(* ======================================================================= *)
(* CamKnowTab.v -- CamEffTab's walk, with known cells: gCurrLevelNum is     *)
(* WMotR and sCameraTriggers[WMotR] is NULL (kfacts).  kw carries the       *)
(* temporaries whose value is known, takes only the live arm of a test on   *)
(* them, and leaves every other statement to CamEffTab.es.                  *)
(* Soundness: CamKnow.v.                                                    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Memory Ctypes Cop Clight Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamEffTab.
Import ListNotations.
Local Open Scope Z_scope.

Definition kfacts : list (ident * memory_chunk * Z * int) :=
  [(camera._gCurrLevelNum, Mint16signed, 0, Int.repr 31); (camera._sCameraTriggers, Mint32, 124, Int.zero)].
Definition kfind (x : ident) (ch : memory_chunk) (z : Z) : option int :=
  match find (fun f => let '(y, c, o, _) := f in Pos.eqb x y && proj_sumbool (chunk_eq ch c) && Z.eqb z o)%bool kfacts with Some (_, _, _, v) => Some v | None => None end.
Definition vint (o : option val) : option int := match o with Some (Vint n) => Some n | _ => None end.
Definition is_cmp (op : binary_operation) : bool := match op with Oeq | One | Olt | Ogt | Ole | Oge => true | _ => false end.
Definition ity (t : type) : bool := match t with Tint _ _ _ => true | _ => false end.
(* the sign after promotion *)
Definition pro (sz : intsize) (si : signedness) : signedness := match sz with I32 => si | _ => Signed end.
Fixpoint kev (lv : list ident) (k : PTree.t int) (a : expr) : option int :=
  match a with
  | Econst_int n _ => Some n
  | Etempvar t _ => k ! t
  | Ecast b ty => match kev lv k b with Some n => vint (sem_cast (Vint n) (typeof b) ty Mem.empty) | None => None end
  | Ebinop op b c _ => if is_cmp op || (ity (typeof b) && ity (typeof c)) then
      match kev lv k b, kev lv k c with Some i, Some j => vint (sem_binary_operation (PTree.empty _) op (Vint i) (typeof b) (Vint j) (typeof c) Mem.empty) | _, _ => None end else None
  | Evar x ty => if mem_idf x lv then None else match access_mode ty with By_value ch => kfind x ch 0 | _ => None end
  | Ederef (Ebinop Oadd (Evar x (Tarray (Tpointer t0 a0) sz a1)) i (Tpointer _ _)) (Tpointer _ _) =>
      if mem_idf x lv || negb (ity (typeof i)) then None else match typeof i, kev lv k i with
      | Tint sz si _, Some n => kfind x Mint32 (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int (pro sz si) n)))) | _, _ => None end
  | _ => None
  end.
Definition ktest (lv : list ident) (k : PTree.t int) (a : expr) : option bool :=
  match kev lv k a with Some n => bool_val (Vint n) (typeof a) Mem.empty | None => None end.
Fixpoint asgd (s : statement) : list ident :=
  match s with
  | Sset t _ => [t]
  | Scall (Some t) _ _ => [t]
  | Sbuiltin (Some t) _ _ _ => [t]
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => asgd a ++ asgd b
  | Sswitch _ l => asgd_ls l
  | Slabel _ a => asgd a
  | _ => [] end
with asgd_ls (l : labeled_statements) : list ident := match l with LSnil => [] | LScons _ s r => asgd s ++ asgd_ls r end.
Definition kkill (k : PTree.t int) (s : statement) : PTree.t int := fold_right (fun t k0 => PTree.remove t k0) k (asgd s).
(* t3: callees whose effect holds from known cells only *)
Definition k_call (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (t3 : etab) (a : expr) (al : list expr) : option (list eff) :=
  match a with
  | Evar g (Tfunction _ _ _) => if mem_idf g lv then None else match et_find g t3 with
      | Some ((pcs, _), l) => if fargs_ok ce ch_FP ch_pins lv tc al pcs then Some l else None | None => None end
  | _ => None end.
Section KW.
Variables (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (rc : fcls) (t2 t3 : etab).
Notation es' := (es ce lv tc rc t2).
Fixpoint kw (k : PTree.t int) (s : statement) : option (res * PTree.t int) :=
  match s with
  | Sset t a => if good ce lv tc rc s then Some (r_one [e_id], match kev lv k a with Some n => PTree.set t n k | None => PTree.remove t k end) else None
  | Ssequence a b => if fl_pair lv a b then option_map (fun r => (r, kkill k s)) (es' s) else
      match kw k a with Some (x, k1) => match kw k1 b with Some (y, k2) => Some (r_seq x y, k2) | None => None end | None => None end
  | Sifthenelse c a b => match ktest lv k c with
      | Some true => kw k a | Some false => kw k b
      | None => match kw k a, kw k b with Some (x, _), Some (y, _) => Some (r_un x y, kkill k s) | _, _ => None end end
  | Sswitch a l => match kev lv k a, typeof a with
      | Some n, Tint _ _ _ => match es' (seq_of_labeled_statement (select_switch (Int.unsigned n) l)) with
          | Some x => Some (R (un (r_n x) (r_b x)) [] (r_r x), kkill k s) | None => None end
      | _, _ => option_map (fun r => (r, kkill k s)) (es' s) end
  | Scall None a al => match k_call ce lv tc t3 a al with Some l => Some (r_one l, kkill k s) | None => option_map (fun r => (r, kkill k s)) (es' s) end
  | _ => option_map (fun r => (r, kkill k s)) (es' s)
  end.
End KW.
