(* ======================================================================= *)
(* DrawGraph.v (unwired: the drawing calls are not in the frame yet,         *)
(* docs/drawing-plan.md step 7) -- the scene graph walk, over any program    *)
(* that resolves the names to these bodies.                                  *)
(*   ND     the nodes the walk can reach, fixed for one drawing               *)
(*   Graph  the clause: read in m0, the memory the drawing starts from.       *)
(*          Lk  the link bytes (type, next, children; sharedChild or func at   *)
(*              20), off everything the drawing writes, so they still hold     *)
(*              m0's values whenever the walk reads them                       *)
(*          Hd  a held-object node's objNode: its callback rewrites it, so it  *)
(*              is in the invariant (HD), and the layer of a node in LYT               *)
(*          Wr  the node cells the walk itself writes: throwMatrix (Th), and   *)
(*              NW: parent of a shared child, and NWT (tag, offset, length:    *)
(*              the animation frame, cameraToObject, a camera's matrixPtr)     *)
(*   TH     afterwards throwMatrix of an object node is as before or NULL.     *)
(*          Inside geo_process_object its own node's is not (RGe's X); the     *)
(*          last store makes it NULL (kz, zr)                                  *)
(*   TG     globals the walk sets to a node of a given type or to NULL; what  *)
(*          they hold is a matter of JZ (Tgk), their cells are off all else    *)
(*   GT     the walk's own functions; LF calls taken by contract; CB the geo   *)
(*          callbacks, a node's tag with the function it may name              *)
(* A NULL node needs no case: the callee's first load is stuck.                *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk PollFlank WpKit.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* CTy z: a node of type z (what the dispatch on the type gives); CAt z d: the address of its byte d;
   CLay: a layer, 0 to 7 *)
Inductive cls := CAny | CGood | CNode | CTy (z : Z) | CAt (z d : Z) | CLay.
(* what a temp holds: a node, NULL or a node of type z, a shared child, the parameter's func, the flags of a node that has a layer *)
Inductive tcl := TN | TT (z : Z) | TS | TF | TL.
(* the types whose functions pass flags >> 8 to geo_append_display_list *)
Definition LYT : list Z := [21; 22; 23; 25; 26; 27; 28; 298; 300].
(* body, type of the parameter (None: any node), classed temps, temps holding a pointer the walk may write through,
   temps read from a display-list cursor, and whether the body stores the parameter's throwMatrix *)
Record grow := { g_f : Clight.function; g_pz : option Z; g_nd : list (ident * tcl); g_gd : list ident; g_sl : list ident; g_x : bool }.
Definition O_THR : Z := 80.
Definition FT : list Z := [259; 268; 276; 298; 300; 302].
Definition LT : list Z := 24 :: 41 :: FT.
Definition NWT : list (Z * Z * Z) := [(24, 64, 8); (24, 84, 12); (276, 52, 4)].
Definition inz (z : Z) (l : list Z) : bool := existsb (Z.eqb z) l.
Lemma inz_in : forall z l, inz z l = true -> In z l.
Proof. intros z l H. apply existsb_exists in H as (y & I & E). apply Z.eqb_eq in E. subst y. exact I. Qed.
Definition isptr (ty : type) : bool := match ty with Tpointer _ a => negb (attr_volatile a) | _ => false end.
Definition iss16 (ty : type) : bool := match access_mode ty with By_value Mint16signed => true | _ => false end.
Fixpoint find_g {A : Type} (x : ident) (T : list (ident * A)) : option A :=
  match T with [] => None | (y, r) :: T' => if Pos.eqb x y then Some r else find_g x T' end.
Lemma find_g_in : forall A x (T : list (ident * A)) r, find_g x T = Some r -> In (x, r) T.
Proof.
  intros A x T r. induction T as [ | (y, s) T IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec x y) as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.
Fixpoint find_fo (S f : ident) (FO : list (ident * ident * Z)) : option Z :=
  match FO with [] => None | (S', f', z) :: l => if Pos.eqb S S' && Pos.eqb f f' then Some z else find_fo S f l end.
Lemma find_fo_in : forall S f FO z, find_fo S f FO = Some z -> In (S, f, z) FO.
Proof.
  intros S f FO z. induction FO as [ | ((S', f'), z') l IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec S S') as [ -> | N ]; cbn [andb] in H; [ | right; exact (IH H) ].
  destruct (Pos.eqb_spec f f') as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.
Definition sub_c (c' c : tcl) : bool :=
  match c', c with
  | TN, TN | TT _, TN | TS, TN | TS, TS | TF, TF | TL, TL => true
  | TT z, TT z' => z =? z'
  | _, _ => false
  end.

Section CHK.
  Variables WG PG : list ident.
  Variable FO : list (ident * ident * Z).
  Variable GT : list (ident * grow).
  Variable LF : list (ident * (list cls * bool)).
  Variable TG : list (ident * Z).
  (* a temp under pointer casts *)
  Fixpoint strip (a : expr) : option ident :=
    match a with
    | Etempvar x ty => if isptr ty then Some x else None
    | Ecast a1 ty => if isptr ty && isptr (typeof a1) then strip a1 else None
    | _ => None
    end.
  (* the lvalue (temp x) + d; an array index only with a constant, over floats *)
  Fixpoint npath (a : expr) : option (ident * Z) :=
    match a with
    | Ederef p _ =>
        match strip p with
        | Some x => Some (x, 0)
        | None =>
            match p with
            | Ebinop Oadd a1 (Econst_int k (Tint I32 Signed _)) _ =>
                match typeof a1, npath a1 with Tarray (Tfloat F32 _) _ _, Some (x, d) => Some (x, d + 4 * Int.signed k) | _, _ => None end
            | _ => None
            end
        end
    | Efield a1 f _ =>
        match typeof a1 with
        | Tstruct St _ => match npath a1, find_fo St f FO with Some (x, d), Some z => Some (x, d + z) | _, _ => None end
        | _ => None
        end
    | _ => None
    end.
  Definition sz4 (ty : type) : bool := match access_mode ty with By_value ch => size_chunk ch =? 4 | _ => false end.
  Definition cls_of (r : grow) : cls := match g_pz r with Some z => CTy z | None => CNode end.
  Section BODY.
    Variables (lv fl sl : list ident) (nd : list (ident * tcl)) (p : ident) (pz : option Z) (gx : bool).
    Definition look (x : ident) : option tcl :=
      match pz with Some z => if Pos.eqb x p then Some (TT z) else find_g x nd | None => find_g x nd end.
    Definition isn (x : ident) : bool := match look x with Some TF | Some TL | None => false | _ => true end.
    Definition tagged (x : ident) (z : Z) : bool := match look x with Some (TT z') => z' =? z | _ => false end.
    Definition fnp : bool := match pz with Some z => inz z FT | None => false end.
    Definition pth (c : tcl) (x : ident) (d : Z) : bool :=
      let sh := (tagged x 24 || tagged x 41) && (d =? 20) in
      match c with
      | TN => isn x && ((d =? 8) || (d =? 16)) || sh
      | TS => sh
      | TT z => tagged x 302 && (d =? 28) && (z =? 24)
      | TF => Pos.eqb x p && fnp && (d =? 20)
      | TL => false
      end.
    Definition isc0 (c : tcl) (a : expr) : bool :=
      match strip a with
      | Some x => match look x with Some c' => sub_c c' c | None => false end
      | None => match npath a with Some (x, d) => isptr (typeof a) && pth c x d | None => false end
      end.
    Definition flg (a : expr) : bool :=
      match npath a with Some (x, d) => existsb (tagged x) LYT && (d =? 2) && iss16 (typeof a) | None => false end.
    Definition isc (c : tcl) (a : expr) : bool := match c with TL => flg a | _ => isc0 c a end.
    Definition tagx (a : expr) : option ident :=
      match npath a with Some (x, d) => if isn x && (d =? 0) && iss16 (typeof a) then Some x else None | None => None end.
    Definition ends_brk (s : statement) : bool := match s with Ssequence _ Sbreak => true | _ => false end.
    (* tf: temp t holds the type of node x.  ts: node x has type c *)
    Definition after (s : statement) : option (ident * ident) :=
      match s with Sset t a => match tagx a with Some x => if Pos.eqb t x then None else Some (t, x) | None => None end | _ => None end.
    Definition adr (z d : Z) (a : expr) : bool :=
      match a with Eaddrof l _ => match npath l with Some (x, d') => tagged x z && (d' =? d) | None => false end | _ => false end.
    Definition lay (a : expr) : bool :=
      match a with
      | Econst_int k (Tint I32 Signed _) => (0 <=? Int.signed k) && (Int.signed k <? 8)
      | Ebinop Oshr (Etempvar t (Tint I16 Signed _)) (Econst_int k (Tint I32 Signed _)) (Tint I32 Signed _) =>
          Int.eq k (Int.repr 8) && match look t with Some TL => true | _ => false end
      | _ => false
      end.
    Definition arg_chk (ts : option (ident * Z)) (c : cls) (a : expr) : bool :=
      match c with
      | CAny => true
      | CGood => FW.hx WG lv fl a
      | CNode => isc TN a
      | CTy z => match strip a with
          | Some x => match ts with Some (y, c') => Pos.eqb x y && (z =? c') | None => false end
              || match pz with Some z' => Pos.eqb x p && (z =? z') | None => false end
          | None => adr z 0 a end
      | CAt z d => adr z d a
      | CLay => lay a
      end.
    Definition nodal (c : cls) : bool := match c with CAny | CGood | CLay => false | _ => true end.
    Fixpoint args_chk (ts : option (ident * Z)) (cs : list cls) (tys : list type) (al : list expr) : bool :=
      match cs, tys, al with
      | [], [], [] => true
      | c :: cs', ty :: tys', a :: al' => (negb (nodal c) || (isptr ty && isptr (typeof a))) && arg_chk ts c a && (match c with CLay => iss16 ty | _ => true end) && args_chk ts cs' tys' al'
      | _, _, _ => false
      end.
    Definition isP (id : ident) : bool := match pz with Some _ => Pos.eqb id p | None => false end.
    Definition res_chk (o : option ident) (g : bool) : bool :=
      match o with None => true | Some id => (mem_id id fl || g) && negb (mem_id id sl) && negb (isP id) && match find_g id nd with None => true | _ => false end end.
    Definition call_chk (ts : option (ident * Z)) (o : option ident) (fid : ident) (tys : list type) (al : list expr) : bool :=
      negb (mem_id fid lv) &&
      match find_g fid GT with
      | Some r => args_chk ts [cls_of r] tys al && res_chk o false
      | None => match find_g fid LF with Some (cs, g) => args_chk ts cs tys al && res_chk o g | None => false end
      end.
    (* func(1 or 5, the parameter, a matrix): 5 only to a held-object node *)
    Definition cb_chk (t : ident) (al : list expr) : bool :=
      match find_g t nd, al with
      | Some TF, [Econst_int c (Tint I32 Signed _); Eaddrof l ty2; a3] =>
          negb (Pos.eqb t p) && fnp && (Int.eq c Int.one || Int.eq c (Int.repr 5) && match pz with Some z => z =? 302 | None => false end)
          && match npath l with Some (x, d) => Pos.eqb x p && (d =? 0) | None => false end && isptr ty2 && FW.hx WG lv fl a3
      | _, _ => false
      end.
    Definition eqc (c : expr) (tf : option (ident * ident)) : option (ident * Z) :=
      match c, tf with
      | Ebinop Oeq (Etempvar t (Tint I16 Signed _)) (Econst_int z (Tint I32 Signed _)) _, Some (t', x) =>
          if Pos.eqb t t' then Some (x, Int.unsigned z) else None
      | _, _ => None
      end.
    Definition nul (r : expr) : bool := match r with Ecast (Econst_int z (Tint I32 Signed _)) ty => Int.eq z Int.zero && isptr ty | _ => false end.
    Definition thr_chk (ts : option (ident * Z)) (l r : expr) : bool :=
      match npath l, ts with
      | Some (x, d), Some (y, c) => Pos.eqb x y && (d =? O_THR) && (c =? 24) && isptr (typeof l) && nul r
      | _, _ => false
      end.
    (* the parameter's own throwMatrix *)
    Definition dst (l : expr) : bool := match npath l with Some (x, d) => Pos.eqb x p && (d =? O_THR) && isptr (typeof l) | None => false end.
    Definition nst (l : expr) : bool :=
      match npath l with
      | Some (x, d) => sz4 (typeof l) && ((match look x with Some TS => d =? 12 | _ => false end)
          || existsb (fun w => match w with (z, d0, n) => tagged x z && (d0 <=? d) && (d + 4 <=? d0 + n) end) NWT)
      | None => false
      end.
    Definition pst (l r : expr) : bool := from lv PG l && isp (typeof l) && isp (typeof r) && px sl r.
    (* a typed global: NULL or a node of its type *)
    Definition tst (l r : expr) : bool :=
      match l with
      | Evar g ty => negb (mem_id g lv) && isptr ty && match find_g g TG with
          | Some z => nul r || match strip r with Some x => tagged x z | None => false end
          | None => false end
      | _ => false
      end.
    Definition set_g (id : ident) (a : expr) : bool :=
      negb (isP id) && match find_g id nd with Some c => mem_id id fl && negb (mem_id id sl) && isc c a | None => set_chk WG PG [] lv fl [] sl id a end.
    Fixpoint chk (tf : option (ident * ident)) (ts : option (ident * Z)) (s : statement) : bool :=
      match s with
      | Sskip | Sbreak | Scontinue | Sreturn None => true
      | Sassign l r => FW.hlv WG lv fl l || thr_chk ts l r || pst l r || nst l || tst l r || (gx && dst l)
      | Sset id a => set_g id a
      | Scall o (Evar fid (Tfunction tys _ _)) al => call_chk ts o fid tys al
      | Scall o (Etempvar t (Tpointer (Tfunction [Tint I32 Signed _; ty2; _] _ _) _)) al => isptr ty2 && cb_chk t al && res_chk o false
      | Ssequence a b => chk None ts a && (ends_brk a || chk (after a) None b)
      | Sloop a b => chk None None a && chk None None b
      | Sifthenelse c a b => chk None (eqc c tf) a && chk None None b
      | Sswitch (Etempvar t (Tint I16 Signed _)) ls => match tf with Some (t', x) => Pos.eqb t t' && swchk x ls | None => false end
      | _ => false
      end
    (* each entry point with its own type; a case that ends in a break hides the cases behind it *)
    with swchk (x : ident) (ls : labeled_statements) : bool :=
      match ls with
      | LSnil => true
      | LScons (Some c) s r => chk None (Some (x, c)) s && ends_brk s && swchk x r
      | LScons None s r => chk None None s && ends_brk s && swchk x r
      end.
    (* nb: ends normally.  zr: ends with the parameter's throwMatrix NULL.  kz: with it as before, or NULL *)
    Fixpoint nb (s : statement) : bool :=
      match s with Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ => true | Ssequence a b | Sifthenelse _ a b => nb a && nb b | _ => false end.
    Fixpoint zr (s : statement) : bool :=
      match s with Sassign l r => dst l && nul r | Ssequence a b => nb a && zr b | _ => false end.
    Fixpoint kz (s : statement) : bool :=
      match s with
      | Sassign l r => negb (dst l) || nul r
      | Ssequence a b => kz a && kz b || nb a && zr b
      | Sifthenelse _ a b => kz a && kz b
      | Sloop _ _ | Sswitch _ _ | Slabel _ _ => false
      | _ => true
      end.
  End BODY.
  Definition lvsG (f : Clight.function) : list ident := map fst (fn_vars f).
  Definition flG (r : grow) : list ident :=
    filter (fun x => negb (mem_id x (g_gd r))) (map fst (fn_params (g_f r)) ++ map fst (fn_temps (g_f r))).
  Definition grow_chk (r : grow) : bool :=
    match fn_params (g_f r) with
    | [(p, _)] => mem_id p (flG r) && negb (mem_id p (g_sl r)) && match g_pz r with Some _ => true | None => match find_g p (g_nd r) with Some TN => true | _ => false end end
        && forallb (fun t => negb (Pos.eqb p (fst t))) (match g_pz r with Some _ => g_nd r | None => [] end)
        && (negb (g_x r) || match g_pz r with Some z => z =? 24 | None => false end && kz p (fn_body (g_f r)))
        && chk (lvsG (g_f r)) (flG r) (g_sl r) (g_nd r) p (g_pz r) (g_x r) None None (fn_body (g_f r))
    | _ => false
    end.
  Definition g_chk : bool := forallb (fun p => grow_chk (snd p)) GT.
  Definition g_bad : list ident := map fst (filter (fun p => negb (grow_chk (snd p))) GT).
End CHK.

Section RUN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables WP WG PG : list ident.
  Variable FO : list (ident * ident * Z).
  Variable GT : list (ident * grow).
  Variable LF : list (ident * (list cls * bool)).
  Variable TG : list (ident * Z).
  Variable CB : list (Z * ident).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JZ : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.

  Definition at_ (o : ptrofs) (d : Z) : Z := Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)).
  Definition tagv (b : block) (o : ptrofs) (z : Z) : Prop := exists i, Mem.load Mint16signed m0 b (at_ o 0) = Some (Vint i) /\ Int.unsigned i = z.
  Definition NDv (v : val) : Prop := v = Vint Int.zero \/ exists b o, v = Vptr b o /\ ND b o.
  Definition NTv (z : Z) (v : val) : Prop := v = Vint Int.zero \/ exists b o, v = Vptr b o /\ ND b o /\ tagv b o z.
  Definition LK : list (Z * Z) := [(0, 2); (8, 4); (16, 4)].
  Definition Lk (b : block) (i : Z) : Prop :=
    exists o d n, ND b o /\ (In (d, n) LK \/ (d = 20 /\ n = 4 /\ exists z, tagv b o z /\ In z LT)) /\ at_ o d <= i < at_ o d + n.
  Definition Hd (b : block) (i : Z) : Prop := exists o, ND b o /\
    (tagv b o 302 /\ at_ o 28 <= i < at_ o 28 + 4 \/ (exists z, In z LYT /\ tagv b o z) /\ at_ o 2 <= i < at_ o 2 + 2).
  Definition Th (b : block) (i : Z) : Prop := exists o, ND b o /\ tagv b o 24 /\ at_ o O_THR <= i < at_ o O_THR + 4.
  (* (b, o) is the shared child of an object node or of the object parent *)
  Definition ShC (b : block) (o : ptrofs) : Prop :=
    exists b1 o1 z, ND b1 o1 /\ tagv b1 o1 z /\ (z = 24 \/ z = 41) /\ Mem.load Mint32 m0 b1 (at_ o1 20) = Some (Vptr b o).
  Definition NW (b : block) (i : Z) : Prop :=
    (exists o, ShC b o /\ at_ o 12 <= i < at_ o 12 + 4) \/
    (exists o z d n, ND b o /\ tagv b o z /\ In (z, d, n) NWT /\ at_ o 0 + d <= i < at_ o 0 + d + n).
  Definition Wr (b : block) (i : Z) : Prop := Th b i \/ NW b i.
  Notation HBx := (HB lp WG m0).
  Notation PBx := (PB lp PG).
  Record Graph : Prop := {
    g_lk : forall b i, Lk b i \/ Hd b i -> Mem.valid_block m0 b /\ ~ HBx b /\ ~ PBx b;
    g_wr : forall b i, Wr b i -> Mem.valid_block m0 b /\ ~ HBx b /\ ~ PBx b /\ SR b i /\ ~ Lk b i /\ ~ Hd b i;
    g_nwt : forall b i, NW b i -> ~ Th b i;
    g_fit : forall b o z d n, ND b o -> tagv b o z -> In (z, d, n) NWT -> at_ o 0 + d + n <= Ptrofs.modulus;
    g_next : forall b o d v, ND b o -> d = 8 \/ d = 16 -> Mem.load Mint32 m0 b (at_ o d) = Some v -> NDv v;
    g_shc : forall b o z v, ND b o -> tagv b o z -> z = 24 \/ z = 41 -> Mem.load Mint32 m0 b (at_ o 20) = Some v -> NDv v;
    g_fn : forall b o z v, ND b o -> tagv b o z -> In z FT -> Mem.load Mint32 m0 b (at_ o 20) = Some v ->
      v = Vint Int.zero \/ exists id b', In (z, id) CB /\ Genv.find_symbol ge id = Some b' /\ v = Vptr b' Ptrofs.zero;
    g_sep : forall b o o', ND b o -> tagv b o 24 -> ND b o' -> tagv b o' 24 ->
      at_ o O_THR = at_ o' O_THR \/ at_ o O_THR + 4 <= at_ o' O_THR \/ at_ o' O_THR + 4 <= at_ o O_THR }.
  Definition HD (m : mem) : Prop :=
    (forall b o v, ND b o -> tagv b o 302 -> Mem.load Mint32 m b (at_ o 28) = Some v -> NTv 24 v) /\
    (forall b o z i, ND b o -> In z LYT -> tagv b o z -> Mem.load Mint16signed m b (at_ o 2) = Some (Vint i) -> 0 <= Int.signed i < 2048).
  Definition JX (m : mem) : Prop := Mem.unchanged_on Lk m0 m /\ HD m /\ JZ m.
  Notation Invx := (Inv lp WP PG [] m0 JX).
  Notation Relx := (Rel lp WP WG PG [] m0 SR JX).
  Definition thr (m : mem) (b : block) (o : ptrofs) : option val := Mem.load Mint32 m b (at_ o O_THR).
  (* but the node X *)
  Definition xne (X : option (block * ptrofs)) (b : block) (o : ptrofs) : Prop :=
    match X with Some (b1, o1) => ~ (b = b1 /\ at_ o O_THR = at_ o1 O_THR) | None => True end.
  Definition THe (X : option (block * ptrofs)) (m m' : mem) : Prop := forall b o, ND b o -> tagv b o 24 -> xne X b o ->
    thr m' b o = thr m b o \/ thr m' b o = Some (Vint Int.zero).
  Definition TH (m m' : mem) : Prop := forall b o, ND b o -> tagv b o 24 -> thr m' b o = thr m b o \/ thr m' b o = Some (Vint Int.zero).
  Definition RGe (X : option (block * ptrofs)) (m m' : mem) : Prop := Relx m m' /\ THe X m m'.
  Definition RG (m m' : mem) : Prop := Relx m m' /\ TH m m'.
  Definition Kx (X : option (block * ptrofs)) (m m' : mem) : Prop :=
    match X with Some (b, o) => thr m' b o = thr m b o \/ thr m' b o = Some (Vint Int.zero) | None => True end.
  Definition Zx (X : option (block * ptrofs)) (m' : mem) : Prop := match X with Some (b, o) => thr m' b o = Some (Vint Int.zero) | None => True end.
  Definition XOK (X : option (block * ptrofs)) : Prop := match X with Some (b, o) => ND b o /\ tagv b o 24 | None => True end.

  Definition TGc (b : block) (i : Z) : Prop := exists g z, In (g, z) TG /\ Genv.find_symbol ge g = Some b /\ 0 <= i < 4.
  Definition Tgo : Prop := forall b i, TGc b i -> ~ HBx b /\ ~ PBx b /\ SR b i /\ ~ Lk b i /\ ~ Hd b i /\ ~ Th b i.
  Definition Tgk : Prop := forall g z b v m m', In (g, z) TG -> Genv.find_symbol ge g = Some b -> NTv z v -> Mem.store Mint32 m b 0 v = Some m' -> JZ m -> JZ m'.
  Hypothesis HG : Graph.
  Hypothesis Hto : Tgo.
  Hypothesis Htk : Tgk.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hwp : forallb (fun g => mem_id g WG) WP = true.
  Hypothesis Dwp : disj PG WG = true.
  (* what the leaves need besides may read no cell the walk writes *)
  Hypothesis Hjz : forall m m', Mem.unchanged_on (fun b i => R lp WG PG m0 b i /\ ~ Wr b i) m m' -> JZ m -> JZ m'.
  Hypothesis Hfo : forall S f z co d bf, In (S, f, z) FO -> (genv_cenv ge) ! S = Some co -> field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) ->
    d = z /\ bf = Full.
  Hypothesis Htab : g_chk WG PG FO GT LF TG = true.
  Hypothesis Hres : forall id r, In (id, r) GT ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (g_f r)).
  Definition clv (c : cls) (v : val) : Prop :=
    match c with CAny => True | CGood => HPv lp WG m0 v | CNode => NDv v | CTy z => exists b o, v = Vptr b o /\ ND b o /\ tagv b o z
    | CAt z d => exists b o, v = Vptr b (Ptrofs.add o (Ptrofs.repr d)) /\ ND b o /\ tagv b o z
    | CLay => exists i, v = Vint i /\ 0 <= Int.signed i < 8 end.
  Hypothesis Hlf : forall fid cs g b fd m vs t m' v, In (fid, (cs, g)) LF -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Invx m -> Forall2 clv cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> RG m m' /\ (g = true -> HPv lp WG m0 v).
  (* a geo callback, called on a node that names it, with GEO_CONTEXT_RENDER or GEO_CONTEXT_HELD_OBJ *)
  Hypothesis Hcb : forall z id b fd m nb no c mt t m' v, In (z, id) CB -> Genv.find_symbol ge id = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> ND nb no -> tagv nb no z -> Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero) ->
    c = Int.one \/ (c = Int.repr 5 /\ z = 302) -> HPv lp WG m0 mt -> Invx m ->
    eval_funcall function_entry2 ge m fd [Vint c; Vptr nb no; mt] t m' v -> RG m m'.

  Lemma jx_keep : forall m m', Mem.unchanged_on (fun b i => R lp WG PG m0 b i /\ ~ Wr b i) m m' -> JX m -> JX m'.
  Proof.
    intros m m' U (L & H & J). split; [ | split; [ | exact (Hjz _ _ U J) ] ].
    - apply (Mem.unchanged_on_trans _ _ _ _ L). eapply Mem.unchanged_on_implies; [ exact U | ].
      intros b i K _. destruct (g_lk HG b i (or_introl K)) as (_ & A & B). split; [ split; assumption | ].
      intros W. destruct (g_wr HG b i W) as (_ & _ & _ & _ & N & _). exact (N K).
    - assert (K : forall b lo ch, (forall i, lo <= i < lo + size_chunk ch -> Hd b i) -> Mem.load ch m' b lo = Mem.load ch m b lo).
      { intros b lo ch D. pose proof (size_chunk_pos ch). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
        + assert (V : Mem.valid_block m0 b) by (apply (g_lk HG b lo); right; apply D; lia). unfold Mem.valid_block in *.
          exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ L)).
        + intros i Hi. destruct (g_lk HG b i (or_intror (D i Hi))) as (_ & A & B). split; [ split; assumption | ].
          intros W. destruct (g_wr HG b i W) as (_ & _ & _ & _ & _ & K). exact (K (D i Hi)). }
      destruct H as (H1 & H2). split.
      + intros b o v N T Lv. rewrite K in Lv; [ exact (H1 b o v N T Lv) | ]. intros i Hi. exists o. split; [ exact N | left; split; [ exact T | exact Hi ] ].
      + intros b o z i N Z T Lv. rewrite K in Lv; [ exact (H2 b o z i N Z T Lv) | ]. intros j Hj. exists o. split; [ exact N | right; split; [ exists z; split; assumption | exact Hj ] ].
  Qed.
  Lemma HjxG : forall m m', Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Proof. intros m m' U. apply jx_keep. eapply Mem.unchanged_on_implies; [ exact U | intros b i (K & _) _; exact K ]. Qed.
  Lemma inv_hb : forall m m', Invx m -> Mem.unchanged_on (fun b _ => ~ HBx b) m m' -> Relx m m'.
  Proof. intros m m' I U. eapply Inv_hb; try eassumption; try reflexivity. exact HjxG. Qed.
  Lemma valid_in : forall m b, Invx m -> Mem.valid_block m0 b -> Mem.valid_block m b.
  Proof. intros m b I V. unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ V (i_nb _ _ _ _ _ _ _ I)). Qed.
  Lemma thr_keep : forall (P : block -> Z -> Prop) m m' b o, Invx m -> ND b o -> tagv b o 24 -> Mem.unchanged_on P m m' ->
    (forall i, at_ o O_THR <= i < at_ o O_THR + 4 -> P b i) -> thr m' b o = thr m b o.
  Proof.
    intros P m m' b o I N T U H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact H ]. apply (valid_in _ _ I).
    apply (g_wr HG b (at_ o O_THR)). left. exists o. split; [ exact N | split; [ exact T | lia ] ].
  Qed.
  Lemma thr_off : forall b o i, ND b o -> tagv b o 24 -> at_ o O_THR <= i < at_ o O_THR + 4 -> ~ HBx b /\ ~ PBx b.
  Proof. intros b o i N T Hi. destruct (g_wr HG b i (or_introl (ex_intro _ o (conj N (conj T Hi))))) as (_ & A & B & _). split; assumption. Qed.
  Lemma rg_hb : forall m m', Invx m -> Mem.unchanged_on (fun b _ => ~ HBx b) m m' -> RG m m'.
  Proof.
    intros m m' I U. split; [ exact (inv_hb _ _ I U) | ]. intros b o N T. left. apply (thr_keep _ _ _ _ _ I N T U).
    intros i Hi. exact (proj1 (thr_off _ _ _ N T Hi)).
  Qed.
  Lemma rg_refl : forall m, Invx m -> RG m m.
  Proof. intros m I. apply (rg_hb _ _ I). apply Mem.unchanged_on_refl. Qed.
  Lemma two_step : forall (x y z : option val) c, y = x \/ y = c -> z = y \/ z = c -> z = x \/ z = c.
  Proof. intros x y z c A [ -> | B ]; [ exact A | right; exact B ]. Qed.
  Lemma rg_trans : forall a b c, RG a b -> RG b c -> RG a c.
  Proof.
    intros a b c (R1 & T1) (R2 & T2). split; [ eapply Rel_trans; eassumption | ]. intros x o N T. exact (two_step _ _ _ _ (T1 x o N T) (T2 x o N T)).
  Qed.
  Lemma rge_trans : forall X a b c, RGe X a b -> RGe X b c -> RGe X a c.
  Proof.
    intros X a b c (R1 & T1) (R2 & T2). split; [ eapply Rel_trans; eassumption | ]. intros x o N T Y. exact (two_step _ _ _ _ (T1 x o N T Y) (T2 x o N T Y)).
  Qed.
  Lemma kx_trans : forall X a b c, Kx X a b -> Kx X b c -> Kx X a c.
  Proof. intros [ (x, o) | ] a b c; [ exact (two_step _ _ _ _) | intros _ _; exact I ]. Qed.
  Lemma rg_e : forall X m m', RG m m' -> RGe X m m'.
  Proof. intros X m m' (A & B). split; [ exact A | intros b o N T _; exact (B b o N T) ]. Qed.
  Lemma rg_k : forall X m m', XOK X -> RG m m' -> Kx X m m'.
  Proof. intros [ (x, o) | ] m m' O (A & B); [ exact (B x o (proj1 O) (proj2 O)) | exact I ]. Qed.
  Lemma zk : forall X m m', Zx X m' -> Kx X m m'.
  Proof. intros [ (x, o) | ] m m' Z; [ right; exact Z | exact I ]. Qed.
  Lemma rge_rg : forall X m m', RGe X m m' -> Kx X m m' -> RG m m'.
  Proof.
    intros X m m' (A & B) K. split; [ exact A | ]. intros b o N T. destruct X as [ (x, y) | ]; [ | exact (B b o N T I) ].
    destruct (eq_block b x) as [ -> | Nb ]; [ | apply (B b o N T); intros (E & _); exact (Nb E) ].
    destruct (Z.eq_dec (at_ o O_THR) (at_ y O_THR)) as [ E | Ne ]; [ unfold Kx, thr in *; rewrite E; exact K | ].
    apply (B x o N T). intros (_ & E). exact (Ne E).
  Qed.
  Lemma rge_inv : forall X a b, RGe X a b -> Invx b.
  Proof. intros X a b ((I & _) & _). exact I. Qed.
  Lemma rg_inv : forall a b, RG a b -> Invx b.
  Proof. intros a b ((I & _) & _). exact I. Qed.

  Definition out_of (b : block) (lo n : Z) (b' : block) (i : Z) : Prop := b' <> b \/ ~ (lo <= i < lo + n).
  Lemma wr_store : forall ch m b lo v m', Invx m -> (forall i, lo <= i < lo + size_chunk ch -> Wr b i) -> Mem.store ch m b lo v = Some m' ->
    Relx m m' /\ Mem.unchanged_on (out_of b lo (size_chunk ch)) m m'.
  Proof.
    intros ch m b lo v m' I W S.
    assert (U : Mem.unchanged_on (out_of b lo (size_chunk ch)) m m').
    { eapply Mem.store_unchanged_on; [ exact S | ]. intros i Hi [ A | A ]; [ exact (A eq_refl) | exact (A Hi) ]. }
    split; [ | exact U ]. pose proof (size_chunk_pos ch) as Ps.
    destruct (g_wr HG b lo (W lo ltac:(lia))) as (_ & _ & P & _). split.
    - constructor.
      + exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
      + intros g b' G Sy. destruct (i_pg _ _ _ _ _ _ _ I g b' G Sy) as (w & L & Sv). exists w. split; [ | exact Sv ].
        apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _. left. intros ->. apply P. exists g. split; assumption.
      + intros g b' w [].
      + refine (jx_keep _ _ _ (i_jx _ _ _ _ _ _ _ I)). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & K) _.
        destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi; exact (K (W i Hi)) | left; exact Nb ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & _ & K) _.
      destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi | left; exact Nb ].
      destruct (g_wr HG b i (W i Hi)) as (_ & _ & _ & Sr & _). exact (K Sr).
  Qed.
  Lemma nw_store : forall ch m b lo v m', Invx m -> (forall i, lo <= i < lo + size_chunk ch -> NW b i) -> Mem.store ch m b lo v = Some m' -> RG m m'.
  Proof.
    intros ch m b lo v m' I W S. destruct (wr_store _ _ _ _ _ _ I (fun i Hi => or_intror (W i Hi)) S) as (A & U). split; [ exact A | ].
    intros b' o' N T. left. apply (thr_keep _ _ _ _ _ I N T U). intros i Hi. destruct (eq_block b' b) as [ -> | Nb ]; [ right | left; exact Nb ].
    intros Hw. apply (g_nwt HG b i (W i Hw)). exists o'. auto.
  Qed.
  Lemma tg_store : forall g z b v m m', Invx m -> In (g, z) TG -> Genv.find_symbol ge g = Some b -> NTv z v -> Mem.store Mint32 m b 0 v = Some m' -> RG m m'.
  Proof.
    intros g z b v m m' I J S N St.
    assert (C : forall i, 0 <= i < 4 -> TGc b i) by (intros i Hi; exists g, z; auto).
    assert (U : Mem.unchanged_on (out_of b 0 4) m m').
    { eapply Mem.store_unchanged_on; [ exact St | ]. intros i Hi [ A | A ]; [ exact (A eq_refl) | exact (A Hi) ]. }
    assert (O : forall b' i, (TGc b' i -> False) -> out_of b 0 4 b' i).
    { intros b' i X. destruct (eq_block b' b) as [ -> | Nb ]; [ right; intros Hi; exact (X (C i Hi)) | left; exact Nb ]. }
    destruct (i_jx _ _ _ _ _ _ _ I) as (L & (H1 & H2) & J0).
    assert (K : forall ch b' lo, (forall i, lo <= i < lo + size_chunk ch -> Hd b' i) -> Mem.load ch m' b' lo = Mem.load ch m b' lo).
    { intros ch b' lo D. pose proof (size_chunk_pos ch). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - apply (valid_in _ _ I). apply (g_lk HG b' lo). right. apply D. lia.
      - intros i Hi. apply O. intros X. exact (proj1 (proj2 (proj2 (proj2 (proj2 (Hto _ _ X))))) (D i Hi)). }
    split; [ split; [ constructor | ] | ].
    - exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros g' b' G Sy. destruct (i_pg _ _ _ _ _ _ _ I g' b' G Sy) as (w & Lw & Sv). exists w. split; [ | exact Sv ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lw ]. intros i _. left. intros ->. apply (proj1 (proj2 (Hto _ _ (C 0 ltac:(lia))))). exists g'. split; assumption.
    - intros g' b' w [].
    - split; [ | split; [ split | exact (Htk _ _ _ _ _ _ J S N St J0) ] ].
      + apply (Mem.unchanged_on_trans _ _ _ _ L). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i Kk _. apply O. intros X. exact (proj1 (proj2 (proj2 (proj2 (Hto _ _ X)))) Kk).
      + intros b' o w Nd T Lw. rewrite K in Lw; [ exact (H1 b' o w Nd T Lw) | ]. intros i Hi. exists o. split; [ exact Nd | left; split; [ exact T | exact Hi ] ].
      + intros b' o y i Nd Y T Lw. rewrite K in Lw; [ exact (H2 b' o y i Nd Y T Lw) | ]. intros q Hq. exists o. split; [ exact Nd | right; split; [ exists y; split; assumption | exact Hq ] ].
    - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & _ & X) _. apply O. intros Y. exact (X (proj1 (proj2 (proj2 (Hto _ _ Y))))).
    - intros b' o Nd T. left. apply (thr_keep _ _ _ _ _ I Nd T U). intros i Hi. apply O. intros X. apply (proj2 (proj2 (proj2 (proj2 (proj2 (Hto _ _ X)))))). exists o. auto.
  Qed.
  Lemma thr_store : forall b o m v m', Invx m -> ND b o -> tagv b o 24 -> Mem.store Mint32 m b (at_ o O_THR) v = Some m' -> RGe (Some (b, o)) m m'.
  Proof.
    intros b o m v m' I N T S. destruct (wr_store Mint32 m b (at_ o O_THR) v m' I) as (A & U); [ | exact S | ].
    { intros i Hi. left. exists o. auto. }
    split; [ exact A | ]. intros b' o' N' T' X. left. apply (thr_keep _ _ _ _ _ I N' T' U). intros i Hi.
    destruct (eq_block b' b) as [ -> | Nb ]; [ right | left; exact Nb ]. cbn [size_chunk].
    destruct (g_sep HG b o o' N T N' T') as [ E | D ]; [ exfalso; apply X; split; [ reflexivity | symmetry; exact E ] | lia ].
  Qed.
  Lemma thr_store0 : forall b o m m', Invx m -> ND b o -> tagv b o 24 -> Mem.store Mint32 m b (at_ o O_THR) (Vint Int.zero) = Some m' ->
    RG m m' /\ thr m' b o = Some (Vint Int.zero).
  Proof.
    intros b o m m' I N T S. assert (Z : thr m' b o = Some (Vint Int.zero)) by exact (Mem.load_store_same _ _ _ _ _ _ S).
    split; [ | exact Z ]. apply (rge_rg (Some (b, o))); [ exact (thr_store _ _ _ _ _ I N T S) | right; exact Z ].
  Qed.

  (* a link read in m reads m0's value *)
  Lemma lk_load : forall m b lo ch v, Invx m -> (forall i, lo <= i < lo + size_chunk ch -> Lk b i) -> Mem.load ch m b lo = Some v -> Mem.load ch m0 b lo = Some v.
  Proof.
    intros m b lo ch v I A L. destruct (i_jx _ _ _ _ _ _ _ I) as (U & _).
    rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact A ].
    apply (g_lk HG b lo). left. apply A. pose proof (size_chunk_pos ch). lia.
  Qed.

  Definition FP (fl sl : list ident) (le : temp_env) : Prop := DrawWalk.Pt lp WP WG m0 fl [] sl le.
  Definition PF (tf : option (ident * ident)) (le : temp_env) : Prop :=
    match tf with None => True | Some (t, x) => exists b o v, le ! x = Some (Vptr b o) /\ ND b o /\ le ! t = Some v /\ (v = Vundef \/ exists i, v = Vint i /\ tagv b o (Int.unsigned i)) end.
  Definition PS (ts : option (ident * Z)) (le : temp_env) : Prop :=
    match ts with None => True | Some (x, c) => exists b o, le ! x = Some (Vptr b o) /\ ND b o /\ tagv b o c end.
  (* the parameter is the node (pb, po) *)
  Definition tcv (pb : block) (po : ptrofs) (c : tcl) (v : val) : Prop :=
    match c with
    | TN => NDv v
    | TT z => NTv z v
    | TS => NDv v /\ forall b o, v = Vptr b o -> ShC b o
    | TF => Mem.load Mint32 m0 pb (at_ po 20) = Some v
    | TL => exists i, v = Vint i /\ 0 <= Int.signed i < 2048
    end.
  Record ST (fl sl : list ident) (nd : list (ident * tcl)) (p : ident) (pz : option Z) (pb : block) (po : ptrofs) (le : temp_env) : Prop := {
    st_f : FP fl sl le;
    st_n : forall t c v, find_g t nd = Some c -> le ! t = Some v -> v = Vundef \/ tcv pb po c v;
    st_p : forall z, pz = Some z -> le ! p = Some (Vptr pb po) /\ ND pb po /\ tagv pb po z }.

  Lemma cast_pp : forall v ty1 ty2 m v', isptr ty1 = true -> isptr ty2 = true -> sem_cast v ty1 ty2 m = Some v' -> v' = v /\ v <> Vundef.
  Proof.
    intros v ty1 ty2 m v' A B C. destruct ty1; try discriminate A. destruct ty2; try discriminate B.
    cbn in C. destruct v; try discriminate C; injection C as <-; split; [ reflexivity | discriminate | reflexivity | discriminate ].
  Qed.
  Lemma ptr_am : forall ty, isptr ty = true -> access_mode ty = By_value Mint32.
  Proof. intros [] H; try discriminate H. reflexivity. Qed.
  Lemma add_at : forall o d z, Ptrofs.add (Ptrofs.add o (Ptrofs.repr d)) (Ptrofs.repr z) = Ptrofs.add o (Ptrofs.repr (d + z)).
  Proof.
    intros o d z. rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.add. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_sym.
    apply Ptrofs.eqm_add; apply Ptrofs.eqm_unsigned_repr.
  Qed.
  Lemma at_fit : forall o d k, 0 <= d -> at_ o 0 + d + k <= Ptrofs.modulus -> 0 < k -> at_ o d = at_ o 0 + d.
  Proof.
    intros o d k D F K. unfold at_ in *. change (Ptrofs.repr 0) with Ptrofs.zero in *. rewrite Ptrofs.add_zero in *. pose proof (Ptrofs.unsigned_range o) as Ro.
    unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by (unfold Ptrofs.max_unsigned; lia). apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
  Qed.

  Section EX.
    Variables (lv fl sl : list ident) (nd : list (ident * tcl)) (p : ident) (pz : option Z) (pb : block) (po : ptrofs) (e : env) (le : temp_env) (m : mem).
    Hypothesis HE : FW.Env lp WG m0 lv e.
    Hypothesis HS : ST fl sl nd p pz pb po le.
    Hypothesis HI : Invx m.
    Lemma gxG : forall a v, FW.hx WG lv fl a = true -> eval_expr ge e le m a v -> HPv lp WG m0 v.
    Proof. intros a v G E. exact (proj1 (FW.hx_sound lp WG m0 lv fl [] e le m HE (proj1 (st_f _ _ _ _ _ _ _ _ HS)) a) v E G). Qed.
    Lemma glvG : forall a loc ofs bf, FW.hlv WG lv fl a = true -> eval_lvalue ge e le m a loc ofs bf -> HBx loc.
    Proof. intros a loc ofs bf G E. exact (proj2 (FW.hx_sound lp WG m0 lv fl [] e le m HE (proj1 (st_f _ _ _ _ _ _ _ _ HS)) a) loc ofs bf E G). Qed.
    Lemma strip_ok : forall a x v, strip a = Some x -> eval_expr ge e le m a v -> le ! x = Some v /\ isptr (typeof a) = true.
    Proof.
      induction a; intros x v S E; try discriminate S; cbn [strip] in S.
      - destruct (isptr t) eqn:P; [ injection S as -> | discriminate S ].
        inv E; [ split; assumption | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      - destruct (isptr t) eqn:P; [ | discriminate S ]. destruct (isptr (typeof a)) eqn:Q; [ | discriminate S ]. cbn [andb] in S.
        inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : eval_expr _ _ _ _ a ?w, Y : sem_cast ?w _ _ _ = Some _ |- _ =>
          destruct (cast_pp _ _ _ _ _ Q P Y) as (-> & _); split; [ exact (proj1 (IHa _ _ S X)) | exact P ] end.
    Qed.
    (* an lvalue of by-reference type evaluates to its address *)
    Lemma ref_ok : forall a x d bl ofs, npath FO a = Some (x, d) -> access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy ->
      eval_expr ge e le m a (Vptr bl ofs) -> exists bf', eval_lvalue ge e le m a bl ofs bf'.
    Proof.
      intros a x d bl ofs Na Ac X. inv X; cbn [npath] in Na; try discriminate Na.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end.
      - destruct Ac; congruence.
      - eexists; eassumption.
      - eexists; eassumption.
      - match goal with Y : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Y end.
    Qed.
    Definition npo (a : expr) : Prop := forall x d bl w bf, npath FO a = Some (x, d) -> eval_lvalue ge e le m a bl w bf ->
      bf = Full /\ exists o, le ! x = Some (Vptr bl o) /\ w = Ptrofs.add o (Ptrofs.repr d).
    Lemma npath_ok2 : forall a, npo a /\ match a with Ebinop _ a1 _ _ => npo a1 | _ => True end.
    Proof.
      induction a as [ | | | | | | a IHa t | | | op a1 IHa1 a2 _ tb | | a IHa f t | | ]; (split; [ | try exact I ]); try (intros x d bl w bf S E; discriminate S).
      - intros x d bl w bf S E. cbn [npath] in S. destruct (strip a) as [ y | ] eqn:Y.
        + injection S as -> <-. inv E. split; [ reflexivity | ].
          exists w. split; [ exact (proj1 (strip_ok _ _ _ Y ltac:(eassumption))) | symmetry; apply Ptrofs.add_zero ].
        + destruct a as [ | | | | | | | | | op a1 a2 tb | | | | ]; try discriminate S. destruct op; try discriminate S.
          destruct a2 as [ k tk | | | | | | | | | | | | | ]; try discriminate S. destruct tk as [ | [] [] ? | | | | | | | ]; try discriminate S.
          destruct (typeof a1) as [ | | | | | [ | | | [] ? | | | | | ] n ta | | | ] eqn:Ta; try discriminate S.
          destruct (npath FO a1) as [ (y, d1) | ] eqn:Na; [ | discriminate S ]. injection S as -> <-. destruct IHa as (_ & IH).
          inv E. match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv X end; [ | match goal with L : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv L end ].
          match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X end; [ | match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end ].
          match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename X into Op end. rewrite Ta in Op.
          match goal with X : eval_expr _ _ _ _ a1 ?u |- _ => rename X into E1; destruct u as [ | iu | | | | bu ou ]; try (cbn in Op; discriminate Op) end.
          destruct (ref_ok _ _ _ _ _ Na ltac:(rewrite Ta; left; reflexivity) E1) as (bf' & L). destruct (IH _ _ _ _ _ Na L) as (_ & o & Lo & ->).
          change (Some (Vptr bu (Ptrofs.add (Ptrofs.add o (Ptrofs.repr d1)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints k)))) = Some (Vptr bl w)) in Op.
          injection Op as <- <-. split; [ reflexivity | ]. exists o. split; [ exact Lo | ]. rewrite <- add_at. f_equal.
          unfold Ptrofs.of_ints, Ptrofs.mul. apply Ptrofs.eqm_samerepr.
          change (Ptrofs.eqm (Ptrofs.unsigned (Ptrofs.repr 4) * Ptrofs.unsigned (Ptrofs.repr (Int.signed k))) (4 * Int.signed k)). apply Ptrofs.eqm_mult; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
      - exact (proj1 IHa1).
      - intros x d bl w bf S E. cbn [npath] in S. destruct (typeof a) as [ | | | | | | | Sn sa | ] eqn:Ta; try discriminate S.
        destruct (npath FO a) as [ (y, d1) | ] eqn:Na; [ | discriminate S ]. destruct (find_fo Sn f FO) as [ z | ] eqn:F; [ | discriminate S ].
        injection S as -> <-. apply find_fo_in in F.
        inv E; [ | congruence ].
        match goal with X : typeof a = Tstruct _ _ |- _ => rewrite Ta in X; injection X as <- <- end.
        match goal with C : _ ! Sn = Some _, D : field_offset _ _ _ = OK _ |- _ => destruct (Hfo _ _ _ _ _ _ F C D) as (-> & ->) end.
        split; [ reflexivity | ].
        match goal with X : eval_expr _ _ _ _ a _ |- _ => destruct (ref_ok _ _ _ _ _ Na ltac:(rewrite Ta; right; reflexivity) X) as (bf' & L) end.
        destruct (proj1 IHa _ _ _ _ _ Na L) as (_ & o & Lo & ->). exists o. split; [ exact Lo | apply add_at ].
    Qed.
    Lemma npath_ok : forall a x d bl w bf, npath FO a = Some (x, d) -> eval_lvalue ge e le m a bl w bf ->
      bf = Full /\ exists o, le ! x = Some (Vptr bl o) /\ w = Ptrofs.add o (Ptrofs.repr d).
    Proof. intros a. exact (proj1 (npath_ok2 a)). Qed.
    Lemma ld32 : forall a x d v, npath FO a = Some (x, d) -> isptr (typeof a) = true -> eval_expr ge e le m a v ->
      exists b o, le ! x = Some (Vptr b o) /\ Mem.load Mint32 m b (at_ o d) = Some v.
    Proof.
      intros a x d v P A E. inv E; cbn [npath] in P; try discriminate P.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (-> & o & Lo & ->) end.
      exists loc, o. split; [ exact Lo | ]. apply ptr_am in A.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end. assumption.
    Qed.
    Lemma look_ok : forall x c v, look nd p pz x = Some c -> le ! x = Some v -> v = Vundef \/ tcv pb po c v.
    Proof.
      intros x c v H L. unfold look in H. destruct pz as [ z | ] eqn:Z; [ | exact (st_n _ _ _ _ _ _ _ _ HS _ _ _ H L) ].
      destruct (Pos.eqb_spec x p) as [ -> | N ]; [ | exact (st_n _ _ _ _ _ _ _ _ HS _ _ _ H L) ]. injection H as <-.
      destruct (st_p _ _ _ _ _ _ _ _ HS z eq_refl) as (Lp & N & T). rewrite L in Lp. injection Lp as ->. right. right. exists pb, po. auto.
    Qed.
    Lemma isn_ok : forall x b o, isn nd p pz x = true -> le ! x = Some (Vptr b o) -> ND b o.
    Proof.
      intros x b o H L. unfold isn in H. destruct (look nd p pz x) as [ c | ] eqn:K; [ | discriminate H ].
      destruct (look_ok _ _ _ K L) as [ X | X ]; [ discriminate X | ].
      destruct c as [ | tz | | | ]; try discriminate H; cbn [tcv] in X; [ | | destruct X as (X & _) ];
        (destruct X as [ X | (b' & o' & X & N) ]; [ discriminate X | injection X as <- <- ]); [ exact N | exact (proj1 N) | exact N ].
    Qed.
    Lemma tagged_ok : forall x z b o, tagged nd p pz x z = true -> le ! x = Some (Vptr b o) -> ND b o /\ tagv b o z.
    Proof.
      intros x z b o H L. unfold tagged in H. destruct (look nd p pz x) as [ [ | z' | | | ] | ] eqn:K; try discriminate H. apply Z.eqb_eq in H. subst z'.
      destruct (look_ok _ _ _ K L) as [ X | [ X | (b' & o' & X & N) ] ]; try discriminate X. injection X as <- <-. exact N.
    Qed.
    Lemma sub_ok : forall c' c v, sub_c c' c = true -> tcv pb po c' v -> tcv pb po c v.
    Proof.
      intros [ | z | | | ] [ | z' | | | ] v H K; try discriminate H; try exact K.
      - destruct K as [ K | (b & o & K & N & _) ]; [ left; exact K | right; exists b, o; auto ].
      - apply Z.eqb_eq in H. subst z'. exact K.
      - exact (proj1 K).
    Qed.
    Lemma lk4 : forall b o d v, ND b o -> d = 8 \/ d = 16 \/ (d = 20 /\ exists z, tagv b o z /\ In z LT) -> Mem.load Mint32 m b (at_ o d) = Some v ->
      Mem.load Mint32 m0 b (at_ o d) = Some v.
    Proof.
      intros b o d v N D L. apply (lk_load _ _ _ _ _ HI) in L; [ exact L | ]. intros i Hi. exists o, d, 4. split; [ exact N | split; [ | exact Hi ] ].
      unfold LK. cbn [In]. destruct D as [ -> | [ -> | (-> & X) ] ]; auto 8.
    Qed.
    Lemma isc0_ok : forall c a v, isc0 FO nd p pz c a = true -> eval_expr ge e le m a v -> v = Vundef \/ tcv pb po c v.
    Proof.
      intros c a v H E. unfold isc0 in H. destruct (strip a) as [ x | ] eqn:Sa.
      { destruct (look nd p pz x) as [ c' | ] eqn:K; [ | discriminate H ].
        destruct (look_ok _ _ _ K (proj1 (strip_ok _ _ _ Sa E))) as [ X | X ]; [ left; exact X | right; exact (sub_ok _ _ _ H X) ]. }
      destruct (npath FO a) as [ (x, d) | ] eqn:P; [ | discriminate H ]. apply andb_prop in H as (A & H). right.
      destruct (ld32 _ _ _ _ P A E) as (b & o & Lx & L).
      assert (SH : (tagged nd p pz x 24 || tagged nd p pz x 41) && (d =? 20) = true -> NDv v /\ forall b' o', v = Vptr b' o' -> ShC b' o').
      { intros Q. apply andb_prop in Q as (Q & D). apply Z.eqb_eq in D. subst d.
        assert (T : exists z, (z = 24 \/ z = 41) /\ ND b o /\ tagv b o z)
          by (apply orb_true_iff in Q as [ Q | Q ]; destruct (tagged_ok _ _ _ _ Q Lx); eauto 6).
        destruct T as (z & Hz & N & T). apply lk4 in L; [ | exact N | right; right; split; [ reflexivity | exists z; split; [ exact T | unfold LT; cbn [In]; destruct Hz as [ -> | -> ]; auto ] ] ].
        split; [ exact (g_shc HG _ _ _ _ N T Hz L) | ]. intros b' o' ->. exists b, o, z. auto. }
      destruct c as [ | z | | | ]; cbn [pth] in H; cbn [tcv]; [ | | | | discriminate H ].
      - apply orb_true_iff in H as [ H | H ]; [ | exact (proj1 (SH H)) ]. apply andb_prop in H as (N & D). apply (isn_ok _ _ _ N) in Lx.
        assert (D' : d = 8 \/ d = 16) by (apply orb_true_iff in D as [ D | D ]; apply Z.eqb_eq in D; auto).
        apply (g_next HG b o d v Lx D'). apply (lk4 b o d v Lx); [ tauto | exact L ].
      - apply andb_prop in H as (H & Z). apply andb_prop in H as (H & D). apply Z.eqb_eq in Z. apply Z.eqb_eq in D. subst z d.
        destruct (tagged_ok _ _ _ _ H Lx) as (N & T). destruct (i_jx _ _ _ _ _ _ _ HI) as (_ & (K & _) & _). exact (K b o v N T L).
      - exact (SH H).
      - apply andb_prop in H as (H & D). apply andb_prop in H as (X & F). apply Z.eqb_eq in D. apply Pos.eqb_eq in X. subst d x. unfold fnp in F.
        destruct pz as [ z | ] eqn:Z; [ | discriminate F ]. destruct (st_p _ _ _ _ _ _ _ _ HS z eq_refl) as (Lp & N & T). rewrite Lx in Lp. injection Lp as -> ->.
        apply lk4; [ exact N | | exact L ]. right. right. split; [ reflexivity | ]. exists z. split; [ exact T | right; right; exact (inz_in _ _ F) ].
    Qed.
    (* a 16-bit read at a node's path *)
    Lemma ld16 : forall a x d v, npath FO a = Some (x, d) -> iss16 (typeof a) = true -> eval_expr ge e le m a v ->
      exists b o, le ! x = Some (Vptr b o) /\ Mem.load Mint16signed m b (at_ o d) = Some v /\ (v = Vundef \/ exists i, v = Vint i).
    Proof.
      intros a x d v P A E.
      assert (A' : access_mode (typeof a) = By_value Mint16signed).
      { unfold iss16 in A. destruct (access_mode (typeof a)) as [ [] | | | ]; try discriminate A. reflexivity. }
      inv E; cbn [npath] in P; try discriminate P.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (-> & o & Lo & ->) end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint16signed) by congruence; subst c end.
      match goal with X : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in X; rename X into L end.
      exists loc, o. split; [ exact Lo | split; [ exact L | ] ].
      pose proof (Mem.load_cast _ _ _ _ _ L) as Ty. cbn in Ty. destruct v as [ | i | | | | ]; try discriminate Ty; eauto.
    Qed.
    Lemma flg_ok : forall a v, flg FO nd p pz a = true -> eval_expr ge e le m a v -> v = Vundef \/ tcv pb po TL v.
    Proof.
      intros a v H E. unfold flg in H. destruct (npath FO a) as [ (x, d) | ] eqn:P; [ | discriminate H ].
      apply andb_prop in H as (H & A). apply andb_prop in H as (H & D). apply Z.eqb_eq in D. subst d.
      apply existsb_exists in H as (z & Z & T). destruct (ld16 _ _ _ _ P A E) as (b & o & Lx & L & [ -> | (i & ->) ]); [ left; reflexivity | right ].
      destruct (tagged_ok _ _ _ _ T Lx) as (N & T'). destruct (i_jx _ _ _ _ _ _ _ HI) as (_ & (_ & K) & _). exists i. split; [ reflexivity | exact (K b o z i N Z T' L) ].
    Qed.
    Lemma isc_ok : forall c a v, isc FO nd p pz c a = true -> eval_expr ge e le m a v -> v = Vundef \/ tcv pb po c v.
    Proof. intros [ | z | | | ] a v H; try exact (isc0_ok _ a v H). exact (flg_ok a v H). Qed.
    Lemma lay_ok : forall a v1 v ty, lay nd p pz a = true -> iss16 ty = true -> eval_expr ge e le m a v1 -> sem_cast v1 (typeof a) ty m = Some v -> clv CLay v.
    Proof.
      assert (G : forall i ty v, 0 <= Int.signed i < 8 -> iss16 ty = true -> sem_cast (Vint i) tint ty m = Some v -> clv CLay v).
      { intros i ty v B T C. destruct ty as [ | [] [] ? | | [] ? | | | | | ]; try discriminate T. cbn in C. injection C as <-.
        exists i. split; [ f_equal | exact B ]. rewrite <- (Int.repr_signed i). apply WpKit.sext_small. lia. }
      intros a v1 v ty H T E C. destruct a as [ k tk | | | | | | | | | op a1 a2 tb | | | | ]; try discriminate H.
      - destruct tk as [ | [] [] ? | | | | | | | ]; try discriminate H. cbn [lay] in H. apply andb_prop in H as (H1 & H2).
        apply Z.leb_le in H1. apply Z.ltb_lt in H2. inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        exact (G k ty v (conj H1 H2) T C).
      - destruct op; try discriminate H. destruct a1 as [ | | | | | t tt | | | | | | | | ]; try discriminate H. destruct tt as [ | [] [] ? | | | | | | | ]; try discriminate H.
        destruct a2 as [ k tk | | | | | | | | | | | | | ]; try discriminate H. destruct tk as [ | [] [] ? | | | | | | | ]; try discriminate H.
        destruct tb as [ | [] [] ? | | | | | | | ]; try discriminate H. cbn [lay] in H. apply andb_prop in H as (H1 & H2). apply Int.same_if_eq in H1. subst k.
        destruct (look nd p pz t) as [ [ | | | | ] | ] eqn:K; try discriminate H2.
        inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
        match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
        match goal with X : le ! t = Some ?u |- _ => destruct (look_ok _ _ _ K X) as [ -> | (i & -> & B) ] end;
          match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in X; try discriminate X; injection X as <- end.
        refine (G _ ty v _ T C). unfold Int.shr. change (Int.unsigned (Int.repr 8)) with 8. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
        assert (0 <= Int.signed i / 256 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
        rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). assumption.
    Qed.
    Lemma tagx_ok : forall a x v, tagx FO nd p pz a = Some x -> eval_expr ge e le m a v ->
      exists b o, le ! x = Some (Vptr b o) /\ ND b o /\ (v = Vundef \/ exists i, v = Vint i /\ tagv b o (Int.unsigned i)).
    Proof.
      intros a x v H E. unfold tagx in H. destruct (npath FO a) as [ (y, d) | ] eqn:P; [ | discriminate H ].
      destruct (isn nd p pz y && (d =? 0) && iss16 (typeof a)) eqn:C; [ injection H as -> | discriminate H ].
      apply andb_prop in C as (C & A). apply andb_prop in C as (C & D). apply Z.eqb_eq in D. subst d.
      assert (A' : access_mode (typeof a) = By_value Mint16signed).
      { unfold iss16 in A. destruct (access_mode (typeof a)) as [ [] | | | ]; try discriminate A. reflexivity. }
      inv E; cbn [npath] in P; try discriminate P.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (-> & o & Lo & ->) end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; try congruence end.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint16signed) by congruence; subst c end.
      match goal with X : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in X; rename X into L end.
      pose proof (isn_ok _ _ _ C Lo) as N.
      exists loc, o. split; [ exact Lo | split; [ exact N | ] ].
      pose proof (Mem.load_cast _ _ _ _ _ L) as Ty. cbn in Ty. destruct v as [ | i | | | | ]; try discriminate Ty; [ left; reflexivity | right ].
      exists i. split; [ reflexivity | ]. exists i. split; [ | reflexivity ].
      apply (lk_load m loc (at_ o 0) Mint16signed _ HI); [ | exact L ]. intros j Hj. exists o, 0, 2. split; [ exact N | split; [ left; left; reflexivity | exact Hj ] ].
    Qed.
    Lemma adr_ok : forall z d a v, adr FO nd p pz z d a = true -> eval_expr ge e le m a v -> clv (CAt z d) v.
    Proof.
      intros z d a v H E. unfold adr in H. destruct a as [ | | | | | | | l ty | | | | | | ]; try discriminate H.
      destruct (npath FO l) as [ (x, d') | ] eqn:P; [ | discriminate H ]. apply andb_prop in H as (H & D). apply Z.eqb_eq in D. subst d'.
      inv E; [ | match goal with L : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv L end ].
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ P L) as (_ & o & Lo & ->) end.
      destruct (tagged_ok _ _ _ _ H Lo). exists loc, o. auto.
    Qed.
    Lemma args_okG : forall ts cs tys al vl, PS ts le -> args_chk WG FO lv fl nd p pz ts cs tys al = true -> eval_exprlist ge e le m al tys vl -> Forall2 clv cs vl.
    Proof.
      intros ts cs tys al vl HT H E. revert cs H. induction E as [ | a al ty tyl v1 v vl Ea C El IH ]; intros [ | c cs ] H; try discriminate H; [ constructor | ].
      cbn [args_chk] in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H & H4). apply andb_prop in H as (H1 & H2). constructor; [ | exact (IH _ H3) ].
      destruct c as [ | | | z | z d | ]; cbn [arg_chk nodal negb orb] in H1, H2; cbn [clv]; [ exact I | | | | | exact (lay_ok _ _ _ _ H2 H4 Ea C) ].
      1: { intros b o ->. apply (sem_cast_vptr_inv _ _ _ _ _ _) in C. subst v1. exact (gxG _ _ H2 Ea b o eq_refl). }
      all: apply andb_prop in H1 as (P1 & P2); destruct (cast_pp _ _ _ _ _ P2 P1 C) as (-> & Nu).
      - destruct (isc_ok TN _ _ H2 Ea) as [ -> | N ]; [ destruct (Nu eq_refl) | exact N ].
      - destruct (strip a) as [ x | ] eqn:Sa.
        + apply orb_true_iff in H2 as [ H2 | H2 ].
          * destruct ts as [ (y, c') | ]; [ | discriminate H2 ].
            apply andb_prop in H2 as (Q1 & Q2). apply Pos.eqb_eq in Q1. apply Z.eqb_eq in Q2. subst y c'.
            destruct HT as (b & o & Lx & N & T). rewrite (proj1 (strip_ok _ _ _ Sa Ea)) in Lx. injection Lx as ->. exists b, o. auto.
          * destruct pz as [ z' | ] eqn:Z; [ | discriminate H2 ]. apply andb_prop in H2 as (Q1 & Q2). apply Pos.eqb_eq in Q1. apply Z.eqb_eq in Q2. subst x z'.
            destruct (st_p _ _ _ _ _ _ _ _ HS z eq_refl) as (Lx & N & T). rewrite (proj1 (strip_ok _ _ _ Sa Ea)) in Lx. injection Lx as ->. exists pb, po. auto.
        + destruct (adr_ok _ _ _ _ H2 Ea) as (b & o & -> & N). exists b, o. rewrite Ptrofs.add_zero. auto.
      - exact (adr_ok _ _ _ _ H2 Ea).
    Qed.
    Lemma nul_ok : forall r ty v2 v, nul r = true -> isptr ty = true -> eval_expr ge e le m r v2 -> sem_cast v2 (typeof r) ty m = Some v -> v = Vint Int.zero.
    Proof.
      intros r ty v2 v H T Er C. destruct r as [ | | | | | | | | | | r1 tr | | | ]; try discriminate H. destruct r1 as [ z tz | | | | | | | | | | | | | ]; try discriminate H.
      destruct tz as [ | [] [] ? | | | | | | | ]; try discriminate H. cbn [nul] in H. apply andb_prop in H as (Z & Pt). apply Int.same_if_eq in Z. subst z.
      assert (v2 = Vint Int.zero).
      { inv Er; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
        destruct tr; try discriminate Pt. match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. reflexivity. }
      subst v2. exact (proj1 (cast_pp _ _ _ _ _ Pt T C)).
    Qed.
    Lemma as32 : forall ty loc o v m', isptr ty = true -> assign_loc ge ty m loc o Full v m' -> Mem.store Mint32 m loc (Ptrofs.unsigned o) v = Some m'.
    Proof.
      intros ty loc o v m' T A. apply ptr_am in T. inv A; try congruence.
      match goal with X : access_mode _ = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end. assumption.
    Qed.
    Lemma tst_ok : forall l r loc ofs bf v2 v m', tst TG lv nd p pz l r = true -> eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
      sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m loc ofs bf v m' -> RG m m'.
    Proof.
      intros l r loc ofs bf v2 v m' H El Er C A. destruct l as [ | | | | g ty | | | | | | | | | ]; try discriminate H. cbn [tst] in H. cbn [typeof] in C, A.
      apply andb_prop in H as (H & H2). apply andb_prop in H as (Nl & Pt). apply negb_true_iff in Nl. destruct (find_g g TG) as [ z | ] eqn:G; [ | discriminate H2 ]. apply find_g_in in G.
      pose proof (proj1 (proj2 HE) g Nl) as Ne. inv El; [ congruence | ]. apply (as32 _ _ _ _ _ Pt) in A.
      refine (tg_store g z _ v m m' HI G ltac:(eassumption) _ A).
      apply orb_true_iff in H2 as [ H2 | H2 ]; [ left; exact (nul_ok _ _ _ _ H2 Pt Er C) | ].
      destruct (strip r) as [ x | ] eqn:Sr; [ | discriminate H2 ]. destruct (strip_ok _ _ _ Sr Er) as (Lx & Pr). destruct (cast_pp _ _ _ _ _ Pr Pt C) as (-> & Nu).
      unfold tagged in H2. destruct (look nd p pz x) as [ [ | z' | | | ] | ] eqn:K; try discriminate H2. apply Z.eqb_eq in H2. subst z'.
      destruct (look_ok _ _ _ K Lx) as [ X | X ]; [ destruct (Nu X) | exact X ].
    Qed.
    Lemma thr_ok : forall ts l r loc ofs bf v2 v m', PS ts le -> thr_chk FO ts l r = true -> eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
      sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m loc ofs bf v m' -> RG m m'.
    Proof.
      intros ts l r loc ofs bf v2 v m' HT H El Er C A. unfold thr_chk in H.
      destruct (npath FO l) as [ (x, d) | ] eqn:P; [ | discriminate H ]. destruct ts as [ (y, c) | ]; [ | discriminate H ].
      apply andb_prop in H as (H & H5). apply andb_prop in H as (H & H4). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      apply Pos.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst y d c.
      destruct (npath_ok _ _ _ _ _ _ P El) as (-> & o & Lo & ->). destruct HT as (b & o' & Lx & N & T). rewrite Lo in Lx. injection Lx as <- <-.
      rewrite (nul_ok _ _ _ _ H5 H4 Er C) in A. exact (proj1 (thr_store0 _ _ _ _ HI N T (as32 _ _ _ _ _ H4 A))).
    Qed.
    (* the parameter's throwMatrix, when the parameter is an object node *)
    Lemma dst_ok : forall l r loc ofs bf v2 v m', pz = Some 24 -> dst FO p l = true -> eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
      sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m loc ofs bf v m' ->
      RGe (Some (pb, po)) m m' /\ (nul r = true -> RG m m' /\ thr m' pb po = Some (Vint Int.zero)).
    Proof.
      intros l r loc ofs bf v2 v m' Z H El Er C A. unfold dst in H. destruct (npath FO l) as [ (x, d) | ] eqn:P; [ | discriminate H ].
      apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply Pos.eqb_eq in H1. apply Z.eqb_eq in H2. subst x d.
      destruct (npath_ok _ _ _ _ _ _ P El) as (-> & o & Lo & ->). destruct (st_p _ _ _ _ _ _ _ _ HS _ Z) as (Lp & N & T). rewrite Lo in Lp. injection Lp as -> ->.
      apply (as32 _ _ _ _ _ H3) in A. split; [ exact (thr_store _ _ _ _ _ HI N T A) | ]. intros Hn.
      rewrite (nul_ok _ _ _ _ Hn H3 Er C) in A. exact (thr_store0 _ _ _ _ HI N T A).
    Qed.
    Lemma nst_ok : forall l loc ofs bf v m', nst FO nd p pz l = true -> eval_lvalue ge e le m l loc ofs bf -> assign_loc ge (typeof l) m loc ofs bf v m' -> RG m m'.
    Proof.
      intros l loc ofs bf v m' H El A. unfold nst in H. destruct (npath FO l) as [ (x, d) | ] eqn:P; [ | discriminate H ]. apply andb_prop in H as (S4 & H).
      destruct (npath_ok _ _ _ _ _ _ P El) as (-> & o & Lo & ->).
      assert (X : exists ch, size_chunk ch = 4 /\ Mem.store ch m loc (at_ o d) v = Some m').
      { unfold sz4 in S4. inv A.
        - match goal with X : access_mode _ = By_value ?c |- _ => rewrite X in S4; exists c end. split; [ apply Z.eqb_eq; exact S4 | assumption ].
        - match goal with X : access_mode _ = By_copy |- _ => rewrite X in S4 end. discriminate S4. }
      destruct X as (ch & Sz & St). apply (nw_store _ _ _ _ _ _ HI) in St; [ exact St | ]. rewrite Sz. intros i Hi.
      apply orb_true_iff in H as [ H | H ].
      - left. destruct (look nd p pz x) as [ [ | | | | ] | ] eqn:K; try discriminate H. apply Z.eqb_eq in H. subst d.
        destruct (look_ok _ _ _ K Lo) as [ X | (_ & X) ]; [ discriminate X | ]. exists o. split; [ exact (X _ _ eq_refl) | exact Hi ].
      - right. apply existsb_exists in H as (((z & d0) & n) & In1 & H). apply andb_prop in H as (H & H2). apply andb_prop in H as (H & H1).
        apply Z.leb_le in H1. apply Z.leb_le in H2. destruct (tagged_ok _ _ _ _ H Lo) as (N & T). exists o, z, d0, n. split; [ exact N | split; [ exact T | split; [ exact In1 | ] ] ].
        pose proof (g_fit HG _ _ _ _ _ N T In1) as F.
        assert (0 <= d0) by (unfold NWT in In1; cbn [In] in In1; destruct In1 as [ E | [ E | [ E | [] ] ] ]; injection E as <- <- <-; lia).
        rewrite (at_fit o d 4) in Hi; lia.
    Qed.
    Lemma pst_ok : forall l r loc ofs bf v2 v m', pst PG lv sl l r = true -> eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
      sem_cast v2 (typeof r) (typeof l) m = Some v -> assign_loc ge (typeof l) m loc ofs bf v m' -> RG m m'.
    Proof.
      intros l r loc ofs bf v2 v m' H El Er C A. unfold pst in H. apply andb_prop in H as (H & H4). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
      destruct (from_inv _ _ _ H1) as (g & ty & -> & G & Ng & Am). destruct (glob_lv _ _ _ _ _ HE _ _ _ _ _ _ _ Ng El) as (Sy & -> & ->). cbn [typeof] in *.
      assert (U : Mem.unchanged_on (fun b _ => b <> loc) m m') by (eapply assign_off; exact A).
      assert (Sv : SPv lp WP v).
      { destruct (px_ok _ _ _ _ _ _ _ _ _ _ _ _ (st_f _ _ _ _ _ _ _ _ HS) H4 Er) as [ -> | Sv ].
        - destruct (typeof r); try discriminate H3. destruct ty; try discriminate H2. cbn in C. discriminate C.
        - pose proof Sv as (g' & b' & o' & _ & _ & ->). destruct (typeof r); try discriminate H3. destruct ty; try discriminate H2. cbn in C. injection C as <-. exact Sv. }
      split; [ eapply pg_store; try eassumption; try reflexivity; exact HjxG | ].
      intros b o N T. left. apply (thr_keep _ _ _ _ _ HI N T U). intros i Hi ->. apply (proj2 (thr_off _ _ _ N T Hi)). exists g. split; assumption.
    Qed.
    Lemma eqc_ok : forall tf c ts v b, PF tf le -> eqc c tf = ts -> eval_expr ge e le m c v -> bool_val v (typeof c) m = Some b -> b = true -> PS ts le.
    Proof.
      intros tf c ts v b HF H E B ->. subst ts. unfold eqc.
      destruct c as [ | | | | | | | | | op a1 a2 ty | | | | ]; try exact I. destruct op; try exact I.
      destruct a1 as [ | | | | | t tt | | | | | | | | ]; try exact I. destruct tt as [ | [] [] ta | | | | | | | ]; try exact I.
      destruct a2 as [ z tz | | | | | | | | | | | | | ]; try exact I. destruct tz as [ | [] [] tza | | | | | | | ]; try exact I.
      destruct tf as [ (t', x) | ]; [ | exact I ]. destruct (Pos.eqb_spec t t') as [ <- | _ ]; [ | exact I ].
      destruct HF as (b & o & w & Lx & N & Lt & W).
      inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
      match goal with X : le ! t = Some ?u |- _ => assert (u = w) by congruence; subst u end.
      match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename X into Op end.
      destruct W as [ -> | (i & -> & T) ]; [ cbn in Op; discriminate Op | ].
      change (Some (Val.of_bool (Int.eq i z)) = Some v) in Op. injection Op as <-. exists b, o. split; [ exact Lx | split; [ exact N | ] ].
      destruct (Int.eq i z) eqn:Q; [ apply Int.same_if_eq in Q; subst z; exact T | ].
      exfalso. cbn [typeof] in B. destruct ty as [ | [] [] ? | | [] ? | | | | | ]; vm_compute in B; congruence.
    Qed.
  End EX.

  Lemma sw_sel : forall lv fl sl nd p pz gx x n ls, swchk WG PG FO GT LF TG lv fl sl nd p pz gx x ls = true ->
    exists ts, chk WG PG FO GT LF TG lv fl sl nd p pz gx None ts (seq_of_labeled_statement (select_switch n ls)) = true /\ (ts = None \/ ts = Some (x, n)).
  Proof.
    intros lv fl sl nd p pz gx x n ls H. unfold select_switch.
    assert (D : exists ts, chk WG PG FO GT LF TG lv fl sl nd p pz gx None ts (seq_of_labeled_statement (select_switch_default ls)) = true /\ (ts = None \/ ts = Some (x, n))).
    { revert H. induction ls as [ | c s r IH ]; intros H; [ exists None; split; [ reflexivity | left; reflexivity ] | ].
      destruct c as [ c | ]; cbn [swchk] in H; apply andb_prop in H as (H & H3); [ exact (IH H3) | ].
      apply andb_prop in H as (H1 & H2). exists None. split; [ | left; reflexivity ].
      apply andb_true_intro; split; [ exact H1 | apply orb_true_intro; left; exact H2 ]. }
    assert (C : forall ls', select_switch_case n ls = Some ls' -> chk WG PG FO GT LF TG lv fl sl nd p pz gx None (Some (x, n)) (seq_of_labeled_statement ls') = true).
    { clear D. revert H. induction ls as [ | c s r IH ]; intros H ls' E; [ discriminate E | ]. cbn [select_switch_case] in E.
      destruct c as [ c | ]; cbn [swchk] in H; apply andb_prop in H as (H & H3); [ | exact (IH H3 _ E) ].
      destruct (zeq c n) as [ -> | _ ]; [ | exact (IH H3 _ E) ]. injection E as <-. apply andb_prop in H as (H1 & H2).
      apply andb_true_intro; split; [ exact H1 | apply orb_true_intro; left; exact H2 ]. }
    destruct (select_switch_case n ls) as [ ls' | ]; [ exists (Some (x, n)); split; [ exact (C _ eq_refl) | right; reflexivity ] | exact D ].
  Qed.

  Lemma st_set : forall fl sl nd p pz pb po le id v, ST fl sl nd p pz pb po le -> FP fl sl (PTree.set id v le) -> isP p pz id = false ->
    (forall c, find_g id nd = Some c -> v = Vundef \/ tcv pb po c v) -> ST fl sl nd p pz pb po (PTree.set id v le).
  Proof.
    intros fl sl nd p pz pb po le id v [ F N P ] F' Ip H. constructor; [ exact F' | | ].
    - intros t c w Ht L. destruct (peq t id) as [ -> | Ne ]; [ rewrite PTree.gss in L; injection L as <-; exact (H _ Ht) | ].
      rewrite PTree.gso in L by exact Ne. exact (N _ _ _ Ht L).
    - intros z Z. rewrite PTree.gso; [ exact (P z Z) | ]. intros ->. rewrite Z in Ip. cbn [isP] in Ip. rewrite Pos.eqb_refl in Ip. discriminate Ip.
  Qed.
  Lemma st_res : forall fl sl nd p pz pb po le o g v, ST fl sl nd p pz pb po le -> res_chk fl sl nd p pz o g = true -> (g = true -> HPv lp WG m0 v) ->
    ST fl sl nd p pz pb po (set_opttemp o v le).
  Proof.
    intros fl sl nd p pz pb po le [ id | ] g v S H G; cbn [set_opttemp]; [ | exact S ]. cbn [res_chk] in H.
    apply andb_prop in H as (H & H4). apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply negb_true_iff in H2. apply negb_true_iff in H3.
    apply (st_set _ _ _ _ _ _ _ _ _ _ S); [ | exact H3 | intros c K; rewrite K in H4; discriminate H4 ].
    apply Pt_set; [ exact (st_f _ _ _ _ _ _ _ _ S) | intros Mf; rewrite Mf in H1; exact (G H1) | discriminate | congruence ].
  Qed.

  Lemma entryG : forall r m v e le m1, grow_chk WG PG FO GT LF TG r = true -> Invx m -> clv (cls_of r) v -> function_entry2 ge (g_f r) [v] m e le m1 ->
    exists p pt pb po, fn_params (g_f r) = [(p, pt)] /\ FW.Env lp WG m0 (lvsG (g_f r)) e /\ ST (flG r) (g_sl r) (g_nd r) p (g_pz r) pb po le /\ RG m m1.
  Proof.
    intros r m v e le m1 C I N E. unfold grow_chk in C. destruct (fn_params (g_f r)) as [ | (p, pt) [ | ] ] eqn:Ps; try discriminate C.
    apply andb_prop in C as (C & _). apply andb_prop in C as (C & _). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
    apply negb_true_iff in C2. inv E. rewrite Ps in *.
    match goal with B : bind_parameter_temps _ _ _ = Some le |- _ => cbn in B; injection B as <- end.
    match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rename X into Av end.
    assert (U : forall t w, (create_undef_temps (fn_temps (g_f r))) ! t = Some w -> w = Vundef) by (intros t w; exact (MtxfBody.create_undef_temps_get _ _ _)).
    assert (V : exists pb po, (forall z, g_pz r = Some z -> v = Vptr pb po /\ ND pb po /\ tagv pb po z) /\ (g_pz r = None -> NDv v)).
    { unfold cls_of in N. destruct (g_pz r) as [ z | ]; cbn [clv] in N.
      - destruct N as (b & o & N). exists b, o. split; [ intros z' Z; injection Z as <-; exact N | discriminate ].
      - exists 1%positive, Ptrofs.zero. split; [ discriminate | intros _; exact N ]. }
    destruct V as (pb & po & V1 & V2). exists p, pt, pb, po. split; [ reflexivity | ].
    split; [ exact (FW.entry_env lp WG m0 _ _ _ _ Av (i_nb _ _ _ _ _ _ _ I)) | split; [ constructor | ] ].
    - apply Pt_set; [ | intros X; congruence | discriminate | congruence ]. split; [ apply FW.undef_Pt | split; [ intros t w X; discriminate X | ] ].
      intros t w _ X. left. exact (U _ _ X).
    - intros t c w Ht L. destruct (peq t p) as [ -> | Ne ].
      + rewrite PTree.gss in L. injection L as <-. destruct (g_pz r) as [ z | ].
        * exfalso. rewrite forallb_forall in C4. specialize (C4 _ (find_g_in _ _ _ _ Ht)). cbn [fst] in C4. rewrite Pos.eqb_refl in C4. discriminate C4.
        * rewrite Ht in C3. destruct c; try discriminate C3. right. exact (V2 eq_refl).
      + rewrite PTree.gso in L by exact Ne. left. exact (U _ _ L).
    - intros z Z. rewrite PTree.gss. destruct (V1 z Z) as (-> & N1). split; [ reflexivity | exact N1 ].
    - apply (rg_hb _ _ I). clear - Av. revert Av.
      generalize empty_env as e0. generalize (fn_vars (g_f r)) as vars. intros vars e0 Av. induction Av as [ | e0 m id ty vars m1 b1 m2 e2 Ha Hr IH ]; [ apply Mem.unchanged_on_refl | ].
      exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) IH).
  Qed.

  Lemma nb_normal : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> nb s = true -> out = Out_normal.
  Proof.
    intros e le m s t le' m' out E. induction E; intros K; try discriminate K; try reflexivity; cbn [nb] in K.
    - apply andb_prop in K as (K1 & K2). auto.
    - apply andb_prop in K as (K1 & K2). auto.
    - apply andb_prop in K as (K1 & K2). destruct b; auto.
  Qed.

  Definition Xof (gx : bool) (pb : block) (po : ptrofs) : option (block * ptrofs) := if gx then Some (pb, po) else None.
  (* what a statement of a checked body keeps *)
  Record SR_ (fl sl : list ident) (nd : list (ident * tcl)) (p : ident) (pz : option Z) (gx : bool) (pb : block) (po : ptrofs) (s : statement) (m : mem) (le' : temp_env) (m' : mem) : Prop := {
    sr_r : RGe (Xof gx pb po) m m';
    sr_s : ST fl sl nd p pz pb po le';
    sr_k : kz FO p s = true -> Kx (Xof gx pb po) m m';
    sr_z : zr FO p s = true -> Zx (Xof gx pb po) m' }.
  Lemma xok : forall fl sl nd p pz gx pb po le, ST fl sl nd p pz pb po le -> (gx = true -> pz = Some 24) -> XOK (Xof gx pb po).
  Proof. intros fl sl nd p pz [ | ] pb po le S H; [ exact (proj2 (st_p _ _ _ _ _ _ _ _ S _ (H eq_refl))) | exact I ]. Qed.
  Lemma sr_rg : forall fl sl nd p pz gx pb po s m le' m', RG m m' -> ST fl sl nd p pz pb po le' -> (gx = true -> pz = Some 24) -> zr FO p s = false ->
    SR_ fl sl nd p pz gx pb po s m le' m'.
  Proof.
    intros fl sl nd p pz gx pb po s m le' m' R S G Z. constructor; [ exact (rg_e _ _ _ R) | exact S | intros _; exact (rg_k _ _ _ (xok _ _ _ _ _ _ _ _ _ S G) R) | congruence ].
  Qed.

  Theorem run_g :
    (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
       forall lv fl sl nd p pz gx pb po tf ts, FW.Env lp WG m0 lv e -> ST fl sl nd p pz pb po le -> PF tf le -> PS ts le -> (gx = true -> pz = Some 24) ->
       chk WG PG FO GT LF TG lv fl sl nd p pz gx tf ts s = true -> Invx m -> SR_ fl sl nd p pz gx pb po s m le' m')
    /\ (forall m fd vs t m' v, eval_funcall function_entry2 ge m fd vs t m' v ->
       forall id r, In (id, r) GT -> fd = Internal (g_f r) -> Forall2 clv [cls_of r] vs -> Invx m -> RG m m').
  Proof.
    apply exec_stmt_funcall_ind.
    - intros e le m lv fl sl nd p pz gx pb po tf ts HE P F S G C I. apply sr_rg; [ exact (rg_refl _ I) | exact P | exact G | reflexivity ].
    - (* assign *)
      intros e le m a1 a2 loc ofs bf v2 v m' El Er Ca As lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C.
      pose proof (xok _ _ _ _ _ _ _ _ _ P G) as XO.
      assert (X : RG m m' \/ (gx = true /\ dst FO p a1 = true)).
      { apply orb_true_iff in C as [ C | C ]; [ left | right; exact (andb_prop _ _ C) ].
        apply orb_true_iff in C as [ C | C ]; [ | eapply tst_ok; eassumption ]. apply orb_true_iff in C as [ C | C ]; [ | eapply nst_ok; eassumption ]. apply orb_true_iff in C as [ C | C ]; [ | eapply pst_ok; eassumption ].
        apply orb_true_iff in C as [ C | C ]; [ | eapply thr_ok; eassumption ].
        apply (rg_hb _ _ I). assert (HL : HBx loc) by (eapply glvG; eassumption).
        eapply Mem.unchanged_on_implies; [ eapply assign_off; exact As | ]. intros b z Nb _ ->. exact (Nb HL). }
      assert (Y : dst FO p a1 = true -> nul a2 = true -> RG m m' /\ Zx (Xof gx pb po) m').
      { intros D N. destruct gx; [ | destruct X as [ X | (X & _) ]; [ split; [ exact X | exact Logic.I ] | discriminate X ] ].
        edestruct dst_ok as (_ & K); [ exact P | exact I | exact (G eq_refl) | exact D | exact El | exact Er | exact Ca | exact As | ]. exact (K N). }
      constructor; [ | exact P | | ].
      + destruct X as [ X | (-> & D) ]; [ exact (rg_e _ _ _ X) | eapply dst_ok; try eassumption; exact (G eq_refl) ].
      + cbn [kz]. intros K. destruct (dst FO p a1) eqn:D; cbn [negb orb] in K; [ exact (rg_k _ _ _ XO (proj1 (Y eq_refl K))) | ].
        destruct X as [ X | (_ & X) ]; [ exact (rg_k _ _ _ XO X) | discriminate X ].
      + cbn [zr]. intros K. apply andb_prop in K as (K1 & K2). exact (proj2 (Y K1 K2)).
    - (* set *)
      intros e le m id a v Ev lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. unfold set_g in C. apply andb_prop in C as (Ip & C). apply negb_true_iff in Ip.
      apply sr_rg; [ exact (rg_refl _ I) | | exact G | reflexivity ].
      destruct (find_g id nd) as [ c | ] eqn:Mn.
      + apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C2.
        apply (st_set _ _ _ _ _ _ _ _ _ _ P); [ | exact Ip | ].
        * apply Pt_set; [ exact (st_f _ _ _ _ _ _ _ _ P) | congruence | discriminate | congruence ].
        * intros c' K. rewrite Mn in K. injection K as <-. eapply isc_ok; eassumption.
      + apply (st_set _ _ _ _ _ _ _ _ _ _ P); [ | exact Ip | congruence ].
        eapply set_ok; try eassumption; try reflexivity. exact (st_f _ _ _ _ _ _ _ _ P).
    - (* call *)
      intros e le m o a al tyargs tyres cc vf vargs f t m' vres Cf Ea El Ff Ty Ev IH lv fl sl nd p pz gx pb po tf ts HE P F S G C I.
      assert (X : exists g, res_chk fl sl nd p pz o g = true /\ RG m m' /\ (g = true -> HPv lp WG m0 vres)).
      2: { destruct X as (g & X1 & X2 & X3). apply sr_rg; [ exact X2 | eapply st_res; eassumption | exact G | reflexivity ]. }
      destruct a as [ | | | | fid fty | tt fty | | | | | | | | ]; try discriminate C.
      + destruct fty as [ | | | | | | ta tr tc | | ]; try discriminate C.
        cbn [chk] in C. unfold call_chk in C. apply andb_prop in C as (Nf & C). apply negb_true_iff in Nf. injection Cf as -> -> ->.
        assert (Sy : exists b, vf = Vptr b Ptrofs.zero /\ Genv.find_symbol ge fid = Some b).
        { destruct HE as (_ & En & _). inv Ea. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
          - match goal with H : e ! fid = Some _ |- _ => rewrite (En fid Nf) in H; discriminate H end.
          - exists loc. split; [ | assumption ]. match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn in *; try discriminate end. reflexivity. }
        destruct Sy as (b & -> & Sy). destruct (find_g fid GT) as [ r | ] eqn:Fr.
        * apply andb_prop in C as (C1 & C2). exists false. split; [ exact C2 | ]. apply find_g_in in Fr. split; [ | discriminate ].
          destruct (Hres _ _ Fr) as (b' & S' & F'). rewrite Sy in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->.
          exact (IH _ _ Fr eq_refl (ltac:(eapply args_okG; eassumption)) I).
        * destruct (find_g fid LF) as [ (cs, g) | ] eqn:Fs; [ | discriminate C ]. apply andb_prop in C as (C1 & C2). exists g. split; [ exact C2 | ].
          exact (Hlf _ _ _ _ _ _ _ _ _ _ (find_g_in _ _ _ _ Fs) Sy Ff I (ltac:(eapply args_okG; eassumption)) Ev).
      + (* a geo callback *)
        cbn [chk] in C. destruct fty as [ | | | | [ | | | | | | ta tr tc | | ] ? | | | | ]; try discriminate C.
        destruct ta as [ | [ | [] [] ? | | | | | | | ] [ | ty2 [ | ty3 [ | ] ] ] ]; try discriminate C.
        apply andb_prop in C as (C & C2). apply andb_prop in C as (T2 & C). exists false. split; [ exact C2 | split; [ | discriminate ] ].
        injection Cf as <- <- <-. unfold cb_chk in C. destruct (find_g tt nd) as [ [ | | | | ] | ] eqn:Ft; try discriminate C.
        destruct al as [ | a1 al ]; [ discriminate C | ]. destruct a1 as [ c tc1 | | | | | | | | | | | | | ]; try discriminate C.
        destruct tc1 as [ | [] [] ? | | | | | | | ]; try discriminate C. destruct al as [ | a2 al ]; [ discriminate C | ].
        destruct a2 as [ | | | | | | | l tl | | | | | | ]; try discriminate C. destruct al as [ | a3 [ | ] ]; try discriminate C.
        apply andb_prop in C as (C & C6). apply andb_prop in C as (C & C5). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (_ & Fn).
        unfold fnp in Fn. destruct pz as [ z | ] eqn:Z; [ | discriminate Fn ]. destruct (st_p _ _ _ _ _ _ _ _ P _ eq_refl) as (Lp & N & T). apply inz_in in Fn.
        assert (L0 : Mem.load Mint32 m0 pb (at_ po 20) = Some vf).
        { inv Ea; [ | match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end ].
          match goal with L : le ! tt = Some _ |- _ => destruct (st_n _ _ _ _ _ _ _ _ P _ _ _ Ft L) as [ -> | K ]; [ discriminate Ff | exact K ] end. }
        destruct (g_fn HG _ _ _ _ N T Fn L0) as [ -> | (cid & b' & Ic & Sc & ->) ]; [ discriminate Ff | ].
        inv El. match goal with X : eval_exprlist _ _ _ _ [_; _] _ _ |- _ => inv X end. match goal with X : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv X end. match goal with X : eval_exprlist _ _ _ _ [] _ _ |- _ => inv X end.
        match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end ] end.
        match goal with X : sem_cast (Vint c) _ _ _ = Some _ |- _ => change (Some (Vint c) = Some v2) in X; injection X as <- end.
        match goal with X : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv L end ] end.
        destruct (npath FO l) as [ (x, d) | ] eqn:Pa; [ | discriminate C4 ]. apply andb_prop in C4 as (X & D). apply Pos.eqb_eq in X. apply Z.eqb_eq in D. subst x d.
        match goal with L : eval_lvalue _ _ _ _ l _ _ _ |- _ => destruct (npath_ok _ _ _ _ _ _ _ _ _ Pa L) as (_ & no & Lo & ->) end.
        rewrite Lp in Lo. injection Lo as <- <-. rewrite Ptrofs.add_zero in *.
        match goal with X : sem_cast (Vptr pb po) _ _ _ = Some _ |- _ => destruct (cast_pp _ _ _ _ _ C5 T2 X) as (-> & _) end.
        match goal with X : eval_expr _ _ _ _ a3 ?w, Y : sem_cast ?w _ _ _ = Some ?u |- _ =>
          assert (HM : HPv lp WG m0 u) by (intros b o' ->; apply (sem_cast_vptr_inv _ _ _ _ _ _) in Y; subst w; eapply gxG; [ exact HE | exact P | exact C6 | exact X | reflexivity ]) end.
        refine (Hcb _ _ _ _ _ _ _ _ _ _ _ _ Ic Sc Ff N T L0 _ HM I Ev).
        apply orb_true_iff in C3 as [ C3 | C3 ]; [ left; exact (Int.same_if_eq _ _ C3) | right ]. apply andb_prop in C3 as (C3 & C7).
        split; [ exact (Int.same_if_eq _ _ C3) | exact (proj1 (Z.eqb_eq _ _) C7) ].
    - (* builtin *) intros. discriminate.
    - (* seq *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out E1 IH1 _ IH2 lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      pose proof (IH1 _ _ _ _ _ _ _ _ _ None _ HE P Logic.I S G C1 I) as [ R1 P1 K1 _ ].
      apply orb_true_iff in C2 as [ B | C2 ].
      { exfalso. destruct s1; try discriminate B. destruct s1_2; try discriminate B. inv E1; [ match goal with X : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv X end | congruence ]. }
      assert (F1 : PF (after FO nd p pz s1) le1).
      { destruct s1; try exact Logic.I. cbn [after]. destruct (tagx FO nd p pz e0) as [ x | ] eqn:Tx; [ | exact Logic.I ].
        destruct (Pos.eqb_spec i x) as [ -> | Nx ]; [ exact Logic.I | ]. inv E1.
        match goal with X : eval_expr _ _ _ _ e0 _ |- _ => edestruct tagx_ok as (b & o & Lx & Nd & W); [ exact P | exact I | exact Tx | exact X | ] end.
        exists b, o, v. rewrite PTree.gso by congruence. rewrite PTree.gss. auto. }
      pose proof (IH2 _ _ _ _ _ _ _ _ _ _ None HE P1 F1 Logic.I G C2 (rge_inv _ _ _ R1)) as [ R2 P2 K2 Z2 ].
      constructor; [ exact (rge_trans _ _ _ _ R1 R2) | exact P2 | | ].
      + cbn [kz]. intros K. apply orb_true_iff in K as [ K | K ]; apply andb_prop in K as (Ka & Kb); [ exact (kx_trans _ _ _ _ (K1 Ka) (K2 Kb)) | exact (zk _ _ _ (Z2 Kb)) ].
      + cbn [zr]. intros K. apply andb_prop in K as (_ & Kb). exact (Z2 Kb).
    - (* seq, stopped *)
      intros e le m s1 s2 t1 le1 m1 out E1 IH1 Ne lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. apply andb_prop in C as (C1 & _).
      pose proof (IH1 _ _ _ _ _ _ _ _ _ None _ HE P Logic.I S G C1 I) as [ R1 P1 K1 _ ]. constructor; [ exact R1 | exact P1 | | ].
      + cbn [kz]. intros K. apply orb_true_iff in K as [ K | K ]; apply andb_prop in K as (Ka & _); [ exact (K1 Ka) | destruct (Ne (nb_normal _ _ _ _ _ _ _ _ E1 Ka)) ].
      + cbn [zr]. intros K. apply andb_prop in K as (Ka & _). destruct (Ne (nb_normal _ _ _ _ _ _ _ _ E1 Ka)).
    - (* if *)
      intros e le m a s1 s2 v1 b t le' m' out Ev B _ IH lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      destruct b.
      + assert (S1 : PS (eqc a tf) le) by (eapply eqc_ok; [ exact F | reflexivity | exact Ev | exact B | reflexivity ]).
        pose proof (IH _ _ _ _ _ _ _ _ _ None _ HE P Logic.I S1 G C1 I) as [ R1 P1 K1 _ ]. constructor; [ exact R1 | exact P1 | | discriminate ].
        cbn [kz]. intros K. exact (K1 (proj1 (andb_prop _ _ K))).
      + pose proof (IH _ _ _ _ _ _ _ _ _ None None HE P Logic.I Logic.I G C2 I) as [ R1 P1 K1 _ ]. constructor; [ exact R1 | exact P1 | | discriminate ].
        cbn [kz]. intros K. exact (K1 (proj2 (andb_prop _ _ K))).
    - intros e le m lv fl sl nd p pz gx pb po tf ts HE P F S G C I. apply sr_rg; [ exact (rg_refl _ I) | exact P | exact G | reflexivity ].
    - (* return a *) intros. discriminate.
    - intros e le m lv fl sl nd p pz gx pb po tf ts HE P F S G C I. apply sr_rg; [ exact (rg_refl _ I) | exact P | exact G | reflexivity ].
    - intros e le m lv fl sl nd p pz gx pb po tf ts HE P F S G C I. apply sr_rg; [ exact (rg_refl _ I) | exact P | exact G | reflexivity ].
    - (* loop, stopped in 1 *)
      intros e le m s1 s2 t le' m' out' out _ IH1 _ lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. apply andb_prop in C as (C1 & _).
      pose proof (IH1 _ _ _ _ _ _ _ _ _ None None HE P Logic.I Logic.I G C1 I) as [ R1 P1 _ _ ]. constructor; [ exact R1 | exact P1 | discriminate | discriminate ].
    - (* loop, stopped in 2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 _ lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      pose proof (IH1 _ _ _ _ _ _ _ _ _ None None HE P Logic.I Logic.I G C1 I) as [ R1 P1 _ _ ].
      pose proof (IH2 _ _ _ _ _ _ _ _ _ None None HE P1 Logic.I Logic.I G C2 (rge_inv _ _ _ R1)) as [ R2 P2 _ _ ].
      constructor; [ exact (rge_trans _ _ _ _ R1 R2) | exact P2 | discriminate | discriminate ].
    - (* loop again *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 lv fl sl nd p pz gx pb po tf ts HE P F S G C I. pose proof C as C0. cbn [chk] in C. apply andb_prop in C as (C1 & C2).
      pose proof (IH1 _ _ _ _ _ _ _ _ _ None None HE P Logic.I Logic.I G C1 I) as [ R1 P1 _ _ ].
      pose proof (IH2 _ _ _ _ _ _ _ _ _ None None HE P1 Logic.I Logic.I G C2 (rge_inv _ _ _ R1)) as [ R2 P2 _ _ ].
      pose proof (IH3 _ _ _ _ _ _ _ _ _ None None HE P2 Logic.I Logic.I G C0 (rge_inv _ _ _ R2)) as [ R3 P3 _ _ ].
      constructor; [ exact (rge_trans _ _ _ _ R1 (rge_trans _ _ _ _ R2 R3)) | exact P3 | discriminate | discriminate ].
    - (* switch *)
      intros e le m a t v n ls le1 m1 out Ev Sw _ IH lv fl sl nd p pz gx pb po tf ts HE P F S G C I. cbn [chk] in C.
      destruct a as [ | | | | | y ty | | | | | | | | ]; try discriminate C. destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate C.
      destruct tf as [ (y', x) | ]; [ | discriminate C ]. apply andb_prop in C as (Y & C). apply Pos.eqb_eq in Y. subst y'.
      destruct (sw_sel _ _ _ _ _ _ _ _ n _ C) as (ts' & C' & T').
      assert (S' : PS ts' le).
      { destruct T' as [ -> | -> ]; [ exact Logic.I | ]. destruct F as (b & o & w & Lx & Nd & Lt & W).
        inv Ev; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with X : le ! y = Some ?u |- _ => assert (u = w) by congruence; subst u end.
        destruct W as [ -> | (i & -> & T) ]; cbn in Sw; [ discriminate Sw | ]. injection Sw as <-. exists b, o. auto. }
      pose proof (IH _ _ _ _ _ _ _ _ _ None ts' HE P Logic.I S' G C' I) as [ R1 P1 _ _ ]. constructor; [ exact R1 | exact P1 | discriminate | discriminate ].
    - (* internal *)
      intros m f vs t e le1 le2 m1 m2 out v m3 En _ IH Ov Fr id r It Fd A I. injection Fd as ->. inv A.
      match goal with X : Forall2 clv [] _ |- _ => inv X end. match goal with X : clv (cls_of r) _ |- _ => rename X into Nv end.
      pose proof Htab as Ht. unfold g_chk in Ht. rewrite forallb_forall in Ht. specialize (Ht _ It). cbn [snd] in Ht.
      destruct (entryG _ _ _ _ _ _ Ht I Nv En) as (p & pt & pb & po & Ps & HE & P & R1).
      unfold grow_chk in Ht. rewrite Ps in Ht. apply andb_prop in Ht as (Ht & C). apply andb_prop in Ht as (_ & Gx).
      assert (G : g_x r = true -> g_pz r = Some 24 /\ kz FO p (fn_body (g_f r)) = true).
      { intros X. rewrite X in Gx. cbn [negb orb] in Gx. apply andb_prop in Gx as (Z & K). split; [ | exact K ].
        destruct (g_pz r) as [ z | ]; [ apply Z.eqb_eq in Z; subst z; reflexivity | discriminate Z ]. }
      pose proof (IH _ _ _ _ _ _ _ _ _ None None HE P Logic.I Logic.I (fun X => proj1 (G X)) C (rg_inv _ _ R1)) as [ R2 _ K _ ].
      assert (R2' : RG m1 m2).
      { apply (rge_rg _ _ _ R2). destruct (g_x r); [ exact (K (proj2 (G eq_refl))) | exact Logic.I ]. }
      apply (rg_trans _ _ _ (rg_trans _ _ _ R1 R2')). apply (rg_hb _ _ (rg_inv _ _ R2')).
      apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros x b ty Hx z Nb. exact (Nb (proj1 HE x b ty Hx)).
    - (* external *) intros m ef ta tr cc vs t v m' _ id r _ Fd. discriminate Fd.
  Qed.

  Theorem graph_call : forall id r b fd m v t m' res, In (id, r) GT -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    clv (cls_of r) v -> Invx m -> eval_funcall function_entry2 ge m fd [v] t m' res -> RG m m'.
  Proof.
    intros id r b fd m v t m' res It S F N I E. destruct (Hres _ _ It) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
    apply (proj2 run_g _ _ _ _ _ _ E id r It eq_refl); [ | exact I ]. constructor; [ exact N | constructor ].
  Qed.
End RUN.
