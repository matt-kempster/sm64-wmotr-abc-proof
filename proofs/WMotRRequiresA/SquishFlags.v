(* ======================================================================= *)
(* SquishFlags (GOAL 2, 2026-11-30): who can set SURFACE_FLAG_DYNAMIC      *)
(* (bit 0 of struct Surface's flags), checked over the generated code of   *)
(* the census TUs (BehaviorScripts.all_tus: the Mario, object, collision   *)
(* and loader TUs, as CollisionCensus / AngleVelCensus).                   *)
(*                                                                          *)
(* (1) flag_stores_value: the ONLY stores to a Surface's flags field (or to *)
(*     a whole struct Surface) are in alloc_surface, add_surface_to_cell,  *)
(*     load_static_surfaces and load_object_surfaces, one each.            *)
(* (2) flag_bit0_value: a conservative bit-0 analysis of each stored value *)
(*     (constants, |, &, << by a constant, integer casts, temps through    *)
(*     every Sset and every call's returns; a read of a Surface's flags    *)
(*     counts as bit 0 clear -- the induction hypothesis; anything else    *)
(*     counts as "may set") says only load_object_surfaces's store can set *)
(*     bit 0: alloc_surface stores 0, add_surface_to_cell ORs 1 << 3,      *)
(*     load_static_surfaces stores (s8) surf_has_no_cam_collision(..)      *)
(*     (which returns 0 or 1 << 1).                                        *)
(* (3) flag_reads_same: in those four functions every Surface-flags read  *)
(*     and every flags store goes through the local `surface`, so the OR  *)
(*     stores re-store the same surface's own old flags.                   *)
(* (4) loader_callers: load_object_surfaces is called only by              *)
(*     load_object_collision_model; load_static_surfaces only by           *)
(*     load_area_terrain.                                                  *)
(* With CollisionCensus.loaders_value (of WMotR's reached behaviors only   *)
(* bhvExclamationBox and bhvCannonClosed reach load_object_collision_      *)
(* model), a surface with bit 0 set in WMotR is a box's or a lid's: the    *)
(* "dynamic" half of the INPUT_SQUISHED test of update_mario_geometry_     *)
(* inputs can only come from those meshes, whose gaps SquishGap checks.    *)
(* Not covered (as CollisionCensus): stores through casted pointers or     *)
(* memcpy builtins, and TUs outside all_tus.                               *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Integers AST Ctypes Cop Clight Maps Ctypesdefs.
From SM64.Generated Require surface_load.
From SM64.Proofs.WMotRRequiresA Require Import BehaviorScripts SquishGap.
Import ListNotations.

Local Open Scope Z_scope.

Definition SURF : ident := surface_load._Surface.
Definition FLAGS : ident := surface_load._flags.

Definition surf_ty (t : type) : bool :=
  match t with Tstruct s _ => Pos.eqb s SURF | _ => false end.

Definition is_sflags (e : expr) : bool :=
  match e with Efield a f _ => Pos.eqb f FLAGS && surf_ty (typeof a) | _ => false end.

(* the stores: (lvalue, value) of each Sassign to a Surface's flags or to a
   whole struct Surface *)
Fixpoint stores (s : statement) : list (expr * expr) :=
  match s with
  | Sassign l r => if is_sflags l || surf_ty (typeof l) then [(l, r)] else []
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => stores a ++ stores b
  | Sswitch _ ls => stores_ls ls
  | Slabel _ a => stores a
  | _ => []
  end
with stores_ls (ls : labeled_statements) : list (expr * expr) :=
  match ls with LSnil => [] | LScons _ a r => stores a ++ stores_ls r end.

Definition census : list (ident * list ident * statement * list (expr * expr)) :=
  flat_map (fun defs => flat_map (fun '(id, g) =>
      match g with
      | Gfun (Internal f) =>
          match stores (fn_body f) with
          | [] => []
          | l => [(id, map fst (fn_params f), fn_body f, l)]
          end
      | _ => []
      end) defs) all_tus.

(* (1) *)
Lemma flag_stores_value :
  map (fun '(id, _, _, l) => (string_of_ident id, length l)) census
  = [("alloc_surface", 1%nat); ("add_surface_to_cell", 1%nat);
     ("load_static_surfaces", 1%nat); ("load_object_surfaces", 1%nat)]%string.
Proof. vm_compute. reflexivity. Qed.

(* ---- (2) the bit-0 analysis ---- *)
Fixpoint sets (t : ident) (s : statement) : list expr :=
  match s with
  | Sset x e => if Pos.eqb x t then [e] else []
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => sets t a ++ sets t b
  | Sswitch _ ls => sets_ls t ls
  | Slabel _ a => sets t a
  | _ => []
  end
with sets_ls (t : ident) (ls : labeled_statements) : list expr :=
  match ls with LSnil => [] | LScons _ a r => sets t a ++ sets_ls t r end.

(* the callee expressions of the calls (and builtins) that write temp t *)
Fixpoint callsto (t : ident) (s : statement) : list (option expr) :=
  match s with
  | Scall (Some x) f _ => if Pos.eqb x t then [Some f] else []
  | Sbuiltin (Some x) _ _ _ => if Pos.eqb x t then [None] else []
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => callsto t a ++ callsto t b
  | Sswitch _ ls => callsto_ls t ls
  | Slabel _ a => callsto t a
  | _ => []
  end
with callsto_ls (t : ident) (ls : labeled_statements) : list (option expr) :=
  match ls with LSnil => [] | LScons _ a r => callsto t a ++ callsto_ls t r end.

Fixpoint rets (s : statement) : list expr :=
  match s with
  | Sreturn (Some e) => [e]
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => rets a ++ rets b
  | Sswitch _ ls => rets_ls ls
  | Slabel _ a => rets a
  | _ => []
  end
with rets_ls (ls : labeled_statements) : list expr :=
  match ls with LSnil => [] | LScons _ a r => rets a ++ rets_ls r end.

(* a non-bool integer type: a cast to it keeps bit 0 (truncation / sign or
   zero extension); a cast to _Bool does not ((bool)2 = 1) *)
Definition int_ty (t : type) : bool :=
  match t with Tint IBool _ _ => false | Tint _ _ _ => true | _ => false end.

(* may e have bit 0 set?  ps: the function's parameters (any value) *)
Fixpoint b0 (n : nat) (ps : list ident) (body : statement) (e : expr) {struct n} : bool :=
  match n with
  | O => true
  | S n' =>
      match e with
      | Econst_int i _ => Z.odd (Int.unsigned i)
      | Ebinop Oor a b _ => b0 n' ps body a || b0 n' ps body b
      | Ebinop Oand a b _ => b0 n' ps body a && b0 n' ps body b
      | Ebinop Oshl a (Econst_int k _) _ =>
          if Int.unsigned k =? 0 then b0 n' ps body a else false
      | Ecast a t => if int_ty t && int_ty (typeof a) then b0 n' ps body a else true
      | Etempvar t _ =>
          existsb (Pos.eqb t) ps
          || existsb (b0 n' ps body) (sets t body)
          || existsb (fun c =>
               match c with
               | Some (Evar g _) =>
                   match PTree.get g fns with
                   | Some [(gps, gb)] => existsb (b0 n' (map fst gps) gb) (rets gb)
                   | _ => true
                   end
               | _ => true
               end) (callsto t body)
      | _ => negb (is_sflags e)
      end
  end.

Lemma flag_bit0_value :
  map (fun '(id, ps, body, l) => (string_of_ident id, map (fun '(_, r) => b0 20 ps body r) l)) census
  = [("alloc_surface", [false]); ("add_surface_to_cell", [false]);
     ("load_static_surfaces", [false]); ("load_object_surfaces", [true])]%string.
Proof. vm_compute. reflexivity. Qed.

(* ---- (3) every flags read / store is through the local `surface` ---- *)
Fixpoint ereads (e : expr) : list expr :=
  match e with
  | Efield a _ _ => (if is_sflags e then [a] else []) ++ ereads a
  | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ => ereads a
  | Ebinop _ a b _ => ereads a ++ ereads b
  | _ => []
  end.

Fixpoint sreads (s : statement) : list expr :=
  match s with
  | Sassign a b => ereads a ++ ereads b
  | Sset _ a => ereads a
  | Scall _ f al => ereads f ++ flat_map ereads al
  | Sbuiltin _ _ _ al => flat_map ereads al
  | Ssequence a b | Sloop a b => sreads a ++ sreads b
  | Sifthenelse c a b => ereads c ++ sreads a ++ sreads b
  | Sreturn (Some a) => ereads a
  | Sswitch a ls => ereads a ++ sreads_ls ls
  | Slabel _ a => sreads a
  | _ => []
  end
with sreads_ls (ls : labeled_statements) : list expr :=
  match ls with LSnil => [] | LScons _ a r => sreads a ++ sreads_ls r end.

Definition via_surface (e : expr) : bool :=
  match e with
  | Ederef (Etempvar x _) _ => Pos.eqb x surface_load._surface
  | _ => false
  end.

Definition lv_base (e : expr) : expr :=
  match e with Efield a _ _ => a | _ => e end.

Lemma flag_reads_same :
  forallb (fun '(_, _, body, l) =>
    forallb via_surface (sreads body) && forallb (fun '(lv, _) => is_sflags lv && via_surface (lv_base lv)) l)
    census = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- (4) the loaders' callers ---- *)
Fixpoint calls (x : ident) (s : statement) : bool :=
  match s with
  | Scall _ (Evar f _) _ => Pos.eqb f x
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => calls x a || calls x b
  | Sswitch _ ls => calls_ls x ls
  | Slabel _ a => calls x a
  | _ => false
  end
with calls_ls (x : ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => false | LScons _ a r => calls x a || calls_ls x r end.

Definition callers (x : ident) : list string :=
  map (fun p => string_of_ident (fst p))
      (filter (fun p => existsb (fun '(_, b) => calls x b) (snd p)) (PTree.elements fns)).

(* every mention of the loaders is a direct call (so no address escapes) *)
Definition mentioned_by (x : ident) : list string :=
  map (fun p => string_of_ident (fst p))
      (filter (fun p => existsb (fun '(_, b) => existsb (Pos.eqb x) (svars b)) (snd p)) (PTree.elements fns)).

Lemma loader_callers :
  (callers surface_load._load_object_surfaces, mentioned_by surface_load._load_object_surfaces,
   callers surface_load._load_static_surfaces, mentioned_by surface_load._load_static_surfaces)
  = (["load_object_collision_model"], ["load_object_collision_model"],
     ["load_area_terrain"], ["load_area_terrain"])%string.
Proof. vm_compute. reflexivity. Qed.
