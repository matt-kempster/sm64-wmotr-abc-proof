(* ====================================================================== *)
(* LandTab (GOAL 2, 2026-12-25): act_freefall_land with its table read.    *)
(*                                                                        *)
(* act_freefall_land calls common_landing_cancels(m, &sFreefallLandAction, *)
(* set_jumping_action), which loads its actions from the table.  The table *)
(* is a writable global; TABS (TabDef, in lvl_w) pins its cells.  The      *)
(* walker (MvRun) has no region for it, so it walks fl_fn: the same        *)
(* generated bodies, transformed by inl (computed, not written by hand):   *)
(*   - the call is put in line, as a loop left by break;                   *)
(*   - a load of a landingAction field is the initializer's constant;      *)
(*   - the setAPressAction parameter is the function passed.               *)
(* LandSim.fl_run: from a memory with TABS, every run of the real handler  *)
(* is a run of fl_fn (same trace, memory and result).  The walk: MvFl.v.   *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_moving level_update.
From SM64.Proofs Require Import Interp.SymJoin.
Import ListNotations.
Local Open Scope Z_scope.

Module MVA := mario_actions_moving.

(* ---------------------------------------------------------------------- *)
(* 1. The transformation.                                                   *)
(* ---------------------------------------------------------------------- *)
(* field, byte offset, value (Tabs.read_freefall) *)
Definition land_cells : list (ident * (Z * int)) :=
  [(MVA._numFrames, (0, Int.repr 4)); (MVA._unk02, (2, Int.repr 5));
   (MVA._verySteepAction, (4, Int.repr 16779404)); (MVA._endAction, (8, Int.repr 201327154));
   (MVA._aPressedAction, (12, Int.repr 50333825)); (MVA._offFloorAction, (16, Int.repr 16779404));
   (MVA._slideAction, (20, Int.repr 80))].
Definition cellf (f : ident) : option (Z * int) :=
  option_map snd (find (fun x => Pos.eqb (fst x) f) land_cells).

Definition tyLA : type := Tstruct MVA._LandingAction noattr.
Definition tyAP : type :=
  Tfunction ((tptr (Tstruct mario._MarioState noattr)) :: tuint :: tuint :: nil) tint cc_default.

(* a load of a table cell *)
Definition cell_of (a : expr) : option (Z * int * type) :=
  match a with
  | Efield (Ederef (Etempvar p tp) ts) f ty =>
      if Pos.eqb p MVA._landingAction && (if type_eq ts tyLA then true else false)
         && ((if type_eq ty tuint then true else false) || (if type_eq ty tshort then true else false))
      then match cellf f with
           | Some (z, i) => if (if type_eq ty tuint then Z.leb 4 z else Z.ltb z 4) then Some (z, i, ty) else None
           | None => None end
      else None
  | _ => None
  end.

(* an expression that names neither of the two table parameters *)
Definition okn (p : ident) : bool :=
  negb (Pos.eqb p MVA._landingAction) && negb (Pos.eqb p MVA._setAPressAction).
Definition noref (a : expr) : bool := forallb okn (etemps a).
Definition okid (o : option ident) : bool :=
  match o with Some x => okn x && negb (Pos.eqb x MVA._m) | None => true end.

Definition sbs_call (a : expr) : bool :=
  match a with Evar f (Tfunction _ _ _) => Pos.eqb f MVA._should_begin_sliding | _ => false end.
Definition m_lhs (a : expr) : bool :=
  match a with
  | Efield (Ederef (Etempvar p _) (Tstruct s at1)) f ty =>
      Pos.eqb p MVA._m && Pos.eqb s mario._MarioState
      && match access_mode ty with By_value _ => true | _ => false end
  | _ => false end.

(* never ends normally / keeps the table when it ends normally *)
Fixpoint nn (s : statement) : bool :=
  match s with
  | Sreturn _ => true
  | Ssequence a b => nn a || nn b
  | Sifthenelse _ a b => nn a && nn b
  | _ => false end.
Fixpoint nk (s : statement) : bool :=
  match s with
  | Sreturn _ | Sskip | Sset _ _ | Sassign _ _ => true
  | Scall _ a _ => sbs_call a
  | Ssequence a b => (nk a && nk b) || nn a || nn b
  | Sifthenelse _ a b => (nk a || nn a) && (nk b || nn b)
  | _ => false end.
Fixpoint notab (s : statement) : bool :=
  match s with
  | Sset _ a => match cell_of a with Some _ => false | None => true end
  | Ssequence a b | Sifthenelse _ a b => notab a && notab b
  | _ => true end.

(* the call's body in line: a return sets _t'1 and leaves the loop *)
Fixpoint inl (s : statement) : option statement :=
  match s with
  | Sskip => Some Sskip
  | Sset x a =>
      if okid (Some x) then
        match cell_of a with
        | Some (_, i, ty) => Some (Sset x (Econst_int i ty))
        | None => if noref a then Some s else None end
      else None
  | Sassign a b => if m_lhs a && noref a && noref b then Some s else None
  | Scall o f l =>
      if okid o && forallb noref l then
        match f with
        | Etempvar p ty => if Pos.eqb p MVA._setAPressAction && (if type_eq ty (tptr tyAP) then true else false)
                           then Some (Scall o (Evar MVA._set_jumping_action tyAP) l) else None
        | _ => if noref f then Some s else None end
      else None
  | Ssequence a b =>
      if notab b || nk a then
        match inl a, inl b with Some a', Some b' => Some (Ssequence a' b') | _, _ => None end
      else None
  | Sifthenelse c a b =>
      if noref c then
        match inl a, inl b with Some a', Some b' => Some (Sifthenelse c a' b') | _, _ => None end
      else None
  | Sreturn (Some a) => if noref a then Some (Ssequence (Sset MVA._t'1 (Ecast a tint)) Sbreak) else None
  | _ => None
  end.

(* act_freefall_land's body, its first call put in line *)
Definition fl_body : option statement :=
  match fn_body MVA.f_act_freefall_land with
  | Ssequence (Ssequence (Scall _ _ _) i) r =>
      option_map (fun b => Ssequence (Ssequence (Sloop b Sbreak) i) r) (inl (fn_body MVA.f_common_landing_cancels))
  | _ => None end.
Definition fl_fn : function :=
  {| fn_return := fn_return MVA.f_act_freefall_land; fn_callconv := fn_callconv MVA.f_act_freefall_land;
     fn_params := fn_params MVA.f_act_freefall_land; fn_vars := nil;
     fn_temps := fn_temps MVA.f_common_landing_cancels;
     fn_body := match fl_body with Some s => s | None => Sskip end |}.

Lemma fl_body_ok : match fl_body with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
