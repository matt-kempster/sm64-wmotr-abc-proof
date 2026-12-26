(* ======================================================================= *)
(* BoxTab.v -- which real calls of the exclamation box leave its place       *)
(* cells alone, by ObjSelf's walk of the generated bodies (vm).              *)
(*   XP        the slot's cells the place clause reads or needs              *)
(*   box_keep  the box's actions 0 and 5, and five callees of its actions    *)
(*             1, 2 and 4, keep them and every other slot                    *)
(* NOT here: actions 1 and 4 spawn; action 2 writes y and oFlags; action 3   *)
(* is BoxUpd.act3_run.  Not used by a capstone yet.                          *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Errors.
From SM64.Generated Require object_helpers behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame.
Import ListNotations.
Local Open Scope Z_scope.
Module OH := object_helpers.
Module BA := behavior_actions.

(* scale, throwMatrix, the links, oFlags, oPos, oVelY, oForwardVel, face angles,
   oGravity, oHomeY, the command and stack, collisionData and transform *)
Definition XP : list (Z * Z) := [(44, 56); (80, 84); (96, 104); (140, 144); (160, 172); (176, 180); (184, 188); (208, 220);
  (228, 232); (360, 364); (460, 500); (536, 604)].
Definition ba_ix : nat :=
  match find (fun e => let '(f, _, _) := e in Pos.eqb f BA._bhv_cannon_base_loop) xotab with
  | Some (_, i, _) => i | None => O end.
Definition oh_ix : nat :=
  match find (fun e => let '(f, _, _) := e in Pos.eqb f OH._cur_obj_become_intangible) xotab with
  | Some (_, i, _) => i | None => O end.
Definition b_start : list s_cand := s_start
  ++ map (fun f => (f, ba_ix, [])) [BA._exclamation_box_act_0; BA._exclamation_box_act_5]
  ++ map (fun f => (f, oh_ix, [])) [OH._cur_obj_unhide; OH._cur_obj_is_mario_ground_pounding_platform; OH._cur_obj_was_attacked_or_ground_pounded].
Definition box_tab : list s_cand := s_rounds None XP 14 b_start.
Lemma box_walk_ok : forallb (s_ent_ok None XP (s_tab_of box_tab)) box_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition kf : list ident := [BA._exclamation_box_act_0; BA._exclamation_box_act_5; OH._cur_obj_become_intangible; OH._cur_obj_become_tangible; OH._cur_obj_hide;
  OH._cur_obj_unhide; OH._cur_obj_was_attacked_or_ground_pounded].
(* stated over any table: the kernel must never unfold box_tab *)
Definition nul (t : stab) (f : ident) : bool := match st_find f t with Some [] => true | _ => false end.
Lemma nul_find : forall t l f, forallb (nul t) l = true -> In f l -> st_find f t = Some [].
Proof.
  intros t l f H I. pose proof (proj1 (forallb_forall _ _) H f I) as N. unfold nul in N.
  destruct (st_find f t) as [[| k ks] |]; [ reflexivity | discriminate N | discriminate N ].
Qed.
Lemma kf_ok : forallb (nul (s_tab_of box_tab)) kf = true.
Proof. vm_compute. reflexivity. Qed.

Section WALK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation ge := (lp_ge lp).
  Variables pool gB : block.
  Variable oc : ptrofs.
  Hypothesis Hpool : Genv.find_symbol ge POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol ge GCO = Some gB.
  Hypothesis Hoc : Ptrofs.unsigned oc + OSZ <= Ptrofs.max_unsigned.

  Theorem box_keep : forall f b fd m t m' vr, In f kf ->
    Genv.find_symbol ge f = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [] t m' vr ->
    SI pool gB oc m -> GV None ge xH pool gB m -> SFR None XP ge xH pool gB oc OSZ m m'.
  Proof.
    intros f b fd m t m' vr Hin Hs Hff Hev Hsi Hgv.
    pose proof (nul_find _ kf f kf_ok Hin) as Hf.
    exact (s_fun_frame None XP ge xH pool gB oc OSZ Hpool HgB Hoc (s_tab_of box_tab) (sLeafS lp)
      (s_leaf_ok lp H12 Hsq pool gB oc None XP xH)
      (s_tab_good lp H12 None XP box_tab box_walk_ok)
      [] fd m [] t m' vr (s_tab_good lp H12 None XP box_tab box_walk_ok f [] Hf b fd Hs Hff) Hev (Forall2_nil _) Hsi Hgv).
  Qed.
  (* so a load of those cells is kept *)
  Theorem box_cells : forall m m' ch d v r, GV None ge xH pool gB m -> SFR None XP ge xH pool gB oc OSZ m m' ->
    In r XP -> fst r <= d -> d + size_chunk ch <= snd r ->
    Mem.load ch m pool (Ptrofs.unsigned oc + d) = Some v -> Mem.load ch m' pool (Ptrofs.unsigned oc + d) = Some v.
  Proof.
    intros m m' ch d v r G H Hr H1 H2 L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ H _ L).
    intros i Hi. left. split; [ reflexivity | right ]. exists r. split; [ exact Hr | lia ].
  Qed.
End WALK.
