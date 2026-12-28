(* ======================================================================= *)
(* BoxEntry.v -- box_hold_ok's entry facts from the object invariant.        *)
(*   box_hold_ow   an exclamation box's whole update keeps clause H, from    *)
(*                 ow_core, lvl_w's audio, table and camera (cam_w) clauses,  *)
(*                 and BLD: the surface lists at the entry.  BLD is   *)
(*                 what is left: ow_core says where the two pools are, but   *)
(*                 not that the lists in them are well formed, nor that the  *)
(*                 box's 12 triangles still fit.                             *)
(*                 Afterwards the box is live, or no surface list holds a new *)
(*                 name (it removed itself in action 4, which loads nothing). *)
(*                 BXS: the lists are well formed after it (BoxLoad.BLS).     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From compcert Require Linking.
From SM64.Generated Require object_helpers camera behavior_script object_list_processor surface_load area.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require FfWorld LsContract ObjLoop FpuFloor FpuValue TabDef SurfObj CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidView SlotUpd BoxLoad BoxHold BoxNat.
From SM64.Proofs.WMotRRequiresA Require LidHold LidPlace OtherKeep SpawnHold SurfMore TabsSine ListRel.
Import ListNotations.
Local Open Scope Z_scope.

Section ENTRY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
(* the pools' cells, and the lists well formed (BLS) *)
Definition BXS (PB : block) (no so : ptrofs) (m : mem) : Prop := pool_lay no so /\ Ple (Genv.genv_next G) PB /\ exists bnp bsp bna bsa bdp,
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp /\ Genv.find_symbol G surface_load._sSurfacePool = Some bsp
  /\ Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna /\ Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa
  /\ Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp /\ BLS lp PB no so bnp bsp bna bsa bdp m.
Theorem box_hold_ow : forall pool la fl gol gmo sdp gdi bm bco m rs fs k,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (* the running slot is a box *)
  In k (nth 9 rs []) -> runs G pool m k BOXS = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  (* the surface lists *)
  (forall PB no so bnp bsp bna bsa bdp, Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Genv.find_symbol G surface_load._sSurfacePool = Some bsp ->
     Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna -> Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa ->
     Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp ->
     Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) -> BLD lp PB no so bnp bsp bna bsa bdp m) ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  LidPlace.holdp G m' /\ exists PB no so, OtherKeep.Hk lp pool la PB no so rs k m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v)
    /\ (SlotUpd.lbit pool k m' \/ forall obj, SurfMore.SM G obj m m') /\ (OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m')
    /\ BXS PB no so m' /\ SpawnWalk.GFP lp m'.
Proof.
  intros pool la fl gol gmo sdp gdi bm bco m rs fs k Hp Hl Hf Hgl Hmo Hco W Au Ta N Ik Rk Lc Cam Pin Ls.
  assert (S : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  pose proof (ObjWorld.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  assert (Hk : 0 <= k < NSLOT) by exact (ring_rng pool la m rs 9 k Vr ltac:(unfold NLIST; lia) Ik).
  destruct (ObjWorld.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (S behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  destruct (S surface_load.prog surface_load._gSurfaceNodesAllocated _ (linked12_LO_surface_load lp H12) ltac:(vm_compute; reflexivity)) as (bna & Sna).
  destruct (S surface_load.prog surface_load._gSurfacesAllocated _ (linked12_LO_surface_load lp H12) ltac:(vm_compute; reflexivity)) as (bsa & Ssa).
  destruct (S surface_load.prog surface_load._gDynamicSurfacePartition _ (linked12_LO_surface_load lp H12) ltac:(vm_compute; reflexivity)) as (bdp & Sdp).
  pose proof (Ls PB no so bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp L2 L1) as B.
  destruct (ObjWorld.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ W) as (_ & _ & _ & Co & MB & _). destruct MB as (BB & SBB & MB).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  assert (Gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N)).
  assert (Pv : Mem.valid_block m PB) by (destruct B as (_ & lo & n & a & _ & _ & _ & B & _); exact (SurfObj.l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ B)).
  destruct (ObjWorld.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3).
  intros t m' vr Ev HH. enough (Go : LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v)
    /\ (SlotUpd.lbit pool k m' \/ forall obj, SurfMore.SM G obj m m') /\ (OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m')
    /\ BXS PB no so m' /\ SpawnWalk.GFP lp m')
    by (destruct Go as (Go1 & Go2); exact (conj Go1 (ex_intro _ PB (ex_intro _ no (ex_intro _ so Go2))))).
  enough (Go : LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v)
    /\ (SlotUpd.lbit pool k m' \/ forall obj, SurfMore.SM G obj m m') /\ (OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m') /\ BLS lp PB no so bnp bsp bna bsa bdp m' /\ SpawnWalk.GFP lp m').
  { destruct Go as (G1 & G2 & G3 & G4 & G5 & Gs & G6 & G7). repeat (split; [ assumption | ]). split; [ | exact G7 ]. split; [ exact (proj1 B) | split; [ exact Np | ] ].
    exists bnp, bsp, bna, bsa, bdp. repeat (split; [ assumption | ]). exact G6. }
  revert t m' vr Ev HH. refine (box_hold_ok lp H12 Hsq Hsv pool la bco bcc PB BB Hp Hl Hco Hcc fl bpg gol Hf Hb Hgl SBB Gl no so bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp (proj1 B)
    k rs m Hk Vr Ik Gv gmo Hmo Pv (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) Rk _ _ _ _ _ _).
  - constructor; [ exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (ObjWorld.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Lc | exact (Bh k Ic) | exact B3 ].
  - split; [ exact B | split; [ exists BB; auto | split; [ exact Ta | split; [ exact (TabsSine.read_sine G m Ta) | ] ] ] ].
    apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k rs m fs); try assumption.
    + exact (ObjWorld.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exists 9%nat. split; [ (unfold LinkWalk.rl12; lia) | exact Ik ].
    + exact (ObjWorld.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
    + exact (ObjWorld.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
    + eapply SpawnHold.opt_of; eassumption.
    + intros j I6. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6.
  - intros l Rl E. unfold runs in Rk. destruct (ld32 m pool (k * OSZ + O_CMD)) as [[| | | | |b w]|] eqn:Lk; try discriminate Rk.
    apply sym_is_sound in Rk. unfold LidHold.rd_lid in Rl. cbv zeta in Rl. rewrite Lk in Rl.
    assert (Ew : Ptrofs.unsigned w = 32).
    { repeat match type of Rl with context [LidHold.zs ?x] => destruct (LidHold.zs x); cbn in Rl; [ | discriminate Rl ] end. injection Rl as <-. exact E. }
    unfold ld32 in Lk. rewrite ObjWorld.CM.load_eq in Lk.
    destruct (proj1 (Co k Ic) b w Rk Lk ltac:(unfold COLL_OFF; lia)) as (mb & Sm & Lm). rewrite SBB in Sm. injection Sm as <-. exact Lm.
  - intros j Hj. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ].
    exists b, o. exact L.
  - destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. split; [ exact I1 | split; [ | exact L ] ].
    intros ->. exact (CollWalk.nodup_disj rs 0 9 k Nr ltac:(discriminate) I1 Ik).
  - exact (cam_ok_w lp PB no so m bnp bsp Cam Snp Ssp L2 L1).
Qed.
End ENTRY.
