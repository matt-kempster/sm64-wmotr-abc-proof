(* ======================================================================= *)
(* CoinEntry.v -- CoinHold.coin_hold with its entry facts read off the       *)
(* object world (ObjWorld.ow_core), as BoxEntry does for a box.  No surface  *)
(* list is asked, so it serves in a time stop too.                           *)
(*   what stays asked: aud_w, TABS, a valid heap, cam_w (camera), and        *)
(*   that the surface pools' block is valid (HoldClear reads it from phiw)   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From compcert Require Linking.
From SM64.Generated Require object_helpers camera behavior_script object_list_processor surface_load area.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require FfWorld LsContract ObjLoop FpuFloor TabDef CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import LidView SlotUpd CoinHold.
From SM64.Proofs.WMotRRequiresA Require LidHold LidPlace OtherKeep SpawnHold SurfSame.
Import ListNotations.
Local Open Scope Z_scope.

Section ENTRY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Theorem coin_hold_ow : forall pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k,
  Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl -> Genv.find_symbol G object_list_processor._gObjectLists = Some gol ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Genv.find_symbol G object_helpers._gCurrentObject = Some bco ->
  Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> Mem.valid_block m PB ->
  Genv.find_symbol G surface_load._sSurfacePool = Some bsp -> Mem.load Mint32 m bsp 0 = Some (Vptr PB so) ->
  obj_w G bm m -> ow_core G pool la fl gol gmo sdp gdi bm m rs fs -> FfWorld.aud_w G m -> TabDef.TABS G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
  (* the running slot is a coin formation, on any list but Mario's and 12 *)
  (exists i, (0 < i < 12)%nat /\ In k (nth i rs [])) -> runs G pool m k COINF = true -> Mem.load Mint32 m bco 0 = Some (slot_v pool k) ->
  FfWorld.cam_w G m ->
  (* gMarioState is &gMarioStates[0]: BuddyEnv.be_ptr *)
  SpawnWalk.PIN lp m ->
  forall t m' vr, eval_funcall function_entry2 G m (Internal behavior_script.f_cur_obj_update) [] t m' vr -> LidPlace.holdp G m ->
  LidPlace.holdp G m' /\ OtherKeep.Hk lp pool la PB no so rs k m m' /\ SurfSame.LK lp PB no m m' /\ OtherKeep.SDk lp pool k m m'
    /\ (forall v, LidHold.rd_view G m = Some v -> LidHold.rd_view G m' = Some v) /\ (SpawnWalk.GFP lp m -> SpawnWalk.GFP lp m')
    /\ OtherKeep.same_scr pool k m m' /\ ListRel.LSR G k m m'.
Proof.
  intros pool la fl gol gmo sdp gdi bm bco bnp bsp PB no so m rs fs k Hp Hl Hf Hgl Hmo Hco Snp L2 Pv Ssp L1 OB W Au Ta N (i & Hi & Ik) Rk Lc Cam Pin.
  assert (S : forall q g v, Linking.linkorder q lp -> (prog_defmap q) ! g = Some v -> exists b, Genv.find_symbol G g = Some b)
    by (intros q g v L D; exact (SymbolicLinking.linkorder_resolves_symbol lp q g v L D)).
  pose proof (ObjWorld.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  pose proof (ObjWorld.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as Vr. pose proof (ObjRing.nth_in_concat _ _ _ Ik) as Ic.
  assert (Hk : 0 <= k < NSLOT) by exact (ring_rng pool la m rs i k Vr ltac:(unfold NLIST; lia) Ik).
  destruct (ObjWorld.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB1 & no1 & so1 & Np & _ & (bnp1 & Snp1 & L3) & _).
  rewrite Snp in Snp1. injection Snp1 as <-. rewrite L2 in L3. injection L3 as <- <-.
  destruct (S behavior_script.prog behavior_script._gCurBhvCommand _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (S area.prog area._gObjParentGraphNode _ (linked12_LO_area lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  assert (Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB).
  { intros id b Sb ->. pose proof (Genv.genv_symb_range _ _ Sb) as Q. exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q Np)). }
  destruct (ObjWorld.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ W) as (Bh & B3).
  refine (coin_hold lp H12 Hsq pool la fl bpg gol gmo bco bcc PB no so Hp Hl Hf Hb Hgl Hmo Hco Hcc Gl bnp Snp k rs m Hk Vr N Pv L2
    (ObjWorld.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k Ic) Rk _ _ bm OB _ _ _).
  - constructor; [ exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W) | exact (ObjWorld.ow_cmdtab _ _ _ _ _ _ _ _ _ _ _ _ W) | exact Lc | exact (Bh k Ic) | exact B3 ].
  - apply (SpawnHold.spw_of lp pool bco la fl gol Hp Hl k rs m fs); try assumption.
    + exact (ObjWorld.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_free _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exists i. split; [ (unfold LinkWalk.rl12; lia) | exact Ik ].
    + exact (ObjWorld.ow_resp _ _ _ _ _ _ _ _ _ _ _ _ W k Ic).
    + exact (ObjWorld.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ W).
    + exact (ObjWorld.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ W).
    + eapply SpawnHold.opt_of; eassumption.
    + intros j I6. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j (ObjRing.nth_in_concat _ _ _ I6)) as (id6 & b6 & o6 & _ & _ & L6). exists b6, o6. exact L6.
  - intros j Hj. destruct (ObjWorld.ow_script _ _ _ _ _ _ _ _ _ _ _ _ W j) as (id & b & o & _ & _ & L); [ destruct Hj as [Hj | Hj]; exact (ObjRing.nth_in_concat _ _ _ Hj) | ].
    exists b, o. exact L.
  - destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ W) as (km & I1 & L & _). exists km. split; [ exact I1 | split; [ | exact L ] ].
    intros ->. exact (CollWalk.nodup_disj rs 0 i k Nr ltac:(lia) I1 Ik).
  - exact (cam_ok_w lp PB no so m bnp bsp Cam Snp Ssp L2 L1).
Qed.
End ENTRY.
