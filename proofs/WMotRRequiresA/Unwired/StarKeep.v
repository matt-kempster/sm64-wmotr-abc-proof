(* ======================================================================= *)
(* StarKeep.v -- bhvHiddenRedCoinStar@5 (GOAL 2 objects).                    *)
(*   slot_pc   RedRoom.slot_pc for any list WS of written globals            *)
(*   gl_pc     Pobjc across a change of WS's globals only                    *)
(*   gen_exit  INVk across a native that changes WS and pool cells Hz off    *)
(*             the running slot's VM window, from what it does to the ghost  *)
(*   loop_keep native_res_on at @5: one store, gRedCoinsCollected            *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows ObjExit SpawnPc SpawnRow UnloadRows StepFree GsfrKeep PreKeep SlotHole PostKeep NativeSweep TurnTab FfWorld.
Import FfWorld.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require StarNat LidReal.
From SM64.Proofs.WMotRRequiresA.Unwired Require RedRoom.
Module CM := SM64.Proofs.Interp.CMem.
Module RR := RedRoom.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SCO := SM64.Generated.surface_collision.

(* what the lemmas below ask of a list of written globals, by computation *)
Definition ids_misc : list ident := [level_update._gMarioStates; OLP._gObjectPool; OLP._gObjectListArray; BS._gCurrentObject;
  BS._gCurBhvCommand; surface_load._gTimeStopState].
Definition ids_scr : list ident := map v_s vm_tab ++ OW.BH3.
Definition apart (ws l : list ident) : bool := forallb (fun id => negb (existsb (Pos.eqb id) ws)) l.
Definition ws_good (ws : list ident) : bool :=
  (SpawnPc.ws_ok1 ws && forallb (SpawnPc.notin lvl_rd_ids) ws)
  && (apart ws PK.ow_ids && apart ws ids_scr && apart ws StepFree.sfr_ids && apart ws ids_misc).
Lemma apart_in : forall ws l, apart ws l = true -> forall id, In id l -> existsb (Pos.eqb id) ws = false.
Proof. intros ws l H id Hin. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) H id Hin)). Qed.
Lemma ws_off : forall ws, ws_good ws = true -> apart ws PK.ow_ids = true /\ apart ws ids_scr = true /\ apart ws StepFree.sfr_ids = true
  /\ apart ws ids_misc = true.
Proof.
  intros ws H. unfold ws_good in H. apply andb_prop in H as [_ H]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2]. exact (conj H1 (conj H2 (conj H3 H4))).
Qed.
Lemma ws_misc : forall ws, ws_good ws = true -> forall id, existsb (Pos.eqb id) ids_misc = true -> existsb (Pos.eqb id) ws = false.
Proof.
  intros ws H id Hin. apply (apart_in ws ids_misc (proj2 (proj2 (proj2 (ws_off ws H))))).
  apply existsb_exists in Hin as (x & Hx & E). apply Pos.eqb_eq in E. subst x. exact Hx.
Qed.
Ltac mi := vm_compute; reflexivity.

(* the scripts the running slot must not be: Mario's, a pole's, a cannon's *)
Definition mpc : list ident := [OW.MARIOS; OW.POLES; OW.CANS].

Section SLOT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variable WS : list ident.
  Hypothesis HWS : ws_good WS = true.
  Notation rg := (rgb lp WS).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.

  (* ---- 1. everything of Pobjc but obj_w: GsfrKeep.gsfr_pc's proof ---- *)
  Section PC.
  Variables g g1 : mem.
  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Rx0 : forall s, In s mpc -> OW.runs G pool g k0 s = false.
  Hypothesis U : Mem.unchanged_on (fun b z => ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis Hty : exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
    /\ In (Int.unsigned t) wmotr_interact_types /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE.
  Hypothesis Av : ClearKeep.pflag = true -> forall a, In a OW.ANGV ->
    Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a)).
  Hypothesis How1 : OW.obj_w G bm g1.

  Theorem slot_pc : Pobjc g1.
  Proof.
    pose proof HP as ((_ & _ & HM) & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (Hring la rs S2 Hr) as Hin.
    assert (sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
    { intros k Hk E. assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
      pose proof (PreKeep.Uj k Hk) as U1. rewrite Eo, (PreKeep.Uj k0 Hk0) in U1. unfold OW.OSZ in U1. lia. }
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
      intros ->. pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R.
      unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
      rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
    assert (LCS : NvTab.LC lp g SafeB).
    { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
      - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
      - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb L). }
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof HWS as HW'. unfold ws_good in HW'. apply andb_prop in HW' as [HW' _]. apply andb_prop in HW' as [W1 W2].
    assert (W3 : SpawnPc.ws_lv WS = true).
    { unfold SpawnPc.ws_lv. apply forallb_forall. intros x Hx. rewrite (proj1 (forallb_forall _ _) W2 x Hx). reflexivity. }
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & Na) _. exact (conj HK Na). }
    assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { apply (BhvStep.closed_nvB SafeB SafeB g g1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB LCS) NV) (fun b H => H)).
      - exact (proj1 (proj2 (proj2 LCS))).
      - exact (proj2 (proj2 (proj2 LCS))). }
    assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
              (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
    { intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ].
      pose (S := fun b : block => gp b <> None).
      assert (HS : NvTab.LC lp g S).
      { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
        - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ].
          exact (closed_valid_mapped _ _ _ _ _ Hcl E).
        - intros b ofs b' o' Hb' L. exact (closed_load gp g Mptr b _ _ Hcl Hb' L). }
      exact (ObjExit.nvB_closed S gp g g1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) NV) NB (fun b H => H)). }
    refine (SpawnPc.pobjc_core lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hpool S2 S3 Hb WS W1
              g g1 k0 HP NB (proj1 NV) U' CL R7' Hk0 Hty (fun Pf => or_intror (or_intror (Av Pf))) _ _ How1 _).
    - intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. intros L. exact (Mne k0 Hk0 L eq_refl).
    - intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & _ & _ & Pk).
      rewrite L in Lu. rewrite (sv_inj k Rk ltac:(congruence)) in Pk.
      destruct Pk as [Pk | Pk]; [ rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in Pk | rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in Pk ]; discriminate Pk.
    - eapply SpawnPc.lvl1; try eassumption.
      eapply SpawnPc.aud1; eassumption.
  Qed.
  End PC.

  (* ---- 2. obj_w, the rings, the cursors across a change of allow_n's globals ---- *)
  Section GL.
  Variables g g1 : mem.
  Hypothesis LG : forall b, ~ rg b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Lemma gl_sym : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) WS = false ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using LG.
    intros id b Hs N. apply LG. intros (x & Hx & Hs'). pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as ->.
    assert (E : existsb (Pos.eqb x) WS = true) by (apply existsb_exists; exists x; exact (conj Hx (Pos.eqb_refl x))).
    congruence.
  Qed.
  Lemma gl_pool : forall ch z, Mem.load ch g1 pool z = Mem.load ch g pool z.
  Proof using LG Hpool HWS. exact (gl_sym _ pool Hpool ltac:(apply (ws_misc WS HWS); mi)). Qed.
  Lemma gl_ow : OW.obj_w G bm g -> OW.obj_w G bm g1.
  Proof using LG Hbm_sym HWS.
    apply (PK.obj_w_unch g g1 G bm).
    - intros id b Hin Hs. exact (gl_sym id b Hs (apart_in _ _ (proj1 (ws_off WS HWS)) id Hin)).
    - intros b Hb. apply LG. intros (id & _ & Hs). pose proof (Genv.genv_symb_range _ _ Hs). unfold Plt, Ple in *. lia.
    - intros z _. exact (gl_sym _ bm Hbm_sym ltac:(apply (ws_misc WS HWS); mi) Mint32 z).
    - intros s b Hin Hs. exact (gl_sym s b Hs (apart_in _ _ (proj1 (proj2 (ws_off WS HWS))) s Hin)).
  Qed.
  Lemma gl_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof using LG Hpool HWS.
    intros la Sl. apply (PK.rings_eq g g1).
    - intros ch' k off _ _ _ _ _. exact (gl_pool _ _).
    - intros z'. apply PK.ld32_eq. exact (gl_sym _ la Sl ltac:(apply (ws_misc WS HWS); mi)).
  Qed.
  Lemma gl_cmd : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD).
  Proof using LG Hpool HWS. intros j. apply PK.ld32_eq. exact gl_pool. Qed.
  Lemma gl_tsa : OW.tsa G g1 = OW.tsa G g.
  Proof using LG HWS.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
    rewrite (gl_sym _ b Hs ltac:(apply (ws_misc WS HWS); mi)). reflexivity.
  Qed.
  Lemma gl_sfr : RenderKeep.phiw lp bm g -> StepFree.sfr G g g1.
  Proof using LG HWS.
    intros Hphi. apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K. apply LG. intros (id & Hid & Hs).
    refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
    destruct (existsb (Pos.eqb id) StepFree.sfr_ids) eqn:E; [ exfalso | reflexivity ].
    apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
    pose proof (apart_in _ _ (proj1 (proj2 (proj2 (ws_off WS HWS)))) id Hx) as N.
    assert (E : existsb (Pos.eqb id) WS = true) by (apply existsb_exists; exists id; exact (conj Hid (Pos.eqb_refl id))). congruence.
  Qed.
  End GL.

  Definition mid_ok (g g1 : mem) : Prop := Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.

  Theorem gl_pc : forall g g1, Pobjc g ->
    (forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In k0 (concat rs)) ->
    (forall s, In s mpc -> OW.runs G pool g k0 s = false) ->
    Mem.unchanged_on (fun b _ => ~ rg b) g g1 -> BhvStep.nvB (NvTab.PVr lp g) g g1 -> Mem.nextblock g1 = Mem.nextblock g -> mid_ok g g1.
  Proof using All.
    intros g g1 HP Hring Rx0 U NV NB.
    assert (LG : forall b, ~ rg b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z).
    { intros b Hn ch z. destruct (plt b (Mem.nextblock g)) as [V | V].
      - apply (Mem.load_unchanged_on_1 _ g g1 ch b z U V). intros i _. exact Hn.
      - assert (A : forall m, Mem.nextblock m = Mem.nextblock g -> Mem.load ch m b z = None).
        { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
          exact (BhvStep.valid_of_load _ _ _ _ _ L). }
        rewrite (A g1 NB), (A g eq_refl). reflexivity. }
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr. pose proof (Hring la rs S2 Hr) as Hin.
    split; [ | split; [ exact (gl_rings g g1 LG) | split; [ exact (gl_cmd g g1 LG) | split; [ exact (gl_tsa g g1 LG) | exact (gl_sfr g g1 LG Hphi) ] ] ] ].
    refine (slot_pc g g1 HP Hring Rx0 _ NV NB _ _ (gl_ow g g1 LG How)).
    - refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & Nr) _. exact Nr.
    - rewrite (gl_pool g g1 LG).
      destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
      assert (Nk : k0 <> km).
      { intros <-. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 Lg) as (sm & _ & Es & ((b & Sb & Lc) & _)).
        pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R.
        unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
        rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
      destruct (Kd0 k0 Hin Nk) as (t & Lt & It & _). exists t. split; [ exact Lt | split; [ exact It | ] ].
      destruct (proj1 (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hin) t Lt) as (P1 & P2 & _).
      split; intros E; [ pose proof (P1 E) as R; rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in R
                       | pose proof (P2 E) as R; rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in R ]; discriminate R.
    - intros _ a _. apply (gl_pool g g1 LG).
  Qed.
End SLOT.

(* ---- the exit ---- *)
Definition plain (s : ident) : bool := negb (existsb (Pos.eqb s) [OW.CANS; OW.LIDS; OW.POLES]).
Section EXIT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variable WS : list ident.
  Hypothesis HWS : ws_good WS = true.
  Notation rg := (rgb lp WS).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation GPo := (ObjInv.GPo lp bm bc0 oc0 SafeB pool oc st0 X).
  Notation GR := (ObjInv.GR lp pool oc bcc nb0).  Variable S : ident.
  Hypothesis HS0 : v_s st0 = S.
  Hypothesis HSp : plain S = true.
  Lemma S_ne : S <> OW.CANS /\ S <> OW.LIDS /\ S <> OW.POLES.
  Proof using HSp.
    clear HS0. unfold plain in HSp. apply negb_true_iff in HSp. repeat split; intros ->; vm_compute in HSp; discriminate HSp.
  Qed.
  Lemma Npb : pool <> bcc. Proof using Hbcc Hp. exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hp ltac:(vm_compute; reflexivity)). Qed.
  Lemma Npg : pool <> go. Proof using Hgo Hp. exact (ClearKeep.symne_b _ _ _ _ _ Hgo Hp ltac:(vm_compute; reflexivity)). Qed.
  Lemma Nbg : bcc <> go. Proof using Hbcc Hgo. exact (ClearKeep.symne_b _ _ _ _ _ Hgo Hbcc ltac:(vm_compute; reflexivity)). Qed.
  Lemma ws_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) WS = false -> ~ rg b.
  Proof using Type.
    intros id b Hs N (x & Hx & Hs'). pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as ->.
    assert (E : existsb (Pos.eqb x) WS = true) by (apply existsb_exists; exists x; exact (conj Hx (Pos.eqb_refl x))). congruence.
  Qed.

  Lemma pl_ne : forall s, plain s = true -> s <> OW.CANS /\ s <> OW.LIDS /\ s <> OW.POLES.
  Proof using Type.
    intros s H. unfold plain in H. apply negb_true_iff in H. repeat split; intros ->; vm_compute in H; discriminate H.
  Qed.
  Lemma s_open_p : forall st m, plain (v_s st) = true -> INV st m ->
    Ple nb0 (Mem.nextblock m) /\ BhvStep.cur go pool oc m /\ exists g, GPo g /\ GR g m.
  Proof using Type.
    intros st m Es (Hn & Hc & _ & _ & g & HGs & Hgr). split; [ exact Hn | split; [ exact Hc | exists g; split; [ | exact Hgr ] ] ].
    destruct (pl_ne _ Es) as (N1 & N2 & N3).
    destruct HGs as [(_ & HG) | [((E & _) & _) | [(_ & E & _) | [(_ & (E & _) & _) | (_ & E & _)]]]];
      [ exact HG | exfalso; first [ exact (N1 E) | exact (N3 E) | rewrite E in N1; exact (N1 eq_refl) ] .. ].
  Qed.
  Lemma s_open : forall st m, v_s st = S -> INV st m ->
    Ple nb0 (Mem.nextblock m) /\ BhvStep.cur go pool oc m /\ exists g, GPo g /\ GR g m.
  Proof using HS0 HSp. intros st m Es. apply s_open_p. rewrite Es. exact HSp. Qed.
  Lemma s_close : forall st m g, ~ ObjInv.inP st -> Ple nb0 (Mem.nextblock m) -> BhvStep.cur go pool oc m -> GPo g -> GR g m -> INV st m.
  Proof using HS0 HSp.
    intros st m g Nc Hn Hc HG Hgr. destruct S_ne as (N1 & N2 & N3). split; [ exact Hn | split; [ exact Hc | split; [ | split ] ] ].
    - intros E. destruct (Nc E).
    - apply ObjInv.hl_vac. rewrite HS0. exact N2.
    - exists g. split; [ | exact Hgr ]. left. split; [ | exact HG ]. intros E. exfalso. congruence.
  Qed.

  Section RUN.
  Variable Hz : Z -> Prop.   (* the pool cells the native may change *)
  Hypothesis HW : forall z, oc + 460 <= z < oc + 504 -> ~ Hz z.
  Definition KA (b : block) (z : Z) : Prop := (b = pool /\ ~ Hz z) \/ (b <> pool /\ ~ rg b).
  Lemma ka_ld : forall m m1 ch b z v, Mem.unchanged_on KA m m1 ->
    (forall i, z <= i < z + size_chunk ch -> KA b i) -> Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v.
  Proof using Type. intros m m1 ch b z v U H L. exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U H L). Qed.
  Lemma ka_win : forall i, oc + 460 <= i < oc + 504 -> KA pool i.
  Proof using HW. intros i Hi. left. exact (conj eq_refl (HW i Hi)). Qed.
  Lemma ka_bc : forall i, KA bcc i.
  Proof using Hbcc Hp HWS. intros i. right. exact (conj (not_eq_sym Npb) (ws_ne _ _ Hbcc ltac:(apply (ws_misc WS HWS); mi))). Qed.
  Lemma ka_go : forall i, KA go i.
  Proof using Hgo Hp HWS. intros i. right. exact (conj (not_eq_sym Npg) (ws_ne _ _ Hgo ltac:(apply (ws_misc WS HWS); mi))). Qed.

  Lemma fol_ka : forall g m m1, GR g m -> Mem.unchanged_on KA m m1 -> BhvStep.pback m m1 ->
    Mem.unchanged_on KA g (ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42).
  Proof using Hbcc Hp.
    clear HS0 HSp Hk. intros g m m1 (_ & U & PB & _) P PB1. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as Lg.
    assert (E42 : Z.of_nat 42 = 42) by reflexivity.
    constructor.
    - rewrite ObjRows.fol_nb. apply Ple_refl.
    - intros b o w p _ Hv'. rewrite ObjRows.fol_perm. unfold Mem.valid_block in Hv'.
      rewrite (PB1 b o w p (Plt_Ple_trans _ _ _ Hv' Lg)), (PB b o w p Hv'). tauto.
    - intros b o Hs Hr. pose proof (Mem.perm_valid_block _ _ _ _ _ Hr) as Vg.
      destruct (peq b bcc) as [-> | Hnb]; [ exact (ObjRows.fol_bc g m1 pool bcc (oc + OW.O_CMD) 42 Npb o) | ].
      assert (Hr' : Mem.perm m b o Cur Readable) by exact (proj2 (PB b o Cur Readable Vg) Hr).
      assert (Cm : ~ (b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 42) ->
                ZMap.get o ((Mem.mem_contents m1) !! b) = ZMap.get o ((Mem.mem_contents g) !! b)).
      { intros Nw. rewrite (Mem.unchanged_on_contents _ _ _ P _ _ Hs Hr'). apply (Mem.unchanged_on_contents _ _ _ U); [ | exact Hr ].
        split; [ exact Hnb | ]. intros (E & H). apply Nw. split; [ exact E | unfold OW.O_CMD, OW.O_STK in *; lia ]. }
      destruct (peq b pool) as [-> | Hnp].
      + destruct (zle (oc + OW.O_CMD) o) as [L1 | L1]; [ destruct (zlt o (oc + OW.O_CMD + 42)) as [L2 | L2] | ].
        * apply (ObjRows.fol_pool_in g m1 pool bcc (oc + OW.O_CMD) 42 o). rewrite E42. lia.
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (rewrite E42; lia). apply Cm. lia.
        * rewrite (ObjRows.fol_pool_out g m1 pool bcc (oc + OW.O_CMD) 42) by (rewrite E42; lia). apply Cm. lia.
      + rewrite (ObjRows.fol_other g m1 pool bcc (oc + OW.O_CMD) 42 b o Hnp Hnb). apply Cm. intros (E & _). exact (Hnp E).
  Qed.
  Lemma vmc_ka : forall m m1 st, In st vm_tab -> Mem.unchanged_on KA m m1 -> BhvStep.vmc G bcc pool oc m st -> BhvStep.vmc G bcc pool oc m1 st.
  Proof using Hbcc Hp HWS HW.
    clear HS0. intros m m1 st Hst U1 HV. destruct (BhvStep.st_facts st Hst) as (_ & _ & Hd & _). destruct HV as ((b & Hsb & Hcm) & Hsi & Hks). split; [ | split ].
    - exists b. split; [ exact Hsb | ]. apply (ka_ld m m1 _ _ _ _ U1); [ | exact Hcm ]. intros i _. apply ka_bc.
    - apply (ka_ld m m1 _ _ _ _ U1); [ | exact Hsi ]. intros i Hi. apply ka_win. unfold OW.O_SIDX in Hi. cbn [size_chunk] in Hi. lia.
    - intros n f Hf. pose proof (Hks n f Hf) as F.
      assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hf; discriminate).
      assert (W : forall i, oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n) <= i
                    < oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n) + size_chunk Mint32 -> KA pool i)
        by (intros i Hi; apply ka_win; unfold OW.O_STK in Hi; cbn [size_chunk] in Hi; lia).
      destruct f as [s0 i0 | ].
      + destruct F as (b0 & Hb0 & L0). exists b0. split; [ exact Hb0 | exact (ka_ld m m1 _ _ _ _ U1 W L0) ].
      + destruct F as (c & L0). exists c. exact (ka_ld m m1 _ _ _ _ U1 W L0).
  Qed.

  Theorem gen_exit_p : forall st m m1, plain (v_s st) = true -> In st vm_tab -> INV st m -> BhvStep.vmc G bcc pool oc m st ->
    Mem.unchanged_on KA m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
    (forall g g1, GPo g -> GR g m -> Mem.unchanged_on KA g g1 -> BhvStep.nvB (NvTab.PVr lp g) g g1 ->
       Mem.nextblock g1 = Mem.nextblock g -> GR g1 m1 -> mid_ok lp bm bc0 oc0 SafeB pool g g1) ->
    (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ BhvStep.vmc G bcc pool oc m1 st.
  Proof using All.
    intros st m m1 Es Hst HI HV U1 NV1 Mid. destruct (s_open_p st m Es HI) as (Hn & Hc & g & (HP & HVg & HX) & Hgr).
    pose proof (Mem.unchanged_on_nextblock _ _ _ U1) as L1.
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
    split; [ | exact (vmc_ka m m1 st Hst U1 HV) ].
    set (g1 := ObjRows.fol g m1 pool bcc (oc + OW.O_CMD) 42).
    pose proof (fol_ka g m m1 Hgr U1 (proj1 NV1)) as Ug.
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1)
      by exact (RR.fol_nv lp bm SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 g m m1 Hgr NV1).
    assert (NBg : Mem.nextblock g1 = Mem.nextblock g) by exact (ObjRows.fol_nb _ _ _ _ _ _).
    assert (Hgr1 : GR g1 m1).
    { apply (ObjRows.fol_gr_n lp bm SafeB go pool oc bcc bcc Npg (not_eq_sym Npb) nb0 X Nbg 42 g m m1 ltac:(cbn; lia) Hgr L1).
      intros b o Hb Hr.
      assert (Vm : Mem.valid_block m b)
        by (destruct Hgr as (_ & Ugm & _); destruct Hb as [-> | (-> & _)]; eapply Mem.valid_block_unchanged_on; [ exact Ugm | exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hbcc) | exact Ugm | exact Vp ]).
      assert (Hs : KA b o).
      { destruct Hb as [-> | (-> & Ho)]; [ apply ka_bc | ].
        assert (E42 : Z.of_nat 42 = 42) by reflexivity. rewrite E42 in Ho. apply ka_win. unfold OW.O_CMD in Ho. lia. }
      pose proof (proj2 (Mem.unchanged_on_perm _ _ _ U1 b o Cur Readable Hs Vm) Hr) as Hr0.
      exact (conj Hr0 (Mem.unchanged_on_contents _ _ _ U1 b o Hs Hr0)). }
    destruct (Mid g g1 (conj HP (conj HVg HX)) Hgr Ug NVg NBg Hgr1) as (HP1 & Rng & Cmd & Tsa & Sfr).
    assert (HG1 : GPo g1).
    { split; [ exact HP1 | split ].
      - apply (PostKeep.vo_un lp pool oc g g1 st0 (RR.Dst0 st0 Hst0)); [ | exact HVg ]. refine (Mem.unchanged_on_implies _ _ _ _ Ug _).
        intros b o (-> & Ho) _. apply ka_win. unfold OW.O_CMD in Ho. lia.
      - exact (HXt g g1 HP HP1 Rng Cmd Tsa Sfr HX). }
    assert (Hc1 : BhvStep.cur go pool oc m1).
    { unfold BhvStep.cur in *. apply (ka_ld m m1 _ _ _ _ U1); [ | exact Hc ]. intros i _. apply ka_go. }
    intros l st' Hl Hin. apply (s_close st' m1 g1); [ | exact (Ple_trans _ _ _ Hn L1) | exact Hc1 | exact HG1 | exact Hgr1 ].
    intros Ip. destruct (ObjInv.P_back st l st' Hst Hl Hin Ip) as (E & _). exact (proj1 (pl_ne _ Es) E).
  Qed.
  Theorem gen_exit : forall st m m1, v_s st = S -> In st vm_tab -> INV st m -> BhvStep.vmc G bcc pool oc m st ->
    Mem.unchanged_on KA m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
    (forall g g1, GPo g -> GR g m -> Mem.unchanged_on KA g g1 -> BhvStep.nvB (NvTab.PVr lp g) g g1 ->
       Mem.nextblock g1 = Mem.nextblock g -> GR g1 m1 -> mid_ok lp bm bc0 oc0 SafeB pool g g1) ->
    (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ BhvStep.vmc G bcc pool oc m1 st.
  Proof using All. intros st m m1 Es. apply gen_exit_p. rewrite Es. exact HSp. Qed.
  End RUN.

  (* what the running slot is, at the frame's start *)
  Lemma run_S : forall g x, BhvStep.Vo lp pool oc g st0 -> OW.runs G pool g k x = true -> x = S.
  Proof using HS0.
    intros g x ((b & Hb & L) & _) R. unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, L in R.
    unfold OW.sym_is in R. destruct (Genv.find_symbol G x) as [b' |] eqn:Hs; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst b'. rewrite <- HS0. exact (Genv.genv_vars_inj _ _ _ Hs Hb).
  Qed.
  Lemma run_S1 : forall g, BhvStep.Vo lp pool oc g st0 -> OW.runs G pool g k S = true.
  Proof using HS0.
    intros g ((b & Hb & L) & _). unfold OW.runs, OW.ld32. rewrite CM.load_eq, L. unfold OW.sym_is. rewrite <- HS0, Hb. apply Pos.eqb_refl.
  Qed.
  Lemma rx_S : existsb (Pos.eqb S) mpc = false -> forall g, BhvStep.Vo lp pool oc g st0 -> forall s, In s mpc -> OW.runs G pool g k s = false.
  Proof using HS0.
    intros N g HV s Hs. destruct (OW.runs G pool g k s) eqn:R; [ exfalso | reflexivity ].
    pose proof (run_S g s HV R) as ->.
    assert (E : existsb (Pos.eqb S) mpc = true) by (apply existsb_exists; exists S; exact (conj Hs (Pos.eqb_refl _))).
    rewrite E in N. discriminate N.
  Qed.
End EXIT.

(* ---- bhvHiddenRedCoinStar@5 ---- *)
Module OB := SM64.Generated.obj_behaviors.
Definition loop_sites : list NativeSweep.site := [(OW.HSTARS, 5%nat, OB._bhv_hidden_red_coin_star_loop)].
Definition GRC : list ident := [OB._gRedCoinsCollected].
Lemma grc_good : ws_good GRC = true. Proof. vm_compute. reflexivity. Qed.
Lemma hs_plain : plain OW.HSTARS = true. Proof. vm_compute. reflexivity. Qed.
Lemma hs_nsp : existsb (Pos.eqb OW.HSTARS) mpc = false. Proof. vm_compute. reflexivity. Qed.
Lemma dm_grc : (prog_defmap OB.prog) ! OB._gRedCoinsCollected = Some (Gvar OB.v_gRedCoinsCollected).
Proof. vm_compute. reflexivity. Qed.

Section LOOP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).

  Notation Vo := (BhvStep.Vo lp pool oc).

  (* the star's cells at the frame's start: action 0, counter < 8 *)
  Lemma star_cells : v_s st0 = OW.HSTARS -> forall g, Pobjc g -> Vo g st0 -> X g ->
    Mem.load Mint32 g pool (oc + OW.O_ACTION) = Some (Vint Int.zero)
    /\ exists c, Mem.load Mint32 g pool (oc + OW.O_HSCOUNT) = Some (Vint c) /\ Int.signed c < 8.
  Proof using Hp HXr Hk.
    intros E0 g HP ((b & Hb & L) & _) HX. rewrite E0 in Hb.
    destruct HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hp in S1. injection S1 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rr.
    pose proof (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ C k (proj1 (HXr g la rs HX S2 Rr))) as PN.
    assert (T : OW.tab_at G pool g k) by (unfold OW.pin_at in PN; tauto).
    assert (L' : OW.ld32 g pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st0))))) by (unfold OW.ld32; rewrite CM.load_eq; exact L).
    exact (OW.hstar_at G pool g k b _ T Hb L').
  Qed.

  Theorem loop_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) loop_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (E0 : v_s st0 = OW.HSTARS) by exact (proj1 (ObjFamily.Qfam_tab (v_s st0) st OW.HSTARS ltac:(left; reflexivity) HQ) Es).
    destruct (s_open lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X OW.HSTARS E0 hs_plain st m Es HI) as (_ & Hc & g & (HP & HVg & HX) & Hgr).
    destruct (star_cells E0 g HP HVg HX) as (A0 & c & C0 & C8).
    assert (Vp : Mem.valid_block g pool) by exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g _ _ HP Hp).
    assert (Rd : forall off v, off + 4 <= 460 -> Mem.load Mint32 g pool (oc + off) = Some v -> Mem.load Mint32 m pool (oc + off) = Some v).
    { intros off v L E. rewrite <- E. destruct Hgr as (_ & U & _ & _). apply (Mem.load_unchanged_on_1 _ g m Mint32 pool (oc + off) U Vp).
      cbn [size_chunk]. intros i Hi. split; [ exact (Npb lp pool bcc Hp Hbcc) | ]. intros (_ & H). unfold OW.O_CMD, OW.O_STK in H. lia. }
    assert (Ff : fd = Internal OB.f_bhv_hidden_red_coin_star_loop)
      by exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) StarNat.dm_lop bfn fd Hs Hff). subst fd.
    destruct (linkorder_resolves_symbol lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_grc) as (grc & Sg).
    assert (N1 : go <> grc) by exact (ClearKeep.symne_b _ _ _ _ _ Sg Hgo ltac:(vm_compute; reflexivity)).
    assert (N2 : pool <> grc) by exact (ClearKeep.symne_b _ _ _ _ _ Sg Hp ltac:(vm_compute; reflexivity)).
    assert (Z0 : 0 <= oc) by (unfold OW.OSZ; lia).
    assert (Z1 : oc + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    destruct (StarNat.loop_run lp H12 go grc pool oc c m t m1 vres Hgo Sg N1 N2 Z0 Z1 Hc (Rd 332 _ ltac:(lia) A0) (Rd 244 _ ltac:(lia) C0) C8 Hev) as (v & St).
    assert (Rg : rgb lp GRC grc) by (exists OB._gRedCoinsCollected; split; [ left; reflexivity | exact Sg ]).
    refine (gen_exit lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv GRC grc_good go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X Hst0 HXr HXt OW.HSTARS E0 hs_plain
              (fun _ => False) (fun _ _ F => F) st m m1 Es Hst HI HV _ _ _).
    - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St). intros i _ [(E & _) | (_ & N)]; [ | exact (N Rg) ].
      exact (N2 (eq_sym E)).
    - exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ St I).
    - intros g' g1 (HP' & HV' & HX') _ U NV NB _.
      refine (gl_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv GRC grc_good pool k Hp Hk g' g1 HP'
                (fun la rs Sl R => proj1 (HXr g' la rs HX' Sl R)) (rx_S lp pool k st0 OW.HSTARS E0 hs_nsp g' HV') _ NV NB).
      refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z Nr _. unfold KA. destruct (peq b pool) as [-> | N];
        [ left; exact (conj eq_refl (fun F => F)) | right; exact (conj N Nr) ].
  Qed.
End LOOP.
