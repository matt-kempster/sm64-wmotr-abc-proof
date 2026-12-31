(* KidPin.v -- NativeSpawn.JS is kept by a spawn whose child runs a script obj_w pins (SpawnOw.pins1 lets no spawn theorem take it). *)
(* The step runs over the whole spawn at once: ms is the memory after spawn_object, m' the one after the caller's stores into     *)
(* the child (chw).  took_ghost_w is used on m' with the child's command cell overwritten by a plain stand-in script Sc           *)
(* (SinkTurn.pk); pb then puts m''s own bytes back in the ghost, and SinkSwap.relabel takes the pins of m' (sink_at, flg_at).     *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Memdata Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree FloorList
  ObjStep ObjExit SurfXf SurfVerts NativeSpawn SinkSwap SinkTurn SpawnerRun.
From SM64.Proofs Require SpawnBodies.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.
Module NS := NativeSpawn.
Module ST := SinkTurn.

(* SpawnerRun.chr and the child's oVelY, oForwardVel and oMoveAngleYaw *)
Definition chw (pool : block) (ko : Z) : SurfXf.reg := fun b z => b = pool
  /\ (ko + 160 <= z < ko + 172 \/ ko + 176 <= z < ko + 180 \/ ko + 184 <= z < ko + 188 \/ ko + 200 <= z < ko + 204
      \/ ko + 312 <= z < ko + 328 \/ ko + 392 <= z < ko + 396 \/ ko + 540 <= z < ko + 604).

(* ---- 1. the ghost with m's bytes at the child's command cell and stack index ---- *)
Lemma set_get : forall n p (c c' : ZMap.t memval) o, p <= o < p + Z.of_nat n -> ZMap.get o (Mem.setN (Mem.getN n p c') p c) = ZMap.get o c'.
Proof.
  induction n as [| n IH]; intros p c c' o H; [ lia | ]. cbn [Mem.getN Mem.setN]. destruct (Z.eq_dec o p) as [-> | N].
  - rewrite Mem.setN_outside by (left; lia). apply ZMap.gss.
  - apply IH. lia.
Qed.
Section PB.
Variables (pool bcc : block) (ko : Z) (m g : mem).
Notation cel := (ST.cel pool ko).
Definition pb_c : PMap.t (ZMap.t memval) :=
  PMap.set pool (Mem.setN (Mem.getN 8 (ko + 460) ((Mem.mem_contents m) !! pool)) (ko + 460) ((Mem.mem_contents g) !! pool)) (Mem.mem_contents g).
Definition pb : mem.
Proof.
  refine (Mem.mkmem pb_c (Mem.mem_access g) (Mem.nextblock g) (Mem.access_max g) (Mem.nextblock_noaccess g) _).
  intros b. unfold pb_c. rewrite PMap.gsspec.
  destruct (peq b pool); [ rewrite Mem.setN_default; apply Mem.contents_default | apply Mem.contents_default ].
Defined.
Lemma pb_perm : forall b o kk p, Mem.perm pb b o kk p <-> Mem.perm g b o kk p.
Proof. intros b o kk p. unfold Mem.perm. cbn. reflexivity. Qed.
Lemma pb_out : forall b o, ~ cel b o -> ZMap.get o ((Mem.mem_contents pb) !! b) = ZMap.get o ((Mem.mem_contents g) !! b).
Proof.
  intros b o N. cbn [Mem.mem_contents pb]. unfold pb_c. rewrite PMap.gsspec. destruct (peq b pool) as [-> | Nb]; [ | reflexivity ].
  rewrite Mem.setN_outside; [ reflexivity | ]. rewrite Mem.getN_length. unfold ST.cel in N. lia.
Qed.
Lemma pb_in : forall o, ko + 460 <= o < ko + 468 -> ZMap.get o ((Mem.mem_contents pb) !! pool) = ZMap.get o ((Mem.mem_contents m) !! pool).
Proof. intros o Ho. cbn [Mem.mem_contents pb]. unfold pb_c. rewrite PMap.gss. apply set_get. lia. Qed.
(* a frame that leaves out the cells *)
Lemma pb_unch : forall P : block -> Z -> Prop, (forall b o, P b o -> ~ cel b o) -> Mem.unchanged_on P g pb.
Proof.
  intros P N. constructor; [ apply Ple_refl | | ].
  - intros b o kk p _ _. rewrite pb_perm. reflexivity.
  - intros b o H _. exact (pb_out b o (N b o H)).
Qed.
Lemma pb_nv : forall S : block -> Prop, (forall o, ko + 460 <= o < ko + 468 -> BhvStep.pmvok S (ZMap.get o ((Mem.mem_contents m) !! pool))) -> BhvStep.nvB S g pb.
Proof.
  intros S H. split.
  - intros b o kk p _. rewrite pb_perm. reflexivity.
  - intros b o _ _ Ne. destruct (ST.cel_dec pool ko b o) as [(-> & Ho) | N]; [ rewrite (pb_in o Ho); exact (H o Ho) | destruct (Ne (pb_out b o N)) ].
Qed.
(* it follows m, if g follows m overwritten at the cells *)
Variable bC : block.
Notation mo := (ST.pk pool ko bC m).
Lemma pb_unm : forall P : block -> Z -> Prop, Mem.unchanged_on P g mo -> Mem.unchanged_on P pb m.
Proof.
  intros P U. constructor; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | | ].
  - intros b o kk p HP Hv. rewrite pb_perm. rewrite (Mem.unchanged_on_perm _ _ _ U b o kk p HP Hv). apply ST.pk_perm.
  - intros b o HP Hr. rewrite pb_perm in Hr. destruct (ST.cel_dec pool ko b o) as [(-> & Ho) | N]; [ symmetry; exact (pb_in o Ho) | ].
    rewrite (pb_out b o N), <- (ST.pk_out pool ko bC m b o N). exact (Mem.unchanged_on_contents _ _ _ U b o HP Hr).
Qed.
Lemma pb_nvm : forall S : block -> Prop, BhvStep.nvB S g mo -> BhvStep.nvB S pb m.
Proof.
  intros S (PB & NC). split.
  - intros b o kk p Hb. rewrite pb_perm, <- (PB b o kk p Hb). symmetry. apply ST.pk_perm.
  - intros b o Hb Hr Ne. destruct (ST.cel_dec pool ko b o) as [(-> & Ho) | N]; [ destruct Ne; symmetry; exact (pb_in o Ho) | ].
    rewrite (pb_out b o N) in Ne. rewrite <- (ST.pk_out pool ko bC m b o N) in Ne |- *. refine (NC b o Hb _ Ne). apply ST.pk_perm. exact Hr.
Qed.
End PB.

Lemma ni_pk : forall lp (S : block -> Prop) pool ko bC m0 m, (forall b, BhvStep.scr_b lp b -> S b) -> BhvStep.scr_b lp bC ->
  SpawnNv.NI S m0 m -> SpawnNv.NI S m0 (ST.pk pool ko bC m).
Proof.
  intros lp S pool ko bC m0 m HS HC ((L & C) & PB). split; [ split; [ exact L | ] | ].
  - intros b o Hb Hr Ne. rewrite ST.pk_perm in Hr. destruct (ST.cel_dec pool ko b o) as [(-> & Ho) | N].
    + pose proof (ST.pk_in lp pool ko bC HC m o Ho) as Q. revert Q. destruct (ZMap.get o _) as [| x | v q j]; [ exact (fun Q => Q) | exact (fun Q => Q) | ].
      destruct v; cbn [BhvStep.pmvok]; try exact (fun Q => Q). apply HS.
    + rewrite (ST.pk_out pool ko bC m b o N) in Ne |- *. exact (C b o Hb Hr Ne).
  - intros b o k p Hb. rewrite ST.pk_perm. exact (PB b o k p Hb).
Qed.

Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs).
  Hypothesis HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 ->
    Vo g st0 -> Vo g1 st0.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation VE := (NS.NE lp).

  (* the child c, its first word w, and the stand-in Sc *)
  Variables (c Sc : ident) (w : int) (bsc : block).
  Notation cst := {| v_s := c; v_i := 0%nat; v_k := [] |}.
  Notation scst := {| v_s := Sc; v_i := 0%nat; v_k := [] |}.
  Hypothesis Tc : exists s, s = cst /\ In s vm_tab.
  Hypothesis Hbsc : Genv.find_symbol G c = Some bsc.
  Hypothesis Hw : nth_error (BhvVM.words c) 0 = Some (Init_int32 w).
  Hypothesis Hwl : 0 <= ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10.
  Hypothesis Ssc : exists b, Genv.find_symbol G Sc = Some b.
  Hypothesis Hsc : SpawnOw.child_cls Sc (Z.to_nat (ObjMake.bhv_list w)).
  Hypothesis Hcb0 : In c OW.bhv_ids /\ ~ In c SpawnOw.pins9.
  Hypothesis HQc : SinkSwap.SF.Qfam Sc cst.

  Lemma tc : In cst vm_tab. Proof using Tc. destruct Tc as (s & <- & H). exact H. Qed.
  Lemma tst : In st vm_tab. Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Lemma tsc : In Sc (map v_s vm_tab).
  Proof using Hsc. destruct Hsc as (_ & _ & (s & Is & Es & _) & _). rewrite <- Es. exact (in_map v_s _ _ Is). Qed.
  Lemma sc_scr : forall b, Genv.find_symbol G Sc = Some b -> BhvStep.scr_b lp b.
  Proof using Hsc. intros b S. exists Sc. exact (conj tsc S). Qed.
  Lemma c_scr : BhvStep.scr_b lp bsc.
  Proof using Tc Hbsc. exists c. exact (conj (in_map v_s vm_tab cst tc) Hbsc). Qed.
  Lemma c_names : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false.
  Proof using Tc.
    assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
      by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) T c (in_map v_s vm_tab cst tc)) as E. apply andb_prop in E as [E1 E2].
    apply negb_true_iff in E1, E2. exact (conj E1 E2).
  Qed.

  Theorem pin_step_w : forall m mdl t ms vr, JS m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
    exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ k <> kc
      /\ (forall bpg, Genv.find_symbol G area._gObjParentGraphNode = Some bpg -> ObjCreate.facts ms pool (k * OW.OSZ) (OW.slot_v pool k)
           (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list w) (Vptr bsc Ptrofs.zero) (OW.slot_v pool kc))))
      /\ (forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oc + d) = Mem.load ch m pool (oc + d))
      /\ (forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
      /\ Ple (Mem.nextblock m) (Mem.nextblock ms)
      /\ forall m', SurfXf.fr (chw pool (k * OW.OSZ)) ms m' ->
           (forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
           OW.sink_at G pool m' k -> OW.flg_at G pool m' k -> JS m'.
  Proof.
    intros m mdl t ms vr HJ Hev.
    destruct Hwl as (W13 & W4 & W5 & W10).
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false ->
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (VE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (VE _ _ _ _ Hs Hp E2 E) ]. }
    assert (Rm : OW.rings m pool la = Some rs)
      by (rewrite (SR.t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS); exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : OW.free_list m pool fl = Some fs)
      by (rewrite (SR.t_free lp pool bcc fl kc Hp Hbcc Hf g m Ug VS); exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : OW.gfx_ok G pool m).
    { intros x Hx. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SR.tslot lp pool bcc kc Hp Hbcc g m Ug VS) by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SR.tsym lp pool bcc kc Hp Hbcc g m Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof c_names as Hcb.
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc (in_map v_s vm_tab cst tc) Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G m).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    destruct (NS.spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ mdl bsc Ptrofs.zero w t ms vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
    assert (Hin : In kc (concat rs)) by exact (HXr g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (R12 : ~ In kc (nth 12%nat rs [])).
    { intros H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12. exact (N12 Hid). }
    assert (Nk : k <> kc).
    { intros ->. destruct Tk as [(E & _) | (Ef & _ & (l & t0 & r0 & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 kc Nd kc Hin eq_refl).
      - apply R12. rewrite E. left. reflexivity. }
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ ~ LsContract.gblk G UnloadObj.ws_u b) m ms).
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 A2) ]. }
    assert (Vm : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block m x)
      by (intros id x Hs; exact (Plt_Ple_trans _ _ _ (VS _ _ Hs) (Ple_trans _ _ _ Hgn Hn))).
    assert (Vs : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
      by (intros id x Hs; exact (Plt_Ple_trans _ _ _ (Vm _ _ Hs) (Mem.unchanged_on_nextblock _ _ _ Uc))).
    (* the cells of another slot from 104 on *)
    assert (LE : forall ch j d, 0 <= j < OW.NSLOT -> j <> k -> 104 <= d -> d + size_chunk ch <= OW.OSZ ->
              Mem.load ch ms pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d)).
    { intros ch j d Hj Njk D1 D2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc (Vm _ _ Hp)). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (VE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (VE _ _ _ _ Hp Hl eq_refl K) | exact (VE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    exists k. split; [ exact Ev | split; [ exact Hk | split; [ exact Nk | split; [ intros ? _; exact HF | split; [ | split; [ exact Vs | split; [ exact (Mem.unchanged_on_nextblock _ _ _ Uc) | ] ] ] ] ] ] ].
    { intros ch d D1 D2. exact (LE ch kc d Hkc (fun E => Nk (eq_sym E)) D1 D2). }
    intros m' (Lm & Um) HNI Hsk Hfl.
    set (ko := k * OW.OSZ) in *.
    destruct Ssc as (bC & Sb). pose proof (sc_scr bC Sb) as HbC.
    set (mo := ST.pk pool ko bC m').
    (* cells of m' and mo *)
    assert (Vp' : Mem.valid_block ms pool) by exact (Vs _ _ Hp).
    assert (LP : forall ch d v, 0 <= d -> (forall i, d <= i < d + size_chunk ch -> ~ (160 <= i < 172 \/ 176 <= i < 180 \/ 184 <= i < 188 \/ 200 <= i < 204 \/ 312 <= i < 328 \/ 392 <= i < 396 \/ 540 <= i < 604)) ->
              Mem.load ch ms pool (ko + d) = Some v -> Mem.load ch m' pool (ko + d) = Some v).
    { intros ch d v D N L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Um); [ | exact L ]. intros i Hi. split; [ exact Vp' | ]. intros (_ & R). apply (N (i - ko)); [ lia | ]. unfold chw, SpawnerRun.chr in R. lia. }
    assert (LO : forall ch d v, d + size_chunk ch <= 460 \/ 468 <= d -> Mem.load ch m' pool (ko + d) = Some v -> Mem.load ch mo pool (ko + d) = Some v).
    { intros ch d v D L. unfold mo. rewrite ST.pk_load by lia. exact L. }
    destruct (SR.cells_spawned ms pool k kc bsc _ Hkc (SR.sc_cells _ _ _) HF) as (Hsp & Hav).
    destruct Hsp as (L1 & L2 & L3 & (ty & L4 & T4) & L5 & L6 & L7). fold ko in L1, L2, L3, L4, L5, L6, L7.
    assert (Lc' : Mem.load Mint32 m' pool (ko + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero))
      by (apply LP; [ unfold OW.O_CMD; lia | unfold OW.O_CMD; cbn [size_chunk]; lia | exact L1 ]).
    assert (Ls' : Mem.load Mint32 m' pool (ko + OW.O_SIDX) = Some (Vint Int.zero))
      by (apply LP; [ unfold OW.O_SIDX; lia | unfold OW.O_SIDX; cbn [size_chunk]; lia | exact L2 ]).
    assert (Hspw : SpawnOw.spawned_w G pool mo k bC).
    { fold ko. split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ].
      - exact (ST.pk_cmd pool ko bC m' (Mem.load_valid_access _ _ _ _ _ Lc')).
      - exact (ST.pk_sidx pool ko bC m' (Mem.load_valid_access _ _ _ _ _ Ls')).
      - exists c, bsc. split; [ exact (proj1 Hcb0) | split; [ exact (proj2 Hcb0) | split; [ exact Hbsc | ] ] ]. fold ko.
        apply LO; [ unfold OW.O_BHV; lia | ]. apply LP; [ unfold OW.O_BHV; lia | unfold OW.O_BHV; cbn [size_chunk]; lia | exact L3 ].
      - exists ty. split; [ | exact T4 ]. unfold O_INTERACT_TYPE, RAW_OFF in *.
        apply LO; [ cbn [size_chunk]; lia | ]. apply LP; [ lia | cbn [size_chunk]; lia | exact L4 ].
      - apply LO; [ unfold OW.O_RTYPE; cbn [size_chunk]; lia | ]. apply LP; [ unfold OW.O_RTYPE; lia | unfold OW.O_RTYPE; cbn [size_chunk]; lia | exact L5 ].
      - apply LO; [ unfold OW.O_NCOLL; cbn [size_chunk]; lia | ]. apply LP; [ unfold OW.O_NCOLL; lia | unfold OW.O_NCOLL; cbn [size_chunk]; lia | exact L6 ].
      - pose proof (SR.cells_parent ms pool k kc bsc _ (SR.sc_cells _ _ _) HF) as Lp. fold ko in Lp.
        exists kc. split; [ exact Hkc | ].
        apply LO; [ unfold OW.O_PARENT; cbn [size_chunk]; lia | ]. apply LP; [ unfold OW.O_PARENT; lia | unfold OW.O_PARENT; cbn [size_chunk]; lia | exact Lp ]. }
    assert (Hav' : forall a, In a OW.ANGV -> Mem.load Mint32 mo pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero)).
    { intros a Ha. fold ko. specialize (Hav a Ha). fold ko in Hav. unfold OW.ANGV in Ha. cbn [In] in Ha.
      apply LO; [ cbn [size_chunk]; lia | ]. apply LP; [ lia | cbn [size_chunk]; lia | exact Hav ]. }
    (* mo follows ms off the child *)
    assert (Umo : Mem.unchanged_on (ObjCreate.KP pool ko) ms mo).
    { refine (Mem.unchanged_on_trans _ _ m' _ (Mem.unchanged_on_implies _ _ _ _ Um _) _).
      - intros b z K Vb. split; [ exact Vb | ]. intros (E & R). unfold ObjCreate.KP, OW.OSZ in K. lia.
      - unfold mo. constructor; [ apply Ple_refl | | ].
        + intros b o kk p _ _. symmetry. apply ST.pk_perm.
        + intros b o K _. apply ST.pk_out. intros (E & R). unfold ObjCreate.KP, OW.OSZ in K. lia. }
    assert (Npl : pool <> la) by exact (VE _ _ _ _ Hp Hl eq_refl). assert (Npf : pool <> fl) by exact (VE _ _ _ _ Hp Hf eq_refl). assert (Nlf : la <> fl) by exact (VE _ _ _ _ Hl Hf eq_refl).
    assert (Npb : pool <> bpg) by exact (VE _ _ _ _ Hp Hb eq_refl). assert (Nlb : la <> bpg) by exact (VE _ _ _ _ Hl Hb eq_refl). assert (Nfb : fl <> bpg) by exact (VE _ _ _ _ Hf Hb eq_refl).
    pose proof (ObjCreate.KP_rcell pool la fl bpg Npl Npf Nlf Npb Nlb Nfb k Hk) as KR.
    assert (R2 : OW.rings mo pool la = Some (ObjRing.upd rs1 (Z.to_nat (ObjMake.bhv_list w)) (nth (Z.to_nat (ObjMake.bhv_list w)) rs1 [] ++ [k])))
      by exact (ObjAlloc.rings_keep pool la _ KR (fun i => or_introl (not_eq_sym Npl)) _ _ _ Npl Umo R1).
    assert (F2 : OW.free_list mo pool fl = Some fs1) by exact (ObjAlloc.free_keep pool fl _ KR (fun i => or_introl (not_eq_sym Npf)) _ _ _ Umo F1).
    assert (G2 : OW.gfx_ok G pool mo).
    { apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Npb G mo Hb)).
      exact (ObjAlloc.gfx_keep pool bpg _ _ mo Umo (ObjCreate.KP_gcell pool la fl bpg Npl Npf Nlf Npb Nlb Nfb k Hk) (proj1 (ObjAlloc.gfx_at_iff pool bpg Npb G _ Hb) G1)). }
    assert (U' : Mem.unchanged_on (SR.KW lp pool la fl bpg SR.ws2 k) m1 mo).
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U _) (Mem.unchanged_on_implies _ _ _ _ Umo _));
        intros b z (A1 & A2 & _) _; [ exact (conj A1 A2) | exact A2 ]. }
    assert (Hws2 : SR.ws_ok2 SR.ws2 = true) by (vm_compute; reflexivity).
    assert (Hscp : exists b o, BhvStep.scr_b lp b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)).
    { destruct HV as ((bs & Hbs & Lcur) & _). exists bs, (Ptrofs.repr (4 * Z.of_nat (v_i st))).
      split; [ exact (BhvStep.scr_b_st lp st bs tst Hbs) | exact Lcur ]. }
    destruct (SR.took_ghost_w lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs pool bcc la fl bpg kc
                Hp Hbcc Hl Hf Hb Hkc SR.ws2 SpawnPc.ws2_ok Hws2 (or_introl eq_refl) ltac:(vm_compute; reflexivity)
                g m m1 mo HP (Ple_trans _ _ _ Hgn Hn) Ug NV Hscp (fun S HS HSs HRC => ni_pk lp S pool ko bC m m' HSs HbC (HNI S HS HSs HRC))
                rs fs rs1 k fs1 (Z.to_nat (ObjMake.bhv_list w)) Sc bC Tk U' Rm Fm Nk Hk ltac:(change OW.NLIST with 13%nat; lia)
                (SpawnOw.child_at_cls G pool g mo k Sc _ Hsc) Sb
                (fun E => NS.fresh_of lp bm bc0 oc0 SafeB pool bcc kc Hp Hbcc g m la fl rs k fs1 HP (HXn g HX) Ug Hl Hf Rm (eq_trans Fm (f_equal Some E))) R2 F2 G2 Hspw Hav')
      as (g1 & HP1 & En & U1 & NV1 & Uw & KX).
    pose proof (KX X HXs HX) as X1.
    assert (V1 : Vo g1 st0).
    { apply (HVo g g1); [ | exact HVg ]. apply (Mem.unchanged_on_implies _ _ _ _ Uw). intros b o (E & R) _. split; [ exact E | ]. unfold OW.O_CMD in R. lia. }
    set (g2 := pb pool ko m' g1).
    pose proof (pb_unm pool ko m' g1 bC _ U1) as U2. fold g2 in U2.
    pose proof (pb_nvm pool ko m' g1 bC _ NV1) as NV2. fold g2 in NV2.
    assert (VS1 : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g1 x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g1 id x HP1 Hs)).
    assert (VS2 : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g2 x) by exact VS1.
    (* the child in the ghosts *)
    assert (Q2 : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch m' pool (ko + d) = Mem.load ch g2 pool (ko + d))
      by (intros ch d D1 D2; exact (SR.tslot lp pool bcc kc Hp Hbcc g2 m' U2 VS2 ch k d D1 D2 (or_introl Nk))).
    assert (Q1 : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch mo pool (ko + d) = Mem.load ch g1 pool (ko + d))
      by (intros ch d D1 D2; exact (SR.tslot lp pool bcc kc Hp Hbcc g1 mo U1 VS1 ch k d D1 D2 (or_introl Nk))).
    assert (A1 : OW.vm_at G pool g1 k scst).
    { split; [ exists bC; split; [ exact Sb | ] | split; [ | intros n f E; destruct n; discriminate E ] ]; cbn [v_i v_k List.length].
      - fold ko. rewrite <- Q1 by (unfold OW.O_CMD; cbn [size_chunk]; lia). exact (proj1 Hspw).
      - fold ko. rewrite <- Q1 by (unfold OW.O_SIDX; cbn [size_chunk]; lia). exact (proj1 (proj2 Hspw)). }
    assert (A2 : OW.vm_at G pool g2 k cst).
    { split; [ exists bsc; split; [ exact Hbsc | ] | split; [ | intros n f E; destruct n; discriminate E ] ]; cbn [v_i v_k List.length].
      - fold ko. rewrite <- Q2 by (unfold OW.O_CMD; cbn [size_chunk]; lia). exact Lc'.
      - fold ko. rewrite <- Q2 by (unfold OW.O_SIDX; cbn [size_chunk]; lia). exact Ls'. }
    assert (Rn : forall s, OW.runs G pool g2 k s = OW.runs G pool m' k s)
      by (intros s; unfold OW.runs, OW.ld32; rewrite !OW.CM.load_eq; fold ko; rewrite Q2 by (unfold OW.O_CMD; cbn [size_chunk]; lia); reflexivity).
    assert (Nc : forall b o, BhvStep.Pfr pool ko bcc b o -> ~ ST.cel pool ko b o) by exact (ST.pfr_cel pool bcc ko).
    assert (HP2 : Pobjc g2).
    { apply (SinkSwap.relabel lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool bcc k Hp Hbcc HSafeB_scr g1 g2 (ObjStep.pc_of_P lp bm bc0 oc0 SafeB g1 HP1)
        (pb_unch pool ko m' g1 _ Nc)
        (pb_nv pool ko m' g1 _ (ST.old_ok lp pool ko m' bsc Ptrofs.zero Int.zero c_scr Lc' Ls')) scst cst Tc A1 A2 HQc).
      - apply (OW.sink_at_ext G pool m' g2 k); [ intros s _; exact (Rn s) | | exact Hsk ].
        intros s _ _. fold ko. split; [ | split ]; symmetry; apply Q2; first [ vm_compute; discriminate | vm_compute; reflexivity | idtac ].
      - apply (OW.flg_at_same G pool m' g2 k); [ intros s _ R; rewrite Rn in R; exact R | | exact Hfl ].
        unfold OW.flg_same. fold ko. split; [ | split ]; symmetry; apply Q2; unfold OW.O_OFLAGS; cbn [size_chunk]; lia. }
    (* off the child's two cells g2 is g1 *)
    pose proof (pb_unch pool ko m' g1 (fun b o => ~ ST.cel pool ko b o) (fun _ _ N => N)) as U12. fold g2 in U12.
    assert (K12 : forall ch b z, (b <> pool \/ z + size_chunk ch <= ko + 460 \/ ko + 468 <= z) -> Mem.valid_block g1 b -> Mem.load ch g2 b z = Mem.load ch g1 b z).
    { intros ch b z D V. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U12 V). intros i Hi (E & R). destruct D as [D | D]; [ exact (D E) | lia ]. }
    assert (X2 : X g2).
    { apply (HXt g1 g2 HP1 HP2); [ | | exact X1 ].
      - intros la' Sl. apply CannonKeep.rings_eq'.
        + intros z off Ho. unfold OW.ld32. rewrite !OW.CM.load_eq. apply K12; [ | exact (VS1 _ _ Hp) ]. right. unfold ko, OW.O_PREV, OW.O_NEXT, OW.OSZ in *. cbn [size_chunk]. lia.
        + intros z. unfold OW.ld32. rewrite !OW.CM.load_eq. apply K12; [ left; exact (VE _ _ _ _ Sl Hp eq_refl) | exact (VS1 _ _ Sl) ].
      - apply (StepFree.sfr_unch lp bm g1 g2 _ (proj1 (proj2 HP1)) U12). intros b z _ Kb (E & _). exact (StepFree.kb_ne G _ pool Hp eq_refl b Kb E). }
    assert (V2 : Vo g2 st0).
    { apply (HVo g1 g2); [ | exact V1 ]. apply (Mem.unchanged_on_implies _ _ _ _ U12). intros b o (E & R) _ (_ & R'). unfold ko, OW.O_CMD, OW.OSZ in *. lia. }
    (* the real memory's own cells *)
    assert (Um' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool ko b z /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m').
    { refine (Mem.unchanged_on_trans _ _ _ _ Uc (Mem.unchanged_on_implies _ _ _ _ Um _)).
      intros b z (_ & K & _) Vb. split; [ exact Vb | ]. intros (E & R). unfold ObjCreate.KP, OW.OSZ in K. lia. }
    assert (LG : forall id x ch z v, Genv.find_symbol G id = Some x -> x <> pool -> x <> la -> x <> fl -> x <> bpg ->
              ~ LsContract.gblk G UnloadObj.ws_u x -> Mem.load ch m x z = Some v -> Mem.load ch m' x z = Some v).
    { intros id x ch z v Hs N1 N2 N3 N4 N5 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Um'); [ | exact L ]. intros i _.
      split; [ split | split; [ left; exact N1 | exact N5 ] ].
      - intros [(K & _) | (K & _)]; [ exact (N1 K) | exact (N4 K) ].
      - intros [(K & _) | [K | K]]; [ exact (N1 K) | exact (N2 K) | exact (N3 K) ]. }
    assert (LO' : forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch m' pool (oc + d) = Mem.load ch m pool (oc + d)).
    { intros ch d D1 D2. rewrite <- (LE ch kc d Hkc (fun E => Nk (eq_sym E)) D1 D2). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Um Vp').
      intros i Hi. split; [ exact Vp' | ]. intros (_ & R). unfold ko, OW.OSZ in *. lia. }
    split; [ exact (Ple_trans _ _ _ Hn (Mem.unchanged_on_nextblock _ _ _ Um')) | split; [ | split ] ].
    - unfold BhvStep.cur in *.
      apply (LG _ go _ _ _ Hgo (VE _ _ _ _ Hgo Hp eq_refl) (VE _ _ _ _ Hgo Hl eq_refl) (VE _ _ _ _ Hgo Hf eq_refl) (VE _ _ _ _ Hgo Hb eq_refl)
               (UnloadObj.gblk_not G UnloadObj.ws_u _ go Hgo ltac:(vm_compute; reflexivity)) Hcu).
    - destruct HV as ((b & Hbb & L) & Li & K). split; [ | split ].
      + exists b. split; [ exact Hbb | ].
        apply (LG _ bcc _ _ _ Hbcc (VE _ _ _ _ Hbcc Hp eq_refl) (VE _ _ _ _ Hbcc Hl eq_refl) (VE _ _ _ _ Hbcc Hf eq_refl)
                 (VE _ _ _ _ Hbcc Hb eq_refl) (UnloadObj.gblk_not G UnloadObj.ws_u _ bcc Hbcc ltac:(vm_compute; reflexivity)) L).
      + rewrite LO' by (unfold OW.O_SIDX, OW.OSZ; cbn [size_chunk]; lia). exact Li.
      + intros n f Hfn. specialize (K n f Hfn).
        pose proof (PollKeep.vm_depth st tst) as D. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hfn; discriminate)) as D1.
        rewrite <- !Z.add_assoc in K |- *. rewrite LO' by (unfold OW.O_STK, OW.OSZ; cbn [size_chunk]; lia). exact K.
    - exists g2. split; [ exact (conj HP2 (conj V2 X2)) | split; [ | exact (conj U2 NV2) ] ]. change (Mem.nextblock g2) with (Mem.nextblock g1). rewrite En. exact Hgn.
  Qed.
  Theorem pin_step : forall m mdl t ms vr, JS m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr bsc Ptrofs.zero] t ms vr ->
    exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ k <> kc
      /\ (forall bpg, Genv.find_symbol G area._gObjParentGraphNode = Some bpg -> ObjCreate.facts ms pool (k * OW.OSZ) (OW.slot_v pool k)
           (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list w) (Vptr bsc Ptrofs.zero) (OW.slot_v pool kc))))
      /\ (forall ch d, 104 <= d -> d + size_chunk ch <= OW.OSZ -> Mem.load ch ms pool (oc + d) = Mem.load ch m pool (oc + d))
      /\ (forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block ms x)
      /\ Ple (Mem.nextblock m) (Mem.nextblock ms)
      /\ forall m', SurfXf.fr (SpawnerRun.chr pool (k * OW.OSZ)) ms m' ->
           (forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
           OW.sink_at G pool m' k -> OW.flg_at G pool m' k -> JS m'.
  Proof.
    intros m mdl t ms vr HJ Hev. destruct (pin_step_w m mdl t ms vr HJ Hev) as (k & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    exists k. do 7 (split; [ assumption | ]). intros m' F. apply A8. refine (SurfXf.fr_impl _ _ _ _ _ F).
    intros b z _ (E & R). split; [ exact E | lia ].
  Qed.
End STEP.
