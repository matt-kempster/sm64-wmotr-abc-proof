(* CutDW.v -- SinkTurn.DW in the middle of a call: DN N m is DW of m cut down to the blocks under N, so the locals born since are free. *)
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags StoreKeeps CannonKeep.
From SM64.Proofs.WMotRRequiresA Require SpawnRow SinkSwap.
From SM64.Proofs.WMotRRequiresA Require ObjStep SlotUpd SlotMore MarioCouV MarioTail GeoVals BuddyFit BhvKeep NonTerWalk FieldWinCensus ObjFld LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module SF := SinkSwap.SF.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep ObjGlob ObjStepRun ObjStepGlb FloorSame.
From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep ObjGlob ObjStepRun ObjStepGlb ObjNat.
From SM64.Generated Require obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require FloorList FloorHeight.
Module OB := SM64.Generated.obj_behaviors.

Lemma part_off : forall id, In id FloorList.part_ids -> existsb (Pos.eqb id) ObjGlob.xg = false /\ Pos.eqb id object_list_processor._gObjectPool = false /\ Pos.eqb id behavior_script._gCurBhvCommand = false.
Proof. intros id [<- | [<- | []]]; vm_compute; auto. Qed.
Lemma st_xg : forall id, In id FloorList.ff_statics -> In id ObjGlob.xg /\ Pos.eqb id obj_behaviors._sObjFloor = false.
Proof. intros id [<- | [<- | [<- | []]]]; (split; [ unfold ObjGlob.xg; cbn [In]; auto 10 | vm_compute; reflexivity ]). Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
(* the real script and its stand-in *)
Variables S0 Sd : ident.
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Hypothesis Tsd : exists s, s = sd /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Ssd : exists b, Genv.find_symbol G Sd = Some b.
Hypothesis P0 : SF.plain S0.
Hypothesis Pd : SF.plain Sd.
Hypothesis L0 : In S0 ObjWorld.live_bhvs.
Hypothesis Ld : In Sd ObjWorld.live_bhvs.
Hypothesis C12 : In S0 ObjCensus.live12 <-> In Sd ObjCensus.live12.
Hypothesis Cpb : In S0 ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids.
Hypothesis Nsk : ~ In Sd ObjWorld.sink_ids.
Hypothesis Nfl : ~ In Sd ObjWorld.flg_ids.
Variables (ls : list nat) (hd : val).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Notation GR nb := (ObjRows.GR lp pool oo bcc nb).
Notation dwp := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation GG := (SinkTurn.GG lp bm bc oc0 SafeB pool k0 Sd ls hd).
Notation INV nb := (ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc sd nb XS sd).
Notation ghk := (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation sd_nf := (ObjStepRun.sd_nf Sd Pd).
Notation sd_tab := (ObjStepRun.sd_tab Sd Tsd).
Notation sd_nsp := (ObjStepRun.sd_nsp Sd Pd).
Notation sd_fam := (ObjStepRun.sd_fam Sd Ld Nsk).

Notation DWA l := (l lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 S0 Sd Tsd Ssd P0 Pd L0 Ld C12 Cpb Nsk Nfl ls hd) (only parsing).
Notation scr_s := (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)).
Notation Xb := (fun b => exists id, In id ObjGlob.xg /\ Genv.find_symbol G id = Some b).
Notation R2 := (Flocq.IEEE754.Binary.B2R 24 128).
Notation NCs := (Genv.find_symbol G surface_collision._gNumCalls).
Notation cut := ObjExit.cut.

(* ---- 1. two memories, cut ---- *)
Lemma and_r : forall A B C : Prop, (B <-> C) -> (A /\ B <-> A /\ C).
Proof using. clear. tauto. Qed.
Lemma and_t : forall A B : Prop, A -> (B <-> A /\ B).
Proof using. clear. tauto. Qed.
Definition nvN (N : block) (Q : block -> Prop) (m m' : mem) : Prop :=
  (forall b o k p, Plt b N -> (Mem.perm m' b o k p <-> Mem.perm m b o k p))
  /\ (forall b o, Plt b N -> Mem.perm m' b o Cur Readable -> ZMap.get o ((Mem.mem_contents m') !! b) <> ZMap.get o ((Mem.mem_contents m) !! b) ->
       BhvStep.pmvok Q (ZMap.get o ((Mem.mem_contents m') !! b))).
Lemma nvN_B : forall N Q m m', Ple N (Mem.nextblock m) -> BhvStep.nvB Q m m' -> nvN N Q m m'.
Proof using.
  intros N Q m m' L (A & B). split; [ intros b o k p V; exact (A b o k p (Plt_Ple_trans _ _ _ V L)) | ].
  intros b o V R D. exact (B b o (Plt_Ple_trans _ _ _ V L) R D).
Qed.
Lemma cut_un : forall N m m' (P : block -> Z -> Prop), Mem.unchanged_on (fun b z => Plt b N /\ P b z) m m' -> Ple N (Mem.nextblock m) -> Mem.unchanged_on P (cut N m) (cut N m').
Proof using.
  intros N m m' P U L. constructor.
  - apply Ple_refl.
  - intros b o k p HP V. unfold Mem.valid_block in V. rewrite ObjExit.cut_nb in V. rewrite !ObjExit.cut_perm.
    exact (and_r _ _ _ (Mem.unchanged_on_perm _ _ _ U b o k p (conj V HP) (Plt_Ple_trans _ _ _ V L))).
  - intros b o HP R. apply ObjExit.cut_perm in R as (V & R). exact (Mem.unchanged_on_contents _ _ _ U b o (conj V HP) R).
Qed.
Lemma cut_nv : forall N Q m m', nvN N Q m m' -> BhvStep.nvB Q (cut N m) (cut N m').
Proof using.
  intros N Q m m' (A & B). split.
  - intros b o k p V. rewrite ObjExit.cut_nb in V. rewrite !ObjExit.cut_perm. exact (and_r _ _ _ (A b o k p V)).
  - intros b o V R D. rewrite ObjExit.cut_nb in V. apply ObjExit.cut_perm in R as (_ & R). exact (B b o V R D).
Qed.

Definition DN (N : block) (m : mem) : Prop := Ple N (Mem.nextblock m) /\ dwp (cut N m).
Lemma cut_eq : forall N m, Ple N (Mem.nextblock m) -> BhvStep.nvB (fun _ => False) (cut N m) m.
Proof using.
  intros N m L. split; [ | intros b o _ _ D; exfalso; exact (D eq_refl) ].
  intros b o k p V. rewrite ObjExit.cut_nb in V. rewrite ObjExit.cut_perm. exact (and_t _ _ V).
Qed.
Lemma dn_in : forall m, dwp m -> DN (Mem.nextblock m) m.
Proof using All.
  intros m D. split; [ apply Ple_refl | ]. apply (DWA ObjStepRun.dw_sfr m _ D).
  - constructor; [ apply Ple_refl | | intros; reflexivity ]. intros b o k p _ V. rewrite ObjExit.cut_perm. exact (and_t _ _ V).
  - split; [ | intros b o _ _ X; exfalso; exact (X eq_refl) ]. intros b o k p V. rewrite ObjExit.cut_perm. exact (iff_sym (and_t _ _ V)).
Qed.
Lemma dn_out : forall N m, DN N m -> dwp m.
Proof using All.
  intros N m (L & D). apply (DWA ObjStepRun.dw_sfr _ m D).
  - exact (Mem.unchanged_on_implies _ _ _ _ (ObjExit.cut_unch N m L) (fun _ _ _ _ => I)).
  - exact (BhvStep.nvB_mono _ _ _ _ (fun _ F => False_ind _ F) (cut_eq N m L)).
Qed.
Lemma dn_lc : forall N m S, Ple N (Mem.nextblock m) -> NvTab.LC lp (cut N m) S -> NvTab.LC lp m S.
Proof using. intros N m S L. exact (NvTab.lc_step lp (cut N m) m S L (BhvStep.nvB_mono _ _ _ _ (fun _ F => False_ind _ F) (cut_eq N m L))). Qed.
Lemma dn_pv : forall N m m', Ple N (Mem.nextblock m) -> nvN N (NvTab.PVr lp m) m m' -> BhvStep.nvB (NvTab.PVr lp (cut N m)) (cut N m) (cut N m').
Proof using. intros N m m' L H. refine (BhvStep.nvB_mono _ _ _ _ _ (cut_nv _ _ _ _ H)). intros b K S HS. exact (K S (dn_lc N m S L HS)). Qed.
Lemma dn_ld : forall N m ch b z, DN N m -> Plt b N -> Mem.load ch (cut N m) b z = Mem.load ch m b z.
Proof using. intros N m ch b z (L & _) V. exact (ObjExit.cut_load_old N m ch b z L V). Qed.
Lemma dn_gv : forall N m id b, DN N m -> Genv.find_symbol G id = Some b -> Plt b N.
Proof using Hco Hp Hcc.
  intros N m id b (_ & D) S. destruct (ghk _ D) as (nb & g & L & _ & _ & (Hg & _) & Va). rewrite ObjExit.cut_nb in L.
  exact (Plt_Ple_trans _ _ _ (Va _ _ S) (Ple_trans _ _ _ Hg L)).
Qed.
Lemma dn_cur : forall N m, DN N m -> Mem.load Mint32 m bco 0 = Some (ObjWorld.slot_v pool k0).
Proof using Hco Hp Hcc. intros N m D. rewrite <- (dn_ld N m _ _ _ D (dn_gv N m _ _ D Hco)). exact (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd _ (proj2 D)). Qed.
Lemma dn_safe : forall N m, DN N m -> NvTab.LC lp m SafeB.
Proof using All. intros N m D. exact (dn_lc N m SafeB (proj1 D) (proj1 (DWA ObjNat.dw_lc _ (proj2 D)))). Qed.

(* ---- 2. the slot's free cells and the wall counter ---- *)
Definition okc (a : Z) : bool := (0 <=? a) && (a <? 608) && forallb (fun r => (a <? fst r) || (snd r <=? a)) ObjFrame.XBn.
Lemma nsfp_c : forall m a, okc a = true -> ~ BhvStep.SFPn lp bco pool oo m pool (oo + a).
Proof using Hco Hp Hk0.
  intros m a H X. assert (Ho : 0 <= oo <= 145312) by (clear -Hk0; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  unfold okc in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply Z.leb_le in H1. apply Z.ltb_lt in H2.
  assert (Uo : Ptrofs.unsigned (Ptrofs.repr oo) = oo) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  destruct X as [(_ & [N | (r & Ir & R)]) | [E | (N & _)]].
  - apply N. unfold ObjSelf.own. rewrite Uo. unfold ObjFrame.OSZ. lia.
  - rewrite Uo in R. pose proof (proj1 (forallb_forall _ _) H3 r Ir) as Q. cbv beta in Q. apply orb_prop in Q as [Q | Q]; [ apply Z.ltb_lt in Q | apply Z.leb_le in Q ]; lia.
  - exact (SinkTurn.Npg lp bco pool Hco Hp E).
  - exact (N eq_refl).
Qed.
Lemma nsfp_n : forall m b z, NCs = Some b -> ~ BhvStep.SFPn lp bco pool oo m b z.
Proof using Hco Hp.
  intros m b z S [(E & _) | [E | (_ & _ & N)]].
  - exact (SinkTurn.ne lp _ _ _ _ S Hp eq_refl E).
  - exact (SinkTurn.ne lp _ _ _ _ S Hco eq_refl E).
  - apply N. exists surface_collision._gNumCalls. split; [ | exact S ]. unfold ObjFrame.allow_n. do 5 right. left. reflexivity.
Qed.
Definition Fs (N : block) : SurfXf.reg := fun b z => (b = pool /\ exists a, okc a = true /\ z = oo + a) \/ NCs = Some b \/ ~ Plt b N.
Definition Fg (N : block) : SurfXf.reg := fun b _ => Xb b \/ ~ Plt b N.
Lemma dn_slot : forall N m m', DN N m -> SurfXf.fr (Fs N) m m' -> nvN N (NvTab.PVr lp m) m m' -> DN N m'.
Proof using All.
  intros N m m' (L & D) (Le & U) NV. split; [ exact (Ple_trans _ _ _ L Le) | ]. apply (DWA ObjStepRun.dw_sfr _ _ D); [ | exact (dn_pv N m m' L NV) ].
  apply cut_un; [ | exact L ]. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (V & X) Vb. split; [ exact Vb | ].
  intros [(-> & a & Oa & ->) | [Sn | Nv]]; [ exact (nsfp_c _ a Oa X) | exact (nsfp_n _ b z Sn X) | exact (Nv V) ].
Qed.
Lemma dn_glob : forall N m m', DN N m -> SurfXf.fr (Fg N) m m' -> nvN N (NvTab.PVr lp m) m m' -> DN N m'.
Proof using All.
  intros N m m' (L & D) (Le & U) NV. split; [ exact (Ple_trans _ _ _ L Le) | ]. apply (DWA ObjStepGlb.dw_glb _ _ D); [ | exact (dn_pv N m m' L NV) ].
  apply cut_un; [ | exact L ]. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (V & _ & X) Vb. split; [ exact Vb | ].
  intros [Y | Nv]; [ exact (X Y) | exact (Nv V) ].
Qed.
(* a store into a free cell of the slot; into a local; a local born or freed *)
Lemma dn_st : forall N m ch a v m', DN N m -> (forall i, a <= i < a + size_chunk ch -> okc i = true) -> BhvStep.cvok (NvTab.PVr lp m) ch v -> Mem.store ch m pool (oo + a) v = Some m' -> DN N m'.
Proof using All.
  intros N m ch a v m' D Oa Cv S. apply (dn_slot N m m' D); [ | exact (nvN_B N _ _ _ (proj1 D) (BhvStep.nvB_store_c _ _ _ _ _ _ _ S Cv)) ].
  apply (SurfXf.fr_store _ _ _ _ _ _ _ S). intros i Hi. left. split; [ reflexivity | ]. exists (i - oo). split; [ apply Oa; lia | lia ].
Qed.
Lemma dn_new : forall N m m', DN N m -> SurfXf.fr (fun b _ => ~ Plt b N) m m' -> (forall b o k p, Plt b N -> (Mem.perm m' b o k p <-> Mem.perm m b o k p)) -> DN N m'.
Proof using All.
  intros N m m' D F Pm. pose proof D as (L & _). apply (dn_glob N m m' D).
  - eapply SurfXf.fr_impl; [ | exact F ]. intros b z _ X. right. exact X.
  - split; [ exact Pm | ]. intros b o V R X. exfalso. apply X. apply (Mem.unchanged_on_contents _ _ _ (proj2 F)); [ | exact (proj1 (Pm b o _ _ V) R) ].
    split; [ exact (Plt_Ple_trans _ _ _ V L) | intros Y; exact (Y V) ].
Qed.
End S.
