(* Copy of DryActIn.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActIn.v's own mask has the bit. *)
(* FireActIn.v -- FireAct.disp_dry's start: its invariant Iv and the pointer facts Xok hold at a handler's call, from the frame world (fworld), *)
(* MWF_real, inputs_ok and `interactObj and usedObj point to the object pool' (st2: MarioFoot.st_ok keeps it, ObjWorld.ow_stale starts it). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require level_update mario interaction camera area object_list_processor.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FrameSplit FfWorld PoolData AnimData.
From SM64.Proofs.WMotRRequiresA Require AudioInv.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound FireActOne.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf FireInt FireAct.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Definition st2 (m : mem) : Prop := forall z b o, z = 120 \/ z = 128 -> Mem.load Mint32 m bm z = Some (Vptr b o) -> Genv.find_symbol G object_list_processor._gObjectPool = Some b.

Lemma dyn_ns : forall b x c, Ple (Genv.genv_next G) b -> Genv.find_symbol G x = Some c -> b <> c.
Proof. intros b x c P S ->. pose proof (Genv.genv_symb_range _ _ S) as R. unfold Ple, Plt in *. lia. Qed.
Lemma sy_ga : FireInt.sym_in level_update._gCurrentArea = true. Proof. vm_compute. reflexivity. Qed.
Lemma sy_rb : FireInt.sym_in mario._sTerrainSounds = true. Proof. vm_compute. reflexivity. Qed.

Section M.
Variables gb ab tb rb : block.
Hypothesis Sgb : Genv.find_symbol G mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol G mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol G interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol G mario._sTerrainSounds = Some rb.
Variable m : mem.
Hypothesis HM : MWF m.
Hypothesis FW : fworld lp bm m.
Hypothesis ST : st2 m.

Lemma root_s : forall z b o, In z SROOTS -> Mem.load Mint32 m bm z = Some (Vptr b o) -> SafeB b.
Proof using HM.
  intros z b' o I0 L. pose proof HM as (_ & _ & _ & _ & _ & _ & R6 & _). pose proof FireInt.sroots_fo as SF. rewrite forallb_forall in SF. specialize (SF _ I0). apply existsb_exists in SF as (fld & I1 & E).
  destruct (field_offset (prog_comp_env mario.prog) fld mario_state_members) as [[dl [ | ]] | ] eqn:F; try discriminate E. apply andb_prop in E as (E1 & E2). apply Z.eqb_eq in E1, E2.
  refine (R6 fld dl b' o _ F _). - unfold CensusV2.mem_id. apply existsb_exists. exists fld. split; [ exact I1 | apply Pos.eqb_refl ]. - cbn [Mem.loadv]. rewrite E2, E1. exact L.
Qed.

Theorem x_start : exists yx, Xok G SafeB rb yx /\ PR lp bm gb ab tb rb yx SafeB m.
Proof using All.
  pose proof FW as (_ & (_ & _ & _ & Hh & Hr & _) & _ & _ & Wf & _ & _ & LW). pose proof Wf as (_ & (d & F) & _).
  pose proof HM as (_ & _ & _ & _ & _ & R5 & _ & R7 & R8 & _ & _ & R11 & R12 & _).
  pose proof (ff_War _ _ _ _ F) as WA. pose proof WA as (ba & oa & Ea & _). rewrite Ea in WA. pose proof (ff_Sar _ _ _ _ F ba oa Ea) as Sar. pose proof (ff_Lar _ _ _ _ F) as La. rewrite Ea in La. change FFW_AREA with 144 in La.
  assert (ab = fw_ab d) as Eab by (pose proof (ff_S5 _ _ _ _ F); congruence).
  pose proof (ff_Lb _ _ _ _ F) as Lb. rewrite <- Eab in Lb. pose proof (ff_Dbt _ _ _ _ F) as Dbt.
  assert (Sa : SafeB ba) by (refine (root_s 144 ba oa _ La); cbn; auto 10).
  assert (Aid : forall g, Genv.find_symbol G g = Some ba -> g = area._gAreaData) by (intros g Sg; destruct Sar as [Sar | Sar]; [ destruct (dyn_ns _ _ _ Sar Sg eq_refl) | exact (Genv.genv_vars_inj G _ _ Sg Sar) ]).
  assert (Nar : ba <> rb) by (intros ->; discriminate (Aid _ Srb)).
  exists (XB (fw_bt d) (fw_ot d) ba oa).
  assert (X0 : Xok G SafeB rb (XB (fw_bt d) (fw_ot d) ba oa)).
  { split; [ split; [ exact (R12 ab 8 _ _ Sab Lb) | exact (dyn_ns _ _ _ Dbt Srb) ] | ]. split; [ exact (conj Sa Nar) | ]. split.
    { cbn [xt xo ya yo]. destruct (ffw_roff_bt bm d ba _ 4 (wblk_cell m _ ba oa SZ_AREA 36 4 WA ltac:(lia) ltac:(lia) ltac:(unfold SZ_AREA; lia))) as [N | N]; [ left; congruence | right; exact N ]. }
    split; [ exact (ff_Sot _ _ _ _ F) | split; [ intros c Sc; exact (dyn_ns _ _ _ Dbt Sc) | exact Aid ] ]. }
  split; [ exact X0 | ].
  assert (OB : forall x b, Genv.find_symbol G x = Some b -> SafeB b -> x <> mario._sTerrainSounds -> x <> area._gAreaData -> x <> camera._sMarioCamState -> Ob lp rb (XB (fw_bt d) (fw_ot d) ba oa) SafeB b).
  { intros x b Sx Sb N1 N2 N3. split; [ exact Sb | split; [ intros ->; exact (N1 (Genv.genv_vars_inj G _ _ Sx Srb)) | split; [ intros ->; exact (N2 (Aid _ Sx)) | intros c Sc ->; exact (N3 (Genv.genv_vars_inj G _ _ Sx Sc)) ] ] ]. }
  intros b z b' o L. split; [ intros -> E; rewrite E in L; exact (R5 gb b' o Sgb L) | ]. split.
  { intros -> I0 N. pose proof (root_s _ _ _ I0 L) as SB. pose proof (ff_Spool _ _ _ _ F) as Sp. unfold SROOTS in I0. cbn [In] in I0.
    destruct I0 as [E | [E | [E | [E | [E | [E | [E | [E | [ ]]]]]]]]]; rewrite <- E in L; try congruence.
    - exact (OB _ _ (ST 120 _ _ (or_introl eq_refl) L) SB ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    - change HELD_OFF with 124 in Hh. rewrite Hh in L. discriminate L.
    - exact (OB _ _ (ST 128 _ _ (or_intror eq_refl) L) SB ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    - change RIDDEN_OFF with 132 in Hr. rewrite Hr in L. discriminate L.
    - pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with 136 in Lo. rewrite Lo in L. injection L as <- _. exact (OB _ _ Sp SB ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    - pose proof (ff_LPC _ _ _ _ F) as Lo. change FFW_PCS with 148 in Lo. rewrite Lo in L. injection L as <- _. exact (OB _ _ (ff_SP _ _ _ _ F) SB ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
    - pose proof (ff_LBS _ _ _ _ F) as Lo. change FFW_BODY with 152 in Lo. rewrite Lo in L. injection L as <- _. exact (OB _ _ (ff_SBS _ _ _ _ F) SB ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). }
  split; [ intros SB; exact (R7 b z b' o SB L) | ].
  split; [ intros -> E; rewrite E in L; exact (R11 ab b' o Sab L) | ].
  split; [ intros -> E; rewrite E, Lb in L; injection L as <- <-; auto | ].
  split; [ intros -> E; rewrite E in L; exact (R8 tb _ Stb L b' o eq_refl) | ].
  split; [ intros -> E; rewrite E, La in L; injection L as <- <-; auto | ].
  intros [(-> & Ez) | (Sc & Ez)]; rewrite Ez in L.
  - cbn [ya yo] in L. destruct (FireInt.sym_ex lp H12 _ sy_ga) as (ga & Sga). pose proof (ff_Acur _ _ _ _ F ga Sga) as Cu. change PD_AREA with 144 in Cu. rewrite La in Cu. symmetry in Cu.
    destruct (cam_w_cb G m (lvl_w_cam G m LW) ga ba oa Sga Cu) as (cb & co & Lc & Dc & _). rewrite Lc in L. injection L as <- _. exact (dyn_ns _ _ _ Dc Srb).
  - pose proof (proj1 (proj2 (cam_w_pins G m (lvl_w_cam G m LW))) _ b (or_introl eq_refl) Sc b' o L) as Sp. intros ->. discriminate (Genv.genv_vars_inj G _ _ Sp Srb).
Qed.

Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis IN : inputs_ok bm m.
Hypothesis D0 : FirePf.dry bm m.
Theorem iv_start : exists yx, Xok G SafeB rb yx /\ FireActSound.Iv lp bm gb ab tb rb yx SafeB 6496 (KA bm rb) m.
Proof using All.
  destruct x_start as (yx & X & P). exists yx. split; [ exact X | ]. destruct D0 as (D8 & D20). pose proof (mwf_real_aud lp bm bc oc0 SafeB m HM) as Au. pose proof (mwf_real_aud_blk lp bm bc oc0 SafeB m) as Ab.
  pose proof HM as ((V1 & _ & V3 & V4 & V5 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R14 & _). pose proof FW as (_ & _ & _ & _ & (Gn & _) & _ & _ & LW).
  split; [ | split; [ exact P | split; [ | split; [ | exact Au ] ] ] ].
  - split; [ exact V1 | split; [ exact (V3 _ Sgb) | split; [ exact (proj2 (proj2 (proj2 (R14 _ Sab)))) | split; [ exact (V5 _ Stb) | split; [ exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Srb) Gn) | split; [ exact V4 | ] ] ] ] ] ].
    intros b Q. exact (proj2 (proj2 (proj2 (Ab b HM Q)))).
  - destruct D8 as (p & L & Z0). exists (Vint p). split; [ exact L | exists p; split; [ reflexivity | exact Z0 ] ].
  - split; [ exact D20 | split; [ exact (proj1 IN) | ] ]. intros z v L. exact (FirePf.snd_cell G m rb z v (lvl_w_tabs G m LW) Srb L).
Qed.
End M.
End S.
