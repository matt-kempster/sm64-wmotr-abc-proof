(* ======================================================================= *)
(* MarioCopyOw.v -- stage 3 of Mario's turn (docs/mario-turn-plan.md): the  *)
(* object world (ObjWorld.obj_w) through the raw word and the copy that     *)
(* follow execute_mario_action in bhv_mario_update.  Both write his object's*)
(* raw words only (CR), and the copy sets his oPosY to his state's y.       *)
(*   cr_ow     obj_w through any step inside CR                             *)
(*   raw_ow    the raw word (MarioTurn.RAW: one store at @244)              *)
(*   copy_ow   copy_mario_state_to_object                                   *)
(* His state's y is in the slot table's bounds: YS, from the height         *)
(* invariant (ys_phi).                                                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Events Clight ClightBigstep Memory Maps Globalenvs.
From Flocq Require Import Binary.
From SM64.Generated Require level_update object_list_processor behavior_script area surface_load behavior_data debug.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing SurfXf BhvVM ClearKeep PollKeep HoldSame SurfSo HoldFrame EmaPost EmaTurn.
From SM64.Proofs.WMotRRequiresA Require MarioRaw MarioCopy MarioTurn CopyHold SavePin SlotUpd NonTerTurn MarioFoot HeightInvariant.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioRest MarioSurf MarioOwn.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MR := MarioRaw.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 120.
Ltac ks := unfold MarioFoot.offist, MarioFoot.MF_IST, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_FLAGS, OW.O_OFLAGS, OW.O_INTSTAT, OW.O_COLLS, OW.OSZ,
  O_INTERACT_TYPE, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF in *; cbn [size_chunk] in *; lia.

(* ---- 1. his state's y ---- *)
Definition Yok (f : float32) : Prop := is_finite 24 128 f = true /\ Float32.cmp Cle f OW.MY_HI = true /\ Float32.cmp Cle OW.MY_LO f = true.
Definition YS (bm : block) (m : mem) : Prop := exists y, Mem.load Mfloat32 m bm 64 = Some (Vsingle y) /\ Yok y.

Local Transparent Float32.cmp Float32.compare.
Lemma real_cle : forall x y, is_finite 24 128 x = true -> is_finite 24 128 y = true -> (B2R 24 128 x <= B2R 24 128 y)%R -> Float32.cmp Cle x y = true.
Proof.
  intros x y Fx Fy H. unfold Float32.cmp, Float32.compare. rewrite Bcompare_correct by assumption.
  destruct (Raux.Rcompare_spec (B2R 24 128 x) (B2R 24 128 y)) as [L | L | L]; cbn; try reflexivity. exfalso. lra.
Qed.
Lemma ys_phi : forall bm R m, HeightInvariant.height_invariant bm R m -> YS bm m.
Proof.
  intros bm R m H. pose proof H as (_ & c & (_ & _ & _ & Hy & _) & Hc). exists (HeightInvariant.c_posy c). split; [ exact Hy | ].
  destruct Hc as ((F & _ & _ & Lo & _) & _). pose proof (HeightInvariant.height_invariant_y bm R m H _ Hy) as Hi.
  unfold HeightInvariant.PHI_YMAX, HeightInvariant.PHI_K, HeightInvariant.PHI_A in Hi.
  destruct OW.my_bounds_real as (Hh & Fh & Hl & Fl). split; [ exact F | split; apply real_cle; try assumption ].
  - rewrite Hh. lra.
  - rewrite Hl. exact Lo.
Qed.

(* ---- 2. a step that writes his raw words only ---- *)
Definition CR (pool : block) (k0 : Z) : SurfXf.reg := fun b z => b = pool /\ (160 <= z - k0 * OW.OSZ < 184 \/ 196 <= z - k0 * OW.OSZ < 248 \/ 276 <= z - k0 * OW.OSZ < 288).
Section CROW.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm pool la fl gol gmo : block) (k0 : Z) (rs : list (list Z)) (m m' : mem).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m).
Hypothesis R : SurfXf.fr (CR pool k0) m m'.
Hypothesis Vr : OW.rings m pool la = Some rs.
Hypothesis I0 : In k0 (nth 0 rs []).
Hypothesis Lm : Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0).
Hypothesis RUN : OW.runs G pool m k0 bhvM = true.
Hypothesis Sf : HoldSame.SF lp m m'.
Hypothesis So' : SurfSo.SO lp m'.
Hypothesis S1 : HoldFrame.S1 lp pool la m.
Hypothesis Ow : OW.obj_w G bm m.
(* his y after *)
Hypothesis Y' : exists y, Mem.load Mfloat32 m' pool (k0 * OW.OSZ + 164) = Some (Vsingle y) /\ Yok y.

Lemma cg : forall id b ch z, id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros id b ch z N S. apply (SurfXf.fr_load _ _ _ _ _ _ R (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0)).
  intros i _ (E & _). subst b. exact (N (Genv.genv_vars_inj G _ _ S Hp)).
Qed.
Lemma cs : forall k d ch, 0 <= k < OW.NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> k <> k0 \/ d + size_chunk ch <= 160 \/ 288 <= d ->
  Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof.
  intros k d ch Rk D0 D1 D. apply (SurfXf.fr_load _ _ _ _ _ _ R (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)).
  intros i Hi (_ & X). change OW.OSZ with 608 in *. lia.
Qed.
Lemma cbmz : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z.
Proof. intros ch z. exact (cg level_update._gMarioStates bm ch z ltac:(discriminate) Hbm). Qed.
Lemma crun : forall id, OW.runs G pool m' k0 id = OW.runs G pool m k0 id.
Proof. intros id. unfold OW.runs, OW.ld32. rewrite !OW.CM.load_eq, cs; [ reflexivity | exact Rk0 | ks | ks | right; right; ks ]. Qed.
Lemma cvm : OW.vm_ok G pool m k0 -> OW.vm_ok G pool m' k0.
Proof.
  intros H. apply OW.vm_ok_at in H as (st & I & ((b & Hs & L1) & L2 & F)). apply OW.vm_ok_at. exists st. split; [ exact I | ].
  pose proof (PollKeep.vm_depth st I) as Dp.
  split; [ exists b; rewrite cs; [ exact (conj Hs L1) | exact Rk0 | ks | ks | right; right; ks ] | split; [ rewrite cs; [ exact L2 | exact Rk0 | ks | ks | right; right; ks ] | ] ].
  intros n f Hn. pose proof (F n f Hn) as Fn. assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *. rewrite cs; [ exact Fn | exact Rk0 | ks | ks | right; right; ks ].
Qed.
Lemma cmact : OW.mact_ok G pool gmo m -> OW.mact_ok G pool gmo m'.
Proof.
  intros M k Rk L. rewrite (cg OLP._gMarioObject gmo Mint32 0 ltac:(discriminate) Hmo) in L.
  destruct (M k Rk L) as ((f & L1 & E1) & (b & S & (o & L2) & D)).
  split; [ exists f; split; [ rewrite cs; [ exact L1 | exact Rk | ks | ks | right; left; ks ] | exact E1 ] | ].
  exists b. split; [ exact S | split; [ exists o; rewrite cs; [ exact L2 | exact Rk | ks | ks | right; right; ks ] | ] ].
  intros d n Ld Hn. rewrite cs in Ld; [ | exact Rk | ks | ks | right; right; ks ].
  destruct (D d n Ld Hn) as [(o1 & L3) | (c & L3)]; [ left; exists o1 | right; exists c ];
    (rewrite <- Z.add_assoc in L3 |- *; rewrite cs; [ exact L3 | exact Rk | ks | ks | right; right; ks ]).
Qed.
Lemma cflg : OW.flg_at G pool m k0 -> OW.flg_at G pool m' k0.
Proof.
  intros H s I Rn. rewrite crun in Rn. destruct (H s I Rn) as (f & L & E). exists f. split; [ | exact E ].
  rewrite cs; [ exact L | exact Rk0 | ks | ks | right; left; ks ].
Qed.
Lemma cmsurf : OW.msurf_ok G bm m -> OW.msurf_ok G bm m'.
Proof.
  intros H z v I L. rewrite cbmz in L. destruct (H z v I L) as [E | (b & o & E & X)]; [ left; exact E | right ].
  exists b, o. split; [ exact E | ]. intros P so (b1 & S & L1). apply (X P so). exists b1. split; [ exact S | ].
  rewrite <- (cg _ b1 Mint32 0 ltac:(discriminate) S). exact L1.
Qed.
Lemma cmy : OW.pin_at G pool m k0 -> forall o, OW.my_chk o (OW.rd_cells m' pool (k0 * OW.OSZ) OW.my_cells) = true.
Proof.
  intros (_ & _ & _ & _ & T) o. pose proof RUN as Rn. unfold OW.runs, OW.sym_is in Rn.
  destruct (OW.ld32 m pool (k0 * OW.OSZ + OW.O_CMD)) as [[ | | | | | b1 o1]|] eqn:Lc; try discriminate Rn.
  destruct (Genv.find_symbol G bhvM) as [b|] eqn:S; [ | discriminate Rn ]. apply Pos.eqb_eq in Rn. subst b1.
  pose proof (OW.tab_at_row G pool m k0 {| OW.tr_s := OW.MARIOS; OW.tr_cells := OW.my_cells; OW.tr_chk := OW.my_chk |} b o1 T ltac:(do 3 right; left; reflexivity) S Lc) as X.
  cbn [OW.tr_chk OW.tr_cells] in X. unfold OW.rd_cells, OW.my_cells in *. cbn [map fst snd] in *. rewrite !OW.CM.load_eq in *.
  destruct Y' as (y & Ly & Y1 & Y2 & Y3). change O_POSY with 164 in *. rewrite Ly.
  rewrite (cs k0 HITBOX_DOWN_OFF Mfloat32), (cs k0 HITBOX_H_OFF Mfloat32) by (first [ exact Rk0 | right; right; ks | ks ]).
  destruct (Mem.load Mfloat32 m pool (k0 * OW.OSZ + 164)) as [[ | | | | f | ]|]; try discriminate X.
  unfold OW.my_chk in *. rewrite !andb_true_iff in X |- *. destruct X as ((_ & X1) & X2). exact (conj (conj (conj (conj Y1 Y2) Y3) X1) X2).
Qed.

Theorem cr_ow : OW.obj_w G bm m'.
Proof.
  destruct Ow as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & W).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. rewrite Hf in E3. injection E3 as <-. rewrite Hgl in E4. injection E4 as <-. rewrite Hmo in E5. injection E5 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as V1. rewrite Vr in V1. injection V1 as <-.
  exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs. do 7 (split; [ assumption | ]).
  assert (Ic : In k0 (concat rs)) by exact (ObjRing.nth_in_concat _ _ _ I0).
  assert (Npl : pool <> la) by (intros X; subst la; pose proof (Genv.genv_vars_inj G _ _ Hl Hp) as Y; discriminate Y).
  assert (RUN' : OW.runs G pool m' k0 bhvM = true) by (rewrite crun; exact RUN).
  assert (N9 : forall rs1 k, OW.rings m pool la = Some rs1 -> In k (nth 9 rs1 []) -> k <> k0).
  { intros rs1 k V1 I ->. rewrite Vr in V1. injection V1 as <-.
    exact (EmaTurn.ring0_ne rs fs k0 (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ W)) I0 (in_or_app _ _ _ (or_intror I))). }
  assert (Ko : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> 0 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 308 \/ 312 <= d ->
    Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d)) by (intros k d ch Rk N D0 D1 _; apply cs; auto).
  assert (Kw : forall id b ch z, In id PollKeep.ow_ids -> id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z)
    by (intros id b ch z _ N S; exact (cg id b ch z N S)).
  assert (A : MarioRest.own_kept G pool la fl gol gmo sdp bm k0 m' rs fs).
  { apply (MarioOwn.own_mf lp bm pool la fl gol gmo sdp gdi k0 m m' rs fs Hp Hl Hf Hgl Hmo E6 Rk0); try assumption.
    - intros id b ch z E S. refine (cg id b ch z _ S). intros ->. vm_compute in E. discriminate E.
    - intros k d ch Rk N (D0 & D1 & _). apply cs; auto.
    - intros d ch I. unfold EmaPost.hc in I. cbn [In] in I. repeat (destruct I as [I | I]; [ injection I as <- <-; apply cs; [ exact Rk0 | ks | ks | right; ks ] | ]). destruct I.
    - apply cbmz.
    - apply cs; [ exact Rk0 | ks | ks | right; left; ks ].
    - intros i Ri. rewrite <- Z.add_assoc. apply cs; [ exact Rk0 | ks | ks | right; left; ks ].
    - apply cs; [ exact Rk0 | ks | ks | right; right; ks ].
    - apply cs; [ exact Rk0 | ks | ks | right; right; ks ]. }
  destruct (MarioSurf.surf_rest lp pool la k0 m m' Sf So' (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ W) (proj2 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ W)) S1 N9) as (SOH & CSH).
  { intros id b ch z I S. refine (cg id b ch z _ S). cbn [In] in I. repeat (destruct I as [<- | I]; [ discriminate | ]). destruct I. }
  { exact Ko. }
  apply (MarioRest.rest_ow G pool la fl gol gmo sdp gdi bm k0 m m' rs fs W A Hmo Npl Rk0 Ic Lm RUN RUN' Kw Ko).
  - apply cs; [ exact Rk0 | ks | ks | right; left; ks ].
  - apply cs; [ exact Rk0 | ks | ks | right; left; ks ].
  - apply cs; [ exact Rk0 | ks | ks | right; right; ks ].
  - apply cs; [ exact Rk0 | ks | ks | right; right; ks ].
  - apply cs; [ exact Rk0 | ks | ks | right; right; ks ].
  - intros i Ri. rewrite <- Z.add_assoc. apply cs; [ exact Rk0 | ks | ks | right; left; ks ].
  - intros k Rk N. left. apply cs; [ exact Rk | ks | ks | left; exact N ].
  - intros z _. left. apply cbmz.
  - intros a La Ia. left. rewrite cbmz in La. split; [ exists a; exact (conj La Ia) | apply cbmz ].
  - intros k I _. left. apply cs; [ exact (MarioRest.rk G pool la fl gol gmo sdp gdi bm m rs fs W Npl k I) | ks | ks | right; right; ks ].
  - exact (cvm (OW.ow_vm _ _ _ _ _ _ _ _ _ _ _ _ W k0 Ic)).
  - exact (cmact (OW.ow_mact _ _ _ _ _ _ _ _ _ _ _ _ W)).
  - exact (cmy (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 Ic)).
  - exact (cflg (OW.ow_flg _ _ _ _ _ _ _ _ _ _ _ _ W k0 Ic)).
  - exact SOH.
  - exact CSH.
  - exact (cmsurf (OW.ow_msurf _ _ _ _ _ _ _ _ _ _ _ _ W)).
Qed.
End CROW.

(* ---- 3. the raw word and the copy ---- *)
Section COPY.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables pool la fl bpg gol gmo bco bcc PB bnp : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable k0 : Z.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation GS0 := (MR.GS0 lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Variables (rs : list (list Z)) (m m' : mem).
Hypothesis Q : GS0 rs m.
Hypothesis Ow : OW.obj_w G bm m.
Hypothesis Ys : YS bm m.

Lemma step_ow : SurfXf.fr (CR pool k0) m m' -> (exists y, Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y) /\ Yok y) -> OW.obj_w G bm m'.
Proof.
  intros R Y'. assert (Ro : SurfXf.fr (MR.OS pool k0) m m') by (refine (SurfXf.fr_impl _ _ _ _ _ R); intros b z _ (E & D); split; [ exact E | lia ]).
  assert (Sf : HoldSame.SF lp m m') by (eapply MR.os_sf; eassumption). assert (So' : SurfSo.SO lp m') by (eapply MR.os_so; eassumption).
  pose proof Q as [Qh Qk Qi Qm Qx Qw Qg Qo Qn Qp Qb Qc Qs]. pose proof Qh as ((_ & _ & Qs1) & _).
  exact (cr_ow lp bm pool la fl gol gmo k0 rs m m' Hbm Hp Hl Hf Hgl Hmo Rk0 (proj1 Qw) R (NonTerTurn.kb_r _ _ _ _ _ _ Qk) Qi Qm Qx Sf So' Qs1 Ow Y').
Qed.

Theorem raw_ow : forall le t le' out, exec_stmt function_entry2 G empty_env le m MarioTurn.RAW t le' m' out -> OW.obj_w G bm m' /\ YS bm m'.
Proof.
  intros le t le' out X. assert (R : SurfXf.fr (MR.RW pool k0) m m') by (eapply MR.raw_fr; eassumption).
  pose proof Q as [Qh Qk Qi Qm Qx Qw Qg Qo Qn Qp Qb Qc Qs]. pose proof (proj1 Qw) as N0.
  split.
  - apply step_ow; [ refine (SurfXf.fr_impl _ _ _ _ _ R); intros b z _ (E & D); split; [ exact E | lia ] | ].
    destruct Ow as (p1 & l1 & fl1 & gol1 & gmo1 & sdp & gdi & rs1 & fs & E1 & E2 & _ & _ & _ & _ & _ & W). rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ W) as V1. rewrite (NonTerTurn.kb_r _ _ _ _ _ _ Qk) in V1. injection V1 as <-.
    destruct (OW.ow_pin _ _ _ _ _ _ _ _ _ _ _ _ W k0 (ObjRing.nth_in_concat _ _ _ Qi)) as (_ & _ & _ & _ & T).
    destruct (proj1 (MarioRest.runs_true G pool m k0 bhvM) Qx) as (b & o & Sb & Lc). destruct (OW.mario_y_at G pool m k0 b o T Sb Lc) as (f & Lf & Yf).
    exists f. split; [ | exact Yf ]. rewrite <- Lf. change O_POSY with 164.
    apply (SurfXf.fr_load _ _ _ _ _ _ R (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)). intros i Hi (_ & D). cbn [size_chunk] in Hi. lia.
  - destruct Ys as (y & Ly & Yy). exists y. split; [ | exact Yy ]. rewrite <- Ly.
    apply (SurfXf.fr_load _ _ _ _ _ _ R (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) N0)). intros i _ (E & _). subst bm. pose proof (Genv.genv_vars_inj G _ _ Hbm Hp) as D. discriminate D.
Qed.

Hypothesis E : MR.EV lp m.
Theorem copy_ow : forall t vr, eval_funcall function_entry2 G m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr -> OW.obj_w G bm m'.
Proof.
  intros t vr X. pose proof Q as [Qh Qk Qi Qm Qx Qw Qg Qo Qn Qp Qb Qc Qs]. pose proof Qh as ((_ & V0 & _) & _). destruct V0 as (v & V & _).
  destruct (MarioCopy.st_xz lp pool la Hp Hl m v V) as (b & Sb & Lx & Lz). change OLP._gMarioStates with level_update._gMarioStates in Sb. rewrite Hbm in Sb. injection Sb as <-.
  assert (Ne : forall i j a c, Pos.eqb i j = false -> Genv.find_symbol G i = Some a -> Genv.find_symbol G j = Some c -> a <> c).
  { intros i j a c Nij A B Ec. subst c. rewrite (Genv.genv_vars_inj G _ _ A B), Pos.eqb_refl in Nij. discriminate Nij. }
  assert (NN : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ refine (Ne _ _ _ _ _ Hbm Hco); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hmo); reflexivity | split; [ refine (Ne _ _ _ _ _ Hbm Hp); reflexivity |
      split; [ refine (Ne _ _ _ _ _ Hco Hp); reflexivity | refine (Ne _ _ _ _ _ Hmo Hp); reflexivity ] ] ] ]. }
  pose proof (SlotUpd.bw_o _ _ _ _ _ Qb) as Cur.
  destruct (CopyHold.copy_run G (ClearKeep.cenv_G lp H12) Hcm bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m t m' vr _ _ Cur Qm Lx Lz X) as (F & _).
  destruct Ys as (y & Ly & Yy). apply step_ow.
  - refine (SurfXf.fr_impl _ _ _ _ _ F). intros b1 z _ (E1 & D). split; [ exact E1 | lia ].
  - exists y. split; [ | exact Yy ]. eapply (CopyHold.copy_run_y G (ClearKeep.cenv_G lp H12) Hcm bm bco gmo pool oo Hbm Hco Hmo ltac:(unfold OW.NSLOT, OW.OSZ in *; lia) NN m t m' vr); eassumption.
Qed.
End COPY.
