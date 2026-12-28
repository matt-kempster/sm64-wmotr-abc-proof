(* ======================================================================= *)
(* MovSplit: GOAL 2's moving-dispatcher row, split per action case.        *)
(*                                                                         *)
(* The AutoSplit analogue for mario_execute_moving_action.  Until          *)
(* 2026-12-24 its whole row was one entry of NaSplit.na_open.  This file   *)
(* PROVES that row (mov_seg) from:                                         *)
(*   - the prologue call check_common_moving_cancels (mov_cancel_row; its  *)
(*     INPUT_STOMPED branch is ruled out by fresh, FfWorld.inputs_ok);     *)
(*   - mario_update_quicksand, PROVED here (qs_run): under R_noA and on a  *)
(*     WMotR floor its two stores are quicksandDepth = 1.1f, then 0.0f,    *)
(*     and it returns 0;                                                   *)
(*   - one row per case whose label is a no-A action (mov_case_list,       *)
(*     computed from the generated switch: 18 cases), each handler called  *)
(*     with the action cell EQUAL to its label and the floor fresh;        *)
(*   - the epilogue's particleFlags stores, PROVED here (epi_run) to keep  *)
(*     mem_ok, the frame world, Phi's cells and fresh.                     *)
(* The other cases (hold / jump / quicksand landings, long jump, ...) are  *)
(* dead: the frame world keeps the action in R_noA.  MovLeaves gives       *)
(* mem_ok across each call.                                                *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_step mario_actions_moving level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking.
From SM64.Proofs Require Import CensusV2 EngineV2Consumer RestSurface AirborneSurface
  DispatchKit MovingSurface.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld
  NoAActions FrameCalls FrameSplit.
From SM64.Proofs Require Import MarioModel.LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FloorExec FfWorld AirSplit AutoSplit ProRows.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA Require Import (coercions) MarioFoot.
Import ListNotations.

Module MOV := mario_actions_moving.
Module STP := mario_step.

Definition f_mov : Clight.function := MOV.f_mario_execute_moving_action.

Definition mov_case_list : list (Z * ident) :=
  match aut_cases moving_cases with Some l => l | None => [] end.
Lemma mov_cases_eq : aut_cases moving_cases = Some mov_case_list.
Proof. vm_compute. reflexivity. Qed.

(* the eighteen live cases, computed *)
Lemma mov_case_list_eq : mov_case_list =
  [(67109952, MOV._act_walking); (1091, MOV._act_turning_around);
   (1092, MOV._act_finish_turning_around); (67109957, MOV._act_braking);
   (67142728, MOV._act_crawling); (67109962, MOV._act_decelerating);
   (8651858, MOV._act_butt_slide); (9176147, MOV._act_stomach_slide);
   (8914006, MOV._act_dive_slide); (8389719, MOV._act_move_punching);
   (75531353, MOV._act_crouch_slide); (8389722, MOV._act_slide_kick_slide);
   (132192, MOV._act_hard_backward_ground_kb); (132193, MOV._act_hard_forward_ground_kb);
   (132194, MOV._act_backward_ground_kb); (132195, MOV._act_forward_ground_kb);
   (132198, MOV._act_ground_bonk); (67110001, MOV._act_freefall_land)].
Proof. vm_compute. reflexivity. Qed.

(* no case's call result temp is m *)
Definition tmp_ok (s : statement) : bool :=
  match s with
  | Ssequence (Ssequence (Scall (Some t) _ _) _) _ => negb (Pos.eqb t MOV._m)
  | _ => true
  end.
Fixpoint ls_tmp_ok (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ s rest => tmp_ok s && ls_tmp_ok rest end.
Lemma ls_tmp_mov : ls_tmp_ok moving_cases = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ls_tmp_sel : forall ls n k s rest, ls_tmp_ok ls = true ->
  select_switch_case n ls = Some (LScons k s rest) -> tmp_ok s = true.
Proof.
  induction ls as [| [k0|] s0 r0 IH]; intros n k s rest H Hs; cbn [ls_tmp_ok select_switch_case] in H, Hs.
  - discriminate Hs.
  - apply andb_true_iff in H as [A B]. destruct (zeq k0 n); [injection Hs as <- <- <-; exact A | exact (IH _ _ _ _ B Hs)].
  - apply andb_true_iff in H as [A B]. exact (IH _ _ _ _ B Hs).
Qed.

Lemma mov_case_callees : forallb (fun kf => mem_id (snd kf) moving_callee_ids) mov_case_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mov_case_mem : forall n f, In (n, f) mov_case_list -> mem_id f moving_callee_ids = true.
Proof.
  intros n f H. pose proof mov_case_callees as R. rewrite forallb_forall in R. exact (R (n, f) H).
Qed.
Lemma ccmc_mem : mem_id MOV._check_common_moving_cancels moving_callee_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the dispatcher's body, with the switch and the epilogue left folded *)
Lemma mov_body :
  fn_body f_mov =
  Ssequence
    (Ssequence
       (Scall (Some MOV._t'1) (Evar MOV._check_common_moving_cancels (Tfunction [tyMSp] tint cc_default))
          [Etempvar MOV._m tyMSp])
       (Sifthenelse (Etempvar MOV._t'1 tint) (Sreturn (Some (Econst_int (Int.repr 1) tint))) Sskip))
    (Ssequence
       (Ssequence
          (Scall (Some MOV._t'2)
             (Evar MOV._mario_update_quicksand (Tfunction (tyMSp :: tfloat :: nil) tuint cc_default))
             (Etempvar MOV._m tyMSp :: Econst_single (Float32.of_bits (Int.repr 1048576000)) tfloat :: nil))
          (Sifthenelse (Etempvar MOV._t'2 tuint) (Sreturn (Some (Econst_int (Int.repr 1) tint))) Sskip))
       (Ssequence
          (Ssequence
             (Sset MOV._t'45 (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr))
                                MOV._action tuint))
             (Sswitch (Etempvar MOV._t'45 tuint) moving_cases))
          (Ssequence moving_epi (Sreturn (Some (Etempvar MOV._cancel tint)))))).
Proof. vm_compute. reflexivity. Qed.

(* the epilogue: `if (!cancel && (m->input & INPUT_IN_WATER)) {
   m->particleFlags |= 1 << 10; m->particleFlags &= ~1; }` *)
Notation pf_lv := (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) MOV._particleFlags tuint).
Lemma epi_shape : exists c0 a1 x y e1 e2,
  moving_epi =
  Ssequence
    (Sifthenelse c0 (Ssequence (Sset MOV._t'44 x) (Sset MOV._t'41 y)) (Sset MOV._t'41 a1))
    (Sifthenelse (Etempvar MOV._t'41 tint)
       (Ssequence
          (Ssequence (Sset MOV._t'43 pf_lv) (Sassign pf_lv (Ebinop Oor (Etempvar MOV._t'43 tuint) e1 tuint)))
          (Ssequence (Sset MOV._t'42 pf_lv) (Sassign pf_lv (Ebinop Oand (Etempvar MOV._t'42 tuint) e2 tuint))))
       Sskip)
  /\ typeof e1 = tint /\ typeof e2 = tint.
Proof. do 6 eexists. split; [vm_compute; reflexivity | split; reflexivity]. Qed.

Lemma pf_fo : mario_fo mario._MarioState MOV._particleFlags = Some (8, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma pf_window : store_window_ok 8 (size_chunk Mint32) = true.
Proof. vm_compute. reflexivity. Qed.

(* mario_update_quicksand's body *)
Notation qs_lv := (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) AUT._quicksandDepth tfloat).
Definition qs_ls : labeled_statements :=
  match fn_body STP.f_mario_update_quicksand with
  | Ssequence (Ssequence _ (Sifthenelse _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Sswitch _ ls)))))) _ => ls
  | _ => LSnil
  end.
Notation f11 := (Float32.of_bits (Int.repr 1066192077)).
Definition qs_mid : statement :=
  Ssequence
    (Ssequence (Sset STP._t'14 qs_lv)
       (Sifthenelse (Ebinop Olt (Etempvar STP._t'14 tfloat) (Econst_single f11 tfloat) tint)
          (Sassign qs_lv (Econst_single f11 tfloat)) Sskip))
    (Ssequence
       (Sset STP._t'8 (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr))
                         mario._floor (tptr (Tstruct mario._Surface noattr))))
       (Ssequence
          (Sset STP._t'9 (Efield (Ederef (Etempvar STP._t'8 (tptr (Tstruct mario._Surface noattr)))
                                    (Tstruct mario._Surface noattr)) mario._type tshort))
          (Sswitch (Etempvar STP._t'9 tshort) qs_ls))).
Lemma qs_body : fn_body STP.f_mario_update_quicksand =
  Ssequence
    (Ssequence
       (Sset STP._t'7 (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint))
       (Sifthenelse (Ebinop Oand (Etempvar STP._t'7 tuint)
                       (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint) tuint)
          (Sassign qs_lv (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)) qs_mid))
    (Sreturn (Some (Econst_int (Int.repr 0) tint))).
Proof. vm_compute. reflexivity. Qed.

(* WMotR's floor types all take the switch's default: no quicksand *)
Lemma qs_sel : forall x, In x wmotr_surface_types ->
  select_switch (Int.unsigned (Int.repr x)) qs_ls = LScons None (Ssequence qsd_stmt Sbreak) LSnil.
Proof.
  intros x H. rewrite wmotr_surface_types_value in H.
  destruct H as [<- | [<- | [<- | [<- | [<- | []]]]]]; vm_compute; reflexivity.
Qed.

(* no R_noA action is a shell-riding one (ACT_FLAG_RIDING_SHELL, bit 16) *)
Lemma R_noA_no_shell_b : forallb (fun a => Int.eq (Int.and (Int.repr a) (Int.repr 65536)) Int.zero) R_noA_list = true.
Proof. vm_compute. reflexivity. Qed.
Lemma R_noA_no_shell : forall a, R_noA a -> Int.eq (Int.and a (Int.repr 65536)) Int.zero = true.
Proof.
  intros a H. pose proof (proj1 (forallb_forall _ _) R_noA_no_shell_b _ H) as X. cbv beta in X.
  rewrite Int.repr_unsigned in X. exact X.
Qed.
Lemma sb_and_shl16 : forall (ce : composite_env) a m v,
  sem_binary_operation ce Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 16)) tint m = Some v ->
  sem_binary_operation ce Oand (Vint a) tuint v tint m = Some (Vint (Int.and a (Int.repr 65536))).
Proof. intros ce a m v H. injection H as <-. reflexivity. Qed.
Lemma f11_lt : Float32.cmp Clt Float32.zero f11 = true.
Proof. vm_compute. reflexivity. Qed.

Ltac cside := let E1 := fresh in
  match goal with Hd : ?d = 8 \/ ?d = 192 |- _ => clear - Hd; destruct Hd as [-> | ->] end;
  unfold QSD_OFF, OFS_ACTION, OFS_ASTATE, OFS_ATIMER, OFS_POSY, OFS_VELY, OFS_FLOORH,
  OFS_MARIOOBJ, FFW_OBJ, FFW_ANIM, FFW_FLOOR, FFW_AREA, FFW_CTL, FFW_WALL, FFW_CEIL, FFW_PCS, FFW_BODY, WALL_OFF,
  CEIL_OFF, FLOOR_OFF, HELD_OFF, RIDDEN_OFF, MARIOOBJ_OFF, USED_OFF, WL_OFF;
  try change (size_chunk Mptr) with 4;
  simpl; lia.

(* ProRows.fc_entry with the return value *)
Lemma fc_entry_r : forall ge m f vargs t m' vres,
  fn_vars f = nil ->
  eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
  exists le le' t' out, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le
    /\ exec_stmt function_entry2 ge empty_env le m (fn_body f) t' le' m' out
    /\ exists mr, outcome_result_value out (fn_return f) vres mr.
Proof.
  intros ge m f vargs t m' vres Hv H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hv in Ha; inv Ha end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
    change (blocks_of_env ge empty_env) with (@nil (block * Z * Z)) in Hf;
    cbn [Mem.free_list] in Hf; injection Hf as <- end.
  do 4 eexists. split; [eassumption |]. split; [eassumption |]. eexists. eassumption.
Qed.

Lemma vs_np : forall f b o, Vsingle f <> Vptr b o. Proof. intros f b o E. discriminate E. Qed.
Lemma vi_np : forall i b o, Vint i <> Vptr b o. Proof. intros i b o E. discriminate E. Qed.

Section MovSplitS.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable bm : block.
  Variable MWF : mem -> Prop.

  Notation ge := (lp_ge lp).
  Notation mem_ok := (mem_ok_lp bm MWF).
  Notation FSc := (FS lp bm MWF).

  Let LO_mario := linked12_LO_mario lp H12.
  Let LO_mov := linked12_LO_mov lp H12.

  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.
  Hypothesis Hwin : forall mm mm' ch (delta : Z) vv,
      MWF mm -> store_window_ok delta (size_chunk ch) = true ->
      Mem.store ch mm bm delta vv = Some mm' -> MWF mm'.
  (* GOAL 1: every moving handler keeps mem_ok (MovLeaves.mov_leaves_linked12) *)
  Hypothesis Hleaves : forall fid f, mem_id fid moving_callee_ids = true ->
      (prog_defmap mario_actions_moving.prog) ! fid = Some (Gfun (Internal f)) ->
      body_pres lp (NoA_real bm) MWF bm f.

  Let ffw_apart := AutoSplit.ffw_apart lp bm.

  (* ---- a change of ONE dead word of Mario's state: particleFlags (8) or
     quicksandDepth (192, left as it was or zero): AutoSplit's QSD lemmas
     over the load facts, so that a pair of stores is one step ---- *)
  Section CELL.
    Variables (m m' : mem) (dc : Z).
    Hypothesis Hdc : dc = 8 \/ dc = 192.
    Hypothesis HLD : forall ch b z, b <> bm \/ z + size_chunk ch <= dc \/ dc + 4 <= z ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Hypothesis HNB : Mem.nextblock m' = Mem.nextblock m.
    Hypothesis HPM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p.
    Hypothesis HCL : forall gp, closed_by gp m -> gp bm = Some (bm, 0) -> closed_by gp m'.
    Hypothesis HQ : Mem.load Mfloat32 m' bm QSD_OFF = Mem.load Mfloat32 m bm QSD_OFF
                    \/ Mem.load Mfloat32 m' bm QSD_OFF = Some (Vsingle Float32.zero).

    Lemma LQ : forall ch b z, b <> bm \/ z + size_chunk ch <= dc \/ dc + 4 <= z ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof. exact HLD. Qed.

    Lemma LQb : forall ch b z, b <> bm -> Mem.load ch m' b z = Mem.load ch m b z.
    Proof. intros ch b z H. apply LQ. left. exact H. Qed.

    Lemma LQm : forall ch z, z + size_chunk ch <= dc \/ dc + 4 <= z ->
      Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof. intros ch z H. apply LQ. right. exact H. Qed.

    Ltac lqm := rewrite LQm by cside.
    Ltac lqm_in H := rewrite LQm in H by cside.

    Lemma cl_action_sat : forall Q, action_sat Q m bm -> action_sat Q m' bm.
    Proof. intros Q H v Hl. apply H. lqm_in Hl. exact Hl. Qed.

    Lemma cl_cells : forall c, ffw ge bm m -> read_cells bm m c -> read_cells bm m' c.
    Proof.
      intros c Hf (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
      destruct (ffw_apart m Hf) as (Ao & _).
      split; [lqm; exact H1 |]. split; [lqm; exact H2 |]. split; [lqm; exact H3 |].
      split; [lqm; exact H4 |]. split; [lqm; exact H5 |]. split; [lqm; exact H6 |].
      exists bo, oo. split; [lqm; exact H7 |].
      rewrite LQb; [exact H8 | exact (Ao bo oo H7)].
    Qed.

    Lemma cl_fresh_fl : fresh_fl bm m -> fresh_fl bm m'.
    Proof.
      intros H y fh Ly Lf. lqm_in Ly. lqm_in Lf.
      destruct (H y fh Ly Lf) as (A & [B | B]); (split; [exact A |]); [left; lqm; exact B | right; exact B].
    Qed.

    Lemma cl_inputs : inputs_ok bm m -> inputs_ok bm m'.
    Proof. apply inputs_ok_keep; lqm; reflexivity. Qed.

    Lemma cl_nn : floor_nn bm m -> floor_nn bm m'.
    Proof. apply floor_nn_keep; lqm; reflexivity. Qed.

    Lemma cl_fresh : fresh bm m -> fresh bm m'.
    Proof. intros (F & I & N). exact (conj (cl_fresh_fl F) (conj (cl_inputs I) (cl_nn N))). Qed.

    Lemma cl_nb : Mem.nextblock m' = Mem.nextblock m.
    Proof. exact HNB. Qed.

    Lemma cl_ffw : ffw ge bm m -> ffw ge bm m'.
    Proof.
      intros (Hgn & (d & F) & FD).
      assert (Gbm : fw_gp d bm = Some (bm, 0)).
      { destruct (fw_gp d bm) as [[b' dl]|] eqn:G0; [| exact (False_ind _ (ff_HM _ _ _ _ F G0))].
        destruct (closed_flat _ _ _ _ _ (ff_HC _ _ _ _ F) G0) as (-> & ->). reflexivity. }
      apply (ffw_keep_off ge bm m m' d (fw_gp d) Hgn F FD).
      - rewrite cl_nb. apply Ple_refl.
      - intros b ofs k p _ Hp. exact (HPM b ofs k p Hp).
      - intros ch b z _ Nr. apply LQb. exact (ffw_roff_bm bm d _ _ _ Nr).
      - exact (fun b h => h).
      - exact (HCL _ (ff_HC _ _ _ _ F) Gbm).
      - intros ch b z Hr. ffw_read_s_split Hr;
          first [ solve [lqm; reflexivity] | solve [apply LQ; right; left; cside]
                | solve [apply LQb; exact (ff_D1 _ _ _ _ F)]
                | solve [apply LQb; exact (AnimKeep.symne_ids ge _ _ _ _ (ff_S5 _ _ _ _ F) Hbm eq_refl)] ].
    Qed.

    Lemma cl_coll : forall v, (forall b o, v = Vptr b o -> b <> bm) -> coll_obj_ok m v -> coll_obj_ok m' v.
    Proof.
      intros v Hb (b & o & t & -> & Lt & Hin & Hp & Hc).
      pose proof (Hb b o eq_refl) as Nb.
      exists b, o, t. split; [reflexivity |]. split; [rewrite LQb by exact Nb; exact Lt |].
      split; [exact Hin |]. split.
      - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
        exists base, top. split; [exact Hi |]. rewrite !LQb by exact Nb. tauto.
      - intros Ht. destruct (Hc Ht) as (y & Hi & P1).
        exists y. split; [exact Hi |]. rewrite LQb by exact Nb. exact P1.
    Qed.

    Lemma cl_world : ffw ge bm m -> wmotr_world bm m -> wmotr_world bm m'.
    Proof.
      intros Hf (Hw & Hc & Hfl & Hh & Hr & Hq & Ho).
      pose proof Hf as (_ & EX & _).
      ffw_unpack EX.
      destruct (ffw_apart m Hf) as (Ao & As & _).
      split; [| split; [| split; [| split; [| split; [| split]]]]].
      - exact I.
      - exact I.
      - intros v Hl. lqm_in Hl. destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
        exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
        rewrite LQb; [exact Lt | exact (As b o Hl)].
      - lqm. exact Hh.
      - lqm. exact Hr.
      - destruct HQ as [-> | ->]; [exact Hq | reflexivity].
      - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
        pose proof (Ao mb mo Hl) as Nb.
        exists mb, mo, s, n. split; [lqm; exact Hl |].
        split; [rewrite LQb by exact Nb; exact Ls |]. split; [exact Hs |].
        split; [rewrite LQb by exact Nb; exact Ln |]. split; [exact Hn |].
        intros i v Hi Hl2. rewrite LQb in Hl2 by exact Nb.
        apply cl_coll; [| exact (Hall i v Hi Hl2)].
        intros cb co ->. change MARIOOBJ_OFF with FFW_OBJ in Hl. rewrite Lo in Hl.
        injection Hl as <- <-.
        rewrite (Co i cb co ltac:(lia) Hl2). exact D1.
    Qed.


    Lemma cl_mobj : ffw ge bm m -> mobj_apart bm m -> mobj_apart bm m'.
    Proof.
      intros Hf Hmo mb mo Hl.
      destruct (ffw_apart m Hf) as (Ao & _ & _).
      lqm_in Hl.
      destruct (Hmo mb mo Hl) as (P1 & P2 & P3).
      split; [exact P1 |]. split.
      - intros off sb so Hoff Hl'.
        destruct Hoff as [-> | [-> | ->]]; lqm_in Hl';
          [exact (P2 WALL_OFF sb so (or_introl eq_refl) Hl')
          | exact (P2 CEIL_OFF sb so (or_intror (or_introl eq_refl)) Hl')
          | exact (P2 FLOOR_OFF sb so (or_intror (or_intror eq_refl)) Hl')].
      - intros i cb co Hi Hl'. rewrite LQb in Hl' by exact (Ao mb mo Hl).
        exact (P3 i cb co Hi Hl').
    Qed.

    Lemma cl_adown : ffw ge bm m -> a_down_real bm m' = a_down_real bm m.
    Proof.
      intros Hf. destruct (ffw_apart m Hf) as (_ & _ & Ac).
      unfold a_down_real. lqm.
      destruct (Mem.load Mptr m bm 156) as [[] |] eqn:E; try reflexivity.
      rewrite LQb; [reflexivity | exact (Ac _ _ E)].
    Qed.

    Lemma cl_used : ffw ge bm m -> used_ok bm m -> used_ok bm m'.
    Proof.
      intros Hf. destruct (ffw_apart m Hf) as (Hmbm & _ & _).
      apply used_ok_keep.
      - intros o ch Hin. apply LQm. cbn [In] in Hin.
        destruct Hin as [E | [E | [E | [E | []]]]]; injection E as <- <-; cside.
      - intros ub uo _ A z _. exact (LQb _ _ _ (proj1 A)).
      - intros mb mo Hl. apply LQb. exact (Hmbm mb mo Hl).
      - intros mb mo Hl i Hi. apply LQb. exact (Hmbm mb mo Hl).
    Qed.

    (* the animation world: the store is in Mario's state, away from its cells *)
    Lemma cl_anim_w : ffw ge bm m -> AnimWorld.anim_w ge bm m -> AnimWorld.anim_w ge bm m'.
    Proof.
      intros Hf AW. pose proof Hf as (Hgn & EX & FD).
      destruct (ffw_apart m Hf) as (Ao & _ & _).
      ffw_unpack EX.
      pose proof AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & _).
      pose proof B as (Sab & _ & _ & _ & L8 & _ & Sy & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbm0).
      assert (ab' = ab) by congruence. subst ab'.
      rewrite Lb in L8. injection L8 as <- <-.
      assert (Nab : ab <> bm) by exact (AnimKeep.symne_ids ge _ _ _ _ S5 Hbm0 eq_refl).
      apply (AnimKeep.anim_w_keep ge bm m m' _ FWF AW); ffw_simpl.
      - rewrite HNB. apply Ple_refl.
      - intros b ofs k p _ Hp. exact (HPM b ofs k p Hp).
      - intros ch b z _ Hr. apply LQb. exact (ffw_roffF_bm _ _ _ _ _ _ _ FWF Hr).
      - lqm. reflexivity.
      - apply LQb. exact Nab.
      - apply LQb. exact Nab.
      - lqm. reflexivity.
      - lqm. reflexivity.
      - right. split; [lqm; reflexivity |]. split; [apply LQb; exact Nab |]. split.
        + intros o ch _. apply LQb. exact (Ao bo oo Lo).
        + intros k rel ch v0 _ _. apply LQb. exact (not_eq_sym (proj2 (Sy _ _ Hbm0))).
    Qed.

    Lemma cl_fworld : fworld lp bm m -> fworld lp bm m'.
    Proof.
      intros (Ha & Hw & Hmo & Hd & Hf & Hu & Haw & Hl).
      split; [exact (cl_action_sat _ Ha) |].
      split; [exact (cl_world Hf Hw) |].
      split; [exact (cl_mobj Hf Hmo) |].
      split; [rewrite (cl_adown Hf); exact Hd |].
      split; [exact (cl_ffw Hf) |]. split; [exact (cl_used Hf Hu) |].
      split; [exact (cl_anim_w Hf Haw) |].
      exact (AnimKeep.lvl_w_keep_ne ge m m' (fun b => b <> bm)
               (fun b Hb => AnimKeep.lvl_rd_ne_bm ge bm m b Haw Hl Hb) (fun ch b z H => LQb ch b z H) Hl).
    Qed.

  End CELL.

  (* ---- one store into the dead word ---- *)
  Lemma st_facts : forall m m1 ch dc x, (dc = 8 \/ dc = 192) -> size_chunk ch = 4 ->
    (forall b o, x <> Vptr b o) -> Mem.store ch m bm dc x = Some m1 ->
    (forall ch' b z, b <> bm \/ z + size_chunk ch' <= dc \/ dc + 4 <= z -> Mem.load ch' m1 b z = Mem.load ch' m b z)
    /\ Mem.nextblock m1 = Mem.nextblock m
    /\ (forall b o k p, Mem.perm m b o k p -> Mem.perm m1 b o k p)
    /\ (forall gp, closed_by gp m -> gp bm = Some (bm, 0) -> closed_by gp m1).
  Proof.
    intros m m1 ch dc x Hd Hsz Hx Hst.
    split; [intros ch' b z H; apply (Mem.load_store_other _ _ _ _ _ _ Hst); rewrite Hsz; exact H |].
    split; [exact (Mem.nextblock_store _ _ _ _ _ _ Hst) |].
    split; [intros b o k p Hp; exact (Mem.perm_store_1 _ _ _ _ _ _ Hst b o k p Hp) |].
    intros gp HC HB. exact (store_closed gp m m1 ch bm dc x Hst HC HB (or_intror Hx)).
  Qed.

  (* a pair of stores into the word is one CELL step *)
  Lemma st2_keep : forall m m1 m' ch dc x y,
    (dc = 8 /\ ch = Mint32) \/ (dc = 192 /\ ch = Mfloat32 /\ y = Vsingle Float32.zero) ->
    (forall b o, x <> Vptr b o) -> (forall b o, y <> Vptr b o) ->
    Mem.store ch m bm dc x = Some m1 -> Mem.store ch m1 bm dc y = Some m' ->
    fworld lp bm m ->
    fworld lp bm m' /\ (forall c, read_cells bm m c -> read_cells bm m' c) /\ (fresh bm m -> fresh bm m')
    /\ (mem_ok m -> mem_ok m').
  Proof.
    intros m m1 m' ch dc x y Hcase Hx Hy H1 H2 Hw.
    assert (Hd : dc = 8 \/ dc = 192) by (destruct Hcase as [(E & _) | (E & _)]; [left | right]; exact E).
    assert (Hsz : size_chunk ch = 4) by (destruct Hcase as [(_ & ->) | (_ & -> & _)]; reflexivity).
    destruct (st_facts m m1 ch dc x Hd Hsz Hx H1) as (L1 & N1 & P1 & C1).
    destruct (st_facts m1 m' ch dc y Hd Hsz Hy H2) as (L2 & N2 & P2 & C2).
    assert (HLD : forall ch' b z, b <> bm \/ z + size_chunk ch' <= dc \/ dc + 4 <= z ->
              Mem.load ch' m' b z = Mem.load ch' m b z)
      by (intros ch' b z H; rewrite (L2 _ _ _ H); exact (L1 _ _ _ H)).
    assert (HNB : Mem.nextblock m' = Mem.nextblock m) by congruence.
    assert (HPM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p) by auto.
    assert (HCL : forall gp, closed_by gp m -> gp bm = Some (bm, 0) -> closed_by gp m')
      by (intros gp HC HB; exact (C2 gp (C1 gp HC HB) HB)).
    assert (HQ : Mem.load Mfloat32 m' bm QSD_OFF = Mem.load Mfloat32 m bm QSD_OFF
                 \/ Mem.load Mfloat32 m' bm QSD_OFF = Some (Vsingle Float32.zero)).
    { destruct Hcase as [(-> & _) | (-> & -> & ->)].
      - left. apply HLD. right. right. unfold QSD_OFF. lia.
      - right. exact (Mem.load_store_same _ _ _ _ _ _ H2). }
    pose proof Hw as (_ & _ & _ & _ & Hf & _).
    split; [exact (cl_fworld m m' dc Hd HLD HNB HPM HCL HQ Hw) |].
    split; [intros c; exact (cl_cells m m' dc Hd HLD c Hf) |].
    split; [exact (cl_fresh m m' dc Hd HLD) |].
    intros (Hv & Hnt & HM).
    split; [unfold Mem.valid_block in *; rewrite HNB; exact Hv |].
    split; [exact (cl_action_sat m m' dc Hd HLD _ Hnt) |].
    assert (W : store_window_ok dc (size_chunk ch) = true)
      by (destruct Hcase as [(-> & ->) | (-> & -> & _)]; [exact pf_window | exact qsd_window]).
    exact (Hwin _ _ _ _ _ (Hwin _ _ _ _ _ HM W H1) W H2).
  Qed.

  Lemma st2_FS : forall m m1 m' ch dc x y,
    (dc = 8 /\ ch = Mint32) \/ (dc = 192 /\ ch = Mfloat32 /\ y = Vsingle Float32.zero) ->
    (forall b o, x <> Vptr b o) -> (forall b o, y <> Vptr b o) ->
    Mem.store ch m bm dc x = Some m1 -> Mem.store ch m1 bm dc y = Some m' ->
    forall (c0 : MarioFoot.start), FSc c0 m -> FSc c0 m' /\ (fresh bm m -> fresh bm m').
  Proof.
    intros m m1 m' ch dc x y Hcase Hx Hy H1 H2 c0 (Hok & Hw & c & Hc & Hmc & K0).
    destruct (st2_keep m m1 m' ch dc x y Hcase Hx Hy H1 H2 Hw) as (Hw' & Hc' & Hf' & Hok').
    split; [| exact Hf']. split; [exact (Hok' Hok) |]. split; [exact Hw' |].
    exists c. split; [exact (Hc' c Hc) |]. split; [exact Hmc |].
    pose proof Hw as (_ & _ & _ & _ & Hf & _ & _ & HL).
    apply (MarioFoot.MF_trans _ _ _ _ _ K0), (MarioFoot.mf_bm ge bm Hbm m m' Hf HL).
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ H2), (Mem.nextblock_store _ _ _ _ _ _ H1). apply Ple_refl.
    - intros ch' b z N. unfold MarioFoot.same. rewrite (Mem.load_store_other _ _ _ _ _ _ H2) by (left; exact N).
      apply (Mem.load_store_other _ _ _ _ _ _ H1). left. exact N.
    - intros o Ho. assert (L : forall mm mm' w, Mem.store ch mm bm dc w = Some mm' ->
                    Mem.load Mint32 mm' bm o = Mem.load Mint32 mm bm o).
      { intros mm mm' w S. apply (Mem.load_store_other _ _ _ _ _ _ S). right. unfold MARIOOBJ_OFF, USED_OFF in Ho.
        destruct Hcase as [(-> & ->) | (-> & -> & _)]; cbn [size_chunk]; lia. }
      unfold MarioFoot.same. rewrite (L _ _ _ H2). exact (L _ _ _ H1).
    - intros o Ho. assert (L : forall mm mm' w, Mem.store ch mm bm dc w = Some mm' ->
                    Mem.load Mint32 mm' bm o = Mem.load Mint32 mm bm o).
      { intros mm mm' w S. apply (Mem.load_store_other _ _ _ _ _ _ S). right.
        destruct Hcase as [(-> & ->) | (-> & -> & _)]; cbn [size_chunk]; lia. }
      unfold MarioFoot.same. rewrite (L _ _ _ H2). exact (L _ _ _ H1).
  Qed.

  (* a store to a field of m, `m->f = a` *)
  Lemma fld_assign : forall le m f ty ch d a t le' m' out v,
    le ! MOV._m = Some v -> marg_ok bm [v] ->
    mario_fo mario._MarioState f = Some (d, Full) -> 0 <= d < 1024 -> access_mode ty = By_value ch ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr)) f ty) a) t le' m' out ->
    v = Vptr bm Ptrofs.zero /\ le' = le /\ out = Out_normal
    /\ exists v1 v2, eval_expr ge empty_env le m a v1 /\ sem_cast v1 (typeof a) ty m = Some v2
                     /\ Mem.store ch m bm d v2 = Some m'.
  Proof.
    intros le m f ty ch d a t le' m' out v Hle Hmarg Hfo Hd Ham H.
    inv H.
    match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => rename L into L1 end.
    destruct (lv_field lp LO_mario _ _ _ _ _ _ _ _ _ _ L1 eq_refl Hfo) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst.
    destruct (ex_agg lp _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite Hle in L0. injection L0 as ->.
    destruct Hmarg as [-> ->].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc end.
    do 2 eexists. split; [eassumption |]. split; [eassumption |].
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
      match goal with Hm : access_mode (typeof _) = _ |- _ =>
        cbn [typeof] in Hm; rewrite Ham in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as Hch; subst end.
    match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => rename Hs into Hst end.
    cbn [fst Mem.storev] in Hst. rewrite Ptrofs.add_zero_l in Hst.
    rewrite Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia).
    exact Hst.
  Qed.

  Lemma ev_single : forall le m f ty v, eval_expr ge empty_env le m (Econst_single f ty) v -> v = Vsingle f.
  Proof.
    intros le m f ty v H. inv H; [reflexivity |].
    match goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end.
  Qed.

  Lemma sc_f32 : forall f m v, sem_cast (Vsingle f) tfloat tfloat m = Some v -> v = Vsingle f.
  Proof. intros f m v H. cbn in H. injection H as <-. reflexivity. Qed.

  (* ---- mario_update_quicksand(m, s): 1.1f, then 0.0f ---- *)
  Lemma qs_run : forall m v s t m' vr,
    marg_ok bm [v] -> fworld lp bm m -> fresh bm m ->
    eval_funcall function_entry2 ge m (Internal STP.f_mario_update_quicksand) [v; s] t m' vr ->
    vr = Vint Int.zero
    /\ exists m1, Mem.store Mfloat32 m bm QSD_OFF (Vsingle f11) = Some m1
         /\ Mem.store Mfloat32 m1 bm QSD_OFF (Vsingle Float32.zero) = Some m'.
  Proof.
    intros m v s t m' vr Hmarg Hw Hfr Hev.
    destruct (fc_entry_r ge m STP.f_mario_update_quicksand _ t m' vr eq_refl Hev)
      as (le0 & lef & t' & out & Hbind & H & mr & Hres).
    assert (Hle : le0 ! MOV._m = Some v).
    { change (fn_params STP.f_mario_update_quicksand) with [(MOV._m, tyMSp); (STP._sinkingSpeed, tfloat)] in Hbind.
      cbn [bind_parameter_temps] in Hbind. injection Hbind as <-. le_simp. reflexivity. }
    clear Hbind Hev. rewrite qs_body in H.
    pose proof Hw as (Hact & HW & _).
    pose proof HW as (_ & _ & Hfl & _ & _ & Hq & _).
    (* the first statement ends normally with the two stores *)
    match type of H with exec_stmt _ _ _ _ ?M (Ssequence ?p1 _) _ _ _ _ =>
      assert (K1 : forall t le' m' out, exec_stmt function_entry2 ge empty_env le0 M p1 t le' m' out ->
         out = Out_normal /\ exists m1, Mem.store Mfloat32 M bm QSD_OFF (Vsingle f11) = Some m1
           /\ Mem.store Mfloat32 m1 bm QSD_OFF (Vsingle Float32.zero) = Some m') end.
    { clear H Hres. intros t0 le' m2 out0 H.
      apply (seq_set_inv lp) in H as (va & Ea & H).
      destruct (ev_fld lp H12 bm MOV._m le0 _ v mario._action tuint Mint32 12 va Hle Hmarg
                  action_fo ltac:(lia) eq_refl Ea) as (-> & La).
      apply x_if in H as (vc & bc & Ec & Bc & H).
      apply eval_expr_Ebinop_inv in Ec as (v1 & v2 & E1 & E2 & S1).
      apply eval_expr_Etempvar_val in E1. rewrite PTree.gss in E1. injection E1 as <-.
      apply eval_expr_Ebinop_inv in E2 as (v5 & v6 & E5 & E6 & S5).
      apply eval_expr_Econst_int_val in E5. apply eval_expr_Econst_int_val in E6. subst v5 v6.
      cbn [typeof] in S5, S1, Bc.
      assert (Hva : exists a, va = Vint a).
      { injection S5 as <-. destruct va; cbn in S1; try discriminate S1. eexists; reflexivity. }
      destruct Hva as (a & ->).
      rewrite (sb_and_shl16 _ a _ _ S5) in S1. injection S1 as <-.
      cbn in Bc. rewrite (R_noA_no_shell a (Hact a La)) in Bc. injection Bc as <-. cbn [negb] in H.
      set (le1 := PTree.set STP._t'7 (Vint a) le0) in H.
      assert (Hle1 : le1 ! MOV._m = Some (Vptr bm Ptrofs.zero)) by (unfold le1; le_simp; exact Hle).
      clearbody le1. unfold qs_mid in H.
      (* depth 0 < 1.1, so depth := 1.1 *)
      match type of H with exec_stmt _ _ _ _ ?M (Ssequence ?p1 _) _ _ _ _ =>
        assert (K : forall t le' m' out, exec_stmt function_entry2 ge empty_env le1 M p1 t le' m' out ->
           out = Out_normal /\ le' ! MOV._m = Some (Vptr bm Ptrofs.zero)
           /\ Mem.store Mfloat32 M bm QSD_OFF (Vsingle f11) = Some m') end.
      { clear H. intros t1 lei m3 out1 H.
        apply (seq_set_inv lp) in H as (vd & Ed & H).
        destruct (ev_fld lp H12 bm MOV._m le1 _ _ AUT._quicksandDepth tfloat Mfloat32 QSD_OFF vd Hle1 (conj eq_refl eq_refl)
                    qsd_fo ltac:(unfold QSD_OFF; lia) eq_refl Ed) as (_ & Ld).
        rewrite Hq in Ld. injection Ld as <-.
        apply x_if in H as (vc & bc & Ec & Bc & H).
        apply eval_expr_Ebinop_inv in Ec as (w1 & w2 & F1 & F2 & T1).
        apply eval_expr_Etempvar_val in F1. rewrite PTree.gss in F1. injection F1 as <-.
        apply ev_single in F2. subst w2.
        cbn [typeof] in T1, Bc.
        change (sem_binary_operation (genv_cenv ge) Olt (Vsingle Float32.zero) tfloat (Vsingle f11) tfloat
                  M) with (Some (Val.of_bool (Float32.cmp Clt Float32.zero f11))) in T1 || idtac.
        injection T1 as <-.
        apply bv_of_bool in Bc. rewrite f11_lt in Bc. subst bc.
        match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
          assert (HL : L ! MOV._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Hle1) end.
        destruct (fld_assign _ _ AUT._quicksandDepth tfloat Mfloat32 QSD_OFF _ _ _ _ _ (Vptr bm Ptrofs.zero)
                    HL (conj eq_refl eq_refl) qsd_fo ltac:(unfold QSD_OFF; lia) eq_refl H)
          as (_ & -> & -> & x1 & x2 & X1 & X2 & Hst).
        apply ev_single in X1. subst x1. cbn [typeof] in X2. apply sc_f32 in X2. subst x2.
        split; [reflexivity |]. split; [le_simp; exact Hle1 | exact Hst]. }
      apply seq_inv in H as [(t3 & le3 & m3 & t4 & H3 & H4) | (t3 & H3 & Hn)].
      2: { destruct (K _ _ _ _ H3) as (-> & _). congruence. }
      destruct (K _ _ _ _ H3) as (_ & Hle3 & Hst1). clear H3 K Hle1.
      (* m->floor, then its type *)
      apply (seq_set_inv lp) in H4 as (vf & Ef & H4).
      destruct (ev_fld lp H12 bm MOV._m le3 _ _ mario._floor (tptr (Tstruct mario._Surface noattr)) Mint32 104 vf Hle3
                  (conj eq_refl eq_refl) fo_floor ltac:(lia) eq_refl Ef) as (_ & Lf).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Lf by (right; left; cbn; unfold QSD_OFF; lia).
      destruct (proj2 (proj2 Hfr)) as (fnb & fno & Lfn).
      assert (Efn : vf = Vptr fnb fno)
        by (try change FFW_FLOOR with 104 in Lfn; try change FLOOR_OFF with 104 in Lf; congruence).
      destruct (surface_ok_ptr _ _ _ _ Efn (Hfl vf Lf)) as (sb & so & ty & -> & Lty & Hin).
      apply (seq_set_inv lp) in H4 as (vt & Et & H4).
      pose proof (ev_stype lp H12 _ _ _ _ _ _ ltac:(apply PTree.gss) Et) as Lt.
      assert (Nsb : sb <> bm).
      { pose proof Hw as (_ & _ & _ & _ & Hf & _).
        exact (proj1 (proj2 (ffw_apart _ Hf)) sb so Lf). }
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst1) in Lt by (left; exact Nsb).
      rewrite Lty in Lt. injection Lt as <-.
      inv H4.
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <- end.
      match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => cbn in Hs; injection Hs as <- end.
      match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
      rewrite <- (Int.repr_signed ty) in Kx. rewrite (qs_sel _ Hin) in Kx.
      cbn [seq_of_labeled_statement] in Kx.
      apply seq_inv in Kx as [(t5 & le5 & m5 & t6 & K5 & K6) | (t5 & K5 & _)].
      { exfalso. exact (seq_break_abnormal _ _ _ _ _ _ _ _ _ K5 eq_refl). }
      match type of K5 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
        assert (HL7 : L ! MOV._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Hle3) end.
      apply seq_inv in K5 as [(t7 & le7 & m7 & t8 & K7 & K8) | (t7 & K7 & Hn7)].
      - inv K8. split; [reflexivity |].
        destruct (qsd_eff lp LO_mario bm _ _ _ _ _ _ _ HL7 (conj eq_refl eq_refl) K7) as (_ & _ & Hst2).
        eexists. split; [exact Hst1 | exact Hst2].
      - destruct (qsd_eff lp LO_mario bm _ _ _ _ _ _ _ HL7 (conj eq_refl eq_refl) K7) as (_ & -> & _).
        congruence. }
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (t1 & H1 & Hn)].
    2: { destruct (K1 _ _ _ _ H1) as (-> & _). congruence. }
    destruct (K1 _ _ _ _ H1) as (_ & HS). inv H2.
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_expr_Econst_int_val in He; subst end.
    split; [| exact HS].
    destruct Hres as [_ Hc0]. cbn in Hc0. injection Hc0 as <-. reflexivity.
  Qed.

  (* ---- the epilogue: nothing, or two particleFlags stores ---- *)
  Lemma or_int : forall (ce : composite_env) a b m v, sem_binary_operation ce Oor a tuint b tint m = Some v ->
    exists i, v = Vint i.
  Proof.
    intros ce a b m v H. destruct a; cbn in H; try discriminate H; destruct b; cbn in H; try discriminate H;
      injection H as <-; eexists; reflexivity.
  Qed.
  Lemma and_int : forall (ce : composite_env) a b m v, sem_binary_operation ce Oand a tuint b tint m = Some v ->
    exists i, v = Vint i.
  Proof.
    intros ce a b m v H. destruct a; cbn in H; try discriminate H; destruct b; cbn in H; try discriminate H;
      injection H as <-; eexists; reflexivity.
  Qed.

  Lemma epi_run : forall le m t le' m' out v,
    le ! MOV._m = Some v -> marg_ok bm [v] ->
    exec_stmt function_entry2 ge empty_env le m moving_epi t le' m' out ->
    out = Out_normal /\ le' ! MOV._cancel = le ! MOV._cancel
    /\ (m' = m \/ exists m1 i j, Mem.store Mint32 m bm 8 (Vint i) = Some m1
                              /\ Mem.store Mint32 m1 bm 8 (Vint j) = Some m').
  Proof.
    intros le m t le' m' out v Hle Hmarg H.
    destruct epi_shape as (c0 & a1 & x & y & e1 & e2 & E & Ty1 & Ty2). rewrite E in H. clear E.
    match type of H with exec_stmt _ _ _ _ _ (Ssequence ?p1 _) _ _ _ _ =>
      assert (K : forall t le1 m1 out, exec_stmt function_entry2 ge empty_env le m p1 t le1 m1 out ->
        out = Out_normal /\ m1 = m /\ le1 ! MOV._m = Some v /\ le1 ! MOV._cancel = le ! MOV._cancel) end.
    { clear H. intros t1 le1 m1 out1 H.
      apply x_if in H as (vc & [|] & Ec & Bc & H).
      - apply (seq_set_inv lp) in H as (v1 & E1 & H).
        apply x_set in H as (v2 & E2 & -> & -> & ->).
        split; [reflexivity |]. split; [reflexivity |]. split; le_simp; [exact Hle | reflexivity].
      - apply x_set in H as (v2 & E2 & -> & -> & ->).
        split; [reflexivity |]. split; [reflexivity |]. split; le_simp; [exact Hle | reflexivity]. }
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & H2) | (t1 & H1 & Hn)].
    2: { destruct (K _ _ _ _ H1) as (-> & _). congruence. }
    destruct (K _ _ _ _ H1) as (_ & -> & Hle1 & Hc1). clear H1 K.
    rewrite <- Hc1. clear Hc1 Hle le. rename le1 into le, Hle1 into Hle.
    apply x_if in H2 as (vc & [|] & Ec & Bc & H).
    2: { apply x_skip in H as (-> & -> & ->). auto. }
    (* one `t = m->pf; m->pf = t op e;` *)
    assert (P : forall tmp op e, Pos.eqb MOV._m tmp = false -> Pos.eqb MOV._cancel tmp = false ->
              typeof e = tint ->
              (forall ce a b m v, sem_binary_operation ce op a tuint b tint m = Some v -> exists i, v = Vint i) ->
              forall le m t le' m' out, le ! MOV._m = Some v ->
              exec_stmt function_entry2 ge empty_env le m
                (Ssequence (Sset tmp pf_lv) (Sassign pf_lv (Ebinop op (Etempvar tmp tuint) e tuint))) t le' m' out ->
              out = Out_normal /\ le' ! MOV._m = Some v /\ le' ! MOV._cancel = le ! MOV._cancel
              /\ exists i, Mem.store Mint32 m bm 8 (Vint i) = Some m').
    { intros tmp op e N1 N2 Te Hop le0 m0 t0 le0' m0' out0 Hl0 H0.
      apply Pos.eqb_neq in N1, N2.
      apply (seq_set_inv lp) in H0 as (v1 & E1 & H0).
      match type of H0 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
        assert (HL : L ! MOV._m = Some v) by (rewrite PTree.gso by exact N1; exact Hl0) end.
      destruct (fld_assign _ _ MOV._particleFlags tuint Mint32 8 _ _ _ _ _ v
                  HL Hmarg pf_fo ltac:(lia) eq_refl H0)
        as (_ & -> & -> & x1 & x2 & X1 & X2 & Hst).
      apply eval_expr_Ebinop_inv in X1 as (w1 & w2 & _ & _ & T1).
      cbn [typeof] in T1, X2. rewrite Te in T1.
      destruct (Hop _ _ _ _ _ T1) as (i & ->). cbn in X2. injection X2 as <-.
      split; [reflexivity |]. split; [rewrite PTree.gso by exact N1; exact Hl0 |].
      split; [rewrite PTree.gso by exact N2; reflexivity |]. exists i. exact Hst. }
    apply seq_inv in H as [(t3 & le3 & m3 & t4 & H3 & H4) | (t3 & H3 & Hn)].
    2: { destruct (P MOV._t'43 Oor _ eq_refl eq_refl Ty1 or_int _ _ _ _ _ _ Hle H3) as (-> & _). congruence. }
    destruct (P MOV._t'43 Oor _ eq_refl eq_refl Ty1 or_int _ _ _ _ _ _ Hle H3) as (_ & Hle3 & Hc3 & i & S3).
    destruct (P MOV._t'42 Oand _ eq_refl eq_refl Ty2 and_int _ _ _ _ _ _ Hle3 H4) as (-> & _ & Hc4 & j & S4).
    split; [reflexivity |]. split; [congruence |]. right. exists m3, i, j. split; assumption.
  Qed.

  Lemma call_step_mov : forall (c0 : MarioFoot.start) v le m f rt cc optid t le' m' out (pre : mem -> Prop)
      (post : mem -> val -> Prop),
    budget_ok c0 -> FSc c0 m -> le ! AUT._m = Some v -> marg_ok bm [v] -> pre m ->
    mem_id f moving_callee_ids = true ->
    (forall fd, resolves lp f fd -> seg_okR lp bm MWF fd [v] pre post) ->
    exec_stmt function_entry2 ge empty_env le m
      (Scall optid (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar AUT._m tyMSp]) t le' m' out ->
    FSc c0 m' /\ out = Out_normal /\ exists vr, le' = set_opttemp optid vr le /\ post m' vr.
  Proof.
    intros c0 v le m f rt cc optid t le' m' out pre post Hb HF Hle Hmarg Hpre Hmem Hrow H.
    inv H.
    match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      destruct (eval_Evar_fun _ _ _ _ _ _ _ _ He) as (b & Hs & ->) end.
    match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
    match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in He; rewrite Hle in He; injection He as <- end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ =>
      assert (v2 = v) as -> by (unfold tyMSp, tptr, sem_cast in Hc; cbn in Hc;
        destruct v; try discriminate Hc; injection Hc as <-; reflexivity) end.
    destruct HF as (Hok & Hw & Hcells).
    match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
      rename Hf into Hev; rename Hff into Hff0 end.
    destruct Hok as (Hv & Hnt & HM).
    destruct (mov_call_pres lp LO_mov bm (NoA_real bm) MWF Hnoa Hleaves f Hmem
                _ m [v] _ _ _ Hev (ex_intro _ b (conj Hs Hff0)) Hmarg (Hnoa m HM) HM Hv Hnt)
      as (Hv' & Hnt' & HM' & _).
    destruct Hcells as (c1 & Hrc & Hmc & K0).
    pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                  wmotr_cannon wmotr_cannons_proved c0 c1 Hb Hmc) as Hb1.
    destruct (Hrow _ (ex_intro _ b (conj Hs Hff0)) m _ _ _ c1 (conj Hv (conj Hnt HM)) Hw Hpre
                (conj Hv' (conj Hnt' HM')) Hrc Hb1 Hev) as (K & Hw' & (c2 & Hrc2 & Hmc2) & Hpost).
    split; [| split; [reflexivity | eexists; split; [reflexivity | exact Hpost]]].
    refine (conj (conj Hv' (conj Hnt' HM')) (conj Hw' (ex_intro _ c2 (conj Hrc2 (conj _ (MarioFoot.MF_trans _ _ _ _ _ K0 (MarioFoot.mf_mono _ _ _ _ _ _ (False_ind _) K))))))).
    exact (rt_trans _ _ _ _ _ Hmc Hmc2).
  Qed.

  (* the switch scrutinee: the action cell *)
  Lemma mov_action_load : forall le m v va,
    le ! AUT._m = Some v -> marg_ok bm [v] ->
    eval_expr ge empty_env le m (Efield (Ederef (Etempvar AUT._m tyMSp) (Tstruct mario._MarioState noattr))
                                   AUT._action tuint) va ->
    v = Vptr bm Ptrofs.zero /\ Mem.load Mint32 m bm 12 = Some va.
  Proof.
    intros le m v va Hle Hmarg H.
    apply eval_expr_Efield_load in H as (loc & ofs & bf & L & D).
    destruct (lv_field lp LO_mario _ _ _ _ _ _ _ _ _ _ L eq_refl action_fo) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst bf.
    destruct (ex_agg lp _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite Hle in L0. injection L0 as ->.
    destruct Hmarg as [-> ->]. split; [reflexivity |].
    inv D; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    assumption.
  Qed.

  (* ---- THE ROWS ---- *)
  (* the prologue's cancels.  FOUND 2026-12-24: FALSE over memories with
     INPUT_STOMPED set (the call then does drop_and_set_mario_action(m,
     ACT_SHOCKWAVE_BOUNCE, 0), outside R_noA).  REPAIRED the same day:
     fresh carries it clear (FfWorld.inputs_ok_stomp), so the row's own
     precondition rules that branch out.  RESTATED 2026-12-25: it ranged
     over every action; the dispatcher is entered only from its own group
     (FrameSplit.grp_ok), so the action is a live case's label
     (grp_label).  PROVED from the real body: MvCan.mov_cancel_proved. *)
  Definition mov_cancel_row : Prop :=
    forall fd v, resolves lp MOV._check_common_moving_cancels fd ->
      seg_okR lp bm MWF fd [v]
        (fun m => marg_ok bm [v]
                  /\ (exists n f, In (n, f) mov_case_list /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n)))
                  /\ fresh bm m) (fun m' _ => fresh bm m').
  Lemma grp_label : forall m, fworld lp bm m -> grp_ok bm mario._mario_execute_moving_action m ->
    exists n f, In (n, f) mov_case_list /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n)).
  Proof.
    intros m (Hact & _) (a & La & Hg). pose proof (Hact a La) as Hr. unfold R_noA in Hr.
    assert (T : forallb (fun k => negb (Z.eqb (Int.unsigned (Int.and (Int.repr k) (Int.repr 448)))
                                          (disp_grp mario._mario_execute_moving_action))
                                 || existsb (fun x => Z.eqb (fst x) k) mov_case_list) R_noA_list = true)
      by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) T _ Hr) as X. cbv beta in X.
    rewrite Int.repr_unsigned, Hg, Z.eqb_refl in X. cbn [negb orb] in X.
    apply existsb_exists in X as ((n & f) & I & E). apply Z.eqb_eq in E. cbn [fst] in E. subst n.
    exists (Int.unsigned a), f. rewrite Int.repr_unsigned. split; assumption.
  Qed.
  (* each no-A case's handler, called with the action cell = its label and
     the floor fresh, returns FALSE or leaves the floor fresh *)
  Definition mov_case_row (n : Z) (f : ident) : Prop :=
    forall fd v, resolves lp f fd ->
      seg_okR lp bm MWF fd [v]
        (fun m => v = Vptr bm Ptrofs.zero /\ Mem.load Mint32 m bm 12 = Some (Vint (Int.repr n))
                  /\ fresh bm m)
        (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
  Definition mov_case_rows : Prop := forall n f, In (n, f) mov_case_list -> mov_case_row n f.

  Lemma mov_sw_part : forall (c : MarioFoot.start) v le m t le' m' out,
    mov_case_rows -> budget_ok c -> FSc c m -> fresh bm m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sset MOV._t'45 (Efield (Ederef (Etempvar MOV._m tyMSp) (Tstruct mario._MarioState noattr))
                                    MOV._action tuint))
                 (Sswitch (Etempvar MOV._t'45 tuint) moving_cases)) t le' m' out ->
    FSc c m' /\ le' ! MOV._m = Some v /\ (fresh bm m' \/ (out = Out_normal /\ le' ! MOV._cancel = Some (Vint Int.zero))).
  Proof.
    intros c v le m t le' m' out Hcase Hb HF HFr Hle Hmarg H.
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ H) as [(t1 & le1 & m1 & t2 & K1 & K2) | (t1 & K1 & Hn)].
    2: { inv K1. congruence. }
    inv K1.
    match goal with He : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => rename He into Ea end.
    destruct (mov_action_load _ _ _ _ Hle Hmarg Ea) as (-> & Hld).
    inv K2.
    match type of Hld with Mem.load _ ?M _ _ = _ => rename M into mF end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <- end.
    match goal with Hs : sem_switch_arg _ _ = Some _ |- _ => rename Hs into Hsw end.
    match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
    destruct v0 as [| i | | | | ]; cbn in Hsw; try discriminate Hsw. injection Hsw as <-.
    pose proof HF as (_ & (Hact & _) & _).
    pose proof (Hact i Hld) as Hr. unfold R_noA in Hr.
    assert (Hex : existsb (Z.eqb (Int.unsigned i)) R_noA_list = true).
    { apply existsb_exists. exists (Int.unsigned i). split; [exact Hr | apply Z.eqb_refl]. }
    destruct (aut_cases_select moving_cases mov_case_list _ mov_cases_eq Hex)
      as [Hnone | (s & rest & f & Hsel & Hcc & Hin)].
    - unfold select_switch in Kx. rewrite Hnone, (aut_cases_default moving_cases _ mov_cases_eq) in Kx.
      cbn in Kx. inv Kx. split; [exact HF |]. split; [le_simp; exact Hle | exact (or_introl HFr)].
    - unfold select_switch in Kx. rewrite Hsel in Kx. cbn [seq_of_labeled_statement] in Kx.
      destruct (aut_case_call_shape s f Hcc) as (t0 & c' & rt & cc & ty' & -> & ->).
      pose proof (ls_tmp_sel _ _ _ _ _ ls_tmp_mov Hsel) as Ht0. cbn [tmp_ok] in Ht0.
      apply negb_true_iff, Pos.eqb_neq in Ht0.
      assert (Hle1 : (PTree.set MOV._t'45 (Vint i) le) ! MOV._m = Some (Vptr bm Ptrofs.zero))
        by (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); exact Hle).
      assert (Hfr : fresh bm mF).
      { exact HFr. }
      assert (Hrow : forall fd, resolves lp f fd ->
                seg_okR lp bm MWF fd [Vptr bm Ptrofs.zero]
                  (fun m0 => Vptr bm Ptrofs.zero = Vptr bm Ptrofs.zero
                             /\ Mem.load Mint32 m0 bm 12 = Some (Vint (Int.repr (Int.unsigned i)))
                             /\ fresh bm m0)
                  (fun m' vr => vr = Vint Int.zero \/ fresh bm m'))
        by (intros fd Hr'; exact (Hcase _ f Hin fd _ Hr')).
      assert (Hpre : Vptr bm Ptrofs.zero = Vptr bm Ptrofs.zero
                     /\ Mem.load Mint32 mF bm 12 = Some (Vint (Int.repr (Int.unsigned i))) /\ fresh bm mF)
        by (rewrite Int.repr_unsigned; exact (conj eq_refl (conj Hld Hfr))).
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ Kx) as [(t3 & le3 & m3 & t4 & K3 & _) | (t3 & K3 & _)].
      { exfalso. exact (seq_break_abnormal _ _ _ _ _ _ _ _ _ K3 eq_refl). }
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K3) as [(t5 & le5 & m5 & t6 & K5 & K6) | (t5 & K5 & Hn5)].
      + inv K6.
        destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K5) as [(t7 & le7 & m7 & t8 & K7 & K8) | (t7 & K7 & Hn7)].
        * destruct (call_step_mov c (Vptr bm Ptrofs.zero) _ _ f rt cc _ _ _ _ _ _ _
                      Hb HF Hle1 Hmarg Hpre (mov_case_mem _ _ Hin) Hrow K7)
            as (HF7 & _ & vr & -> & Hpost).
          inv K8.
          match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
            apply eval_expr_Etempvar_val in He; cbn [set_opttemp] in He;
            rewrite PTree.gss in He; injection He as -> end.
          split; [exact HF7 |].
          split; [cbn [set_opttemp]; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); rewrite PTree.gso by congruence; exact Hle1 |].
          destruct Hpost as [-> | Hf7]; [right | left; exact Hf7].
          split; [reflexivity | apply PTree.gss].
        * congruence.
      + destruct (seq_inv _ _ _ _ _ _ _ _ _ _ K5) as [(t7 & le7 & m7 & t8 & K7 & K8) | (t7 & K7 & Hn7)].
        * inv K8. congruence.
        * destruct (call_step_mov c (Vptr bm Ptrofs.zero) _ _ f rt cc _ _ _ _ _ _ _
                      Hb HF Hle1 Hmarg Hpre (mov_case_mem _ _ Hin) Hrow K7) as (_ & -> & _).
          congruence.
  Qed.

  Lemma dm_qs : (prog_defmap mario_step.prog) ! MOV._mario_update_quicksand
    = Some (Gfun (Internal STP.f_mario_update_quicksand)).
  Proof. vm_compute. reflexivity. Qed.

  (* the quicksand prologue's call, at any sinking speed (0.25f here, 0.5f
     for the stationary and object dispatchers, StatSplit) *)
  Lemma qs_callD : forall fb (c0 : MarioFoot.start) v le m t le' m' out,
    FSc c0 m -> fresh bm m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
    exec_stmt function_entry2 ge empty_env le m
      (Scall (Some MOV._t'2)
             (Evar MOV._mario_update_quicksand (Tfunction (tyMSp :: tfloat :: nil) tuint cc_default))
             (Etempvar MOV._m tyMSp :: Econst_single fb tfloat :: nil))
      t le' m' out ->
    out = Out_normal /\ le' = PTree.set MOV._t'2 (Vint Int.zero) le /\ FSc c0 m' /\ fresh bm m'
    /\ Mem.load Mfloat32 m' bm QSD_OFF = Some (Vsingle Float32.zero).
  Proof.
    intros fb c0 v le m t le' m' out HF Hfr Hle Hmarg H.
    inv H.
    match goal with Hc : classify_fun _ = _ |- _ => cbn in Hc; injection Hc as <- <- <- end.
    match goal with He : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
      destruct (eval_Evar_fun _ _ _ _ _ _ _ _ He) as (b & Hs & ->) end.
    match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hl end.
    match goal with Hl : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hl end.
    match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in He; rewrite Hle in He; injection He as <- end.
    match goal with Hc : sem_cast v (typeof (Etempvar _ _)) _ _ = Some ?w |- _ =>
      assert (w = v) as -> by (unfold tyMSp, tptr, sem_cast in Hc; cbn in Hc;
        destruct v; try discriminate Hc; injection Hc as <-; reflexivity) end.
    match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
      rename Hf into Hev; rename Hff into Hff0;
      pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_stp lp H12) dm_qs (ex_intro _ b (conj Hs Hff0))) as ->
    end.
    destruct (qs_run _ _ _ _ _ _ Hmarg (proj1 (proj2 HF)) Hfr Hev) as (-> & m1 & S1 & S2).
    destruct (st2_FS _ _ _ Mfloat32 QSD_OFF (Vsingle f11) (Vsingle Float32.zero)
                (or_intror (conj eq_refl (conj eq_refl eq_refl))) (vs_np _) (vs_np _) S1 S2 c0 HF) as (HF' & Hfr').
    split; [reflexivity |]. split; [reflexivity |]. split; [exact HF' |].
    split; [exact (Hfr' Hfr) | exact (Mem.load_store_same _ _ _ _ _ _ S2)].
  Qed.
  Lemma qs_call : forall fb (c0 : MarioFoot.start) v le m t le' m' out,
    FSc c0 m -> fresh bm m -> le ! MOV._m = Some v -> marg_ok bm [v] ->
    exec_stmt function_entry2 ge empty_env le m
      (Scall (Some MOV._t'2)
             (Evar MOV._mario_update_quicksand (Tfunction (tyMSp :: tfloat :: nil) tuint cc_default))
             (Etempvar MOV._m tyMSp :: Econst_single fb tfloat :: nil))
      t le' m' out ->
    out = Out_normal /\ le' = PTree.set MOV._t'2 (Vint Int.zero) le /\ FSc c0 m' /\ fresh bm m'.
  Proof.
    intros fb c0 v le m t le' m' out HF Hfr Hle Hmarg H.
    destruct (qs_callD fb c0 v le m t le' m' out HF Hfr Hle Hmarg H) as (A & B & C & D & _). auto.
  Qed.

  (* THE MOVING DISPATCHER'S ROW *)
  Theorem mov_seg : forall v,
    mov_cancel_row -> mov_case_rows -> marg_ok bm [v] ->
    seg_okR lp bm MWF (Internal f_mov) [v]
      (fun m => fresh bm m /\ grp_ok bm mario._mario_execute_moving_action m)
      (fun m' vr => vr = Vint Int.zero \/ fresh bm m').
  Proof.
    intros v Hcan Hcase Hmarg m t m' vr c Hok Hw (Hfr & Hgrp) Hok' Hc Hb Hev.
    set (cs := MarioFoot.Build_start c m).
    assert (HF0 : FSc cs m) by exact (FS_start lp bm MWF c m Hok Hw Hc).
    enough (HF : FSc cs m' /\ (vr = Vint Int.zero \/ fresh bm m'))
      by (destruct HF as (HF & HP); destruct (FS_out lp bm MWF c m m' HF) as (K & Hw' & HC); exact (conj K (conj Hw' (conj HC HP)))).
    inv Hev.
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ =>
      change (fn_vars MOV.f_mario_execute_moving_action) with (@nil (ident * type)) in Hav; inv Hav end.
    match goal with Hfree : Mem.free_list _ _ = Some _ |- _ =>
      cbn in Hfree; injection Hfree as <- end.
    match goal with Hbind : bind_parameter_temps _ _ _ = Some _ |- _ =>
      change (fn_params MOV.f_mario_execute_moving_action) with [(MOV._m, tyMSp)] in Hbind;
      cbn in Hbind; injection Hbind as <- end.
    match goal with Hr : outcome_result_value _ _ _ _ |- _ => rename Hr into Hres end.
    match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
      rewrite mov_body in Hx; rename Hx into HB end.
    set (le0 := PTree.set MOV._m v _) in HB.
    assert (Hle0 : le0 ! MOV._m = Some v) by apply PTree.gss.
    clearbody le0.
    pose proof (fun fd Hr => Hcan fd v Hr) as Hpro1.
    match goal with |- FSc cs ?M /\ _ => match type of Hres with outcome_result_value ?O _ _ _ =>
    enough (HB' : FSc cs M /\ (fresh bm M \/ O = Out_return (Some (Vint Int.zero, tint)))) end end.
    { destruct HB' as (HF & [Hf | ->]); [exact (conj HF (or_intror Hf)) |].
      split; [exact HF | left]. destruct Hres as [_ Hc0]. cbn in Hc0. injection Hc0 as <-. reflexivity. }
    (* prologue 1: the cancels; if it says cancel, return *)
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ HB) as [(t1 & le1 & mm1 & t2 & J1 & J2) | (t1 & J1 & Hout)].
    2: { destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J1) as [(ta & lea & ma & tb & Ha & Hb') | (ta & Ha & Hout')].
         - destruct (call_step_mov cs v le0 _ MOV._check_common_moving_cancels _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                       (conj Hmarg (conj (grp_label _ Hw Hgrp) Hfr)) ccmc_mem Hpro1 Ha) as (HFa & _ & _ & _ & Hfa).
           destruct (noset_le _ _ _ _ _ _ _ _ _ Hb' eq_refl) as [_ ->]. exact (conj HFa (or_introl Hfa)).
         - destruct (call_step_mov cs v le0 _ MOV._check_common_moving_cancels _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                       (conj Hmarg (conj (grp_label _ Hw Hgrp) Hfr)) ccmc_mem Hpro1 Ha) as (_ & -> & _).
           congruence. }
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J1) as [(ta & lea & ma & tb & Ha & Hb') | (ta & Ha & Hout')].
    2: { congruence. }
    destruct (call_step_mov cs v le0 _ MOV._check_common_moving_cancels _ _ _ _ _ _ _ _ _ Hb HF0 Hle0 Hmarg
                (conj Hmarg (conj (grp_label _ Hw Hgrp) Hfr)) ccmc_mem Hpro1 Ha) as (HFa & _ & vr1 & -> & Hfa).
    destruct (noset_le _ _ _ _ _ _ _ _ _ Hb' eq_refl) as [-> ->].
    assert (Hle1 : (set_opttemp (Some MOV._t'1) vr1 le0) ! MOV._m = Some v)
      by (cbn; rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); exact Hle0).
    clear HB J1 Ha Hb'.
    (* prologue 2: quicksand, returns 0 *)
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J2) as [(t3 & le3 & m3 & t4 & J3 & J4) | (t3 & J3 & Hout)].
    2: { destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J3) as [(tx & lex & mx & ty & Hx1 & Hx2) | (tx & Hx1 & Hx3)].
         - destruct (qs_call _ cs v _ _ _ _ _ _ HFa Hfa Hle1 Hmarg Hx1) as (_ & _ & HF3 & Hf3).
           destruct (noset_le _ _ _ _ _ _ _ _ _ Hx2 eq_refl) as [_ ->]. exact (conj HF3 (or_introl Hf3)).
         - destruct (qs_call _ cs v _ _ _ _ _ _ HFa Hfa Hle1 Hmarg Hx1) as (-> & _). congruence. }
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J3) as [(tx & lex & mx & ty & Hx1 & Hx2) | (tx & Hx1 & Hx3)].
    2: { congruence. }
    destruct (qs_call _ cs v _ _ _ _ _ _ HFa Hfa Hle1 Hmarg Hx1) as (_ & -> & HF3 & Hf3).
    destruct (noset_le _ _ _ _ _ _ _ _ _ Hx2 eq_refl) as [-> ->].
    assert (Hle3 : (PTree.set MOV._t'2 (Vint Int.zero) (set_opttemp (Some MOV._t'1) vr1 le0)) ! MOV._m = Some v)
      by (rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity); exact Hle1).
    clear J2 J3 Hx1 Hx2 HF0 HFa Hfa Hle1.
    (* the switch *)
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J4) as [(t5 & le5 & m5 & t6 & J5 & J6) | (t5 & J5 & Hout)].
    2: { destruct (mov_sw_part cs v _ _ _ _ _ _ Hcase Hb HF3 Hf3 Hle3 Hmarg J5) as (HF5 & _ & [Hf5 | (-> & _)]);
           [exact (conj HF5 (or_introl Hf5)) | congruence]. }
    destruct (mov_sw_part cs v _ _ _ _ _ _ Hcase Hb HF3 Hf3 Hle3 Hmarg J5) as (HF5 & Hle5 & Hsw).
    (* the epilogue, then return *)
    assert (KE : forall t le6 m6 out6, exec_stmt function_entry2 ge empty_env le5 m5 moving_epi t le6 m6 out6 ->
              out6 = Out_normal /\ le6 ! MOV._cancel = le5 ! MOV._cancel /\ FSc cs m6 /\ (fresh bm m5 -> fresh bm m6)).
    { intros t7 le6 m6 out6 H6.
      destruct (epi_run _ _ _ _ _ _ _ Hle5 Hmarg H6) as (-> & Ec & [-> | (mq & i & j & S1 & S2)]).
      - split; [reflexivity |]. split; [exact Ec |]. split; [exact HF5 | exact (fun h => h)].
      - destruct (st2_FS _ _ _ Mint32 8 (Vint i) (Vint j) (or_introl (conj eq_refl eq_refl))
                    (vi_np _) (vi_np _) S1 S2 cs HF5) as (HF' & Hfr').
        split; [reflexivity |]. split; [exact Ec |]. split; [exact HF' | exact Hfr']. }
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ J6) as [(t7 & le7 & m7 & t8 & J7 & J8) | (t7 & J7 & Hout)].
    2: { destruct (KE _ _ _ _ J7) as (-> & _). congruence. }
    destruct (KE _ _ _ _ J7) as (_ & Ec & HF7 & Hf7).
    destruct Hsw as [Hf5 | (_ & Hc5)].
    - destruct (noset_le _ _ _ _ _ _ _ _ _ J8 eq_refl) as [_ ->]. exact (conj HF7 (or_introl (Hf7 Hf5))).
    - inv J8. split; [exact HF7 | right].
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_expr_Etempvar_val in He; rewrite Ec, Hc5 in He; injection He as <- end.
      reflexivity.
  Qed.

  Lemma mov_defmap :
    (prog_defmap MOV.prog) ! mario._mario_execute_moving_action = Some (Gfun (Internal f_mov)).
  Proof. vm_compute. reflexivity. Qed.
  Lemma mov_is : is_umi mario._mario_execute_moving_action = false
    /\ is_fk mario._mario_execute_moving_action = false
    /\ is_disp mario._mario_execute_moving_action = true.
  Proof. vm_compute. repeat split; reflexivity. Qed.

  Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.

  (* the row NaSplit's body walk asks for *)
  Theorem mov_row : mov_cancel_row -> mov_case_rows ->
    forall fd v, resolves lp mario._mario_execute_moving_action fd ->
      seg_okR lp bm MWF fd [v] (pre_of lp bm mario._mario_execute_moving_action v)
        (post_of bm mario._mario_execute_moving_action).
  Proof.
    intros Hcan Hcase fd v Hr.
    pose proof (resolve_pin_fd lp _ _ _ _ LO_mov mov_defmap Hr) as ->.
    destruct mov_is as (Iu & Ik & Id).
    intros m t m' vr c Hok Hw (Hgv & Hx) Hok' Hc Hb Hev.
    unfold xpre in Hx. rewrite Ik, Id in Hx.
    assert (Hmarg : marg_ok bm [v]).
    { destruct v; cbn; try exact I. destruct Hgv as (gb & Hg & Hl).
      exact (Hgms m (proj2 (proj2 Hok)) gb b i Hg Hl). }
    unfold post_of. rewrite Iu, Ik, Id. cbn [orb].
    exact (mov_seg v Hcan Hcase Hmarg m t m' vr c Hok Hw Hx Hok' Hc Hb Hev).
  Qed.
End MovSplitS.
