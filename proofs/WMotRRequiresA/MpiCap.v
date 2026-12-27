(* ======================================================================= *)
(* MpiCap (GOAL 2, 2026-12-25): interact_cap's handler row, PROVED from    *)
(* the generated bodies.                                                   *)
(*                                                                         *)
(* Up to its last call the handler keeps InteractFoot's footprint, the     *)
(* audio blocks included, and Mario's value cells, but for one arm: in an  *)
(* idle action or ACT_WALKING (both grounded) the action becomes           *)
(* ACT_PUTTING_ON_CAP (sma256_val).  The last call, play_cap_music, is a   *)
(* step of its own (aud_step): it changes only the cap music path's        *)
(* globals and keeps AudioInv, by the audio contract the capstone already  *)
(* has (AudioInv.ls_frame_ai: load_sequence's footprint).                  *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Reals Lra Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors Linking.
From SM64.Generated Require mario level_update object_list_processor interaction audio_external sound_init memory camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue RealFrameLinked LinkedTwelve.
From SM64.Proofs Require NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal MpiBreak.
From SM64.Proofs.WMotRRequiresA Require InteractFoot InteractPole CollWalk ObjLoop HoleX.
From SM64.Proofs.WMotRRequiresA Require BodyFrame LsContract CapAudio AudioInv AudioWire.
From SM64.Proofs Require AudioBodies CensusV2.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module AX := audio_external.
Module SI := sound_init.

(* ---- idle, or ACT_WALKING: a grounded action ---- *)
Definition talk (a : int) : bool :=
  negb (Int.eq (Int.and a (Int.repr 4194304)) Int.zero) || Int.eq a (Int.repr 67109952).
Definition gndb (a : int) : bool :=
  negb (Int.eq a ACT_FREEFALL) && negb (Int.eq a ACT_BUTT_SLIDE_AIR) && negb (Int.eq a ACT_SLIDE_KICK)
  && negb (Int.eq a ACT_GROUND_POUND) && negb (Int.eq a ACT_FORWARD_ROLLOUT || Int.eq a ACT_BACKWARD_ROLLOUT)
  && negb (is_air a) && negb (is_pend a).
Lemma gndb_mode : forall a st, gndb a = true -> mode_of_action a st = M_Ground.
Proof.
  intros a st H. unfold gndb in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with X : negb _ = true |- _ => apply negb_true_iff in X end.
  unfold mode_of_action, roll_prep.
  repeat match goal with X : _ = false |- _ => rewrite X end. reflexivity.
Qed.
Lemma talk_ground : forall a st, R_noA a -> talk a = true -> mode_of_action a st = M_Ground.
Proof.
  intros a st I T. apply gndb_mode.
  assert (X : forallb (fun z => negb (talk (Int.repr z)) || gndb (Int.repr z)) R_noA_list = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in X. specialize (X _ I). rewrite Int.repr_unsigned, T in X. exact X.
Qed.

(* a grounded action to a grounded cutscene one, state and timer 0 *)
Lemma talk_move : forall c w, budget_ok c -> R_noA (c_action c) -> talk (c_action c) = true ->
  In w [4872; 4874; 4925] ->
  MCh c (mkCells (Int.repr w) Int.zero Int.zero (c_posy c) (c_vely c) (c_floorh c) (c_gfxy c)).
Proof.
  intros c w Hb HR HT Hw. apply rt_step. split; [exact (proj1 Hb) |].
  assert (G : mode_of c = M_Ground) by exact (talk_ground _ _ HR HT).
  assert (Gw : gndb (Int.repr w) = true /\ Int.eq (Int.repr w) ACT_LEDGE_GRAB = false).
  { cbn [In] in Hw. repeat (destruct Hw as [<- | Hw]; [vm_compute; split; reflexivity |]). destruct Hw. }
  apply (S_attach _ _ _ _ _ (R2 (c_posy c))).
  - left. split; [exact G | lra].
  - cbn [c_posy]. lra.
  - right. split; [reflexivity | exact G].
  - unfold mode_of. cbn [c_action]. rewrite (gndb_mode _ _ (proj1 Gw)). exact I.
  - cbn [c_action]. intros X. exfalso. pose proof (proj2 Gw) as N. rewrite X, Int.eq_true in N. discriminate N.
Qed.

Lemma cut_used : forall w, In w [4872; 4874; 4925] -> ~ In (Int.unsigned (Int.repr w)) used_acts.
Proof.
  intros w Hw. apply IF.zmem_nin. cbn [In] in Hw.
  repeat (destruct Hw as [<- | Hw]; [vm_compute; reflexivity |]). destruct Hw.
Qed.

Lemma dm_gmcf : (prog_defmap INT.prog) ! INT._get_mario_cap_flag = Some (Gfun (Internal INT.f_get_mario_cap_flag)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_v2s : (prog_defmap memory.prog) ! memory._virtual_to_segmented
  = Some (Gfun (Internal memory.f_virtual_to_segmented)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_pcm : (prog_defmap SI.prog) ! SI._play_cap_music = Some (Gfun (Internal SI.f_play_cap_music)).
Proof. vm_compute. reflexivity. Qed.

(* the pieces of interact_cap *)
Definition cp_in : statement :=
  match fn_body INT.f_interact_cap with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ a _)) _))) => a | _ => Sskip end.
Definition cp_test : statement :=
  match cp_in with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence a _) _)))))) => a
  | _ => Sskip end.
Definition cp_put : statement :=
  match cp_in with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _
      (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence a _) _)) _)))))) => a
  | _ => Sskip end.
Definition c_cap : IF.HC := IF.mkHC [] [] [] [] [] [] [INT._set_mario_action] [] [INT._play_sound; INT._get_mario_cap_flag].
Definition vgc : list ident := [INT._play_sound; INT._get_mario_cap_flag].

(* a statement that never sets x *)
Fixpoint nts (x : ident) (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Scall None _ _ | Sreturn _ => true
  | Sset y _ | Scall (Some y) _ _ => negb (Pos.eqb x y)
  | Ssequence a b | Sifthenelse _ a b => nts x a && nts x b
  | _ => false
  end.
Lemma nts_keep : forall (ge : genv) e le m s t le' m' out x,
  exec_stmt function_entry2 ge e le m s t le' m' out -> nts x s = true -> le' ! x = le ! x.
Proof.
  intros ge e le m s t le' m' out x H. induction H; intros N; cbn [nts] in N; try discriminate N; auto.
  - apply negb_true_iff, Pos.eqb_neq in N. apply PTree.gso. exact N.
  - destruct optid; [| reflexivity]. apply negb_true_iff, Pos.eqb_neq in N. apply PTree.gso. exact N.
  - apply andb_prop in N as [A B]. rewrite (IHexec_stmt2 B). exact (IHexec_stmt1 A).
  - apply andb_prop in N as [A B]. exact (IHexec_stmt A).
  - apply andb_prop in N as [A B]. destruct b; auto.
Qed.

(* the checks are asserted first, on the statement read off H (docs/coq-traps.md) *)
Ltac stp1 S J H J' :=
  lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
    let C1 := fresh in
    assert (C1 : IF.hw_chk c_cap s = true) by (vm_compute; reflexivity);
    pose proof (S _ _ _ _ _ _ _ J C1 H) as J'; clear C1 end.
Ltac stp2 S J H J' :=
  lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
    let C1 := fresh in let C2 := fresh in
    assert (C1 : IF.hw_chk c_cap s = true) by (vm_compute; reflexivity);
    assert (C2 : vk_chk vgc [] s = true) by (vm_compute; reflexivity);
    pose proof (S _ _ _ _ _ _ _ J C1 C2 H) as J'; clear C1 C2 end.
(* a step of the walk: an early end finishes *)
Ltac peel S J Hx FIN :=
  let H1 := fresh "H" in let J' := fresh "J" in
  apply seq_inv in Hx as [(?uu & ?lq & ?mq & ?uu & H1 & Hx) | (H1 & _)];
    [ stp2 S J H1 J'; clear J H1; rename J' into J | stp2 S J H1 J'; exact (FIN _ _ J') ].
Ltac peelo S J Lo LoK Hx FIN :=
  let H1 := fresh "H" in let J' := fresh "J" in let L' := fresh "L" in
  apply seq_inv in Hx as [(?uu & ?lq & ?mq & ?uu & H1 & Hx) | (H1 & _)];
    [ stp2 S J H1 J';
      lazymatch type of H1 with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
        let C := fresh in assert (C : nts INT._o s = true) by (vm_compute; reflexivity);
        pose proof (LoK _ _ _ _ _ _ _ Lo C H1) as L'; clear C end;
      clear J Lo H1; rename J' into J; rename L' into Lo
    | stp2 S J H1 J'; exact (FIN _ _ J') ].

Section MC.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
  Notation xs := (exec_stmt function_entry2 ge empty_env).

  (* ==================================================================== *)
  (* set_mario_action, for the cutscene actions, by value                  *)
  (* ==================================================================== *)
  Lemma sma256_val : forall m w z' t m' vr, In w [4872; 4874; 4925] ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action)
      [Vptr bm Ptrofs.zero; Vint (Int.repr w); Vint z'] t m' vr ->
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) m m'
    /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ vr = Vint Int.one /\ IP.st0 bm m'.
  Proof.
    intros m w z' t m' vr Hw H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [mario.f_set_mario_action fn_params] in (fn_params mario.f_set_mario_action) in
    change (fn_params mario.f_set_mario_action) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! mario._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity);
      assert (La : L ! mario._action = Some (Vint (Int.repr w))) by (le_s; reflexivity);
      assert (Lz : L ! mario._actionArg = Some (Vint z')) by (le_s; reflexivity);
      generalize dependent L end.
    intros le0 Hx Lm La Lz. rewrite IF.sma_shape in Hx.
    assert (SW : forall t1 le1 m1 out1,
              xs le0 m (Sswitch (Ebinop Oand (Etempvar mario._action tuint) (Econst_int (Int.repr 448) tint) tuint) IF.sma_sl)
                t1 le1 m1 out1 -> m1 = m /\ out1 = Out_normal /\ IP.PW bm w le1).
    { intros t1 le1 m1 out1 Hsw. inv Hsw.
      match goal with Hev : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
        apply ev_binop in Hev as (v1 & v2 & E1 & E2 & E3) end.
      apply ev_temp in E1. rewrite La in E1. injection E1 as <-. apply ev_const in E2. subst v2.
      cbn in E3. injection E3 as <-.
      match goal with Ha : sem_switch_arg _ _ = Some _ |- _ => cbn in Ha; injection Ha as <- end.
      assert (E : Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 256).
      { clear - Hw. cbn [In] in Hw. repeat (destruct Hw as [<- | Hw]; [vm_compute; reflexivity |]). destruct Hw. }
      match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
        rewrite E, IF.sw_256 in Hx; rename Hx into Hc end.
      unfold IF.smc_arm, IF.sma_sl in Hc. cbn [mario.f_set_mario_action fn_body] in Hc.
      apply seq_inv in Hc as [(ta & lea & ma & tb & Ha & _) | (Ha & _)].
      { exfalso. apply seq_inv in Ha as [(? & ? & ? & ? & _ & Hbk) | (_ & Hn)];
          [apply IF.brk_inv in Hbk as (_ & _ & E'); discriminate E' |]. apply Hn. reflexivity. }
      apply seq_inv in Ha as [(ta & lea & ma & tb & Ha & Hbk) | (Ha & Hn)].
      2: { exfalso. exact (Hn (IP.sl_normal _ _ _ _ _ _ _ _ _ Ha ltac:(vm_compute; reflexivity))). }
      apply IF.brk_inv in Hbk as (-> & -> & ->).
      apply (seq_n lp) in Ha as (tc & lec & mc & td & Hc1 & Hst); [| reflexivity].
      apply call_inv in Hc1 as (tya & tyr & cco & vf & vargs & fd' & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
      rewrite (IF.fun_mario lp H12 _ _ IF.dm_smc _ _ Hsf Hff) in Hcall.
      destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
        as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E' & -> & E1 & C1 & E2 & C2 & E3 & C3).
      injection E' as <- <- <-. apply ev_temp in E1. apply ev_temp in E2. apply ev_temp in E3.
      rewrite Lm in E1. injection E1 as <-. rewrite La in E2. injection E2 as <-. rewrite Lz in E3. injection E3 as <-.
      cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
      assert (Uw : In (Int.unsigned (Int.repr w)) [4872; 4874; 4925]).
      { clear - Hw. cbn [In] in Hw. repeat (destruct Hw as [<- | Hw]; [apply IF.zmem_in; vm_compute; reflexivity |]). destruct Hw. }
      destruct (IF.smc_ok lp bm _ _ _ _ _ _ Uw Hcall) as (-> & ->).
      apply set_inv in Hst as (v' & Ev & -> & -> & _). apply ev_temp in Ev. cbn [set_opttemp] in Ev.
      rewrite PTree.gss in Ev. injection Ev as <-.
      split; [reflexivity | split; [reflexivity |]]. cbn [set_opttemp]. unfold IP.PW.
      split; [le_s; exact Lm | apply PTree.gss]. }
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hsw & Hx) | (Hsw & Hn)].
    2: { exfalso. exact (Hn (proj1 (proj2 (SW _ _ _ _ Hsw)))). }
    destruct (SW _ _ _ _ Hsw) as (-> & _ & P1).
    destruct (IP.sma_tail_val lp H12 bm 0 ltac:(unfold IF.NSL; lia) _ _ _ _ _ _ _ P1 Hx) as (A & B & -> & C).
    destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. auto.
  Qed.

  (* the call, as the handlers make it: the value cells after *)
  Lemma sma256_vs : forall o w le m t le' m' out a s tm y v, In w [4872; 4874; 4925] ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> VS bm a s tm y v m ->
    xs le m (Scall o (Evar INT._set_mario_action (Tfunction [tptr IF.tMSx; tuint; tuint] tuint cc_default))
         [Etempvar INT._m (tptr IF.tMSx); Econst_int (Int.repr w) tint; Econst_int (Int.repr 0) tint]) t le' m' out ->
    VS bm (Int.repr w) Int.zero Int.zero y v m'.
  Proof.
    intros o w le m t le' m' out a s tm y v Hw Lm (_ & _ & _ & V4 & V5) Hx.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (IF.fun_mario lp H12 _ _ IF.dm_sma _ _ Hsf Hff) in Hcall.
    destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
      as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. rewrite Lm in E1. injection E1 as <-.
    apply ev_const in E2. apply ev_const in E3. subst w2 w3.
    cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
    destruct (sma256_val _ _ _ _ _ _ Hw Hcall) as (U & L & _ & S1 & S2).
    split; [exact L |]. split; [exact S1 |]. split; [exact S2 |].
    split; (refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ _); [| eassumption]);
      cbn [size_chunk]; intros i Hi (_ & X); lia.
  Qed.

  (* ==================================================================== *)
  (* closedness, carried along a body's statements                         *)
  (* ==================================================================== *)
  Definition CK (m : mem) (le : temp_env) (m1 : mem) : Prop :=
    forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m1 /\ syms_mapped ge gp' /\ temps_ok gp' le.

  Lemma ck_clk : forall m le m1, CK m le m1 -> CLK lp bm m m1.
  Proof. intros m le m1 H gp A B C. destruct (H gp A B C) as (g & X & Y & Z & _). exists g. auto. Qed.
  Lemma ck_step : forall m le m1 s t le1 m2 out, CK m le m1 -> xs le m1 s t le1 m2 out -> CK m le1 m2.
  Proof.
    intros m le m1 s t le1 m2 out H Hx gp A B C. destruct (H gp A B C) as (g & X & Y & Z & T).
    assert (EM : env_mapped g empty_env) by (intros x b ty Hl; rewrite PTree.gempty in Hl; discriminate Hl).
    destruct (proj1 (exec_closed ge) _ _ _ _ _ _ _ _ Hx g Y Z EM T) as (g' & I1 & Y' & T' & _).
    exists g'. split.
    - intros b Hb. specialize (X b Hb). destruct (g b) as [[b1 d] |] eqn:E; [| congruence].
      rewrite (I1 _ _ _ E). discriminate.
    - split; [exact Y' |]. split; [exact (syms_incr ge _ _ I1 Z) | exact T'].
  Qed.
  Lemma ck_init : forall m f vargs le, bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le ->
    (forall v, In v vargs -> match v with Vptr b _ => b = bm \/ b = pb | _ => True end) -> CK m le m.
  Proof.
    intros m f vargs le Hb Hv gp A B C. exists gp. split; [auto |]. split; [exact A |]. split; [exact B |].
    refine (bind_ok gp _ _ _ _ (create_undef_ok gp _) _ Hb).
    apply Forall_forall. intros v Hin. pose proof (Hv v Hin) as X.
    destruct v; try constructor. apply vok_mk_ptr. apply (closed_mapped_flat _ _ _ A).
    destruct X as [-> | ->]; [exact C | exact (B _ _ Hpb)].
  Qed.

  (* ==================================================================== *)
  (* THE AUDIO STEP                                                        *)
  (* ==================================================================== *)
  Section AUDIO.
  Hypothesis Hlsf : AudioInv.ls_frame_ai lp.
  Notation afip := (AudioWire.afi lp CapAudio.cap_ids).

  Ltac ids_ai :=
    let g := fresh "g" in let Hg := fresh "Hg" in
    intros g Hg; cbn [CensusV2.mem_id existsb] in Hg;
    repeat (apply orb_true_iff in Hg as [Hg | Hg];
            [ apply Pos.eqb_eq in Hg; subst g; assumption | ]);
    discriminate Hg.
  Ltac ai_sym q LO f gt ids :=
    refine (AudioWire.afi_of_body lp CapAudio.cap_ids q _ f LO _ _);
    [ vm_compute; reflexivity
    | apply (AudioWire.afi_body lp CapAudio.cap_ids gt ids f); [ vm_compute; reflexivity | ids_ai ] ].

  Lemma ai_play_music : afip AX._play_music.
  Proof.
    pose proof (AudioWire.ai_play_seq lp H12 Hlsf). pose proof (AudioWire.ai_stop_bgm lp H12 Hlsf).
    ai_sym AX.prog (linked12_LO_audio_external lp H12) AX.f_play_music (@nil (ident * ident))
      [AX._seq_player_play_sequence; AX._stop_background_music].
  Qed.
  Lemma ai_play_cap_music : afip SI._play_cap_music.
  Proof.
    pose proof ai_play_music. pose proof (AudioWire.ai_stop_bgm lp H12 Hlsf).
    ai_sym SI.prog (linked12_LO_sound_init lp H12) SI.f_play_cap_music (@nil (ident * ident))
      [AX._play_music; AX._stop_background_music].
  Qed.

  (* a call that changes only cap_ids' globals and keeps AudioInv *)
  Lemma aud_step : forall m00 m m' c, OUT lp bm False m00 m c -> CLK lp bm m m' ->
    BodyFrame.Q2 (CapAudio.ak lp CapAudio.cap_ids) m m' -> AudioInv.AudioInv ge m' -> OUT lp bm False m00 m' c.
  Proof.
    intros m00 m m' c (K0 & FW & (CS & SK) & HF & c' & Hc & HM) HK HQ AI1.
    destruct (at_ lp bm pb Hpb m FW CS) as (km & (Hkm & Hmo & Hcl)).
    assert (NG : forall id b, Genv.find_symbol ge id = Some b -> CensusV2.mem_id id CapAudio.cap_ids = false ->
              ~ LsContract.gblk ge CapAudio.cap_ids b).
    { intros id b Hs N (g & Hin & Hg).
      assert (g = id) by (eapply Genv.genv_vars_inj; [exact Hg | exact Hs]). subst g.
      assert (T : CensusV2.mem_id id CapAudio.cap_ids = true)
        by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]).
      rewrite T in N. discriminate N. }
    assert (LB : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z).
    { intros ch z. apply (BodyFrame.Q2_load _ _ _ HQ). intros i _. unfold CapAudio.ak.
      apply (NG _ _ Hbm). vm_compute. reflexivity. }
    assert (LP : forall ch z, Mem.load ch m' pb z = Mem.load ch m pb z).
    { intros ch z. apply (BodyFrame.Q2_load _ _ _ HQ). intros i _. unfold CapAudio.ak.
      apply (NG _ _ Hpb). vm_compute. reflexivity. }
    assert (Nbp : bm <> pb) by exact (IF.bm_pb lp bm pb Hbm Hpb).
    pose proof FW as (_ & _ & _ & _ & HFF & _ & HAW & HLW).
    assert (HH : ffw_hh m' pb (Ptrofs.repr (km * 608))).
    { pose proof HFF as (_ & (d & F) & _). pose proof (ff_Lo _ _ _ _ F) as Lo.
      change FFW_OBJ with 136 in Lo. rewrite Hmo in Lo. injection Lo as E1 E2.
      destruct (ff_HH _ _ _ _ F) as (h & Lh & Eh). rewrite <- E1, <- E2 in Lh.
      exists h. rewrite LP. split; [exact Lh |]. exact Eh. }
    assert (LD : forall ch b z, ~ HoleX.chg lp CapAudio.cap_ids b -> (b <> bm \/ HoleX.hzi z (size_chunk ch)) ->
               HoleX.ozx pb (Ptrofs.repr (km * 608)) 56 0 b z (size_chunk ch) -> Mem.load ch m' b z = Mem.load ch m b z).
    { intros ch b z Hcg _ _. apply (BodyFrame.Q2_load _ _ _ HQ). intros j _ G. apply Hcg. right. exact G. }
    assert (PM : forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p) by exact (BodyFrame.Q2_perm _ _ _ HQ).
    assert (NB : Ple (Mem.nextblock m) (Mem.nextblock m')) by exact (proj1 (proj2 HQ)).
    assert (XGok : forallb (fun id => negb (existsb (Pos.eqb id) HoleX.safe_ids)
                                      || existsb (Pos.eqb id) HoleX.warp_ids) CapAudio.cap_ids = true)
      by (vm_compute; reflexivity).
    assert (OWL : 36 <= 56 /\ 0 <= 0 /\ 56 + 0 <= 56) by lia.
    assert (HAU : aud_w ge m') by (apply AudioInv.aud_w_eq; exact AI1).
    assert (LO : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pb (Ptrofs.repr (km * 608)))) by exact Hmo.
    assert (HWW : warp_w ge m').
    { assert (XN : forallb (fun id => negb (existsb (Pos.eqb id) HoleX.warp_ids)) CapAudio.cap_ids = true)
        by (vm_compute; reflexivity).
      eapply HoleX.hx_warp_nw with (XG := CapAudio.cap_ids) (m := m) (m' := m') (ob := pb)
        (oo0 := Ptrofs.repr (km * 608)) (ow := 56) (wl := 0); eassumption. }
    assert (HCT : cut_w ge m').
    { assert (XN : existsb (Pos.eqb camera._sObjectCutscene) CapAudio.cap_ids = false) by (vm_compute; reflexivity).
      eapply HoleX.hx_cut_nw with (XG := CapAudio.cap_ids) (m := m) (m' := m') (ob := pb)
        (oo0 := Ptrofs.repr (km * 608)) (ow := 56) (wl := 0); eassumption. }
    split.
    { apply (MarioFoot.MFt_trans _ _ _ _ _ K0).
      refine (MarioFoot.mft_mono False False False True _ _ _ _ (fun X => X) (fun _ => Logic.I) (proj1 (_ : MarioFoot.MFt ge bm m m' /\ MarioFoot.MF ge bm m m'))). eapply HoleX.hx_MFt with (XG := CapAudio.cap_ids) (m := m) (m' := m') (ob := pb)
        (oo0 := Ptrofs.repr (km * 608)) (ow := 56) (wl := 0);
        lazymatch goal with
        | |- MarioFoot.mf_freet _ = true => vm_compute; reflexivity
        | |- _ \/ _ => left; vm_compute; reflexivity
        | _ => eassumption
        end. }
    split.
    { eapply HoleX.hx_fworld with (XG := CapAudio.cap_ids) (m := m) (m' := m') (ob := pb)
        (oo0 := Ptrofs.repr (km * 608)) (ow := 56) (wl := 0); eassumption. }
    split.
    { split.
      - refine (coll_slots_ext bm m m' _ _ CS); [intros o _; apply LB |].
        intros mb mo i L _. rewrite LO in L. injection L as <- <-. apply LP.
      - intros y fh Ly Lf. rewrite LB in Ly, Lf. exact (SK y fh Ly Lf). }
    split.
    { destruct HF as [N | F]; [left; unfold floor_null in *; rewrite LB; exact N | right].
      eapply HoleX.hx_fresh with (XG := CapAudio.cap_ids) (m := m) (m' := m') (ob := pb)
        (oo0 := Ptrofs.repr (km * 608)) (ow := 56) (wl := 0); eassumption. }
    exists c'. split; [| exact HM].
    destruct Hc as (C1 & C2 & C3 & C4 & C5 & C6 & bo & oo & C7 & C8).
    change OFS_MARIOOBJ with 136 in C7. change Mptr with Mint32 in C7. rewrite Hmo in C7. injection C7 as <- <-.
    do 6 (split; [rewrite LB; assumption |]).
    exists pb, (Ptrofs.repr (km * 608)). split; [change Mptr with Mint32; rewrite LB; exact Hmo | rewrite LP; exact C8].
  Qed.

  Lemma aud_oth : forall k m0 m m', BodyFrame.Q2 (CapAudio.ak lp CapAudio.cap_ids) m m' -> OTH bm pb k m0 m -> OTH bm pb k m0 m'.
  Proof.
    intros k m0 m m' HQ (O & A & B).
    assert (NG : forall id b, Genv.find_symbol ge id = Some b -> CensusV2.mem_id id CapAudio.cap_ids = false ->
              forall ch z, Mem.load ch m' b z = Mem.load ch m b z).
    { intros id b Hs N ch z. apply (BodyFrame.Q2_load _ _ _ HQ). intros i _. unfold CapAudio.ak. intros (g & Hin & Hg).
      assert (g = id) by (eapply Genv.genv_vars_inj; [exact Hg | exact Hs]). subst g.
      assert (T : CensusV2.mem_id id CapAudio.cap_ids = true)
        by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]).
      rewrite T in N. discriminate N. }
    split; [| split; [intros d D | intros km j A1 R1 N1 N2]].
    - intros km ch d A1 R1 R2. rewrite (NG _ _ Hpb ltac:(vm_compute; reflexivity)). exact (O km ch d A1 R1 R2).
    - rewrite (NG _ _ Hbm ltac:(vm_compute; reflexivity)). exact (A d D).
    - rewrite (NG _ _ Hpb ltac:(vm_compute; reflexivity)). exact (B km j A1 R1 N1 N2).
  Qed.

  (* ==================================================================== *)
  (* THE ROW                                                               *)
  (* ==================================================================== *)
  Theorem cap_both : forall km k ty m t m' vr c,
      NoAImpliesNoFlyLinked.mem_ok_lp bm MWF m -> fworld lp bm m -> mpi_in bm m -> FR bm m -> AT bm pb km m ->
      IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
      In (Int.unsigned ty, INT._interact_cap) IF.live_h -> NoAImpliesNoFlyLinked.mem_ok_lp bm MWF m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m (Internal INT.f_interact_cap) [Vptr bm Ptrofs.zero; Vint ty; Vptr pb (Ptrofs.repr (k * 608))] t m' vr ->
      OUT lp bm False m m' c /\ OTH bm pb k m m'.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev.
    pose proof HA as (Hkm & Hmo & Hcl). pose proof HIn as (CS & SK).
    pose proof (w_gn lp bm m FW) as Hgn. pose proof (w_held lp bm m FW) as Hhe. pose proof (w_ridden lp bm m FW) as Hri.
    pose proof (w_act lp bm m FW) as Hac.
    pose proof (IP.coll_ne pb km m Hcl k Hk) as Nk.
    pose proof (proj1 Hk) as Hkr. pose proof (bx1 k (proj1 Hkr)) as B1.
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & _).
    assert (V0 : VS bm (c_action c) (c_state c) (c_timer c) (c_posy c) (c_vely c) m) by (repeat split; assumption).
    set (PX := fun o : Z => km * 608 <= o < km * 608 + 608).
    assert (HP : forall o, PX o -> km * 608 <= o < km * 608 + 608) by auto.
    assert (KNP : forall x z, MpiVal.KV bm pb PX x z -> MpiVal.KV bm pb (fun _ => False) x z).
    { intros x z K. apply (Mem.unchanged_on_implies _ _ _ _ K). intros b0 o0 [X | (_ & [])] _. left. exact X. }
    (* the globals-only callees *)
    assert (KGS : forall BX (m0 : mem), GN lp m0 -> forall KX, incl KX AUD -> forall g, In g vgc -> IF.KG lp bm pb km m0 KX BX g).
    { intros BX m0 G0 KX IX.
      assert (Kps : IF.KG lp bm pb km m0 KX BX INT._play_sound)
        by (apply (IF.kg_ps lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX]).
      assert (Kv : IF.KG lp bm pb km m0 KX BX INT._virtual_to_segmented).
      { intros b fd Hs Hf X m1 va t1 m2 vr1 HQ H.
        rewrite (IF.fun_tu lp _ _ _ (linked12_LO_memory lp H12) dm_v2s _ _ Hs Hf) in H.
        refine (IF.gw_body lp bm pb km m0 KX BX _ _ _ [] memory.f_virtual_to_segmented eq_refl ltac:(vm_compute; reflexivity) _ X m1 va t1 m2 vr1 HQ H);
          first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX | intros g []]. }
      assert (Kg : IF.KG lp bm pb km m0 KX BX INT._get_mario_cap_flag).
      { intros b fd Hs Hf X m1 va t1 m2 vr1 HQ H.
        rewrite (IF.fun_int lp H12 _ _ dm_gmcf _ _ Hs Hf) in H.
        refine (IF.gw_body lp bm pb km m0 KX BX _ _ _ [INT._virtual_to_segmented] INT.f_get_mario_cap_flag eq_refl ltac:(vm_compute; reflexivity) _ X m1 va t1 m2 vr1 HQ H);
          first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX | intros g [<- | []]; exact Kv]. }
      intros g [<- | [<- | []]]; assumption. }
    assert (VGS : forall g, In g vgc -> VG lp bm pb PX g).
    { intros g Hg. apply (vg_of_kg lp bm pb Hbm Hpb PX km g Hkm HP). intros m0 G0.
      exact (KGS 1 m0 G0 [] (incl_nil_l _) g Hg). }
    (* the footprint side of a step *)
    set (HQ := fun (le : temp_env) (m1 : mem) => IF.PT bm pb km m (- 1 - k) c_cap k le /\ IF.Inv lp bm pb km m AUD (- 1 - k) m1 /\ CK m le m1).
    assert (ST1 : forall le m1 s t1 le1 m2 out, HQ le m1 -> IF.hw_chk c_cap s = true -> xs le m1 s t1 le1 m2 out -> HQ le1 m2).
    { intros le m1 s t1 le1 m2 out (P & I1 & K) Hs Hx.
      destruct (IF.hw_walk lp H12 bm pb km m AUD (- 1 - k) Hbm Hpb Hkm Hgn Hmo Hcl (incl_refl _) B1 Hhe Hri Hac
                  c_cap k (Mem.load Mint32 m1 bm 164)
                  ltac:(intros g []) ltac:(intros g [<- | []]; apply (IF.sma_ks lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact Hgn | exact Hmo | exact Hcl | exact (incl_refl _) | exact B1 | exact Hhe | exact Hri | exact Hac])
                  ltac:(intros g []) (KGS (- 1 - k) m Hgn AUD (incl_refl _))
                  _ _ _ _ _ _ _ _ Hx eq_refl Hs P (conj I1 eq_refl)) as ((I2 & _) & P2).
      split; [exact P2 | split; [exact I2 | exact (ck_step _ _ _ _ _ _ _ _ K Hx)]]. }
    (* the value side of a step *)
    assert (ST2 : forall le m1 s t1 le1 m2 out, le ! INT._m = Some (Vptr bm Ptrofs.zero) -> GN lp m1 ->
              vk_chk vgc [] s = true -> xs le m1 s t1 le1 m2 out -> MpiVal.KV bm pb PX m1 m2).
    { intros le m1 s t1 le1 m2 out L G Hs Hx.
      exact (proj1 (vk_walk lp H12 bm pb Hbm Hpb PX vgc [] VGS ltac:(intros g []) _ _ _ _ _ _ _ Hx Hs L G)). }
    set (J1 := fun (le : temp_env) (m1 : mem) => HQ le m1 /\ MpiVal.KV bm pb PX m m1).
    set (J2 := fun (le : temp_env) (m1 : mem) => HQ le m1 /\ (MpiVal.KV bm pb PX m m1
                 \/ (talk (c_action c) = true /\ VS bm (Int.repr 4925) Int.zero Int.zero (c_posy c) (c_vely c) m1))).
    assert (HG : forall le m1, HQ le m1 -> GN lp m1).
    { intros le m1 (_ & I1 & _). exact (Ple_trans _ _ _ Hgn (Mem.unchanged_on_nextblock _ _ _ (proj1 I1))). }
    assert (S1 : forall le m1 s t1 le1 m2 out, J1 le m1 -> IF.hw_chk c_cap s = true -> vk_chk vgc [] s = true ->
              xs le m1 s t1 le1 m2 out -> J1 le1 m2).
    { intros le m1 s t1 le1 m2 out (A & B) Hs1 Hs2 Hx. split; [exact (ST1 _ _ _ _ _ _ _ A Hs1 Hx) |].
      exact (kv_trans _ _ _ _ _ _ B (ST2 _ _ _ _ _ _ _ (proj1 (proj1 A)) (HG _ _ A) Hs2 Hx)). }
    assert (S2 : forall le m1 s t1 le1 m2 out, J2 le m1 -> IF.hw_chk c_cap s = true -> vk_chk vgc [] s = true ->
              xs le m1 s t1 le1 m2 out -> J2 le1 m2).
    { intros le m1 s t1 le1 m2 out (A & B) Hs1 Hs2 Hx. split; [exact (ST1 _ _ _ _ _ _ _ A Hs1 Hx) |].
      pose proof (ST2 _ _ _ _ _ _ _ (proj1 (proj1 A)) (HG _ _ A) Hs2 Hx) as K.
      destruct B as [B | (T & B)]; [left; exact (kv_trans _ _ _ _ _ _ B K) | right].
      split; [exact T | exact (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ K) B)]. }
    assert (J12 : forall le m1, J1 le m1 -> J2 le m1) by (intros le m1 (A & B); split; [exact A | left; exact B]).
    (* the finish *)
    assert (FIN : forall le m1, J2 le m1 -> OUT lp bm False m m1 c /\ OTH bm pb k m m1).
    { intros le m1 ((P & I0 & K) & X). split; [| exact (oth_inv lp bm pb Hbm Hpb km k m m1 (proj1 Hkr) FW HA I0)].
      pose proof (IF.inv_wide lp bm pb km m AUD (- 1 - k) m1 (proj1 (Z.leb_le _ _) B1) I0) as I1. destruct X as [B | (T & (W1 & W2 & W3 & W4 & W5))]); pose proof (ck_clk _ _ _ K) as HK.
      - exact (fin_kv lp bm pb Hbm Hpb PX km m m1 c HA FW HIn HF Hc I1 HK (fun o H => H) B).
      - refine (fin_other lp bm pb Hbm Hpb km m m1 c (Int.repr 4925) Int.zero Int.zero (c_vely c)
                  HA FW HIn HF Hc I1 HK W1 W2 W3 W4 W5 _ _ _).
        + apply cut_used. cbn. tauto.
        + apply talk_move; [exact Hb | exact (Hac _ C1) | exact T | cbn; tauto].
        + intros I. exfalso. vm_compute in I. destruct I as [I | [I | []]]; discriminate I. }
    (* the entry *)
    destruct (IF.fentry_r lp _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hbp & Hx & _).
    pose proof (ck_init m _ _ _ Hbp (h_args bm pb ty k)) as K0.
    let p := eval cbv [INT.f_interact_cap fn_params] in (fn_params INT.f_interact_cap) in
    change (fn_params INT.f_interact_cap) with p in Hbp.
    cbn [bind_parameter_temps] in Hbp. injection Hbp as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity);
      assert (Lo : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608)))) by (le_s; reflexivity);
      generalize dependent L end.
    intros le0 K0 Hx Lm Lo.
    assert (J0 : J1 le0 m).
    { split; [| apply kv_refl]. split; [| split; [apply IF.Inv_refl | exact K0]].
      apply IF.pt_gen; [exact Hkm | exact Lm | intros v Hv; right; split; [exact (own1 pb km m k (proj1 Hkr) Hk) |]; rewrite Lo in Hv; injection Hv as <-; reflexivity | intros y w []]. }
    pose proof (fun le1 m1 H => FIN le1 m1 (J12 le1 m1 H)) as FIN1.
    cbv [INT.f_interact_cap fn_body] in Hx.
    assert (OK : forall le1 m1 t1 le2 m2 out2, J1 le1 m1 -> le1 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608))) ->
              xs le1 m1 cp_in t1 le2 m2 out2 -> OUT lp bm False m m2 c /\ OTH bm pb k m m2).
    { clear Hx J0 K0 Lm Lo le0 le' out Hev t vr m'.
      intros le1 m1 t1 le2 m2 out2 JJ Lo Hx. cbv [cp_in INT.f_interact_cap fn_body] in Hx.
      (* m->interactObj = o *)
      apply (seq_n lp) in Hx as (t3 & le3 & m3 & t4 & A & Hx); [| reflexivity].
      stp2 S1 JJ A J3.
      destruct (IP.st_mf lp bm _ _ _ IF.tObjx _ 120 Mint32 _ _ _ _ (IP.fo_io lp H12) eq_refl ltac:(lia)
                  (proj1 (proj1 (proj1 JJ))) A) as (-> & _ & _). clear JJ A.
      (* o->oInteractStatus *)
      apply (seq_n lp) in Hx as (t5 & le5 & m5 & t6 & A & Hx); [| reflexivity].
      assert (J5 : J1 le5 m5).
      { split; [stp1 ST1 (proj1 J3) A X1; exact X1 |].
        destruct (IP.st_raw lp H12 pb _ _ _ _ tint 43 _ Mint32 k _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkr Lo A)
          as (_ & _ & v2 & v & _ & _ & S).
        refine (kv_trans _ _ _ _ _ _ (proj2 J3) _).
        apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). change IF.SLOT with 608. change IF.NSL with 240 in Hkr.
        cbn [size_chunk]. intros i Hi [(E & _) | (_ & X)];
          [exact (IF.bm_pb lp bm pb Hbm Hpb (eq_sym E)) | unfold PX in X; lia]. }
      clear J3 A Lo.
      peel S1 J5 Hx FIN1. peel S1 J5 Hx FIN1. peel S1 J5 Hx FIN1. peel S1 J5 Hx FIN1.
      (* the action *)
      apply (seq_n lp) in Hx as (t7 & le7 & m7 & t8 & A & Hx); [| vm_compute; reflexivity].
      assert (J7 : J2 le7 m7).
      { split; [stp1 ST1 (proj1 J5) A X1; exact X1 |].
        match type of J5 with J1 ?l ?mm => rename l into leA; rename mm into mA end.
        pose proof (proj1 (proj1 (proj1 J5))) as LmA.
        pose proof (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ (proj2 J5)) V0) as VA.
        apply (seq_n lp) in A as (t9 & le9 & m9 & t10 & T & A); [| vm_compute; reflexivity].
        stp2 S1 J5 T J9.
        assert (TT : forall b, le9 ! INT._t'2 = Some b -> bool_val b tint m9 = Some true -> talk (c_action c) = true).
        { apply (seq_n lp) in T as (ta & lea & ma & tb & A1 & T); [| reflexivity].
          apply set_inv in A1 as (w & Ew & -> & -> & _).
          pose proof (IF.ev_mf lp bm _ _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) LmA Ew) as Lw.
          rewrite (proj1 VA) in Lw. injection Lw as <-. clear Ew.
          apply if_inv in T as (vv & b & Ev & Bv & T).
          match type of Ev with eval_expr _ _ ?L _ _ _ => assert (L8 : L ! INT._t'8 = Some (Vint (c_action c))) by apply PTree.gss end.
          mask Ev (Int.repr 4194304) L8.
          apply bv_int in Bv; [| right; reflexivity]. subst b. unfold talk.
          destruct (Int.eq (Int.and (c_action c) (Int.repr 4194304)) Int.zero); cbn [negb orb] in T |- *; [| intros; reflexivity].
          apply (seq_n lp) in T as (tc & lec & mc & td & A1 & T); [| reflexivity].
          apply set_inv in A1 as (w & Ew & -> & -> & _).
          match type of Ew with eval_expr _ _ ?L _ _ _ => assert (LmB : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; exact LmA) end.
          pose proof (IF.ev_mf lp bm _ _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) LmB Ew) as Lw.
          rewrite (proj1 VA) in Lw. injection Lw as <-. clear Ew LmB.
          apply set_inv in T as (w & Ew & -> & -> & _). apply ev_castb in Ew as (w1 & Ew & Cw).
          match type of Ew with eval_expr _ _ ?L _ _ _ => assert (L9 : L ! INT._t'9 = Some (Vint (c_action c))) by apply PTree.gss end.
          rewrite (ev_eqc _ _ _ _ _ _ _ L9 Ew) in Cw.
          intros b Hbv Bv. rewrite PTree.gss in Hbv. injection Hbv as <-.
          destruct (Int.eq (c_action c) (Int.repr 67109952)); [reflexivity |].
          cbn in Cw. injection Cw as <-. cbn in Bv. discriminate Bv. }
        apply if_inv in A as (vv & b & Ev & Bv & A). apply ev_temp in Ev. destruct b.
        - right. split; [exact (TT _ Ev Bv) |].
          apply (seq_n lp) in A as (tc & lec & mc & td & A1 & A); [| reflexivity].
          stp2 S1 J9 A1 JC.
          exact (sma256_vs _ 4925 _ _ _ _ _ _ _ _ _ _ _ ltac:(cbn; tauto) (proj1 (proj1 (proj1 JC)))
                   (vs_kv bm pb _ _ _ _ _ _ _ (KNP _ _ (proj2 JC)) V0) A).
        - left. stp2 S1 J9 A JC. exact (proj2 JC). }
      clear J5 A.
      peel S2 J7 Hx FIN. peel S2 J7 Hx FIN.
      (* the music *)
      pose proof (FIN _ _ J7) as O7.
      match type of J7 with J2 ?l ?mm => rename l into leB; rename mm into mB end.
      assert (MU : forall t9 le9 m9 out9, xs leB mB
                (Sifthenelse (Ebinop One (Etempvar INT._capMusic tushort) (Econst_int (Int.repr 0) tint) tint)
                   (Scall None (Evar INT._play_cap_music (Tfunction (tushort :: nil) tvoid cc_default))
                      (Etempvar INT._capMusic tushort :: nil)) Sskip) t9 le9 m9 out9 -> OUT lp bm False m m9 c /\ OTH bm pb k m m9).
      { intros t9 le9 m9 out9 H. apply if_inv in H as (vv & b & _ & _ & H). destruct b.
        2: { apply skip_inv in H as (-> & _). exact O7. }
        apply call_inv in H as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
        cbn in Hcf. injection Hcf as <- <- <-.
        destruct (CollWalk.evf ge mB leB _ _ vf Evf eq_refl) as (bf & Hsf & ->).
        destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & _ & CC1).
        injection E as <-.
        assert (N : exists i, u1 = Vint i).
        { cbn [typeof] in CC1. unfold sem_cast in CC1. cbn in CC1. destruct w1; try discriminate CC1. injection CC1 as <-. eauto. }
        destruct N as (i & ->).
        assert (HK : CLK lp bm mB m9)
          by (refine (clk_call lp bm pb Hpb _ _ _ _ _ _ Hcall _); intros v [<- | []]; exact I).
        assert (AI0 : AudioInv.AudioInv ge mB)
          by (apply AudioInv.aud_w_eq; exact (lvl_w_aud ge mB (w_lvl lp bm mB (proj1 (proj2 (proj1 O7)))))).
        assert (Hfp : Genv.find_funct_ptr ge bf = Some fd)
          by (rewrite <- Genv.find_funct_find_funct_ptr; exact Hff).
        destruct (ai_play_cap_music bf fd Hsf Hfp _ _ _ _ _ Hcall AI0) as (HQ2 & AI1).
        split; [exact (aud_step m mB m9 c (proj1 O7) HK HQ2 AI1)|]. exact (aud_oth k m mB m9 HQ2 (proj2 O7)). }
      apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & H & Hr) | (H & _)]; [| exact (MU _ _ _ _ H)].
      apply ret_inv in Hr as (-> & _). exact (MU _ _ _ _ H). }
    (* the head: the flag, and the test *)
    assert (LoK : forall le1 m1 s t1 le2 m2 out2, le1 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608))) ->
              nts INT._o s = true -> xs le1 m1 s t1 le2 m2 out2 -> le2 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * 608)))).
    { intros le1 m1 s t1 le2 m2 out2 L N H. rewrite (nts_keep _ _ _ _ _ _ _ _ _ INT._o H N). exact L. }
    peelo S1 J0 Lo LoK Hx FIN1. peelo S1 J0 Lo LoK Hx FIN1. peelo S1 J0 Lo LoK Hx FIN1.
    match type of J0 with J1 ?l ?mm => rename l into leH; rename mm into mH end.
    assert (IFS : forall t9 le9 m9 out9, xs leH mH (match fn_body INT.f_interact_cap with
              | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence a _))) => a | _ => Sskip end) t9 le9 m9 out9 ->
              OUT lp bm False m m9 c /\ OTH bm pb k m m9).
    { intros t9 le9 m9 out9 H. cbv [INT.f_interact_cap fn_body] in H.
      peelo S1 J0 Lo LoK H FIN1.
      apply if_inv in H as (vv & b & _ & _ & H). destruct b.
      - exact (OK _ _ _ _ _ _ J0 Lo H).
      - apply skip_inv in H as (-> & _). exact (FIN1 _ _ J0). }
    apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & H & Hr) | (H & _)]; [| exact (IFS _ _ _ _ H)].
    apply ret_inv in Hr as (-> & _). exact (IFS _ _ _ _ H).
  Qed.
  Theorem cap_row : hrow lp bm pb MWF False INT._interact_cap INT.f_interact_cap.
  Proof. intros km k ty m t m' vr c A B C D E F G H I J K L. exact (proj1 (cap_both km k ty m t m' vr c A B C D E F G H I J K L)). Qed.
  Lemma cap_oth : hrowO lp bm pb MWF INT._interact_cap INT.f_interact_cap.
  Proof. intros km k ty m t m' vr c A B C D E F G H I J K L. exact (proj2 (cap_both km k ty m t m' vr c A B C D E F G H I J K L)). Qed.
  End AUDIO.
End MC.
