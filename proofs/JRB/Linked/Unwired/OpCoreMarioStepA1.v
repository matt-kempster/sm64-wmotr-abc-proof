(* OpCoreMarioStepA1.v -- 70-TU `ClightBigstep` Contract for `MS.f_perform_ground_quarter_step`
   (unconditional `rwr_preserves_y` + exact lower/upper wall, `find_floor`, `vec3f_find_ceil`
   witness chain + full framing preserving `flags/action/faceAngle/vel/forwardVel/slideVel/waterLevel/marioObj`
   + exact 2-case `pos`/`floor`/`floorHeight` update). 0 Admitted. *)
From Coq Require Import Bool ZArith Reals List Lia. Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkFull OpSurfaceCollision OpMarioStep OpQuarterStepAndPlatform OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightRwrCore OpClightAirQStepBody OpClightKinematicSteps OpCoreSurfCollA OpCoreSurfCollC OpCoreMarioStep0 OpCoreMarioStepA0.
Local Open Scope Z_scope.
Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog prog_comp_env jrb_linked_full_70.
Module M := mario. Module MS := mario_step. Module MU := math_util. Module SC := surface_collision.

Local Ltac a1_inv_e :=
  repeat match goal with
  | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
  | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end]
  end.

Local Ltac a1_clean_cast :=
  repeat match goal with
  | Hcs : Cop.sem_cast (Vsingle _) _ tfloat _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast] in Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tarray tptr Archi.ptr64] in Hcs; inv Hcs
  | Hcs : Cop.sem_cast (Vptr _ _) _ (Tpointer _ _) _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast tarray tptr Archi.ptr64] in Hcs; inv Hcs
  end.

Local Ltac a1_resolve_call fid Hsym Hfd :=
  lazymatch goal with Hf : eval_expr _ _ _ _ (Evar fid _) ?vf, Hff : Genv.find_funct _ ?vf = Some _ |- _ =>
    inv Hf; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar fid _) _ _ _ |- _ => inv Hl; [lazymatch goal with E : _ ! fid = Some _ |- _ => repeat (rewrite PTree.gso in E by cl_ident_neq); rewrite PTree.gempty in E; discriminate E end |] end;
    lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; try (lazymatch goal with Ham_ : access_mode _ = _ |- _ => cbn [typeof access_mode tptr tfloat tarray tshort tint] in Ham_; discriminate Ham_ end) end;
    lazymatch goal with Hs : Genv.find_symbol _ fid = Some _ |- _ => rewrite Hsym in Hs; inv Hs end;
    rewrite Hfd in Hff; inv Hff end;
  lazymatch goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [typeof Cop.classify_fun] in Hcf; inv Hcf end.

(* 1. 70-TU `MS.f_perform_ground_quarter_step`: Full Framing + Exact Witness Chain *)
Definition gq_bm_preserved (ge : genv) (m : mem) (bm b_ip : block) (b : block) (o : Z) : Prop :=
  Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b /\
  (b <> bm \/ o < 60 \/ (72 <= o < 96) \/ (100 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o).

Theorem op_core70_perform_ground_quarter_step_exact :
  forall lp m bm b_ip b_nc act px py pz t mq vq,
    jrb_linked_full_70 lp -> let ge := globalenv lp in
    Ple (Genv.genv_next ge) (Mem.nextblock m) -> b_ip <> bm ->
    Mem.valid_block m bm -> Mem.valid_block m b_ip -> Mem.valid_block m b_nc ->
    ~ is_sc_counter_sym ge bm -> ~ is_sc_counter_sym ge b_ip ->
    Genv.find_symbol ge SC._gNumCalls = Some b_nc ->
    Mem.load Mfloat32 m bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m bm 68 = Some (Vsingle pz) ->
    Mem.load Mint32 m bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    (exists x_ip, Mem.load Mfloat32 m b_ip 0 = Some (Vsingle x_ip)) ->
    Mem.load Mfloat32 m b_ip 4 = Some (Vsingle py) ->
    (exists z_ip, Mem.load Mfloat32 m b_ip 8 = Some (Vsingle z_ip)) ->
    eval_funcall function_entry2 ge m (Internal MS.f_perform_ground_quarter_step) [Vptr bm Ptrofs.zero; Vptr b_ip Ptrofs.zero] t mq vq ->
    t = E0 /\ Mem.valid_block mq bm /\ Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m mq /\
    exists m_al1 m_al2 bcl bfl m_l m_u m_ff m_vfc x_l z_l x_u z_u fh v_ceil px' py' pz',
      ~ Mem.valid_block m bcl /\ ~ Mem.valid_block m bfl /\
      Mem.alloc m 0 4 = (m_al1, bcl) /\ Mem.alloc m_al1 0 4 = (m_al2, bfl) /\
      (exists v_lw, eval_funcall function_entry2 ge m_al2 (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_ip Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 1106247680)); Vsingle (Float32.of_bits (Int.repr 1103101952))] E0 m_l v_lw) /\
      Mem.load Mfloat32 m_l b_ip 0 = Some (Vsingle x_l) /\ Mem.load Mfloat32 m_l b_ip 4 = Some (Vsingle py) /\ Mem.load Mfloat32 m_l b_ip 8 = Some (Vsingle z_l) /\
      (exists v_uw, eval_funcall function_entry2 ge m_l (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_ip Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 1114636288)); Vsingle (Float32.of_bits (Int.repr 1112014848))] E0 m_u v_uw) /\
      Mem.load Mfloat32 m_u b_ip 0 = Some (Vsingle x_u) /\ Mem.load Mfloat32 m_u b_ip 4 = Some (Vsingle py) /\ Mem.load Mfloat32 m_u b_ip 8 = Some (Vsingle z_u) /\
      eval_funcall function_entry2 ge m_u (Internal SC.f_find_floor) [Vsingle x_u; Vsingle py; Vsingle z_u; Vptr bfl Ptrofs.zero] E0 m_ff (Vsingle fh) /\
      eval_funcall function_entry2 ge m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_ip Ptrofs.zero; Vsingle fh; Vptr bcl Ptrofs.zero] E0 m_vfc v_ceil /\
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_u /\
      Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff /\
      Mem.load Mfloat32 mq bm 60 = Some (Vsingle px') /\ Mem.load Mfloat32 mq bm 64 = Some (Vsingle py') /\ Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz') /\
      ((px' = px /\ py' = py /\ pz' = pz /\ Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m mq) \/
       (px' = x_u /\ (py' = py \/ py' = fh) /\ pz' = z_u /\
        exists v_fl, Mem.load Mptr m_ff bfl 0 = Some v_fl /\ v_fl <> Vnullptr /\
          Mem.load Mptr mq bm 104 = Some (Val.load_result Mptr v_fl) /\ Mem.load Mfloat32 mq bm 112 = Some (Vsingle fh))).
Proof.
  intros lp m bm b_ip b_nc act px py pz t mq vq H70 ge Hnb_ge Hip_bm Hvb_bm Hvb_ip Hvb_nc Hbm_nsc Hip_nsc Hsym_nc Hpx Hpy Hpz Hact Hnshell [x0 Hip0] Hip1 [z0 Hip2] Hfc.
  pose proof (jrb_full70_cenv_has_mario_step lp H70) as Hce.
  destruct ocs_ident_eq as (Hid_rwr & Hid_ff & Hid_vfc & Hid_fwl & Hid_vc & Hid_vs & Hid_at).
  destruct (jrb_full70_resolves_sc_fns lp H70) as ((b_ff&Hsym_ff&Hfd_ff)&_&_&_&_&_&(b_fwl&Hsym_fwl&Hfd_fwl)).
  destruct (jrb_full70_resolves_mario_coll_fns lp H70) as ((b_rwr&Hsym_rwr&Hfd_rwr)&(b_vfc&Hsym_vfc&Hfd_vfc)).
  destruct (jrb_full70_resolves_step_fns lp H70) as (_&_&_&_&_&_&_&(b_vc&Hsym_vc&Hfd_vc)&(b_vs&Hsym_vs&Hfd_vs)&_&(b_at&Hsym_at&Hfd_at)&_).
  fold ge in Hce, Hsym_ff, Hfd_ff, Hsym_fwl, Hfd_fwl, Hsym_rwr, Hfd_rwr, Hsym_vfc, Hfd_vfc, Hsym_vc, Hfd_vc, Hsym_vs, Hfd_vs, Hsym_at, Hfd_at.
  assert (Hip_nc : b_nc <> b_ip) by (intros ->; exact (Hip_nsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))).
  assert (Ho_zero12 : Ptrofs.unsigned Ptrofs.zero + 12 <= Ptrofs.modulus) by (rewrite Ptrofs.unsigned_zero; change Ptrofs.modulus with 4294967296; lia).
  inv Hfc; lazymatch goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  lazymatch goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MS.f_perform_ground_quarter_step create_undef_temps bind_parameter_temps] in Hb; inv Hb end.
  lazymatch goal with Ha : alloc_variables _ _ _ _ ?e1 ?m1 |- _ =>
    assert (Hal_c : alloc_variables ge empty_env m (fn_vars MS.f_perform_ground_quarter_step) e1 m1) by exact Ha;
    cbn [fn_vars MS.f_perform_ground_quarter_step] in Ha; inv Ha; lazymatch goal with Ha2 : alloc_variables _ _ _ _ _ _ |- _ => inv Ha2; lazymatch goal with Ha3 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha3 end end end.
  lazymatch goal with Ha1 : Mem.alloc m 0 _ = (?ma1, ?b1_), Ha2 : Mem.alloc ?ma1 0 _ = (?ma2, ?b2_) |- _ =>
    rename ma1 into m_al1, ma2 into m_al2, b1_ into bcl, b2_ into bfl, Ha1 into Hal_cl, Ha2 into Hal_fl end; cbn [sizeof tptr Archi.ptr64] in Hal_cl, Hal_fl.
  assert (Hfr_cl : ~ Mem.valid_block m bcl) by (eapply Mem.fresh_block_alloc; exact Hal_cl).
  assert (Hfr_fl : ~ Mem.valid_block m bfl) by (intros Hv; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hv]]).
  assert (Hvb_nc2 : Mem.valid_block m_al2 b_nc) by (eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_nc]]).
  assert (Hvb_ip2 : Mem.valid_block m_al2 b_ip) by (eapply Mem.valid_block_alloc; [exact Hal_fl | eapply Mem.valid_block_alloc; [exact Hal_cl | exact Hvb_ip]]).
  assert (Hvb_fl2 : Mem.valid_block m_al2 bfl) by (eapply Mem.valid_new_block; exact Hal_fl).
  assert (Hfl_cl : bfl <> bcl) by (intros ->; eapply Mem.fresh_block_alloc; [exact Hal_fl | eapply Mem.valid_new_block; exact Hal_cl]).
  assert (Hfl_ip : bfl <> b_ip) by (intros ->; exact (Hfr_fl Hvb_ip)). assert (Hfl_bm : bfl <> bm) by (intros ->; exact (Hfr_fl Hvb_bm)).
  assert (Hcl_ip : bcl <> b_ip) by (intros ->; exact (Hfr_cl Hvb_ip)).
  assert (Hfl_gl : forall id, Genv.find_symbol ge id = Some bfl -> id <> SC._gNumCalls)
    by (intros id Hs; exfalso; apply Hfr_fl; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) Hnb_ge)).
  assert (Hu_al : Mem.unchanged_on (fun _ _ => True) m m_al2) by (eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact Hal_cl | eapply Mem.alloc_unchanged_on; exact Hal_fl]).
  lazymatch goal with Hx : exec_stmt _ _ _ _ _ (fn_body MS.f_perform_ground_quarter_step) _ _ _ _ |- _ => cbn [fn_body MS.f_perform_ground_quarter_step] in Hx end.
  (* 1. lowerWall = resolve_and_return_wall_collisions(nextPos, 30.0f, 24.0f) *)
  step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'1) _ _) (Sset MS._lowerWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'1) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._lowerWall _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end; a1_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  do 3 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ => apply cl_eval_temp_inv in He; repeat (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
  a1_inv_e; a1_clean_cast.
  assert (Lip0_a : Mem.loadv Mfloat32 m_al2 (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0))) = Some (Vsingle x0)) by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip0]).
  assert (Lip1_a : Mem.loadv Mfloat32 m_al2 (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) = Some (Vsingle py)) by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip1]).
  assert (Lip2_a : Mem.loadv Mfloat32 m_al2 (Vptr b_ip (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8))) = Some (Vsingle z0)) by (cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); eapply Mem.load_unchanged_on; [exact Hu_al | intros; exact I | exact Hip2]).
  lazymatch goal with Hfc_l : eval_funcall _ _ m_al2 (Internal M.f_resolve_and_return_wall_collisions) _ _ ?ml _ |- _ =>
    destruct (op_core70_rwr_preserves_y lp m_al2 b_ip Ptrofs.zero x0 py z0 _ _ b_nc _ ml _ H70 Ho_zero12 Hip_nc Hvb_nc2 Hsym_nc Lip0_a Lip1_a Lip2_a Hfc_l) as (-> & Hu_l & x_l & z_l & Ll0 & Ll1 & Ll2);
    rename Hfc_l into Hrwr_l, ml into m_l end.
  (* 2. upperWall = resolve_and_return_wall_collisions(nextPos, 60.0f, 50.0f) *)
  step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'2) _ _) (Sset MS._upperWall _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'2) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._upperWall _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._resolve_and_return_wall_collisions _) _ |- _ => rewrite Hid_rwr in He end; a1_resolve_call M._resolve_and_return_wall_collisions Hsym_rwr Hfd_rwr.
  do 3 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ => apply cl_eval_temp_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
  a1_inv_e; a1_clean_cast.
  assert (Hvb_nc_l : Mem.valid_block m_l b_nc) by (eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_nc2]).
  lazymatch goal with Hfc_u : eval_funcall _ _ m_l (Internal M.f_resolve_and_return_wall_collisions) _ _ ?mu _ |- _ =>
    destruct (op_core70_rwr_preserves_y lp m_l b_ip Ptrofs.zero x_l py z_l _ _ b_nc _ mu _ H70 Ho_zero12 Hip_nc Hvb_nc_l Hsym_nc Ll0 Ll1 Ll2 Hfc_u) as (-> & Hu_u & x_u & z_u & Lu0 & Lu1 & Lu2);
    rename Hfc_u into Hrwr_u, mu into m_u end.
  assert (Ll0' : Mem.load Mfloat32 m_l b_ip 0 = Some (Vsingle x_l)) by (cbn [Mem.loadv] in Ll0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll0).
  assert (Ll1' : Mem.load Mfloat32 m_l b_ip 4 = Some (Vsingle py)) by (cbn [Mem.loadv] in Ll1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll1).
  assert (Ll2' : Mem.load Mfloat32 m_l b_ip 8 = Some (Vsingle z_l)) by (cbn [Mem.loadv] in Ll2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Ll2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Ll2).
  assert (Lu0' : Mem.load Mfloat32 m_u b_ip 0 = Some (Vsingle x_u)) by (cbn [Mem.loadv] in Lu0; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu0 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu0).
  assert (Lu1' : Mem.load Mfloat32 m_u b_ip 4 = Some (Vsingle py)) by (cbn [Mem.loadv] in Lu1; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu1 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu1).
  assert (Lu2' : Mem.load Mfloat32 m_u b_ip 8 = Some (Vsingle z_u)) by (cbn [Mem.loadv] in Lu2; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Lu2 by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lu2).
  (* 3. floorHeight = find_floor(nextPos[0], nextPos[1], nextPos[2], &floor) *)
  step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'24 _) _) (Sset MS._floorHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'24 _) _) _ _ _ _ |- _ =>
      inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'25 _) _) _ _ _ _ |- _ =>
        inv_sseq H2; lazymatch goal with H3 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'26 _) _) _ _ _ _ |- _ =>
          inv_sseq H3; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end end end end] end.
  repeat (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end).
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'3) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._floorHeight _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end.
  lazymatch type of Lu0' with Mem.load _ ?mu_c _ _ = _ => try rename mu_c into m_u end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ => eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 0) in He; [cbn [Z.mul Pos.mul] in He; rewrite Lu0' in He; inv He | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | lia] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 1) _) _) _) _ |- _ => eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 1) in He; [cbn [Z.mul Pos.mul] in He; rewrite Lu1' in He; inv He | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | lia] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ => eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 2) in He; [cbn [Z.mul Pos.mul] in He; rewrite Lu2' in He; inv He | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | lia] end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._find_floor _) _ |- _ => rewrite Hid_ff in He end; a1_resolve_call SC._find_floor Hsym_ff Hfd_ff.
  do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'24 _) _ |- _ => apply cl_eval_temp_inv in He; do 2 (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'25 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gso, PTree.gss in He by cl_ident_neq; inv He end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'26 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
  lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._floor _) _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end]; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MS._floor _) _ _ _ |- _ => inv Hl; [rewrite PTree.gss in *; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; clear E end | rewrite PTree.gss in *; discriminate] end end.
  a1_clean_cast.
  lazymatch goal with Hff_ : eval_funcall _ _ m_u (Internal SC.f_find_floor) _ _ ?mff ?vff |- _ =>
    destruct (op_core70_find_floor_writes_only lp m_u _ _ _ bfl Ptrofs.zero _ mff vff H70 Hff_) as [-> Hu_ff];
    rename Hff_ into Hfc_ff, mff into m_ff end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'3 _) _ |- _ => apply cl_eval_temp_inv in He; cbn [set_opttemp] in He; rewrite PTree.gss in He; inv He end.
  (* 4. ceilHeight = vec3f_find_ceil(nextPos, floorHeight, &ceil) *)
  step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some MS._t'4) _ _) (Sset MS._ceilHeight _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end];
    lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'4) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._ceilHeight _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_find_ceil _) _ |- _ => rewrite Hid_vfc in He end; a1_resolve_call M._vec3f_find_ceil Hsym_vfc Hfd_vfc.
  do 3 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ => apply cl_eval_temp_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
  lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
  lazymatch goal with He : eval_expr _ _ _ _ (Eaddrof (Evar MS._ceil _) _) _ |- _ => inv He; [| lazymatch goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end]; lazymatch goal with Hl : eval_lvalue _ _ _ _ (Evar MS._ceil _) _ _ _ |- _ => inv Hl; [rewrite PTree.gso, PTree.gss in * by cl_ident_neq; lazymatch goal with E : Some _ = Some _ |- _ => injection E as <-; clear E end | rewrite PTree.gso, PTree.gss in * by cl_ident_neq; discriminate] end end.
  repeat match goal with Hcs : Cop.sem_cast ?vv _ tfloat _ = Some _ |- _ => cbn [typeof] in Hcs; unfold Cop.sem_cast, Cop.classify_cast in Hcs; destruct vv; cbn in Hcs; try discriminate Hcs; inv Hcs end; a1_clean_cast.
  assert (Hvb_ip_u : Mem.valid_block m_u b_ip) by (eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_ip2]]).
  assert (Hvb_ip_ff : Mem.valid_block m_ff b_ip) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | exact Hvb_ip_u]).
  assert (Hip_gl : forall sym, Genv.find_symbol ge sym = Some b_ip -> sym <> SC._gNumCalls /\ sym <> SC._gNumFindFloorMisses /\ sym <> SC._gFindFloorIncludeSurfaceIntangible)
    by (intros sym Hs; repeat split; intros ->; apply Hip_nsc; eexists; (split; [exact Hs | first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]])).
  assert (Lip0_ff : Mem.load Mfloat32 m_ff b_ip 0 = Some (Vsingle x_u)) by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | exact Lu0']).
  assert (Lip1_ff : Mem.load Mfloat32 m_ff b_ip 4 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | exact Lu1']).
  assert (Lip2_ff : Mem.load Mfloat32 m_ff b_ip 8 = Some (Vsingle z_u)) by (eapply Mem.load_unchanged_on; [exact Hu_ff | intros; split; [exact Hvb_ip_u | split; [exact (not_eq_sym Hfl_ip) | exact Hip_gl]] | exact Lu2']).
  lazymatch goal with Hv_ : eval_funcall _ _ m_ff (Internal M.f_vec3f_find_ceil) [Vptr b_ip Ptrofs.zero; Vsingle ?fh_; Vptr bcl Ptrofs.zero] _ ?mv ?vc |- _ =>
    destruct (op_core70_vec3f_find_ceil lp m_ff b_ip Ptrofs.zero fh_ bcl Ptrofs.zero x_u z_u _ mv vc H70 Hvb_ip_ff ltac:(cbn [Mem.loadv]; rewrite Ptrofs.unsigned_zero; exact Lip0_ff) ltac:(cbn [Mem.loadv]; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); exact Lip2_ff) Hv_) as (b_fil & mA & mB & Hfr_fil & Hal_f & Hfc_c & Hfr_f);
    destruct (op_core70_find_ceil_writes_only lp mA _ _ _ bcl Ptrofs.zero _ mB vc H70 Hfc_c) as [-> Hu_fc];
    rename fh_ into fh, vc into v_ceil, Hv_ into Hfc_vfc, mv into m_vfc end.
  assert (Hu_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m_ff b /\ b <> bcl /\ (forall id, Genv.find_symbol ge id = Some b -> id <> SC._gNumCalls)) m_ff m_vfc).
  { eapply cl_unch_trans; [eapply Mem.alloc_unchanged_on; exact Hal_f |].
    eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_fc | intros b _ (Hv & Hne & Hgl) _; split; [eapply Mem.valid_block_alloc; [exact Hal_f | exact Hv] | exact (conj Hne Hgl)]] |].
    eapply Mem.free_unchanged_on; [exact Hfr_f | intros _ _ (Hv & _); exact (Hfr_fil Hv)]. }
  (* 5. waterLevel = find_water_level(nextPos[0], nextPos[2]) *)
  step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'22 _) _) (Sset MS._waterLevel _)) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'22 _) _) _ _ _ _ |- _ =>
      inv_sseq H1; lazymatch goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'23 _) _) _ _ _ _ |- _ =>
        inv_sseq H2; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; congruence end end end] end.
  repeat (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end).
  lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall (Some MS._t'5) _ _) _ _ _ Out_normal, Hs : exec_stmt _ _ _ _ _ (Sset MS._waterLevel _) _ _ _ Out_normal |- _ => inv Hc; inv Hs end.
  lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._find_water_level _) _ |- _ => rewrite Hid_fwl in He end; a1_resolve_call SC._find_water_level Hsym_fwl Hfd_fwl.
  lazymatch goal with Hfc_w : eval_funcall _ _ _ (Internal SC.f_find_water_level) _ _ _ _ |- _ => destruct (op_find_water_level_pure ge _ _ _ _ _ Hfc_w) as [-> ->] end.
  lazymatch type of Hu_vfc with Mem.unchanged_on _ m_ff ?mv_c => try rename mv_c into m_vfc end.
  assert (Hu_al_u : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m_al2 m_u)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_l | intros b _ (_ & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]] | eapply cl_unch_weaken; [exact Hu_u | intros b _ (_ & Hne & Hnsc) _; split; [exact Hne | intros ->; exact (Hnsc (ex_intro _ SC._gNumCalls (conj Hsym_nc (or_introl eq_refl))))]]]).
  assert (Hu_m_u : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_u)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al | intros; exact I] | exact Hu_al_u]).
  assert (Hu_u_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m_u m_ff)
    by (eapply cl_unch_weaken; [exact Hu_ff | intros b _ (Hv & _ & Hnsc) Hvu; split; [exact Hvu | split; [intros ->; exact (Hfr_fl Hv) | intros sym Hs; repeat split; intros ->; apply Hnsc; eexists; (split; [exact Hs | first [left; reflexivity | right; left; reflexivity | right; right; reflexivity]])]]]).
  assert (Hu_m_ff : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff)
    by (eapply cl_unch_trans; [exact Hu_m_u | exact Hu_u_ff]).
  assert (Hu_al_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m_al2 m_vfc)
    by (eapply cl_unch_trans; [exact Hu_al_u | eapply cl_unch_trans; [exact Hu_u_ff | eapply cl_unch_weaken; [exact Hu_vfc | intros b _ (Hv & _ & Hnsc) Hvff; split; [exact Hvff | split; [intros ->; exact (Hfr_cl Hv) | intros sym Hs ->; apply Hnsc; exists SC._gNumCalls; exact (conj Hs (or_introl eq_refl))]]]]]).
  assert (Hu_m_vfc : Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_vfc)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al | intros; exact I] | exact Hu_al_vfc]).
  assert (Lip0_5 : Mem.load Mfloat32 m_vfc b_ip 0 = Some (Vsingle x_u)) by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip0_ff]).
  assert (Lip1_5 : Mem.load Mfloat32 m_vfc b_ip 4 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip1_ff]).
  assert (Lip2_5 : Mem.load Mfloat32 m_vfc b_ip 8 = Some (Vsingle z_u)) by (eapply Mem.load_unchanged_on; [exact Hu_vfc | intros; split; [exact Hvb_ip_ff | split; [exact (not_eq_sym Hcl_ip) | intros sym Hs; exact (proj1 (Hip_gl sym Hs))]] | exact Lip2_ff]).
  (* 6. m->wall = upperWall *)
  step_seq_na; lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._wall _) _) _ _ _ _ |- _ =>
    destruct ms_offsets_exact as (_&_&_&_&_&_&_&_&_&Hwo&_);
    eapply (ocs_m_field_assign_unch _ _ _ _ bm MS._wall _ Mptr 96) in Has;
      [destruct Has as (-> & _ & -> & Hu_w) | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | exact Hwo | reflexivity | lia] end.
  lazymatch type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => rename mw_c into m_w end.
  assert (Hvb_bm_w : Mem.valid_block m_w bm) by (eapply Mem.valid_block_unchanged_on; [exact Hu_w | eapply Mem.valid_block_unchanged_on; [exact Hu_m_vfc | exact Hvb_bm]]).
  assert (Hpx_w : Mem.load Mfloat32 m_w bm 60 = Some (Vsingle px)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; exact (conj Hvb_bm (conj (not_eq_sym Hip_bm) Hbm_nsc)) | exact Hpx]]).
  assert (Hpy_w : Mem.load Mfloat32 m_w bm 64 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; exact (conj Hvb_bm (conj (not_eq_sym Hip_bm) Hbm_nsc)) | exact Hpy]]).
  assert (Hpz_w : Mem.load Mfloat32 m_w bm 68 = Some (Vsingle pz)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; exact (conj Hvb_bm (conj (not_eq_sym Hip_bm) Hbm_nsc)) | exact Hpz]]).
  assert (Hact_w : Mem.load Mint32 m_w bm 12 = Some (Vint act)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_m_vfc | intros; exact (conj Hvb_bm (conj (not_eq_sym Hip_bm) Hbm_nsc)) | exact Hact]]).
  assert (Lip0_w : Mem.load Mfloat32 m_w b_ip 0 = Some (Vsingle x_u)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip0_5]).
  assert (Lip1_w : Mem.load Mfloat32 m_w b_ip 4 = Some (Vsingle py)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip1_5]).
  assert (Lip2_w : Mem.load Mfloat32 m_w b_ip 8 = Some (Vsingle z_u)) by (eapply Mem.load_unchanged_on; [exact Hu_w | intros; left; exact Hip_bm | exact Lip2_5]).
  assert (Hvb_fl_ff : Mem.valid_block m_ff bfl) by (eapply Mem.valid_block_unchanged_on; [exact Hu_ff | eapply Mem.valid_block_unchanged_on; [exact Hu_u | eapply Mem.valid_block_unchanged_on; [exact Hu_l | exact Hvb_fl2]]]).
  assert (Hu_ff_w_bfl : Mem.unchanged_on (fun b _ => b = bfl) m_ff m_w)
    by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vfc | intros b0 o0 Heq _; rewrite Heq; exact (conj Hvb_fl_ff (conj Hfl_cl Hfl_gl))] | eapply cl_unch_weaken; [exact Hu_w | intros b0 o0 Heq _; rewrite Heq; left; exact Hfl_bm]]).
  (* Helper closing all 4 return paths from m_w -> m_e -> mq *)
  lazymatch goal with Hfr_main : Mem.free_list _ (blocks_of_env ge ?e_fr) = Some mq |- _ =>
    assert (Hfin : forall m_e px' py' pz',
      Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m_w m_e ->
      Mem.free_list m_e (blocks_of_env ge e_fr) = Some mq ->
      Mem.load Mfloat32 m_e bm 60 = Some (Vsingle px') -> Mem.load Mfloat32 m_e bm 64 = Some (Vsingle py') -> Mem.load Mfloat32 m_e bm 68 = Some (Vsingle pz') ->
      ((px' = px /\ py' = py /\ pz' = pz /\ Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m_w m_e) \/
       (px' = x_u /\ (py' = py \/ py' = fh) /\ pz' = z_u /\
        exists v_fl, Mem.load Mptr m_w bfl 0 = Some v_fl /\ v_fl <> Vnullptr /\
          Mem.load Mptr m_e bm 104 = Some (Val.load_result Mptr v_fl) /\ Mem.load Mfloat32 m_e bm 112 = Some (Vsingle fh))) ->
      E0 = E0 /\ Mem.valid_block mq bm /\ Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m mq /\
      exists m_al1' m_al2' bcl' bfl' m_l' m_u' m_ff' m_vfc' x_l' z_l' x_u' z_u' fh' v_ceil' px'' py'' pz'',
        ~ Mem.valid_block m bcl' /\ ~ Mem.valid_block m bfl' /\ Mem.alloc m 0 4 = (m_al1', bcl') /\ Mem.alloc m_al1' 0 4 = (m_al2', bfl') /\
        (exists v_lw, eval_funcall function_entry2 ge m_al2' (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_ip Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 1106247680)); Vsingle (Float32.of_bits (Int.repr 1103101952))] E0 m_l' v_lw) /\
        Mem.load Mfloat32 m_l' b_ip 0 = Some (Vsingle x_l') /\ Mem.load Mfloat32 m_l' b_ip 4 = Some (Vsingle py) /\ Mem.load Mfloat32 m_l' b_ip 8 = Some (Vsingle z_l') /\
        (exists v_uw, eval_funcall function_entry2 ge m_l' (Internal M.f_resolve_and_return_wall_collisions) [Vptr b_ip Ptrofs.zero; Vsingle (Float32.of_bits (Int.repr 1114636288)); Vsingle (Float32.of_bits (Int.repr 1112014848))] E0 m_u' v_uw) /\
        Mem.load Mfloat32 m_u' b_ip 0 = Some (Vsingle x_u') /\ Mem.load Mfloat32 m_u' b_ip 4 = Some (Vsingle py) /\ Mem.load Mfloat32 m_u' b_ip 8 = Some (Vsingle z_u') /\
        eval_funcall function_entry2 ge m_u' (Internal SC.f_find_floor) [Vsingle x_u'; Vsingle py; Vsingle z_u'; Vptr bfl' Ptrofs.zero] E0 m_ff' (Vsingle fh') /\
        eval_funcall function_entry2 ge m_ff' (Internal M.f_vec3f_find_ceil) [Vptr b_ip Ptrofs.zero; Vsingle fh'; Vptr bcl' Ptrofs.zero] E0 m_vfc' v_ceil' /\
        Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_u' /\
        Mem.unchanged_on (fun b _ => Mem.valid_block m b /\ b <> b_ip /\ ~ is_sc_counter_sym ge b) m m_ff' /\
        Mem.load Mfloat32 mq bm 60 = Some (Vsingle px'') /\ Mem.load Mfloat32 mq bm 64 = Some (Vsingle py'') /\ Mem.load Mfloat32 mq bm 68 = Some (Vsingle pz'') /\
        ((px'' = px /\ py'' = py /\ pz'' = pz /\ Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m mq) \/
         (px'' = x_u' /\ (py'' = py \/ py'' = fh') /\ pz'' = z_u' /\
          exists v_fl, Mem.load Mptr m_ff' bfl' 0 = Some v_fl /\ v_fl <> Vnullptr /\
            Mem.load Mptr mq bm 104 = Some (Val.load_result Mptr v_fl) /\ Mem.load Mfloat32 mq bm 112 = Some (Vsingle fh')))) end.
  { intros m_e px' py' pz' Hu_e Hfr_e Lpx_e Lpy_e Lpz_e Hcase.
    assert (Hu_all : Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m mq).
    { eapply core70_alloc_free_fresh_unch; [intros ? ? (Hv & _); exact Hv | exact Hal_c | | exact Hfr_e].
      eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_al_vfc | intros b o (Hv & Hne & Hnsc & _) _; exact (conj Hv (conj Hne Hnsc))] |].
      eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_w | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] | exact Hu_e]. }
    assert (Hu_fr_bm : Mem.unchanged_on (fun b _ => b = bm) m_e mq).
    { eapply free_list_unchanged_on_pred; [exact Hfr_e |].
      intros b0 lo hi Hin o _ ->; unfold blocks_of_env in Hin; rewrite in_map_iff in Hin; destruct Hin as [[id [b1 ty1]] [Heq Hin_e]]; cbn [block_of_binding] in Heq; inv Heq; apply PTree.elements_complete in Hin_e.
      destruct (Pos.eq_dec id MS._floor) as [-> | Hn1]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hfr_fl Hvb_bm) | rewrite PTree.gso in Hin_e by exact Hn1; destruct (Pos.eq_dec id MS._ceil) as [-> | Hn2]; [rewrite PTree.gss in Hin_e; inv Hin_e; exact (Hfr_cl Hvb_bm) | rewrite PTree.gso in Hin_e by exact Hn2; rewrite PTree.gempty in Hin_e; discriminate Hin_e]]. }
    split; [reflexivity | split; [eapply Mem.valid_block_unchanged_on; [exact Hu_fr_bm | eapply Mem.valid_block_unchanged_on; [exact Hu_e | exact Hvb_bm_w]] | split; [exact Hu_all |]]].
    exists m_al1, m_al2, bcl, bfl, m_l, m_u, m_ff, m_vfc, x_l, z_l, x_u, z_u, fh, v_ceil, px', py', pz'.
    split; [exact Hfr_cl | split; [exact Hfr_fl | split; [exact Hal_cl | split; [exact Hal_fl | split; [eexists; exact Hrwr_l | split; [exact Ll0' | split; [exact Ll1' | split; [exact Ll2' | split; [eexists; exact Hrwr_u | split; [exact Lu0' | split; [exact Lu1' | split; [exact Lu2' | split; [exact Hfc_ff | split; [exact Hfc_vfc | split; [exact Hu_m_u | split; [exact Hu_m_ff |]]]]]]]]]]]]]]]].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpx_e] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpy_e] |].
    split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lpz_e] |].
    destruct Hcase as [(-> & -> & -> & Hu_fl_w) | (-> & Hpy' & -> & v_fl & Lfl_w & Hvfl_nn & Lfl_e & Lfh_e)].
    - left; split; [reflexivity | split; [reflexivity | split; [reflexivity | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_m_vfc | intros b0 o0 [Heq _] _; rewrite Heq; exact (conj Hvb_bm (conj (not_eq_sym Hip_bm) Hbm_nsc))] | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_w | intros b0 o0 [Heq Ho] _; rewrite Heq; cbv [size_chunk Mptr Archi.ptr64]; right; lia] | eapply cl_unch_trans; [exact Hu_fl_w | eapply cl_unch_weaken; [exact Hu_fr_bm | intros b0 o0 [Heq _] _; exact Heq]]]]]]].
    - right; split; [reflexivity | split; [exact Hpy' | split; [reflexivity | exists v_fl]]].
      split; [destruct (Mem.load Mptr m_ff bfl 0) as [v0_ff|] eqn:L0; [pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_ff_w_bfl ltac:(intros; reflexivity) L0); congruence | exfalso; destruct (Mem.load_valid_access _ _ _ _ _ Lfl_w) as [Hp Hal_p]; destruct (Mem.valid_access_load m_ff Mptr bfl 0 (conj (fun o Ho => proj2 (Mem.unchanged_on_perm _ _ _ Hu_ff_w_bfl bfl o Cur Readable eq_refl Hvb_fl_ff) (Hp o Ho)) Hal_p)) as [v0_ff Lv0]; congruence] |].
      split; [exact Hvfl_nn | split; [eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lfl_e] | eapply Mem.load_unchanged_on; [exact Hu_fr_bm | intros; reflexivity | exact Lfh_e]]]. }
  (* 7. Branching: floor==NULL / !ACT_FLAG_RIDING_SHELL / nextPos[1] > fh+100 / fh+160 >= ceilHeight / stay-on-ground *)
  lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ => inv Hsq end.
  - lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'21 _) _ _ _ Out_normal |- _ => inv Hs end end.
    lazymatch goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?vfl |- _ => pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ vfl ltac:(apply PTree.gss) Hev) as Hld_fl_w; rename vfl into v_fl end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ =>
      inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end |
        assert (Hvfl_nn : v_fl <> Vnullptr) by (intros ->; a1_inv_e; lazymatch goal with Hlk : (PTree.set MS._t'21 _ _) ! MS._t'21 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end; try (lazymatch goal with Hcs : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof Cop.sem_cast Cop.classify_cast Archi.ptr64] in Hcs; inv Hcs end); lazymatch goal with Hsb : Cop.sem_binary_operation _ Oeq _ _ _ _ _ = Some ?vv, Hb : Cop.bool_val ?vv _ _ = Some false |- _ => cbn [typeof] in Hsb, Hb; unfold Vnullptr, Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.cmp_ptr, Cop.sem_cast, Cop.classify_cast, Val.of_optbool, Val.of_bool in Hsb; cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; replace (Int.eq Int.zero (Int.repr 0)) with true in Hsb by (vm_compute; reflexivity); cbn in Hsb; inv Hsb; unfold Cop.bool_val, Cop.classify_bool in Hb; cbn in Hb; replace (Int.eq Int.one Int.zero) with false in Hb by (vm_compute; reflexivity); discriminate Hb end);
        lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
    (* 8. ACT_FLAG_RIDING_SHELL -> FALSE *)
    step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'20 _) (Sifthenelse _ _ _)) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'20 _) _) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'6 _) (Sset MS._t'6 _)) _ _ _ _ |- _ => inv Hif; destruct b; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end end] end.
    lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'20 _) _) _ _ _ Out_normal |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'20 _) _ _ _ Out_normal |- _ => inv Hs end end.
    lazymatch goal with He : eval_expr _ _ _ _ (Efield _ MS._action _) _ |- _ => eapply eval_expr_action_load in He; [rewrite Hact_w in He; inv He | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss] end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ Out_normal |- _ => inv Hif end.
    lazymatch goal with He : eval_expr _ _ _ _ (Ebinop Oand (Etempvar MS._t'20 _) _ _) ?vv, Hb : Cop.bool_val ?vv _ _ = Some _ |- _ => cbn [typeof] in Hb; eapply ocs_non_shell_false in He; [rewrite He in Hb; inv Hb | apply PTree.gss | exact Hnshell] end.
    lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'6 _) _ _ _ Out_normal |- _ => inv Hs; lazymatch goal with He : eval_expr _ _ _ _ (Econst_int (Int.repr 0) tint) _ |- _ => apply eval_expr_Econst_int_inv in He; subst end end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'6 _) _ Sskip) _ _ _ _ |- _ =>
      inv Hif; lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'6 _) ?vv, Hb : Cop.bool_val ?vv _ _ = Some _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He; cbn [typeof] in Hb; unfold Cop.bool_val, Cop.classify_bool in Hb; cbn in Hb; replace (Int.eq (Int.repr 0) Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb; inv Hb end;
      lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    (* 9. if (nextPos[1] > floorHeight + 100.0f) *)
    lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ => inv Hsq end.
    + lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'16 _) _ _ _ Out_normal |- _ => inv Hs end end.
      lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hif; destruct b;
        [ exfalso; lazymatch goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Sreturn _))))) _ _ _ Out_normal |- _ =>
            inv Hb1; [| congruence]; lazymatch goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Sreturn _)))) _ _ _ Out_normal |- _ =>
              inv Hb2; [| congruence]; lazymatch goal with Hb3 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
                inv Hb3; [| congruence]; lazymatch goal with Hb4 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
                  inv Hb4; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end end end
        | lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
      (* 10. if (floorHeight + 160.0f >= ceilHeight) return 2; *)
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop Oge _ _ _) (Sreturn _) Sskip) _) _ _ _ _ |- _ => inv Hsq end.
      * lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ => inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
        (* 11. Stay on ground: vec3f_set(m->pos, nextPos[0], floorHeight, nextPos[2]); m->floor = floor; m->floorHeight = floorHeight; wallDYaw tail *)
        step_seq_na; repeat (lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ Out_normal |- _ => inv_sseq Hsq end; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ Out_normal |- _ => inv Hs end).
        lazymatch type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => try rename mw_c into m_w end.
        lazymatch goal with He : eval_expr _ _ _ m_w (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 0) _) _) _) _ |- _ => eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 0) in He; [cbn [Z.mul Pos.mul] in He; rewrite Lip0_w in He; inv He | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | lia] end.
        lazymatch goal with He : eval_expr _ _ _ m_w (Ederef (Ebinop Oadd (Etempvar MS._nextPos _) (Econst_int (Int.repr 2) _) _) _) _ |- _ => eapply (ocs_eval_ptr_idx_load _ _ _ _ MS._nextPos b_ip 2) in He; [cbn [Z.mul Pos.mul] in He; rewrite Lip2_w in He; inv He | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | lia] end.
        lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hc end.
        lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_set _) _ |- _ => rewrite Hid_vs in He end; a1_resolve_call MU._vec3f_set Hsym_vs Hfd_vs.
        do 4 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
        lazymatch goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ => eapply (sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss] end.
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'14 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gso, PTree.gss in He by cl_ident_neq; inv He end.
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._floorHeight _) _ |- _ => apply cl_eval_temp_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._t'15 _) _ |- _ => apply cl_eval_temp_inv in He; rewrite PTree.gss in He; inv He end.
        a1_clean_cast.
        lazymatch goal with Hfc_vs : eval_funcall _ _ m_w (Internal MU.f_vec3f_set) _ _ ?mvs _ |- _ =>
          destruct (ocs_vec3f_set_range _ m_w bm 60 x_u fh z_u _ mvs _ Hvb_bm_w ltac:(lia) Hfc_vs) as (-> & Hu_vs & Lpx_vs & Lpy_vs & Lpz_vs); cbn [Z.add] in Lpx_vs, Lpy_vs, Lpz_vs; rename mvs into m_vs end.
        step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'13 _) (Sassign _ _)) _ _ _ Out_normal |- _ => inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'13 _) _ _ _ Out_normal |- _ => inv Hs end end.
        lazymatch goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?v13 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v13 ltac:(apply PTree.gss) Hev) as Hld_fl_vs;
          pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_vs ltac:(intros; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_ff_w_bfl | exact Hvb_fl_ff] | left; exact Hfl_bm]) Hld_fl_w);
          assert (v13 = v_fl) as -> by congruence; clear Hld_fl_vs end.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ Out_normal |- _ =>
          destruct ms_offsets_exact as (_&_&_&_&_&_&_&_&_&_&Hof_fl&_);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'13 v_fl) in Has; [destruct Has as (-> & _ & -> & Lfl_11 & Hu_fl) | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        step_seq_na; lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ Out_normal |- _ =>
          destruct ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has; [destruct Has as (-> & _ & -> & Lfh_11 & Hu_fh) | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | exact Hof_fh | lia] end.
        lazymatch goal with Htl : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse (Ebinop One (Etempvar MS._upperWall _) _ _) _ Sskip) (Sreturn _)) _ _ _ _ |- _ =>
          eapply (exec_stmt_pure_or_calls _ [MS._atan2s]) in Htl; [destruct Htl as [-> ->] | intros fid [<- | []]; split; [do 2 (rewrite PTree.gso by cl_ident_neq); apply PTree.gempty | intros b fd m0 args t0 m0' vr Hs Hf Hc; rewrite Hid_at in Hs; rewrite Hsym_at in Hs; inv Hs; rewrite Genv.find_funct_find_funct_ptr in Hfd_at; rewrite Hfd_at in Hf; inv Hf; destruct args as [| va0 [| va1 [|]]]; try (inv Hc; lazymatch goal with He2 : function_entry2 _ _ _ _ _ _ _ |- _ => inv He2 end; lazymatch goal with Hb2 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params fn_temps MU.f_atan2s create_undef_temps bind_parameter_temps] in Hb2; discriminate Hb2 end); exact (op_core70_atan2s_pure lp _ _ _ _ _ _ H70 Hc)] | vm_compute; reflexivity] end.
        repeat first [rewrite E0_left | rewrite E0_right].
        lazymatch type of Hu_vs with Mem.unchanged_on _ _ ?m_vs_c =>
        lazymatch type of Hu_fh with Mem.unchanged_on _ _ ?m_end_11 =>
          assert (Hu_tail_11 : Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m_w m_end_11)
            by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vs | intros b o (_ & _ & _ & Hrng) Hv; split; [exact Hv | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]] | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_fl | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] | eapply cl_unch_weaken; [exact Hu_fh | intros b o (_ & _ & _ & Hrng) _; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]]]);
          assert (Hu_pos_11 : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_vs_c m_end_11)
            by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_fl | intros b o [Heq Ho] _; rewrite Heq; cbv [size_chunk Mptr Archi.ptr64]; right; lia] | eapply cl_unch_weaken; [exact Hu_fh | intros b o [Heq Ho] _; rewrite Heq; right; lia]]) end end.
        eapply Hfin with (px' := x_u) (py' := fh) (pz' := z_u); try eassumption;
          try (eapply Mem.load_unchanged_on; [exact Hu_pos_11 | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]);
          right; split; [reflexivity | split; [right; reflexivity | split; [reflexivity | exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn | split; [eapply Mem.load_unchanged_on; [exact Hu_fh | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl_11] | exact Lfh_11]]]]]].
      * lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ => inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | exfalso; lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        repeat first [rewrite E0_left | rewrite E0_right]; eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply cl_unch_refl | left; split; [reflexivity | split; [reflexivity | split; [reflexivity | apply cl_unch_refl]]]].
    + lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'16 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'16 _) _ _ _ Out_normal |- _ => inv Hs end end.
      lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ => inv Hif; destruct b; [| exfalso; lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
      lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ => inv Hsq end.
      * lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'18 _) _ _ _ Out_normal |- _ => inv Hs end end.
        lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ Out_normal |- _ => inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end] end.
        step_seq_na; lazymatch goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ Out_normal |- _ => inv Hc end.
        lazymatch goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ => rewrite Hid_vc in He end; a1_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
        do 2 (lazymatch goal with Ha : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Ha end); lazymatch goal with Ha : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Ha end.
        lazymatch goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ => eapply (sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss] end.
        lazymatch goal with He : eval_expr _ _ _ _ (Etempvar MS._nextPos _) _ |- _ => apply cl_eval_temp_inv in He; cbn [set_opttemp] in He; repeat (rewrite PTree.gso in He by cl_ident_neq); rewrite PTree.gss in He; inv He end.
        a1_clean_cast.
        lazymatch type of Hu_w with Mem.unchanged_on _ m_vfc ?mw_c => try rename mw_c into m_w end.
        lazymatch goal with Hfc_vc : eval_funcall _ _ m_w (Internal MU.f_vec3f_copy) _ _ ?mvc _ |- _ =>
          destruct (ocs_vec3f_copy_range _ m_w bm 60 b_ip 0 x_u py z_u _ mvc _ (not_eq_sym Hip_bm) Hvb_bm_w ltac:(lia) ltac:(lia) Lip0_w Lip1_w Lip2_w Hfc_vc) as (-> & Hu_vc & Lpx_vc & Lpy_vc & Lpz_vc); cbn [Z.add] in Lpx_vc, Lpy_vc, Lpz_vc; rename mvc into m_vc end.
        step_seq_na; lazymatch goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'17 _) (Sassign _ _)) _ _ _ Out_normal |- _ => inv_sseq Hsq; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'17 _) _ _ _ Out_normal |- _ => inv Hs end end.
        lazymatch goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?v17 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v17 ltac:(apply PTree.gss) Hev) as Hld_fl_vc;
          pose proof (Mem.load_unchanged_on _ _ _ _ _ _ _ Hu_vc ltac:(intros; split; [eapply Mem.valid_block_unchanged_on; [exact Hu_ff_w_bfl | exact Hvb_fl_ff] | left; exact Hfl_bm]) Hld_fl_w);
          assert (v17 = v_fl) as -> by congruence; clear Hld_fl_vc end.
        lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ Out_normal |- _ =>
          destruct ms_offsets_exact as (_&_&_&_&_&_&_&_&_&_&Hof_fl&_);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'17 v_fl) in Has; [destruct Has as (-> & _ & -> & Lfl_3 & Hu_fl) | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        step_seq_na; lazymatch goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ Out_normal |- _ =>
          destruct ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has; [destruct Has as (-> & _ & -> & Lfh_3 & Hu_fh) | exact Hce | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | cbn [set_opttemp]; repeat (rewrite PTree.gso by cl_ident_neq); apply PTree.gss | exact Hof_fh | lia] end.
        lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end; repeat first [rewrite E0_left | rewrite E0_right].
        lazymatch type of Hu_vc with Mem.unchanged_on _ _ ?m_vc_c =>
        lazymatch type of Hu_fh with Mem.unchanged_on _ _ ?m_end_3 =>
          assert (Hu_3 : Mem.unchanged_on (gq_bm_preserved ge m bm b_ip) m_w m_end_3)
            by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_vc | intros b o (_ & _ & _ & Hrng) Hv; split; [exact Hv | destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]] | eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_fl | intros b o (_ & _ & _ & Hrng) _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]] | eapply cl_unch_weaken; [exact Hu_fh | intros b o (_ & _ & _ & Hrng) _; destruct Hrng as [Hne | Hrng]; [left; exact Hne | right; lia]]]]);
          assert (Hu_pos_3 : Mem.unchanged_on (fun b o => b = bm /\ 60 <= o < 72) m_vc_c m_end_3)
            by (eapply cl_unch_trans; [eapply cl_unch_weaken; [exact Hu_fl | intros b o [Heq Ho] _; rewrite Heq; cbv [size_chunk Mptr Archi.ptr64]; right; lia] | eapply cl_unch_weaken; [exact Hu_fh | intros b o [Heq Ho] _; rewrite Heq; right; lia]]) end end.
        eapply Hfin with (px' := x_u) (py' := py) (pz' := z_u); try eassumption;
          try (eapply Mem.load_unchanged_on; [exact Hu_pos_3 | intros i Hi; cbn [size_chunk] in Hi; split; [reflexivity | lia] | assumption]);
          right; split; [reflexivity | split; [left; reflexivity | split; [reflexivity | exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn | split; [eapply Mem.load_unchanged_on; [exact Hu_fh | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl_3] | exact Lfh_3]]]]]].
      * lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'18 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'18 _) _ _ _ Out_normal |- _ => inv Hs end end.
        lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ => inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | exfalso; lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        repeat first [rewrite E0_left | rewrite E0_right]; eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply cl_unch_refl | left; split; [reflexivity | split; [reflexivity | split; [reflexivity | apply cl_unch_refl]]]].
  - lazymatch goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'21 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ => inv_sseq H1; lazymatch goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'21 _) _ _ _ Out_normal |- _ => inv Hs end end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sreturn _) Sskip) _ _ _ _ |- _ => inv Hif; destruct b; [lazymatch goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end | exfalso; lazymatch goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
    repeat first [rewrite E0_left | rewrite E0_right]; eapply Hfin with (px' := px) (py' := py) (pz' := pz); try eassumption; [apply cl_unch_refl | left; split; [reflexivity | split; [reflexivity | split; [reflexivity | apply cl_unch_refl]]]].
Qed.
