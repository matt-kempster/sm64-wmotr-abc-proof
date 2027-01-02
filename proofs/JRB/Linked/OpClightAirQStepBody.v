(* ======================================================================= *)
(* OpClightAirQStepBody.v — Shared 5-Exit-Path `ClightBigstep` Engine for  *)
(*   `mario_step.f_perform_air_quarter_step` (`mario_step.v:2984-3597`)    *)
(*                                                                         *)
(* Reusable across BOTH Region 1 (`OutdoorsBay` in `OpClightOutdoorsSeal`) *)
(* and Region 3 (`OceanCave` in `OpClightKinematicSteps`).                 *)
(*                                                                         *)
(* Zero Admitted, zero custom Axiom/Parameter, zero unpinned constants.    *)
(* ======================================================================= *)

From Coq Require Import ZArith Reals List Bool PArith.BinPos Lia Lra.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN Core.Raux.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats Values
  Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.

From SM64.Generated Require mario mario_step math_util surface_collision.
From SM64.Proofs.Linked Require
  JRBLinkCore OpMarioStep OpQuarterStepAndPlatform OpPerformStepLoops
  OpClightStepHelpers OpClightStepLoops OpClightWriteSets OpClightRwrCore.

Local Open Scope Z_scope.

Module M   := mario.
Module MS  := mario_step.
Module MU  := math_util.
Module SC  := surface_collision.
Module CSH := OpClightStepHelpers.
Module CSL := OpClightStepLoops.
Module CWS := OpClightWriteSets.
Import OpClightRwrCore.

Local Notation f32_R x := (Binary.B2R 24 128 x).
Local Notation f32_fin x := (Binary.is_finite 24 128 x = true).

(* ======================================================================= *)
(* 1. Wall-Tail Framing Engine (`mario_step.v:3434-3597`)                  *)
(* ======================================================================= *)

Ltac aqb_resolve_call fid Hsym Hfd :=
  match goal with
  | He : eval_expr _ _ _ _ (Evar fid _) _,
    Hf : Genv.find_funct _ _ = Some _ |- _ =>
      inv He;
      match goal with Hl : eval_lvalue _ _ _ _ (Evar fid _) _ _ _ |- _ =>
        inv Hl;
        [ first [match goal with Hn : _ ! fid = None |- _ => rewrite Hn in *; discriminate end
                | repeat (rewrite PTree.gso in * by (let H_ := fresh in intro H_; discriminate H_)); rewrite PTree.gempty in *; discriminate]
        | match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ =>
            cbn [typeof] in Hdr; inv Hdr;
            try (match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat tshort tptr tint tuint] in Ham; discriminate Ham end) end;
          match goal with Hs : Genv.find_symbol _ fid = Some _ |- _ =>
            rewrite Hsym in Hs; inv Hs;
            rewrite Genv.find_funct_find_funct_ptr in Hf;
            rewrite Hfd in Hf; inv Hf end ] end;
      try (match goal with Hcf : classify_fun _ = _ |- _ => cbn [typeof classify_fun] in Hcf; inv Hcf end)
  end.

Fixpoint ocs_tail_ok (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id MS._m)
  | Sassign (Efield (Ederef (Etempvar id _) (Tstruct sid _)) fld fty) rhs =>
      Pos.eqb id MS._m && Pos.eqb sid MS._MarioState &&
      ((Pos.eqb fld MS._wall && match fty with Tpointer _ _ => true | _ => false end) ||
       (Pos.eqb fld MS._flags && match fty with Tint I32 Unsigned _ => true | _ => false end &&
        match rhs with Ebinop Oor (Etempvar _ (Tint I32 Unsigned _)) (Econst_int _ (Tint I32 Signed _)) (Tint I32 Unsigned _) => true | _ => false end))
  | Sassign _ _ | Sbuiltin _ _ _ _ | Sgoto _ => false
  | Scall (Some id) (Evar fid (Tfunction _ _ _)) _ =>
      negb (Pos.eqb id MS._m) && Pos.eqb fid MS._atan2s
  | Scall None (Evar fid (Tfunction _ _ _)) _ => Pos.eqb fid MS._atan2s
  | Scall _ _ _ => false
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => ocs_tail_ok s1 && ocs_tail_ok s2
  | Sswitch _ _ | Slabel _ _ => false
  end.

Theorem exec_air_qstep_wall_tail_preserves :
  forall lp e le m s t le' m' out bm,
    JRBLinkCore.jrb_linked_core lp ->
    e ! MS._atan2s = None ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    ocs_tail_ok s = true ->
    exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out ->
    t = E0 /\
    le' ! MS._m = Some (Vptr bm Ptrofs.zero) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 4 \/ (8 <= o < 96) \/ 100 <= o) m m' /\
    (forall fl0, Mem.load Mint32 m bm 4 = Some (Vint fl0) -> exists fl', Mem.load Mint32 m' bm 4 = Some (Vint fl')).
Proof.
  intros lp e le m s t le' m' out bm Hcore He_at Hlem Hok Hexec.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct (ocs_core_resolves lp Hcore) as (_ & _ & _ & (b_at & Hsym_at & Hfd_at)).
  destruct ocs_ident_eq as (_ & _ & _ & _ & _ & _ & Hid_at).
  induction Hexec; cbn [ocs_tail_ok] in Hok; try (discriminate Hok);
    try (split; [reflexivity | split; [exact Hlem | split; [apply Mem.unchanged_on_refl | intros fl0 Hfl; exists fl0; exact Hfl]]]).
  - destruct a1; try (discriminate Hok); destruct a1; try (discriminate Hok);
    destruct a1; try (discriminate Hok); destruct t0; try (discriminate Hok).
    repeat match goal with Hp : (_ && _)%bool = true |- _ => apply andb_prop in Hp as [? ?] end.
    match goal with Hp : Pos.eqb _ MS._m = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    match goal with Hp : Pos.eqb _ MS._MarioState = true |- _ => apply Pos.eqb_eq in Hp; subst end.
    inv H; [| match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end].
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
    match goal with Hev : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Hev end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hlv end.
    ocs_inv_eexpr; match goal with Hlk : _ ! MS._m = Some _ |- _ => tryif constr_eq Hlk Hlem then fail else (rewrite Hlem in Hlk; inv Hlk) end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end.
    destruct Hce as ([co_m [Hco_m [Hm_m Hfa_m]]] & _);
    match goal with Hc_ : (genv_cenv _) ! MS._MarioState = Some _ |- _ =>
      tryif constr_eq Hc_ Hco_m then fail else (rewrite Hco_m in Hc_; inv Hc_) end.
    match goal with Hor : (_ || _)%bool = true |- _ => apply orb_prop in Hor as [Hw | Hf] end.
    + apply andb_prop in Hw as [Hw Hty]; apply Pos.eqb_eq in Hw; subst; destruct t; try (discriminate Hty).
      destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hwo & _).
      match goal with Hfo2 : field_offset _ MS._wall _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hwo) in Hfo2; inv Hfo2 end.
      inv H2; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat tshort tptr tint tuint] in Ham; try (discriminate Ham); inv Ham end.
      match goal with Hst : Mem.storev _ _ (Vptr ?bb _) _ = Some _ |- _ =>
        unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
        assert (Huw0 : Mem.unchanged_on (fun b o => b <> bb \/ o < 96 \/ 100 <= o) m m')
          by (eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [H1' | H2']]; [congruence | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia | cbv [size_chunk Mptr Archi.ptr64] in Hi; lia]]);
        split; [reflexivity | split; [exact Hlem | split; [eapply Mem.unchanged_on_implies; [exact Huw0 | intros b o [Hne | [H1' | [H2' | H3']]] _; [left; exact Hne | right; lia | right; lia | right; lia]] |]]];
        intros fl0 Hfl; exists fl0; eapply Mem.load_unchanged_on; [exact Huw0 | intros i Hi; cbn [size_chunk] in Hi; right; lia | exact Hfl] end.
    + apply andb_prop in Hf as [Hf Hrhs]; apply andb_prop in Hf as [Hf Hty]; apply Pos.eqb_eq in Hf; subst.
      destruct t as [| i_f s_f ? | | | | | | |]; try (discriminate Hty); destruct i_f, s_f; try (discriminate Hty).
      destruct a2 as [| | | | | | | | | bop_f e_fl e_fr t_fr | | | |]; try (discriminate Hrhs).
      destruct bop_f; try (discriminate Hrhs).
      destruct e_fl as [| | | | | ? t_fl | | | | | | | |]; try (discriminate Hrhs).
      destruct t_fl as [| if1 sf1 ? | | | | | | |]; try (discriminate Hrhs); destruct if1, sf1; try (discriminate Hrhs).
      destruct e_fr as [z_fr t_fr1 | | | | | | | | | | | | |]; try (discriminate Hrhs).
      destruct t_fr1 as [| if2 sf2 ? | | | | | | |]; try (discriminate Hrhs); destruct if2, sf2; try (discriminate Hrhs).
      destruct t_fr as [| if3 sf3 ? | | | | | | |]; try (discriminate Hrhs); destruct if3, sf3; try (discriminate Hrhs).
      destruct OpMarioStep.ms_offsets_exact as (_ & Hfo & _).
      match goal with Hfo2 : field_offset _ MS._flags _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hfo) in Hfo2; inv Hfo2 end.
      inv H2; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat tshort tptr tint tuint] in Ham; try (discriminate Ham); inv Ham end.
      ocs_inv_eexpr.
      match goal with Hsb : sem_binary_operation _ Oor ?v1 _ _ _ _ = Some ?v2 |- _ =>
        cbn [typeof] in Hsb; unfold sem_binary_operation, sem_or, sem_binarith, sem_cast, classify_cast in Hsb;
        cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb;
        destruct v1; cbn in Hsb; try (discriminate Hsb); inv Hsb end.
      match goal with Hc_ : sem_cast (Vint _) _ _ _ = Some _ |- _ =>
        cbn [typeof] in Hc_; unfold sem_cast, classify_cast in Hc_; cbn in Hc_; change Archi.ptr64 with false in Hc_; cbn in Hc_; inv Hc_ end.
      match goal with Hst : Mem.storev Mint32 _ (Vptr ?bb _) (Vint ?ii) = Some _ |- _ =>
        unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
        rename Hst into Hst_f end.
      match goal with Hst_f : Mem.store Mint32 ?m_pre ?bb 4 (Vint ?ii) = Some ?m_post |- _ =>
        assert (Huf : Mem.unchanged_on (fun b o => b <> bb \/ o < 4 \/ (8 <= o < 96) \/ 100 <= o) m_pre m_post)
          by (eapply Mem.store_unchanged_on; [exact Hst_f | intros o_i Hi [Hne | [H1' | [H2' | H3']]]; [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]]) end.
      split; [reflexivity | split; [exact Hlem | split; [exact Huf |]]].
      intros _ _; pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_f) as Hls; cbn [Val.load_result] in Hls; eexists; exact Hls.
  - apply negb_true_iff in Hok; apply Pos.eqb_neq in Hok.
    split; [reflexivity | split; [rewrite PTree.gso by (exact (not_eq_sym Hok)); exact Hlem | split; [apply Mem.unchanged_on_refl | intros fl0 Hfl; exists fl0; exact Hfl]]].
  - destruct optid as [id |]; destruct a as [| | | | fid t_fn | | | | | | | | |]; try (discriminate Hok);
    destruct t_fn as [| | | | | | t_args t_res cc_fn | |]; try (discriminate Hok).
    + apply andb_prop in Hok as [Hne Hfid]; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply Pos.eqb_eq in Hfid; subst fid.
      match goal with He : eval_expr _ _ _ _ (Evar MS._atan2s _) _ |- _ => rewrite Hid_at in He end;
      rewrite Hid_at in He_at; aqb_resolve_call MU._atan2s Hsym_at Hfd_at.
      match goal with Hfc : eval_funcall _ _ _ (Internal MU.f_atan2s) _ _ _ _ |- _ =>
        destruct (CWS.op_atan2s_pure _ _ _ _ _ _ Hcore Hfc) as [-> ->] end.
      split; [reflexivity | split; [cbn [set_opttemp]; rewrite PTree.gso by (exact (not_eq_sym Hne)); exact Hlem | split; [apply Mem.unchanged_on_refl | intros fl0 Hfl; exists fl0; exact Hfl]]].
    + apply Pos.eqb_eq in Hok; subst fid;
      match goal with He : eval_expr _ _ _ _ (Evar MS._atan2s _) _ |- _ => rewrite Hid_at in He end;
      rewrite Hid_at in He_at; aqb_resolve_call MU._atan2s Hsym_at Hfd_at.
      match goal with Hfc : eval_funcall _ _ _ (Internal MU.f_atan2s) _ _ _ _ |- _ =>
        destruct (CWS.op_atan2s_pure _ _ _ _ _ _ Hcore Hfc) as [-> ->] end.
      split; [reflexivity | split; [exact Hlem | split; [apply Mem.unchanged_on_refl | intros fl0 Hfl; exists fl0; exact Hfl]]].
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_at Hlem H1) as (-> & Hlem1 & Hu1 & Hfl1); destruct (IHHexec2 He_at Hlem1 H2) as (-> & Hlem2 & Hu2 & Hfl2).
    split; [reflexivity | split; [exact Hlem2 | split; [eapply Mem.unchanged_on_trans; eassumption | intros fl0 Hf0; destruct (Hfl1 fl0 Hf0) as [fl1 Hf1]; exact (Hfl2 fl1 Hf1)]]].
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec He_at Hlem H1).
  - apply andb_prop in Hok as [H1 H2]; destruct b; [exact (IHHexec He_at Hlem H1) | exact (IHHexec He_at Hlem H2)].
  - apply andb_prop in Hok as [H1 _]; exact (IHHexec He_at Hlem H1).
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_at Hlem H1) as (-> & Hlem1 & Hu1 & Hfl1); destruct (IHHexec2 He_at Hlem1 H2) as (-> & Hlem2 & Hu2 & Hfl2).
    split; [reflexivity | split; [exact Hlem2 | split; [eapply Mem.unchanged_on_trans; eassumption | intros fl0 Hf0; destruct (Hfl1 fl0 Hf0) as [fl1 Hf1]; exact (Hfl2 fl1 Hf1)]]].
  - apply andb_prop in Hok as [H1 H2].
    destruct (IHHexec1 He_at Hlem H1) as (-> & Hlem1 & Hu1 & Hfl1); destruct (IHHexec2 He_at Hlem1 H2) as (-> & Hlem2 & Hu2 & Hfl2).
    assert (Hlp : ocs_tail_ok (Sloop s1 s2) = true) by (cbn; rewrite H1, H2; reflexivity).
    destruct (IHHexec3 He_at Hlem2 Hlp) as (-> & Hlem3 & Hu3 & Hfl3).
    split; [reflexivity | split; [exact Hlem3 | split; [eapply Mem.unchanged_on_trans; [exact Hu1 | eapply Mem.unchanged_on_trans; eassumption]
                  | intros fl0 Hf0; destruct (Hfl1 fl0 Hf0) as [fl1 Hf1]; destruct (Hfl2 fl1 Hf1) as [fl2 Hf2]; exact (Hfl3 fl2 Hf2)]]].
Qed.

(* ======================================================================= *)
(* 2. Shared Micro-Helpers for `MS.f_perform_{air,ground}_quarter_step`    *)
(* ======================================================================= *)

Lemma ocs_m_field_assign_unch :
  forall ge e le m bm fld fty ch ofs tid t le' m' out,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    field_offset OpMarioStep.ms_ce fld OpMarioStep.mario_state_members = OK (ofs, Full) ->
    access_mode fty = By_value ch ->
    0 <= ofs <= 1000 ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                (Tstruct MS._MarioState noattr)) fld fty)
               (Etempvar tid fty)) t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ ofs + size_chunk ch <= o) m m'.
Proof.
  intros ge e le m bm fld fty ch ofs tid t le' m' out Hce Hlem Hfo Hch Hofs Has.
  eapply (CSL.sl_exec_m_field_assign _ _ _ _ bm fld fty ch ofs) in Has;
    [destruct Has as (-> & -> & -> & v0 & Hst) | exact Hce | exact Hlem | exact Hfo | exact Hch | exact Hofs].
  split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
  eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [congruence | lia | lia]].
Qed.

Lemma ocs_m_ptr_field_assign_temp :
  forall ge e le m bm fld fty ofs tid v_rhs t le' m' out,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    le ! tid = Some v_rhs ->
    field_offset OpMarioStep.ms_ce fld OpMarioStep.mario_state_members = OK (ofs, Full) ->
    (match fty with Tpointer _ _ => True | _ => False end) ->
    0 <= ofs <= 1000 ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                (Tstruct MS._MarioState noattr)) fld fty)
               (Etempvar tid fty)) t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    Mem.load Mptr m' bm ofs = Some (Val.load_result Mptr v_rhs) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ ofs + size_chunk Mptr <= o) m m'.
Proof.
  intros ge e le m bm fld fty ofs tid v_rhs t le' m' out Hce Hlem Hlt Hfo Hptr Hofs Has.
  destruct fty; try contradiction.
  inv Has.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ =>
    inv Hl; [| match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  ocs_inv_eexpr.
  match goal with Hlk : _ ! MS._m = Some _ |- _ => tryif constr_eq Hlk Hlem then fail else (rewrite Hlem in Hlk; inv Hlk) end.
  match goal with Hlk : _ ! tid = Some _ |- _ => tryif constr_eq Hlk Hlt then fail else (rewrite Hlt in Hlk; inv Hlk) end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end.
  destruct Hce as ([co_m [Hco_m [Hm_m Hfa_m]]] & _).
  match goal with Hc_ : (genv_cenv _) ! MS._MarioState = Some _ |- _ =>
    tryif constr_eq Hc_ Hco_m then fail else (rewrite Hco_m in Hc_; inv Hc_) end.
  match goal with Hfo2 : field_offset _ fld _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hfo) in Hfo2; inv Hfo2 end.
  match goal with Hcs : sem_cast ?v1 _ _ _ = Some ?v0 |- _ =>
    cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs;
    destruct v1; cbn in Hcs; try discriminate Hcs; inv Hcs end.
  all: match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha;
    match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode] in Ham; try (discriminate Ham); inv Ham end end.
  all: lazymatch goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
    split; [reflexivity | split; [reflexivity | split; [reflexivity |]]];
    split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst); reflexivity
           | eapply Mem.store_unchanged_on; [exact Hst | intros j Hj [Hne | [Hlo | Hhi]]; [congruence | lia | lia]]] end.
Qed.

Lemma ocs_eval_local_ptr_load :
  forall ge e le m id b t_p v,
    e ! id = Some (b, Tpointer t_p noattr) ->
    eval_expr ge e le m (Evar id (Tpointer t_p noattr)) v ->
    Mem.load Mptr m b 0 = Some v.
Proof.
  intros ge e le m id b t_p v He Hv.
  inv Hv; match goal with Hl : eval_lvalue _ _ _ _ (Evar id _) _ _ _ |- _ =>
    inv Hl; [rewrite He in *; match goal with Hq : Some _ = Some _ |- _ => inv Hq end | rewrite He in *; discriminate] end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd;
    match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; try (discriminate Ham); inv Ham end;
    match goal with Hld : Mem.loadv Mptr _ _ = _ |- _ =>
      unfold Mem.loadv in Hld; rewrite Ptrofs.unsigned_zero in Hld; exact Hld end end.
Qed.

Lemma ocs_m_f32_field_assign_temp :
  forall ge e le m bm fld ofs tid v_rhs t le' m' out,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    le ! tid = Some (Vsingle v_rhs) ->
    field_offset OpMarioStep.ms_ce fld OpMarioStep.mario_state_members = OK (ofs, Full) ->
    0 <= ofs <= 1000 ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                (Tstruct MS._MarioState noattr)) fld tfloat)
               (Etempvar tid tfloat)) t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    Mem.load Mfloat32 m' bm ofs = Some (Vsingle v_rhs) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < ofs \/ ofs + 4 <= o) m m'.
Proof.
  intros ge e le m bm fld ofs tid v_rhs t le' m' out Hce Hlem Hlt Hfo Hofs Has.
  inv Has.
  match goal with Hl : eval_lvalue _ _ _ _ (Efield _ fld _) _ _ _ |- _ =>
    inv Hl; [| match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  ocs_inv_eexpr.
  match goal with Hlk : _ ! MS._m = Some _ |- _ => tryif constr_eq Hlk Hlem then fail else (rewrite Hlem in Hlk; inv Hlk) end.
  match goal with Hlk : _ ! tid = Some _ |- _ => tryif constr_eq Hlk Hlt then fail else (rewrite Hlt in Hlk; inv Hlk) end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end.
  destruct Hce as ([co_m [Hco_m [Hm_m Hfa_m]]] & _).
  match goal with Hc_ : (genv_cenv _) ! MS._MarioState = Some _ |- _ =>
    tryif constr_eq Hc_ Hco_m then fail else (rewrite Hco_m in Hc_; inv Hc_) end.
  match goal with Hfo2 : field_offset _ fld _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hfo) in Hfo2; inv Hfo2 end.
  match goal with Hcs : sem_cast (Vsingle v_rhs) _ _ _ = Some _ |- _ => cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; inv Hcs end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat] in Ham; try (discriminate Ham); inv Ham end end.
  match goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hst; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hst by (change Ptrofs.max_unsigned with 4294967295; lia);
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hld; cbn [Val.load_result] in Hld;
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hld |]]]];
    eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] end.
Qed.

Lemma ocs_m_pos_idx_assign_temp :
  forall ge e le m bm idx tid v_rhs t le' m' out,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    le ! tid = Some (Vsingle v_rhs) ->
    0 <= idx < 3 ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Ederef (Ebinop Oadd
                          (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                          (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3))
                          (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat)
               (Etempvar tid tfloat)) t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    Mem.load Mfloat32 m' bm (60 + 4 * idx) = Some (Vsingle v_rhs) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 60 + 4 * idx \/ 64 + 4 * idx <= o) m m'.
Proof.
  intros ge e le m bm idx tid v_rhs t le' m' out Hce Hlem Hlt Hidx Has.
  inv Has.
  match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ =>
    eapply (CSL.sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | exact Hlem] end.
  ocs_inv_eexpr; match goal with Hlk : _ ! tid = Some _ |- _ => tryif constr_eq Hlk Hlt then fail else (rewrite Hlt in Hlk; inv Hlk) end.
  match goal with Hsb : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof] in Hsb; unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hsb;
    cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
  match goal with Hcs : sem_cast (Vsingle v_rhs) _ _ _ = Some _ |- _ => cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; inv Hcs end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat] in Ham; try (discriminate Ham); inv Ham end end.
  match goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hst;
    replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))))
      with (60 + 4 * idx) in Hst
      by (unfold Ptrofs.of_ints, Ptrofs.mul, Ptrofs.add;
          rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
          rewrite !(Ptrofs.unsigned_repr 60), !(Ptrofs.unsigned_repr 4), !(Ptrofs.unsigned_repr idx) by (change Ptrofs.max_unsigned with 4294967295; lia);
          rewrite (Ptrofs.unsigned_repr (4 * idx)) by (change Ptrofs.max_unsigned with 4294967295; lia);
          rewrite (Ptrofs.unsigned_repr (60 + 4 * idx)) by (change Ptrofs.max_unsigned with 4294967295; lia); lia);
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hld; cbn [Val.load_result] in Hld;
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hld |]]]];
    eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] end.
Qed.

Lemma ocs_eval_local_arr_load :
  forall ge e le m id b_arr idx v,
    e ! id = Some (b_arr, tarray tfloat 3) ->
    0 <= idx < 3 ->
    eval_expr ge e le m
      (Ederef (Ebinop Oadd (Evar id (tarray tfloat 3)) (Econst_int (Int.repr idx) tint) (tptr tfloat)) tfloat) v ->
    Mem.load Mfloat32 m b_arr (4 * idx) = Some v.
Proof.
  intros ge e le m id b_arr idx v He Hidx Hv.
  inv Hv; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He1 : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He1; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He2 : eval_expr _ _ _ _ (Evar id _) _ |- _ =>
    inv He2; match goal with Hl : eval_lvalue _ _ _ _ (Evar id _) _ _ _ |- _ =>
      inv Hl; [rewrite He in *; ocs_clean_some | rewrite He in *; discriminate] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end end.
  ocs_inv_eexpr.
  match goal with Hsb : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof] in Hsb; unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hsb;
    cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat] in Ham; try (discriminate Ham); inv Ham end end.
  unfold Mem.loadv in *;
  replace (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr idx)))))
    with (4 * idx) in *
    by (destruct (Z.eq_dec idx 0) as [->|]; [vm_compute; reflexivity|];
        destruct (Z.eq_dec idx 1) as [->|]; [vm_compute; reflexivity|];
        assert (idx = 2) as -> by lia; vm_compute; reflexivity);
  assumption.
Qed.

Lemma ocs_non_shell_false :
  forall ge e le m id act v,
    le ! id = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    eval_expr ge e le m
      (Ebinop Oand (Etempvar id tuint)
         (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 16) tint) tint) tuint) v ->
    bool_val v tuint m = Some false.
Proof.
  intros ge e le m id act v Hlt Hzero He.
  ocs_inv_eexpr; match goal with Hlk : _ ! id = Some _ |- _ => tryif constr_eq Hlk Hlt then fail else (rewrite Hlt in Hlk; inv Hlk) end.
  match goal with H1 : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in H1; unfold sem_binary_operation, sem_shl, sem_shift in H1; cbn in H1;
    replace (Int.ltu (Int.repr 16) Int.iwordsize) with true in H1 by (vm_compute; reflexivity); inv H1 end.
  match goal with H2 : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in H2; unfold sem_binary_operation, sem_and, sem_binarith, sem_cast, classify_cast in H2;
    cbn in H2; change Archi.ptr64 with false in H2; cbn in H2; inv H2 end.
  replace (Int.shl (Int.repr 1) (Int.repr 16)) with (Int.repr 65536) by (vm_compute; reflexivity).
  rewrite Hzero; reflexivity.
Qed.

Lemma ocs_ptr_eq_null_false :
  forall ge e le m id b_hit v,
    le ! id = Some (Vptr b_hit Ptrofs.zero) ->
    eval_expr ge e le m
      (Ecast (Ebinop Oeq (Etempvar id (tptr (Tstruct MS._Surface noattr)))
                (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool) v ->
    v = Vint Int.zero.
Proof.
  intros ge e le m id b_hit v Hlt He.
  ocs_inv_eexpr; match goal with Hlk : _ ! id = Some _ |- _ => tryif constr_eq Hlk Hlt then fail else (rewrite Hlt in Hlk; inv Hlk) end.
  match goal with H1 : sem_cast (Vint (Int.repr 0)) _ (tptr tvoid) _ = Some _ |- _ => cbn [typeof] in H1; unfold sem_cast, classify_cast in H1; cbn in H1; change Archi.ptr64 with false in H1; cbn in H1; inv H1 end.
  match goal with H2 : sem_binary_operation _ Oeq _ _ _ _ _ = Some _ |- _ =>
    cbn [typeof] in H2; unfold sem_binary_operation, sem_cmp, classify_cmp, cmp_ptr, Val.cmpu, Val.cmpu_bool, Val.of_optbool in H2; cbn in H2;
    change Archi.ptr64 with false in H2; cbn in H2;
    try (replace (Int.eq (Int.repr 0) Int.zero) with true in H2 by (vm_compute; reflexivity));
    cbn in H2;
    match type of H2 with
    | option_map _ (if ?c then Some _ else None) = Some _ => destruct c; cbn in H2; [inv H2 | discriminate H2]
    | (if ?c then Some _ else None) = Some _ => destruct c; cbn in H2; [inv H2 | discriminate H2]
    end end.
  match goal with H3 : sem_cast _ _ tbool _ = Some _ |- _ => cbn [typeof] in H3; unfold sem_cast, classify_cast in H3; cbn in H3; inv H3 end; reflexivity.
Qed.

Lemma ocs_eval_m_floorHeight :
  forall ge e le m bm vv,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge e le m
      (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                      (Tstruct MS._MarioState noattr)) MS._floorHeight tfloat) vv ->
    Mem.load Mfloat32 m bm 112 = Some vv.
Proof.
  intros ge e le m bm vv ([co_m [Hco_m [Hm_m Hfa_m]]] & _) Hlm Hev.
  inv Hev; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._floorHeight _) _ _ _ |- _ =>
    inv Hl; [| match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end] end.
  match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end.
  match goal with He1 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He1 end.
  match goal with Hl1 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl1 end.
  ocs_inv_eexpr; match goal with Hlk : _ ! MS._m = Some _ |- _ => tryif constr_eq Hlk Hlm then fail else (rewrite Hlm in Hlk; inv Hlk) end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end.
  match goal with Hc_ : (genv_cenv _) ! MS._MarioState = Some _ |- _ =>
    tryif constr_eq Hc_ Hco_m then fail else (rewrite Hco_m in Hc_; inv Hc_) end.
  destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _).
  match goal with Hfo : field_offset _ MS._floorHeight _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hof_fh) in Hfo; inv Hfo end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hd; inv Hd; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat] in Ham; try (discriminate Ham); inv Ham end end.
  match goal with Hld : Mem.loadv Mfloat32 _ _ = Some _ |- _ =>
    unfold Mem.loadv in Hld; rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Hld by (change Ptrofs.max_unsigned with 4294967295; lia); exact Hld end.
Qed.

Lemma ocs_m_vel1_assign_zero :
  forall ge e le m bm t le' m' out,
    OpMarioStep.cenv_has_mario_step ge ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge e le m
      (Sassign (Ederef (Ebinop Oadd
                          (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr)))
                                          (Tstruct MS._MarioState noattr)) MS._vel (tarray tfloat 3))
                          (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat)
               (Econst_single (Float32.of_bits (Int.repr 0)) tfloat)) t le' m' out ->
    t = E0 /\ out = Out_normal /\ le' = le /\
    Mem.load Mfloat32 m' bm 76 = Some (Vsingle Float32.zero) /\
    Mem.unchanged_on (fun b o => b <> bm \/ o < 76 \/ 80 <= o) m m'.
Proof.
  intros ge e le m bm t le' m' out ([co_m [Hco_m [Hm_m Hfa_m]]] & _) Hlem Has.
  inv Has; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
    inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with He : eval_expr _ _ _ _ (Efield _ MS._vel _) _ |- _ =>
    inv He; match goal with Hl : eval_lvalue _ _ _ _ (Efield _ MS._vel _) _ _ _ |- _ =>
      inv Hl; [| match goal with Ht : typeof _ = Tunion _ _ |- _ => cbn [typeof] in Ht; discriminate Ht end] end;
    match goal with Ht : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Ht; inv Ht end;
    match goal with He2 : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv He2 end;
    match goal with Hl2 : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl2 end;
    ocs_inv_eexpr; match goal with Hlk : _ ! MS._m = Some _ |- _ => tryif constr_eq Hlk Hlem then fail else (rewrite Hlem in Hlk; inv Hlk) end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end;
    match goal with Hc_ : (genv_cenv _) ! MS._MarioState = Some _ |- _ =>
      tryif constr_eq Hc_ Hco_m then fail else (rewrite Hco_m in Hc_; inv Hc_) end;
    destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & Hvo & _);
    match goal with Hfo : field_offset _ MS._vel _ = OK (_, _) |- _ => rewrite Hm_m, (Hfa_m _ _ Hvo) in Hfo; inv Hfo end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end end.
  ocs_inv_eexpr.
  match goal with Hsb : sem_binary_operation _ Oadd (Vptr _ _) _ (Vint _) _ _ = Some _ |- _ =>
    cbn [typeof] in Hsb; unfold sem_binary_operation, sem_add, classify_add, sem_add_ptr_int in Hsb;
    cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb end.
  match goal with Hcs : sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn in Hcs; inv Hcs end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ham : access_mode _ = _ |- _ => cbn [typeof access_mode tfloat] in Ham; try (discriminate Ham); inv Ham end end.
  match goal with Hst : Mem.storev Mfloat32 _ _ _ = Some _ |- _ =>
    unfold Mem.storev in Hst;
    replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero (Ptrofs.repr 72)) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 1))))) with 76 in Hst by (vm_compute; reflexivity);
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hvy0; cbn [Val.load_result] in Hvy0;
    replace (Float32.of_bits (Int.repr 0)) with Float32.zero in Hvy0 by (vm_compute; reflexivity);
    split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact Hvy0 |]]]];
    eapply Mem.store_unchanged_on; [exact Hst | intros i Hi [Hne | [Hlo | Hhi]]; [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]] end.
Qed.

Local Transparent Float32.cmp Float32.compare.

Lemma ocs_vec3f_copy_range :
  forall ge m b_d base_d b_s base_s x y z t m' vres,
    b_d <> b_s -> Mem.valid_block m b_d ->
    0 <= base_d <= 1000 -> 0 <= base_s <= 1000 ->
    Mem.load Mfloat32 m b_s base_s = Some (Vsingle x) ->
    Mem.load Mfloat32 m b_s (base_s + 4) = Some (Vsingle y) ->
    Mem.load Mfloat32 m b_s (base_s + 8) = Some (Vsingle z) ->
    eval_funcall function_entry2 ge m (Internal MU.f_vec3f_copy)
      [Vptr b_d (Ptrofs.repr base_d); Vptr b_s (Ptrofs.repr base_s)] t m' vres ->
    t = E0 /\
    Mem.unchanged_on (fun b o => Mem.valid_block m b /\ (b <> b_d \/ o < base_d \/ base_d + 12 <= o)) m m' /\
    Mem.load Mfloat32 m' b_d base_d = Some (Vsingle x) /\
    Mem.load Mfloat32 m' b_d (base_d + 4) = Some (Vsingle y) /\
    Mem.load Mfloat32 m' b_d (base_d + 8) = Some (Vsingle z).
Proof.
  intros ge m b_d base_d b_s base_s x y z t m' vres Hne Hvb_d Hbd Hbs Hx Hy Hz Hfc; inv Hfc.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  cbn [fn_vars fn_params fn_temps fn_body MU.f_vec3f_copy] in *.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    inv Ha; match goal with Ha2 : alloc_variables _ _ _ nil _ _ |- _ => inv Ha2 end end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; inv Hb end.
  rename b1 into b_loc.
  assert (Hvb_s : Mem.valid_block m b_s)
    by (eapply Mem.load_valid_access in Hx as [Hp _]; eapply Mem.perm_valid_block; exact (Hp base_s ltac:(cbn; lia))).
  assert (Hne_ld : b_loc <> b_d) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  assert (Hne_ls : b_loc <> b_s) by (intros ->; eapply Mem.fresh_block_alloc; eassumption).
  set (Q := fun b o => Mem.valid_block m b /\ b <> b_loc /\ (b <> b_d \/ o < base_d \/ base_d + 12 <= o)).
  match goal with Halc : Mem.alloc m _ _ = (?mA, b_loc) |- _ =>
    pose proof (Mem.unchanged_on_implies (fun b _ => Mem.valid_block m b) Q m mA
                  (Mem.alloc_unchanged_on _ _ _ _ _ _ Halc) (fun b _ H _ => proj1 H)) as Hu_al end.
  OpMarioStep.step_seq_na.
  match goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Evar MU._dest _) _) _ _ _ _ |- _ => inv Ha end.
  match goal with Hlv : eval_lvalue _ _ _ _ (Evar MU._dest _) _ _ _ |- _ =>
    inv Hlv; [rewrite PTree.gss in *; match goal with E : Some _ = Some _ |- _ => symmetry in E; inv E end
             | rewrite PTree.gss in *; discriminate] end.
  match goal with He : eval_expr _ _ _ _ (Etempvar MU._dest _) _ |- _ =>
    apply OpMarioStep.eval_expr_Etempvar_inv in He;
    match type of He with ?lhs = Some _ =>
      assert (Hlk : lhs = Some (Vptr b_d (Ptrofs.repr base_d))) by OpMarioStep.lookup_m;
      rewrite Hlk in He; inv He; clear Hlk end end.
  OpMarioStep.step_eval.
  match goal with Hc : sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => cbn in Hc; inv Hc end.
  lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    cbn [typeof] in Hal; inv Hal; try (cbn [access_mode] in *; discriminate);
    match goal with Ham : access_mode _ = By_value _ |- _ => cbn [access_mode] in Ham; inv Ham end;
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      cbn [Mem.storev] in Hst; rewrite Ptrofs.unsigned_zero in Hst;
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hloc0;
      cbn [Mptr Archi.ptr64 Val.load_result] in Hloc0; change Mint32 with Mptr in Hloc0;
      pose proof (Mem.unchanged_on_trans _ _ _ _ Hu_al
                    (Mem.store_unchanged_on Q _ _ _ _ _ _ Hst (fun _ _ Hq => proj1 (proj2 Hq) eq_refl))) as Hu0; clear Hst end end.
  Local Ltac vc_step idx b_d base_d b_s base_s Hloc Hsrc Hu Q :=
    OpMarioStep.step_seq_na; OpMarioStep.step_seq_set;
    lazymatch goal with He : eval_expr _ _ _ _ (Evar MU._dest _) _ |- _ =>
      pose proof (OpQuarterStepAndPlatform.eval_expr_local_ptr_var _ _ _ _ _ _ _ _ (PTree.gss _ _ _) Hloc He) as ->; clear He end;
    OpMarioStep.step_seq_set;
    lazymatch goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ =>
      eapply (OpQuarterStepAndPlatform.eval_expr_ptr_idx_load _ _ _ _ MU._src b_s base_s idx) in He;
        [try (replace (base_s + 4 * 0) with base_s in He by lia);
         try (replace (base_s + 4 * 1) with (base_s + 4) in He by lia);
         try (replace (base_s + 4 * 2) with (base_s + 8) in He by lia);
         pose proof (Mem.load_unchanged_on _ _ _ Mfloat32 b_s _ _ Hu ltac:(intros ? _; repeat split; try assumption; [congruence | left; congruence]) Hsrc) as Hsrc_m;
         rewrite Hsrc_m in He; inv He; clear Hsrc_m
        | OpMarioStep.lookup_m | lia | lia] end;
    lazymatch goal with Ha : exec_stmt _ _ _ _ _ (Sassign (Ederef _ _) _) _ _ _ _ |- _ => inv Ha end;
    lazymatch goal with Hlv : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ =>
      eapply (OpQuarterStepAndPlatform.eval_lvalue_ptr_idx _ _ _ _ _ b_d base_d idx) in Hlv;
        [destruct Hlv as (-> & -> & ->) | OpMarioStep.lookup_m | lia | lia] end;
    OpMarioStep.step_eval;
    lazymatch goal with Hal : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      cbn [typeof] in Hal; apply OpQuarterStepAndPlatform.assign_float32_store in Hal; [| lia];
      try (replace (base_d + 4 * 0) with base_d in Hal by lia);
      try (replace (base_d + 4 * 1) with (base_d + 4) in Hal by lia);
      try (replace (base_d + 4 * 2) with (base_d + 8) in Hal by lia) end.
  vc_step 0 b_d base_d b_s base_s Hloc0 Hx Hu0 Q.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d base_d (Vsingle x) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdx1; cbn [Val.load_result] in Hdx1;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc1; rewrite Hloc0 in Hloc1;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu0
                  (Mem.store_unchanged_on Q _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & _ & [Hne' | [Hlo | Hhi]]); [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu1; clear Hst end.
  vc_step 1 b_d base_d b_s base_s Hloc1 Hy Hu1 Q.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 4) (Vsingle y) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdy2; cbn [Val.load_result] in Hdy2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx2; rewrite Hdx1 in Hdx2;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mptr b_loc 0 (or_introl Hne_ld)) as Hloc2; rewrite Hloc1 in Hloc2;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu1
                  (Mem.store_unchanged_on Q _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & _ & [Hne' | [Hlo | Hhi]]); [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu2; clear Hst end.
  vc_step 2 b_d base_d b_s base_s Hloc2 Hz Hu2 Q.
  lazymatch goal with Hst : Mem.store Mfloat32 _ b_d (base_d + 8) (Vsingle z) = Some _ |- _ =>
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hdz3; cbn [Val.load_result] in Hdz3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d base_d ltac:(right; cbn [size_chunk]; lia)) as Hdx3; rewrite Hdx2 in Hdx3;
    pose proof (Mem.load_store_other _ _ _ _ _ _ Hst Mfloat32 b_d (base_d + 4) ltac:(right; cbn [size_chunk]; lia)) as Hdy3; rewrite Hdy2 in Hdy3;
    pose proof (Mem.unchanged_on_trans _ _ _ _ Hu2
                  (Mem.store_unchanged_on Q _ _ _ _ _ _ Hst ltac:(intros i Hi (_ & _ & [Hne' | [Hlo | Hhi]]); [congruence | cbn [size_chunk] in Hi; lia | cbn [size_chunk] in Hi; lia]))) as Hu3; clear Hst end.
  match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
  lazymatch goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some m' |- _ =>
    pose proof (CSH.cks_free_single_env_unch Q _ _ _ _ _ _ Hfr ltac:(intros ? (_ & Hne_ & _); exact (Hne_ eq_refl))) as Huf1;
    pose proof (CSH.cks_free_single_env_unch (fun b _ => b = b_d) _ _ _ _ _ _ Hfr ltac:(intros ? Heq; exact (Hne_ld Heq))) as Hufd end.
  split; [reflexivity |].
  split; [eapply Mem.unchanged_on_implies; [eapply Mem.unchanged_on_trans; [exact Hu3 | exact Huf1] |];
          intros b o [Hv Hrng] _; repeat split; [exact Hv | intros ->; eapply Mem.fresh_block_alloc; eassumption | exact Hrng] |].
  repeat split; (eapply Mem.load_unchanged_on; [exact Hufd | intros; reflexivity | assumption]).
Qed.

Lemma ocs_f32_ge_zero_R :
  forall vy,
    f32_fin vy ->
    Float32.cmp Cge vy (Float32.of_bits (Int.repr 0)) = true ->
    (0 <= f32_R vy)%R.
Proof.
  intros vy Hfin Hcmp.
  replace (Float32.of_bits (Int.repr 0)) with Float32.zero in Hcmp by (vm_compute; reflexivity).
  unfold Float32.cmp, Float32.compare, cmp_of_comparison in Hcmp.
  pose proof (Binary.Bcompare_correct 24 128 vy Float32.zero Hfin eq_refl) as Hbc.
  rewrite Hbc in Hcmp; cbn [f32_R Float32.zero] in Hcmp.
  destruct (Rcompare_spec (f32_R vy) 0%R); cbn in Hcmp; try (discriminate Hcmp); lra.
Qed.

Local Opaque Float32.cmp Float32.compare.

(* ======================================================================= *)
(* 3. Shared 5-Exit-Path Walker for `MS.f_perform_air_quarter_step`        *)
(*    (`mario_step.v:2984-3597`, extracted definitionally via `strip_seq`) *)
(* ======================================================================= *)

Fixpoint strip_seq (n : nat) (s : statement) : statement :=
  match n, s with
  | O, _ => s
  | S k, Ssequence _ s2 => strip_seq k s2
  | S _, _ => s
  end.

Definition air_qstep_after_wall_null : statement :=
  strip_seq 7 (fn_body MS.f_perform_air_quarter_step).

Definition air_qstep_body_unch_pred (bm : block) (b : block) (o : Z) : Prop :=
  b <> bm \/ o < 4 \/ (8 <= o < 60) \/ (72 <= o < 76) \/ (80 <= o < 96) \/
  (100 <= o < 104) \/ (108 <= o < 112) \/ 116 <= o.

Local Lemma exec_air_qstep_ledge_disabled :
  forall ge e le m s_then stepArg t le' m' out,
    le ! MS._stepArg = Some (Vint stepArg) ->
    (Int.and stepArg Int.one = Int.zero \/ exists b_hit, le ! MS._upperWall = Some (Vptr b_hit Ptrofs.zero)) ->
    exec_stmt function_entry2 ge e le m
      (Ssequence
         (Ssequence
            (Sifthenelse (Ebinop Oand (Etempvar MS._stepArg tuint) (Econst_int (Int.repr 1) tint) tuint)
              (Sset MS._t'10 (Ecast (Ebinop Oeq (Etempvar MS._upperWall (tptr (Tstruct MS._Surface noattr)))
                                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool))
              (Sset MS._t'10 (Econst_int (Int.repr 0) tint)))
            (Sifthenelse (Etempvar MS._t'10 tint)
              (Sset MS._t'11 (Ecast (Ebinop One (Etempvar MS._lowerWall (tptr (Tstruct MS._Surface noattr)))
                                       (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) tbool))
              (Sset MS._t'11 (Econst_int (Int.repr 0) tint))))
         (Sifthenelse (Etempvar MS._t'11 tint) s_then Sskip)) t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal /\
    (forall id, id <> MS._t'10 -> id <> MS._t'11 -> le' ! id = le ! id).
Proof.
  intros ge e le m s_then stepArg t le' m' out Hlsa Hledge Hlg.
  inv Hlg;
    [| exfalso;
       match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
         inv H1; [match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'11 _) (Sset MS._t'11 _)) _ _ _ _ |- _ =>
                    inv H2; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end
                 | match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'10 _) (Sset MS._t'10 _)) _ _ _ _ |- _ =>
                    inv H2; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end] end].
  match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ (Sset MS._t'10 _) (Sset MS._t'10 _)) _) _ _ _ Out_normal |- _ =>
    inv H1; [| exfalso; match goal with H2 : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'10 _) (Sset MS._t'10 _)) _ _ _ _ |- _ =>
      inv H2; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end] end.
  match goal with Hif10 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand (Etempvar MS._stepArg _) _ _) _ _) _ _ _ _ |- _ => inv Hif10 end.
  match goal with Hif11 : exec_stmt _ _ _ ?le10 ?m10 (Sifthenelse (Etempvar MS._t'10 _) _ _) _ _ _ _ |- _ =>
    assert (H10 : m10 = m /\ le10 ! MS._t'10 = Some (Vint Int.zero) /\ forall id, id <> MS._t'10 -> le10 ! id = le ! id);
    [ destruct b;
      [ destruct Hledge as [Hz | [b_hit Hvu]];
        [ exfalso; ocs_inv_eexpr;
          match goal with Hlk : _ ! MS._stepArg = Some _ |- _ => tryif constr_eq Hlk Hlsa then fail else (rewrite Hlsa in Hlk; inv Hlk) end;
          match goal with Hsb : sem_binary_operation _ Oand (Vint stepArg) _ _ _ _ = Some ?vv, Hb : bool_val ?vv _ _ = Some true |- _ =>
            cbn [typeof] in Hsb, Hb; unfold sem_binary_operation, sem_and, sem_binarith, sem_cast, classify_cast in Hsb;
            cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb; inv Hsb;
            change (Int.repr 1) with Int.one in Hb; rewrite Hz in Hb;
            unfold bool_val, classify_bool in Hb; cbn in Hb;
            replace (Int.eq Int.zero Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb; discriminate Hb end
        | match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'10 _) _ _ _ _ |- _ => inv Hs end;
          match goal with He : eval_expr _ _ _ _ (Ecast (Ebinop Oeq _ _ _) tbool) _ |- _ =>
            eapply ocs_ptr_eq_null_false in He; [subst | exact Hvu] end;
          split; [reflexivity | split; [apply PTree.gss | intros id Hne; apply PTree.gso; exact Hne]] ]
      | match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'10 _) _ _ _ _ |- _ => inv Hs; ocs_inv_eexpr end;
        split; [reflexivity | split; [change (Int.repr 0) with Int.zero; apply PTree.gss | intros id Hne; apply PTree.gso; exact Hne]] ]
    | destruct H10 as (-> & Ht10_z & Hkeep10);
      match goal with Hs10 : exec_stmt _ _ _ _ _ (if b then Sset MS._t'10 _ else Sset MS._t'10 _) ?t10 _ _ _ |- _ =>
        assert (Ht10_e : t10 = E0) by (destruct b; inv Hs10; reflexivity); subst t10 end;
      inv Hif11; ocs_inv_eexpr;
      match goal with Hlk : _ ! MS._t'10 = Some ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
        tryif constr_eq Hlk Ht10_z then fail else (rewrite Ht10_z in Hlk; inv Hlk; cbn [typeof] in Hb; unfold bool_val, classify_bool in Hb; cbn in Hb;
          replace (Int.eq Int.zero Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb; inv Hb) end;
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'11 _) _ _ _ _ |- _ => inv Hs; ocs_inv_eexpr end;
      match goal with Hif_lg : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'11 _) _ Sskip) _ _ _ _ |- _ =>
        inv Hif_lg; ocs_inv_eexpr;
        match goal with Hlk : (PTree.set MS._t'11 _ _) ! MS._t'11 = Some ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
          rewrite PTree.gss in Hlk; inv Hlk; cbn [typeof] in Hb; unfold bool_val, classify_bool in Hb; cbn in Hb;
          replace (Int.eq (Int.repr 0) Int.zero) with true in Hb by (vm_compute; reflexivity); cbn in Hb; inv Hb end;
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end;
      repeat (rewrite E0_left in * || rewrite E0_right in *);
      split; [reflexivity | split; [reflexivity | split; [reflexivity | intros id Hn10 Hn11; rewrite PTree.gso by exact Hn11; exact (Hkeep10 id Hn10)]]] ] end.
Qed.

(** Walks ALL 5 exit paths of `air_qstep_after_wall_null` (`mario_step.v:2984-3597`):
    - Path 1 (`floor == NULL`): `pos.{x,z} = (px, pz)`, `pos.y in {y1, m->floorHeight}`, `vel.y = vy`
    - Path 2 (`nextPos[1] <= floorHeight`):
      - 2a (`nextPos[1] - floorHeight > -78`): `pos = (dx_l, fh, dz_l)`, `m->floorHeight = fh`, `vel.y = vy`
      - 2b (else): `pos = (px, fh, pz)`, `vel.y = vy`
    - Path 3 (`nextPos[1] + 160 > ceilHeight`):
      - 3a (`vel[1] >= 0`): `pos = (px, py, pz)`, `vel.y = 0.0f` (`0 <= f32_R vy`)
      - 3b (`nextPos[1] <= m->floorHeight`): `pos = (px, m->floorHeight, pz)`, `vel.y = vy`
      - 3c (else): `pos = (px, y1, pz)`, `vel.y = vy`
    - Path 4 (`check_ledge_grab`): operationally DISABLED whenever `stepArg & 1 == 0` OR `upperWall = Vptr b_hit 0`!
    - Path 5 (normal air move + wall tail): `pos = (dx_l, y1, dz_l)`, `m->floorHeight = fh`, `vel.y = vy`. *)
Theorem exec_air_qstep_body_cases :
  forall lp e le m_w bm bnp bfl stepArg act px py pz vx vy vz dx_l y1 dz_l fh t le' m_end out,
    JRBLinkCore.jrb_linked_core lp ->
    e ! MS._nextPos = Some (bnp, tarray tfloat 3) ->
    e ! MS._floor = Some (bfl, tptr (Tstruct MS._Surface noattr)) ->
    e ! MS._atan2s = None ->
    e ! MU._vec3f_copy = None ->
    bnp <> bm ->
    bfl <> bm ->
    Mem.valid_block m_w bm ->
    le ! MS._m = Some (Vptr bm Ptrofs.zero) ->
    le ! MS._stepArg = Some (Vint stepArg) ->
    le ! MS._floorHeight = Some (Vsingle fh) ->
    (Int.and stepArg Int.one = Int.zero \/ exists b_hit, le ! MS._upperWall = Some (Vptr b_hit Ptrofs.zero)) ->
    Mem.load Mfloat32 m_w bm 60 = Some (Vsingle px) ->
    Mem.load Mfloat32 m_w bm 64 = Some (Vsingle py) ->
    Mem.load Mfloat32 m_w bm 68 = Some (Vsingle pz) ->
    Mem.load Mfloat32 m_w bm 72 = Some (Vsingle vx) ->
    Mem.load Mfloat32 m_w bm 76 = Some (Vsingle vy) ->
    Mem.load Mfloat32 m_w bm 80 = Some (Vsingle vz) ->
    Mem.load Mint32 m_w bm 12 = Some (Vint act) ->
    Int.and act (Int.repr 65536) = Int.zero ->
    Mem.load Mfloat32 m_w bnp 0 = Some (Vsingle dx_l) ->
    Mem.load Mfloat32 m_w bnp 4 = Some (Vsingle y1) ->
    Mem.load Mfloat32 m_w bnp 8 = Some (Vsingle dz_l) ->
    exec_stmt function_entry2 (globalenv lp) e le m_w air_qstep_after_wall_null t le' m_end out ->
    t = E0 /\
    Mem.unchanged_on (fun b o => Mem.valid_block m_w b /\ air_qstep_body_unch_pred bm b o) m_w m_end /\
    (Mem.unchanged_on (fun b o => b = bm /\ 112 <= o < 116) m_w m_end \/
     Mem.load Mfloat32 m_end bm 112 = Some (Vsingle fh)) /\
    (Mem.unchanged_on (fun b o => b = bm /\ 104 <= o < 108) m_w m_end \/
     exists v_fl, Mem.load Mptr m_w bfl 0 = Some v_fl /\ v_fl <> Vnullptr /\
                  Mem.load Mptr m_end bm 104 = Some (Val.load_result Mptr v_fl)) /\
    (forall fl0, Mem.load Mint32 m_w bm 4 = Some (Vint fl0) -> exists fl', Mem.load Mint32 m_end bm 4 = Some (Vint fl')) /\
    exists px' py' pz' vy',
      Mem.load Mfloat32 m_end bm 60 = Some (Vsingle px') /\
      Mem.load Mfloat32 m_end bm 64 = Some (Vsingle py') /\
      Mem.load Mfloat32 m_end bm 68 = Some (Vsingle pz') /\
      Mem.load Mfloat32 m_end bm 76 = Some (Vsingle vy') /\
      ((px' = px /\ pz' = pz) \/ (px' = dx_l /\ pz' = dz_l)) /\
      (py' = py \/ py' = y1 \/ py' = fh \/ Mem.load Mfloat32 m_w bm 112 = Some (Vsingle py')) /\
      (vy' = vy \/ (vy' = Float32.zero /\ (f32_fin vy -> (0 <= f32_R vy)%R))).
Proof.
  intros lp e le m_w bm bnp bfl stepArg act px py pz vx vy vz dx_l y1 dz_l fh t le' m_end out
    Hcore He_np He_fl He_at He_vc Hnp_bm Hfl_bm Hvb_bm Hlem Hlsa Hlfh Hledge
    Hpx Hpy Hpz Hvx Hvy Hvz Hact Hnshell Lnp0 Lnp1 Lnp2 Hexec.
  pose proof (OpPerformStepLoops.linked_core_preserves_perform_step_loops lp Hcore) as (_ & Hce & _).
  destruct (ocs_core_resolves lp Hcore) as (_ & (b_vc & Hsym_vc & Hfd_vc) & _).
  destruct ocs_ident_eq as (_ & _ & _ & _ & Hid_vc & _).
  cbv [air_qstep_after_wall_null strip_seq fn_body MS.f_perform_air_quarter_step] in Hexec.
  (* Exit path 1: if (floor == NULL) *)
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
    inv Hsq end.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
      inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'41 _) _ _ _ _ |- _ => inv Hs end.
    lazymatch goal with Hev : eval_expr _ _ _ ?mw (Evar MS._floor _) ?vfl |- _ =>
      pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ vfl He_fl Hev) as Hld_fl_w;
      rename vfl into v_fl end.
    lazymatch goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
      inv Hif; destruct b;
      [ exfalso;
        match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'43 _) _) (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
          inv Hb1; [| congruence];
          match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
            inv Hb2; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end
      | assert (Hvfl_nn : v_fl <> Vnullptr);
        [ intros ->; ocs_inv_eexpr;
          match goal with Hlk : (PTree.set MS._t'41 _ _) ! MS._t'41 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
          try (match goal with Hcs : sem_cast _ _ _ _ = Some _ |- _ =>
                 cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs; cbn in Hcs; inv Hcs end);
          lazymatch goal with Hsb : sem_binary_operation _ Oeq _ _ _ _ _ = Some ?vv, Hb : bool_val ?vv _ _ = Some false |- _ =>
            cbn [typeof] in Hsb, Hb; unfold Vnullptr, sem_binary_operation, sem_cmp, classify_cmp, cmp_ptr, sem_cast, classify_cast, Val.of_optbool, Val.of_bool in Hsb;
            cbn in Hsb; change Archi.ptr64 with false in Hsb; cbn in Hsb;
            replace (Int.eq Int.zero (Int.repr 0)) with true in Hsb by (vm_compute; reflexivity); cbn in Hsb; inv Hsb;
            unfold bool_val, classify_bool in Hb; cbn in Hb;
            replace (Int.eq Int.one Int.zero) with false in Hb by (vm_compute; reflexivity); cbn in Hb; discriminate Hb end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] ] end.
    (* ACT_FLAG_RIDING_SHELL -> FALSE *)
    OpMarioStep.step_seq_na.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'40 _) (Sifthenelse _ _ _)) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv Hsq; [| exfalso; match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'40 _) _) _ _ _ _ |- _ =>
        inv H1; [match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ (Sset MS._t'6 _) (Sset MS._t'6 _)) _ _ _ _ |- _ =>
                   inv Hif; destruct b; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end end
                | match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end] end.
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'40 _) _) _ _ _ _ |- _ =>
      inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'40 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ MS._action _) _ |- _ =>
      eapply OpMarioStep.eval_expr_action_load in He; [| exact Hce | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem];
      rewrite Hact in He; inv He end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oand _ _ _) _ _) _ _ _ _ |- _ => inv Hif end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oand (Etempvar MS._t'40 _) _ _) ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
      cbn [typeof] in Hb; eapply ocs_non_shell_false in He; [rewrite He in Hb; inv Hb | apply PTree.gss | exact Hnshell] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'6 _) _ _ _ _ |- _ => inv Hs; ocs_inv_eexpr end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar MS._t'6 _) _ Sskip) _ _ _ _ |- _ =>
      inv Hif; ocs_inv_eexpr;
      match goal with Hlk : (PTree.set MS._t'6 _ _) ! MS._t'6 = Some ?vv, Hb : bool_val ?vv _ _ = Some _ |- _ =>
        rewrite PTree.gss in Hlk; inv Hlk; cbn [typeof] in Hb; unfold bool_val, classify_bool in Hb; cbn in Hb;
        try (replace (Int.eq (Int.repr 0) Int.zero) with true in Hb by (vm_compute; reflexivity)); cbn in Hb; inv Hb end;
      match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end end.
    (* Exit path 2: if (nextPos[1] <= floorHeight) *)
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'35 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
      inv Hsq end.
    + match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'35 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
        inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'35 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hif; destruct b;
        [ exfalso;
          match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
            inv Hb1; [| congruence];
            match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
              inv Hb2; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
      (* Exit path 3: if (nextPos[1] + 160 > ceilHeight) *)
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'26 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
        inv Hsq end.
      * match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'26 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
          inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'26 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
          inv Hif; destruct b;
          [ exfalso;
            match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Ssequence _ (Sreturn _)))) _ _ _ Out_normal |- _ =>
              inv Hb1; [| congruence];
              match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
                inv Hb2; [| congruence];
                match goal with Hb3 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
                  inv Hb3; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end end
          | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
        (* Exit path 4: check_ledge_grab — DISABLED by Hledge! *)
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Ssequence (Sifthenelse (Ebinop Oand (Etempvar MS._stepArg _) _ _) _ _) _) (Sifthenelse (Etempvar MS._t'11 _) _ Sskip)) _) _ _ _ _ |- _ =>
          inv Hsq end;
          match goal with Hlg : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sifthenelse (Ebinop Oand (Etempvar MS._stepArg _) _ _) _ _) _) (Sifthenelse (Etempvar MS._t'11 _) _ Sskip)) _ _ _ _ |- _ =>
            eapply (exec_air_qstep_ledge_disabled _ _ _ _ _ stepArg) in Hlg;
              [ destruct Hlg as (-> & Hm_lg & Hout_lg & Hkeep_lg); try (exfalso; congruence); rewrite Hm_lg in *; clear Hm_lg
              | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hlsa
              | destruct Hledge as [Hz | [b_hit Hvu]]; [left; exact Hz | right; exists b_hit; repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hvu] ] end.
        match goal with H5 : exec_stmt _ _ _ ?le5 _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ =>
          assert (Hlem_5 : le5 ! MS._m = Some (Vptr bm Ptrofs.zero))
            by (rewrite Hkeep_lg by (intro H_; discriminate H_); repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem);
          assert (Hlfh_5 : le5 ! MS._floorHeight = Some (Vsingle fh))
            by (rewrite Hkeep_lg by (intro H_; discriminate H_); repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlfh) end.
        (* Exit path 5: vec3f_copy(m->pos, nextPos) + m->floor = floor + m->floorHeight = floorHeight + wall tail *)
        OpMarioStep.step_seq_na.
        match goal with Hc : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Hc end.
        match goal with He : eval_expr _ _ _ _ (Evar MS._vec3f_copy _) _ |- _ => rewrite Hid_vc in He end.
        aqb_resolve_call MU._vec3f_copy Hsym_vc Hfd_vc.
        repeat match goal with Hargs : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hargs end.
        match goal with He : eval_expr _ _ _ _ (Efield _ MS._pos _) _ |- _ =>
          eapply (CSL.sl_eval_m_pos_ptr _ _ _ _ bm) in He; [subst | exact Hce | exact Hlem_5] end.
        match goal with He : eval_expr _ _ _ _ (Evar MS._nextPos _) _ |- _ =>
          inv He; match goal with Hl : eval_lvalue _ _ _ _ (Evar MS._nextPos _) _ _ _ |- _ =>
            inv Hl; [match goal with Hlk : e ! MS._nextPos = Some _ |- _ =>
                       tryif constr_eq Hlk He_np then fail else (rewrite He_np in Hlk; inv Hlk) end
                    | match goal with Hlk : e ! MS._nextPos = None |- _ => rewrite He_np in Hlk; discriminate Hlk end] end;
          match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in Hd; inv Hd; try (match goal with Ham : access_mode _ = _ |- _ => cbn [access_mode] in Ham; discriminate Ham end) end end.
        repeat match goal with Hcs : sem_cast (Vptr _ _) _ (tptr _) _ = Some _ |- _ => cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs; change Archi.ptr64 with false in Hcs; cbn in Hcs; inv Hcs end.
        match goal with Hfc_c : eval_funcall _ _ _ (Internal MU.f_vec3f_copy) _ _ _ _ |- _ => rename Hfc_c into Hfc_vc end.
        try rewrite Ptrofs.add_zero_l in Hfc_vc; change Ptrofs.zero with (Ptrofs.repr 0) in Hfc_vc.
        destruct (ocs_vec3f_copy_range _ _ bm 60 _ 0 dx_l y1 dz_l _ _ _ (not_eq_sym Hnp_bm) Hvb_bm ltac:(lia) ltac:(lia) Lnp0 Lnp1 Lnp2 Hfc_vc)
          as (-> & Hu_c2 & Lpx_2 & Lpy_2 & Lpz_2); cbn [Z.add Pos.add Pos.succ] in Lpx_2, Lpy_2, Lpz_2.
        match type of Hu_c2 with Mem.unchanged_on _ _ ?mc2 => rename mc2 into m_c2 end.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'24 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'24 _) _ _ _ _ |- _ => inv Hs end.
        assert (Hvb_fl_w : Mem.valid_block _ bfl)
          by (eapply Mem.load_valid_access in Hld_fl_w as [Hp _]; eapply Mem.perm_valid_block; exact (Hp 0 ltac:(cbv [size_chunk Mptr Archi.ptr64]; lia))).
        lazymatch goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?v24 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v24 He_fl Hev) as Hld_fl_c2;
          rewrite (Mem.load_unchanged_on _ _ _ Mptr bfl 0 _ Hu_c2 (fun _ _ => conj Hvb_fl_w (or_introl Hfl_bm)) Hld_fl_w) in Hld_fl_c2;
          injection Hld_fl_c2 as <- end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'24 v_fl) in Has;
            [destruct Has as (-> & _ & -> & Lfl2 & Hu_fl2)
            | exact Hce | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_5 | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lfh2 & Hu_fh2)
            | exact Hce
            | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_5
            | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlfh_5
            | exact Hof_fh | lia] end.
        match goal with Ht : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sifthenelse (Ebinop One _ _ _) _ _) _) (Sreturn _)) _ _ _ _ |- _ =>
          eapply (exec_air_qstep_wall_tail_preserves lp _ _ _ _ _ _ _ _ bm Hcore) in Ht;
            [destruct Ht as (-> & _ & Hu_tl & Hfl_tl)
            | exact He_at
            | rewrite PTree.gso by (intro H_; discriminate H_); exact Hlem_5
            | vm_compute; reflexivity] end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        match type of Hpx with Mem.load _ ?m_init _ _ = _ =>
          assert (Hu_tail : Mem.unchanged_on (fun b o => Mem.valid_block m_init b /\ air_qstep_body_unch_pred bm b o) m_init m_end) end.
        { unfold air_qstep_body_unch_pred in *.
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_c2 | intros b o [Hvb Hpre] _; split; [exact Hvb | destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]]] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fl2 | intros b o [_ Hpre] _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |].
          eapply Mem.unchanged_on_trans;
            [eapply Mem.unchanged_on_implies; [exact Hu_fh2 | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |].
          eapply Mem.unchanged_on_implies; [exact Hu_tl | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]]. }
        match type of Hu_c2 with Mem.unchanged_on _ _ ?mc2 =>
          assert (Hu_fl_tl : Mem.unchanged_on (fun b o => b = bm /\ (60 <= o < 84)) mc2 m_end) end.
        { eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_fl2 | intros b o [-> Ho] _; cbv [size_chunk Mptr Archi.ptr64]; right; lia] |].
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_fh2 | intros b o [-> Ho] _; right; lia] |].
          eapply Mem.unchanged_on_implies; [exact Hu_tl | intros b o [-> Ho] _; right; lia]. }
        split; [reflexivity | split; [exact Hu_tail |]].
        split; [right; eapply Mem.load_unchanged_on; [exact Hu_tl | intros i Hi; cbn in Hi; right; lia | exact Lfh2] |].
        split; [right; exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn |
                  eapply Mem.load_unchanged_on; [exact Hu_tl | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia |
                    eapply Mem.load_unchanged_on; [exact Hu_fh2 | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl2]]]] |].
        split.
        { intros fl0 Hfl0; apply Hfl_tl with (fl0 := fl0);
          eapply Mem.load_unchanged_on; [exact Hu_fh2 | intros i Hi; cbn in Hi; right; lia |
            eapply Mem.load_unchanged_on; [exact Hu_fl2 | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia |
              eapply Mem.load_unchanged_on; [exact Hu_c2 | intros i Hi; cbn in Hi; split; [exact Hvb_bm | right; lia] | exact Hfl0]]]. }
        exists dx_l, y1, dz_l, vy; repeat split;
          try (eapply Mem.load_unchanged_on; [exact Hu_fl_tl | intros i Hi; cbn in Hi; split; [reflexivity | lia] | assumption]);
          try (eapply Mem.load_unchanged_on; [exact Hu_fl_tl | intros i Hi; cbn in Hi; split; [reflexivity | lia] |
                 eapply Mem.load_unchanged_on; [exact Hu_c2 | intros i Hi; cbn in Hi; split; [exact Hvb_bm | right; lia] | exact Hvy]]);
          [right; split; reflexivity | right; left; reflexivity | left; reflexivity].
      * (* Exit path 3 taken: nextPos[1] + 160 > ceilHeight *)
        match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'26 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
          inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'26 _) _ _ _ _ |- _ => inv Hs end.
        match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
          inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'31 _) (Sifthenelse _ _ Sskip)) _) _ _ _ _ |- _ =>
          inv Hsq end.
        -- match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'31 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
             inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
           match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'31 _) _ _ _ _ |- _ => inv Hs end.
           match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
             inv Hif; destruct b;
             [ exfalso; match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence (Sassign _ _) (Ssequence _ (Sreturn _))) _ _ _ Out_normal |- _ =>
                 inv Hb1; [| congruence];
                 match goal with Hb2 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
                   inv Hb2; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end end
             | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
           match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'28 _) _) _) _ _ _ _ |- _ => inv Hsq end.
           ++ (* Path 3c: m->pos[1] = nextPos[1] *)
              match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'28 _) _) _ _ _ Out_normal |- _ =>
                inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'28 _) _ _ _ _ |- _ => inv Hs end.
              match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'29 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
                inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'29 _) _ _ _ _ |- _ => inv Hs end.
              match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
                inv Hif; destruct b;
                [ exfalso; match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
                    inv Hb1; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end
                | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
              OpMarioStep.step_seq_na.
              match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'27 _) (Sassign _ _)) _ _ _ _ |- _ =>
                inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'27 _) _ _ _ _ |- _ => inv Hs end.
              match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) _ _) _) _ |- _ =>
                eapply (ocs_eval_local_arr_load _ _ _ _ MS._nextPos bnp 1) in He;
                  [cbn [Z.mul Pos.mul] in He; rewrite Lnp1 in He; inv He | exact He_np | lia] end.
              match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
                eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'27 y1) in Has;
                  [destruct Has as (-> & _ & -> & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
                  | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
              match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
              repeat (rewrite E0_left in * || rewrite E0_right in *).
              split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
              split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
              split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
              split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
              exists px, y1, pz, vy; repeat split;
                try (eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | assumption]);
                try exact Lpy_s; [left; split; reflexivity | right; left; reflexivity | left; reflexivity].
           ++ (* Path 3b: m->pos[1] = m->floorHeight *)
              match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'28 _) _) _ _ _ _ |- _ =>
                inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'28 _) _ _ _ _ |- _ => inv Hs end.
              match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'29 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
                inv H2; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'29 _) _ _ _ _ |- _ => inv Hs end.
              match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
                inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
              OpMarioStep.step_seq_na.
              match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'30 _) (Sassign _ _)) _ _ _ _ |- _ =>
                inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
              match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'30 _) _ _ _ _ |- _ => inv Hs end.
              match goal with Has : exec_stmt _ _ _ (PTree.set MS._t'30 ?vv ?le0) _ (Sassign _ (Etempvar MS._t'30 tfloat)) _ _ _ _,
                              He : eval_expr _ _ ?le0 _ (Efield _ MS._floorHeight _) ?vv |- _ =>
                eapply (ocs_eval_m_floorHeight _ _ _ _ bm) in He;
                  [| exact Hce | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hlem];
                rename He into Hmfh_v;
                inv Has; ocs_inv_eexpr;
                match goal with Hlk : (PTree.set MS._t'30 vv le0) ! MS._t'30 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
                match goal with Hcs : sem_cast ?v_s _ _ _ = Some _ |- _ =>
                  cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs;
                  is_var v_s; destruct v_s; cbn in Hcs; try (discriminate Hcs); inv Hcs end;
                assert (Has2 : exec_stmt function_entry2 (globalenv lp) _ _ _
                                 (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat) (Etempvar MS._t'30 tfloat))
                                 E0 _ _ Out_normal) by (econstructor; [eassumption | econstructor; apply PTree.gss | reflexivity | eassumption]);
                eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'30) in Has2;
                  [destruct Has2 as (_ & _ & _ & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
                  | exact Hce | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
              match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
              repeat (rewrite E0_left in * || rewrite E0_right in *).
              split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
              split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
              split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
              split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
              eexists px, _, pz, vy; repeat split;
                try (eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | assumption]);
                try exact Lpy_s; [left; split; reflexivity | right; right; right; exact Hmfh_v | left; reflexivity].
        -- (* Path 3a: m->vel[1] >= 0.0f -> m->vel[1] = 0.0f *)
           match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'31 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
             inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
           match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'31 _) _ _ _ _ |- _ => inv Hs end.
           match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr 1) tint) _) _) _ |- _ =>
             eapply (OpMarioStep.eval_expr_vel_load _ _ _ _ bm 1) in He;
               [cbn [Z.mul Z.add Pos.mul Pos.add Pos.succ] in He; rewrite Hvy in He; inv He
               | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | lia] end.
           match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
             inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
           assert (Hvy_ge0 : Float32.cmp Cge vy (Float32.of_bits (Int.repr 0)) = true).
           { ocs_inv_eexpr.
             match goal with Hlk : (PTree.set MS._t'31 (Vsingle vy) _) ! MS._t'31 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end.
             match goal with Hsb : sem_binary_operation _ Oge (Vsingle vy) _ (Vsingle _) _ _ = Some ?vv,
                             Hbv : bool_val ?vv _ _ = Some true |- _ =>
               cbn [typeof] in Hsb, Hbv; unfold sem_binary_operation, sem_cmp, classify_cmp, sem_binarith, sem_cast, classify_cast, Val.of_bool in Hsb; cbn in Hsb; inv Hsb;
               unfold bool_val, classify_bool in Hbv; cbn in Hbv;
               destruct (Float32.cmp Cge vy (Float32.of_bits (Int.repr 0)));
               [reflexivity | replace (Int.eq Int.zero Int.zero) with true in Hbv by (vm_compute; reflexivity); cbn in Hbv; discriminate Hbv] end. }
           OpMarioStep.step_seq_na.
           match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Ederef (Ebinop Oadd (Efield _ MS._vel _) _ _) _) _) _ _ _ _ |- _ =>
             eapply (ocs_m_vel1_assign_zero _ _ _ _ bm) in Has;
               [destruct Has as (-> & _ & -> & Hvy0 & Hu_v)
               | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem] end.
           match goal with Hr : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ _ |- _ =>
             eapply CSH.exec_stmt_no_mem_write in Hr; [destruct Hr as [-> ->] | vm_compute; reflexivity] end.
           repeat (rewrite E0_left in * || rewrite E0_right in *).
           split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_v | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
           split; [left; eapply Mem.unchanged_on_implies; [exact Hu_v | intros b o [-> Ho] _; right; lia] |].
           split; [left; eapply Mem.unchanged_on_implies; [exact Hu_v | intros b o [-> Ho] _; right; lia] |].
           split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_v | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
           exists px, py, pz, Float32.zero; repeat split;
             try (eapply Mem.load_unchanged_on; [exact Hu_v | intros i Hi; cbn in Hi; right; lia | assumption]);
             [exact Hvy0
             | left; split; reflexivity
             | left; reflexivity
             | right; split; [reflexivity | intro Hfin; exact (ocs_f32_ge_zero_R vy Hfin Hvy_ge0)]].
    + (* Exit path 2 taken: nextPos[1] <= floorHeight *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'35 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
        inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'35 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
      OpMarioStep.step_seq_na.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Ogt _ _ _) _ Sskip) _ _ _ _ |- _ => inv Hif2 end.
      destruct b.
      * (* Path 2a: pos = (dx_l, fh, dz_l), m->floor = floor, m->floorHeight = fh *)
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'38 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'38 _) _ _ _ _ |- _ => inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) (Econst_int (Int.repr 0) tint) _) _) _ |- _ =>
          eapply (ocs_eval_local_arr_load _ _ _ _ MS._nextPos bnp 0) in He;
            [cbn [Z.mul Pos.mul] in He; rewrite Lnp0 in He; inv He | exact He_np | lia] end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 0 MS._t'38 dx_l) in Has;
            [destruct Has as (-> & _ & -> & Lpx_b & Hu_b0); cbn [Z.mul Z.add] in Lpx_b, Hu_b0
            | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'37 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'37 _) _ _ _ _ |- _ => inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) (Econst_int (Int.repr 2) tint) _) _) _ |- _ =>
          eapply (ocs_eval_local_arr_load _ _ _ _ MS._nextPos bnp 2) in He;
            [cbn [Z.mul Pos.mul] in He; rewrite (Mem.load_unchanged_on _ _ _ Mfloat32 bnp 8 _ Hu_b0 (fun _ _ => or_introl Hnp_bm) Lnp2) in He; inv He | exact He_np | lia] end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
          eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 2 MS._t'37 dz_l) in Has;
            [destruct Has as (-> & _ & -> & Lpz_b & Hu_b2); cbn [Z.mul Z.add] in Lpz_b, Hu_b2
            | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'36 _) (Sassign _ _)) _ _ _ _ |- _ =>
          inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'36 _) _ _ _ _ |- _ => inv Hs end.
        lazymatch goal with Hev : eval_expr _ _ _ _ (Evar MS._floor _) ?v36 |- _ =>
          pose proof (ocs_eval_local_ptr_load _ _ _ _ MS._floor bfl _ v36 He_fl Hev) as Hld_fl_b2;
          rewrite (Mem.load_unchanged_on _ _ _ Mptr bfl 0 _ Hu_b2 (fun _ _ => or_introl Hfl_bm)
                     (Mem.load_unchanged_on _ _ _ Mptr bfl 0 _ Hu_b0 (fun _ _ => or_introl Hfl_bm) Hld_fl_w)) in Hld_fl_b2;
          injection Hld_fl_b2 as <- end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ _ |- _ =>
          destruct OpMarioStep.ms_offsets_exact as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hof_fl & _);
          eapply (ocs_m_ptr_field_assign_temp _ _ _ _ bm MS._floor _ 104 MS._t'36 v_fl) in Has;
            [destruct Has as (-> & _ & -> & Lfl_b & Hu_bfl)
            | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | apply PTree.gss | exact Hof_fl | exact I | lia] end.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ _ |- _ =>
          destruct OpQuarterStepAndPlatform.ms_offsets_quarter_exact as (Hof_fh & _);
          eapply (ocs_m_f32_field_assign_temp _ _ _ _ bm MS._floorHeight 112 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lfh_b & Hu_bfh)
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlfh
            | exact Hof_fh | lia] end.
        OpMarioStep.step_seq_na.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ (Etempvar MS._floorHeight tfloat)) _ _ _ _ |- _ =>
          eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lpy_b & Hu_b1); cbn [Z.mul Z.add] in Lpy_b, Hu_b1
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlfh
            | lia] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        match type of Hpx with Mem.load _ ?m_init _ _ = _ =>
          assert (Hu_2a : Mem.unchanged_on (fun b o => air_qstep_body_unch_pred bm b o \/ (b = bm /\ ((4 <= o < 8) \/ (76 <= o < 80)))) m_init m_end) end.
        { unfold air_qstep_body_unch_pred in *.
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_b0 | intros b o Hpre _; destruct Hpre as [[Hne | Hrng] | [-> Ho]]; [left; exact Hne | right; lia | right; lia]] |].
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_b2 | intros b o Hpre _; destruct Hpre as [[Hne | Hrng] | [-> Ho]]; [left; exact Hne | right; lia | right; lia]] |].
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_bfl | intros b o Hpre _; cbv [size_chunk Mptr Archi.ptr64]; destruct Hpre as [[Hne | Hrng] | [-> Ho]]; [left; exact Hne | right; lia | right; lia]] |].
          eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Hu_bfh | intros b o Hpre _; destruct Hpre as [[Hne | Hrng] | [-> Ho]]; [left; exact Hne | right; lia | right; lia]] |].
          eapply Mem.unchanged_on_implies; [exact Hu_b1 | intros b o Hpre _; destruct Hpre as [[Hne | Hrng] | [-> Ho]]; [left; exact Hne | right; lia | right; lia]]. }
        split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_2a | intros b o [_ Hp] _; left; exact Hp] |]].
        split; [right; eapply Mem.load_unchanged_on; [exact Hu_b1 | intros i Hi; cbn in Hi; right; lia | exact Lfh_b] |].
        split; [right; exists v_fl; split; [exact Hld_fl_w | split; [exact Hvfl_nn |
                  eapply Mem.load_unchanged_on; [exact Hu_b1 | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia |
                    eapply Mem.load_unchanged_on; [exact Hu_bfh | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lfl_b]]]] |].
        split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_2a | intros i Hi; cbn in Hi; right; split; [reflexivity | lia] | exact Hfl0] |].
        exists dx_l, fh, dz_l, vy; repeat split;
          [ eapply Mem.load_unchanged_on; [exact Hu_b1 | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_bfh | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_bfl | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_b2 | intros i Hi; cbn in Hi; right; lia | exact Lpx_b]]]]
          | exact Lpy_b
          | eapply Mem.load_unchanged_on; [exact Hu_b1 | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_bfh | intros i Hi; cbn in Hi; right; lia | eapply Mem.load_unchanged_on; [exact Hu_bfl | intros i Hi; cbv [size_chunk Mptr Archi.ptr64] in Hi; right; lia | exact Lpz_b]]]
          | eapply Mem.load_unchanged_on; [exact Hu_2a | intros i Hi; cbn in Hi; right; split; [reflexivity | lia] | exact Hvy]
          | right; split; reflexivity | right; right; left; reflexivity | left; reflexivity ].
      * (* Path 2b: m->pos[1] = floorHeight *)
        match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end.
        OpMarioStep.step_seq_na.
        match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ (Etempvar MS._floorHeight tfloat)) _ _ _ _ |- _ =>
          eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._floorHeight fh) in Has;
            [destruct Has as (-> & _ & -> & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
            | exact Hce
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem
            | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlfh
            | lia] end.
        match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
        repeat (rewrite E0_left in * || rewrite E0_right in *).
        split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
        split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
        split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
        split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
        exists px, fh, pz, vy; repeat split;
          try (eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | assumption]);
          try exact Lpy_s; [left; split; reflexivity | right; right; left; reflexivity | left; reflexivity].
  - (* Exit path 1 taken: floor == NULL *)
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'41 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
      inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'41 _) _ _ _ _ |- _ => inv Hs end.
    match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
      inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
    match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset MS._t'43 _) _) _) _ _ _ _ |- _ => inv Hsq end.
    + (* Path 1c: m->pos[1] = nextPos[1] *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'43 _) _) _ _ _ Out_normal |- _ =>
        inv H1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'43 _) _ _ _ _ |- _ => inv Hs end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'44 _) (Sifthenelse _ _ Sskip)) _ _ _ Out_normal |- _ =>
        inv H2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'44 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ Out_normal |- _ =>
        inv Hif; destruct b;
        [ exfalso; match goal with Hb1 : exec_stmt _ _ _ _ _ (Ssequence _ (Sreturn _)) _ _ _ Out_normal |- _ =>
            inv Hb1; [match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ Out_normal |- _ => inv Hr end | congruence] end
        | match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end ] end.
      OpMarioStep.step_seq_na.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'42 _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'42 _) _ _ _ _ |- _ => inv Hs end.
      match goal with He : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) _ _) _) _ |- _ =>
        eapply (ocs_eval_local_arr_load _ _ _ _ MS._nextPos bnp 1) in He;
          [cbn [Z.mul Pos.mul] in He; rewrite Lnp1 in He; inv He | exact He_np | lia] end.
      match goal with Has : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ =>
        eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'42 y1) in Has;
          [destruct Has as (-> & _ & -> & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
          | exact Hce | repeat (rewrite PTree.gso by (intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      repeat (rewrite E0_left in * || rewrite E0_right in *).
      split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
      split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
      split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
      split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
      exists px, y1, pz, vy; repeat split;
        try (eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | assumption]);
        try exact Lpy_s; [left; split; reflexivity | right; left; reflexivity | left; reflexivity].
    + (* Path 1b: m->pos[1] = m->floorHeight *)
      match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'43 _) _) _ _ _ _ |- _ =>
        inv H1; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'43 _) _ _ _ _ |- _ => inv Hs end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'44 _) (Sifthenelse _ _ Sskip)) _ _ _ _ |- _ =>
        inv H2; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'44 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Hif : exec_stmt _ _ _ _ _ (Sifthenelse _ _ Sskip) _ _ _ _ |- _ =>
        inv Hif; destruct b; [| exfalso; match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk; congruence end] end.
      OpMarioStep.step_seq_na.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sset MS._t'45 _) (Sassign _ _)) _ _ _ _ |- _ =>
        inv Hsq; [| exfalso; match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs; congruence end] end.
      match goal with Hs : exec_stmt _ _ _ _ _ (Sset MS._t'45 _) _ _ _ _ |- _ => inv Hs end.
      match goal with Has : exec_stmt _ _ _ (PTree.set MS._t'45 ?vv ?le0) _ (Sassign _ (Etempvar MS._t'45 tfloat)) _ _ _ _,
                      He : eval_expr _ _ ?le0 _ (Efield _ MS._floorHeight _) ?vv |- _ =>
        eapply (ocs_eval_m_floorHeight _ _ _ _ bm) in He;
          [| exact Hce | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hlem];
        rename He into Hmfh_v;
        inv Has; ocs_inv_eexpr;
        match goal with Hlk : (PTree.set MS._t'45 vv le0) ! MS._t'45 = Some _ |- _ => rewrite PTree.gss in Hlk; inv Hlk end;
        match goal with Hcs : sem_cast ?v_s _ _ _ = Some _ |- _ =>
          cbn [typeof] in Hcs; unfold sem_cast, classify_cast in Hcs; cbn in Hcs;
          is_var v_s; destruct v_s; cbn in Hcs; try (discriminate Hcs); inv Hcs end;
        assert (Has2 : exec_stmt function_entry2 (globalenv lp) _ _ _
                         (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat) (Etempvar MS._t'45 tfloat))
                         E0 _ _ Out_normal) by (econstructor; [eassumption | econstructor; apply PTree.gss | reflexivity | eassumption]);
        eapply (ocs_m_pos_idx_assign_temp _ _ _ _ bm 1 MS._t'45) in Has2;
          [destruct Has2 as (_ & _ & _ & Lpy_s & Hu_s); cbn [Z.mul Z.add] in Lpy_s, Hu_s
          | exact Hce | repeat (rewrite PTree.gso by (let H_ := fresh in intro H_; discriminate H_)); exact Hlem | apply PTree.gss | lia] end.
      match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end.
      repeat (rewrite E0_left in * || rewrite E0_right in *).
      split; [reflexivity | split; [eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [_ Hpre] _; destruct Hpre as [Hne | Hrng]; [left; exact Hne | right; lia]] |]].
      split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
      split; [left; eapply Mem.unchanged_on_implies; [exact Hu_s | intros b o [-> Ho] _; right; lia] |].
      split; [intros fl0 Hfl0; exists fl0; eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | exact Hfl0] |].
      eexists px, _, pz, vy; repeat split;
        try (eapply Mem.load_unchanged_on; [exact Hu_s | intros i Hi; cbn in Hi; right; lia | assumption]);
        try exact Lpy_s; [left; split; reflexivity | right; right; right; exact Hmfh_v | left; reflexivity].
Qed.
