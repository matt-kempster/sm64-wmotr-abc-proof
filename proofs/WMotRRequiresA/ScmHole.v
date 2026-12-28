(* ======================================================================= *)
(* ScmHole (GOAL 2, 2026-12-25): the standing group's camera calls, from   *)
(* the frame world and PoolData.pool_w, both kept (holeP).                 *)
(*   scm_hole    set_camera_mode(m->area->camera, integers)                *)
(*   snd_holeP   raise_ / lower_background_noise (StHole's, and pool_w)    *)
(*   hw_sound    any run of a statement hw accepts: assignments to temps,  *)
(*               those calls, and `t = gCameraMovementFlags;               *)
(*               gCameraMovementFlags = t & e` (bit 11 stays off: FlagBit)  *)
(*   usc_hole    the real update_mario_sound_and_camera(m)                 *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario camera level_update sound_init surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame LinkedTwelve AirborneSurface
  HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs Require Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange BodyFrame LsContract CapAudio AudioInv AudioWire FfWorld ProRows.
From SM64.Proofs.WMotRRequiresA Require HoleX StHole SfRow StCut CamFootSound.
From SM64.Proofs.WMotRRequiresA Require Import PoolData PoolFrame ScmFoot ScmCall HoleC.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require CamHoleTab FlagBit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module H := StHole.
Module CC := Generic.ClightClosed.

Lemma scm_strict : xg_strict scm_FP = true. Proof. vm_compute. reflexivity. Qed.
Definition gcmf : ident := mario._gCameraMovementFlags.
Lemma gcmf_strict : xg_strict [gcmf] = true. Proof. vm_compute. reflexivity. Qed.

(* ---- the walker ---- *)
Notation fe x s f s' :=
  (Efield (Ederef (Etempvar x (tptr (Tstruct s noattr))) (Tstruct s noattr)) f (tptr (Tstruct s' noattr))).
Definition is_fe (e : expr) (s f s' : ident) : option ident :=
  match e with
  | Efield (Ederef (Etempvar x t1) t2) g t3 =>
      if type_eq t1 (tptr (Tstruct s noattr)) then if type_eq t2 (Tstruct s noattr) then
      if type_eq t3 (tptr (Tstruct s' noattr)) then if Pos.eqb g f then Some x else None else None else None else None
  | _ => None end.
Lemma is_fe_ok : forall e s f s' x, is_fe e s f s' = Some x -> e = fe x s f s'.
Proof.
  intros e s f s' x E. unfold is_fe in E.
  destruct e as [ | | | | | | | | | | | [ | | | | | | [ | | | | | y t1 | | | | | | | | ] t2 | | | | | | | ] g t3 | | ]; try discriminate E.
  destruct (type_eq t1 _) as [-> |]; [| discriminate E]. destruct (type_eq t2 _) as [-> |]; [| discriminate E].
  destruct (type_eq t3 _) as [-> |]; [| discriminate E]. destruct (Pos.eqb g f) eqn:G; [| discriminate E].
  apply Pos.eqb_eq in G. subst g. injection E as <-. reflexivity.
Qed.

(* a temp: false = holds m->area, true = holds m->area->camera *)
Definition kenv := list (ident * bool).
Definition kin (k : kenv) (x : ident) (b : bool) : bool := existsb (fun y => Pos.eqb x (fst y) && Bool.eqb b (snd y)) k.
Definition kdel (k : kenv) (x : ident) : kenv := filter (fun y => negb (Pos.eqb x (fst y))) k.
Definition int_ty (a : expr) : bool :=
  if type_eq (typeof a) tint then true else if type_eq (typeof a) tuchar then true else false.
Definition snd_call (f : ident) : bool :=
  Pos.eqb f H.SI._raise_background_noise || Pos.eqb f H.SI._lower_background_noise.
Definition scm_sig : list type := [tptr (Tstruct mario._Camera noattr); tshort; tshort].
Definition scm_args (k : kenv) (al : list expr) (tyl : list type) : bool :=
  match al with
  | [Etempvar y ty; a; b] =>
      kin k y true && (if type_eq ty (tptr (Tstruct mario._Camera noattr)) then true else false)
      && int_ty a && int_ty b && (if list_eq_dec type_eq tyl scm_sig then true else false)
  | _ => false end.

Definition flg_pr (a b : statement) : bool := match a with Sset t _ => negb (Pos.eqb t mario._m) | _ => false end && CamHoleTab.fl_pair [] a b.
Fixpoint hw (k : kenv) (s : statement) : option kenv :=
  match s with
  | Sskip => Some k
  | Sset x e =>
      if Pos.eqb x mario._m then None else
      match is_fe e mario._MarioState mario._area mario._Area with
      | Some y => if Pos.eqb y mario._m then Some ((x, false) :: kdel k x) else Some (kdel k x)
      | None =>
          match is_fe e mario._Area mario._camera mario._Camera with
          | Some y => if kin k y false then Some ((x, true) :: kdel k x) else Some (kdel k x)
          | None => Some (kdel k x) end end
  | Ssequence a b => if flg_pr a b then Some [] else match hw k a with Some k1 => hw k1 b | None => None end
  | Sifthenelse _ a b =>
      match hw k a, hw k b with
      | Some k1, Some k2 => Some (filter (fun y => kin k2 (fst y) (snd y)) k1)
      | _, _ => None end
  | Sreturn _ => Some k
  | Scall None (Evar f (Tfunction tyl _ _)) al =>
      if snd_call f then Some []
      else if Pos.eqb f camera._set_camera_mode && scm_args k al tyl then Some [] else None
  | _ => None
  end.

Lemma kin_in : forall k x b, kin k x b = true -> In (x, b) k.
Proof.
  intros k x b E. unfold kin in E. apply existsb_exists in E as ((y & c) & I & E). cbn [fst snd] in E.
  apply andb_prop in E as [E1 E2]. apply Pos.eqb_eq in E1. apply Bool.eqb_prop in E2. subst. exact I.
Qed.

Lemma fo_area : FrameSplit.mario_fo mario._MarioState mario._area = Some (144, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma fo_camera : FrameSplit.mario_fo mario._Area mario._camera = Some (36, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma usc_walk : hw [] (fn_body mario.f_update_mario_sound_and_camera) <> None.
Proof. intros E. vm_compute in E. discriminate E. Qed.
Lemma dm_usc : (prog_defmap mario.prog) ! mario._update_mario_sound_and_camera
  = Some (Gfun (Internal mario.f_update_mario_sound_and_camera)).
Proof. vm_compute. reflexivity. Qed.

Section SH.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
  Variable bm : block.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Notation args m vargs := (exists g0, closed_by g0 m /\ CC.syms_mapped ge g0 /\ Forall (CC.vok g0) vargs).

  Definition holeP (m m' : mem) : Prop := H.hole lp bm m m' /\ pool_w ge bm m'.
  Definition W0 (m : mem) : Prop := fworld lp bm m /\ pool_w ge bm m.

  Lemma holeP_W : forall m m', holeP m m' -> W0 m'.
  Proof. intros m m' ((A & _) & P). exact (conj A P). Qed.
  Lemma holeP_refl : forall m, W0 m -> holeP m m.
  Proof. intros m (A & P). split; [| exact P]. split; [exact A |]. split; [reflexivity | split; [auto | split; [auto | apply MarioFoot.MFt_refl]]]. Qed.
  Lemma holeP_trans : forall m1 m2 m3, holeP m1 m2 -> holeP m2 m3 -> holeP m1 m3.
  Proof.
    intros m1 m2 m3 ((_ & K1 & R1 & F1 & MK1) & _) ((A & K2 & R2 & F2 & MK2) & P). split; [| exact P].
    split; [exact A |]. split; [intros ch z Hz; rewrite (K2 ch z Hz); exact (K1 ch z Hz) |].
    split; [intros c Hc; exact (R2 c (R1 c Hc)) | split; [intros Hf; exact (F2 (F1 Hf)) | exact (MarioFoot.MFt_trans _ _ _ _ _ MK1 MK2)]].
  Qed.

  (* ---- pool_w across a hole of named globals (and m->invincTimer) ---- *)
  Lemma pool_named : forall ws, H.hole_ids_ok ws = true -> forall m m', fworld lp bm m -> pool_w ge bm m ->
    (forall ch b z, ~ gblk ge ws b -> (b <> bm \/ z + size_chunk ch <= 38 \/ 40 <= z) -> Mem.load ch m' b z = Mem.load ch m b z) ->
    pool_w ge bm m'.
  Proof.
    intros ws Hws m m' (_ & _ & _ & _ & (_ & EX & _) & _) (PD & FS & AC) K. ffw_unpack EX.
    unfold H.hole_ids_ok in Hws. apply andb_true_iff in Hws as [Hk _]. apply andb_true_iff in Hk as [Hk K2]. apply andb_true_iff in Hk as [XGok K1].
    apply negb_true_iff in K1.
    match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
    pose proof (HoleX.Wff_xgl lp ws XGok m gp rl W) as W1.
    pose proof (H.gblk_not lp ws _ _ Hbm K1) as NG.
    assert (KR : keepR (rl ++ HoleX.xgl lp ws) m m').
    { intros ch b z _ R. apply (proj1 (roff_app _ _ _ _ _ (HoleX.xgl_hd lp ws))) in R as [R X]. apply K.
      - intros Y. exact (wreg_off _ _ _ _ X (HoleX.xgl_wreg lp ws b Y)).
      - left. intros ->. exact (wreg_off _ _ _ _ R (ffw_wregF_bm _ _ _ _ FWF)). }
    assert (KG : forall id b, Genv.find_symbol ge id = Some b -> existsb (Pos.eqb id) HoleX.safe_ids = true ->
              existsb (Pos.eqb id) HoleX.warp_ids = false -> b <> bm -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0).
    { intros id b Hs T N Nb. apply K; [exact (HoleX.xg_not_safe lp ws XGok id b Hs T N) | left; exact Nb]. }
    assert (NB : forall id b, Genv.find_symbol ge id = Some b -> Pos.eqb id level_update._gMarioStates = false -> b <> bm).
    { intros id b Hs N ->. rewrite (Genv.genv_vars_inj _ _ _ Hs Hbm), Pos.eqb_refl in N. discriminate N. }
    assert (KB : forall ch z, z + size_chunk ch <= 38 \/ 40 <= z -> Mem.load ch m' bm z = Mem.load ch m bm z)
      by (intros ch z Hz; apply K; [exact NG | right; exact Hz]).
    assert (KP : forall id b, In id pool_ids -> Genv.find_symbol ge id = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m b 0).
    { intros id b Hin Hs. destruct Hin as [<- | [<- | []]];
        (refine (KG _ b Hs _ _ (NB _ b Hs _)); vm_compute; reflexivity). }
    split; [exact (pool_data_keep2 ge m m' _ gp SZ_SURFACE KR W1 KP PD) |]. split.
    - apply (floor_slot_back ge bm m m' PD); [intros b Hs; exact (KP _ b (or_introl eq_refl) Hs) | | exact FS].
      intros sb s L. left. rewrite KB in L by (unfold PD_FLOOR; cbn [size_chunk]; lia). exact L.
    - apply (area_cur_keep ge bm m m'); [| apply KB; unfold PD_AREA; cbn [size_chunk]; lia | exact AC].
      intros b Hs. refine (KG _ b Hs _ _ (NB _ b Hs _)); vm_compute; reflexivity.
  Qed.

  Lemma snd_holeP : forall f, snd_call f = true -> forall m m' fd vargs t vr, resolves lp f fd -> W0 m ->
    eval_funcall function_entry2 ge m fd vargs t m' vr -> args m vargs -> holeP m m'.
  Proof.
    intros f Hf m m' fd vargs t vr Hr (HW & HP) Hev Ha. split.
    - refine (H.snd_hole lp H12 bm Hbm f _ m m' fd vargs t vr Hr HW Hev Ha).
      apply orb_prop in Hf as [E | E]; apply Pos.eqb_eq in E; subst f; cbn [In]; tauto.
    - assert (HA : afi lp H.snd_ws f)
        by (apply orb_prop in Hf as [E | E]; apply Pos.eqb_eq in E; subst f; [exact (H.ho_raise lp H12) | exact (H.ho_lower_bgn lp H12)]).
      destruct Hr as (b & Hs & Hff). rewrite Genv.find_funct_find_funct_ptr in Hff.
      pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HL).
      destruct (HA b fd Hs Hff m vargs t m' vr Hev (proj1 (aud_w_eq ge m) (lvl_w_aud ge m HL))) as (HQ & _).
      apply (pool_named H.snd_ws H.snd_ws_ok m m' HW HP). intros ch b0 z N _. apply (Q2_load _ _ _ HQ). intros i _. exact N.
  Qed.

  (* a change HoleC accepts, by a step closed under injections *)
  Lemma hc_holeP : forall XG, xg_strict XG = true -> forall m m' cb co, W0 m -> cam_cb ge m cb co -> MarioFoot.flg_ok ge m m' ->
    Ple (Mem.nextblock m) (Mem.nextblock m') -> (forall b o k p, Mem.perm m b o k p -> Mem.perm m' b o k p) ->
    (forall ch b z, ~ HoleX.xg lp XG b -> (b <> cb \/ z + size_chunk ch <= Ptrofs.unsigned co \/ Ptrofs.unsigned co + 48 <= z) ->
       Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall gp, closed_by gp m -> CC.syms_mapped ge gp -> gp bm <> None ->
       exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ CC.syms_mapped ge gp') -> holeP m m'.
  Proof.
    intros XG XS m m' cb co (HW & HP) CB FL NB PM LD CLK.
    destruct (hc_keep lp bm XG XS m m' cb co Hbm CB HP NB PM LD CLK FL HW) as (A & P & K & R & F & MK).
    split; [| exact P]. split; [exact A |]. split; [intros ch z _; exact (K ch z) | exact (conj R (conj F MK))].
  Qed.

  Lemma area_cam : forall m, W0 m -> exists bad o cb co, Mem.load Mint32 m bm FFW_AREA = Some (Vptr bad o)
    /\ Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vptr cb co) /\ cam_cb ge m cb co.
  Proof.
    intros m (HW & HP). pose proof HW as (_ & _ & _ & _ & (_ & (d & F) & _) & _ & _ & HL).
    pose proof (ff_Lar _ _ _ _ F) as La. destruct (ff_War _ _ _ _ F) as (bad & o & E & _). rewrite E in La.
    destruct (SfRow.lu_sym lp H12 level_update._gCurrentArea ltac:(intros X; vm_compute in X; discriminate X)) as (ga & Sg).
    pose proof (proj2 (proj2 HP) ga Sg) as AC. change PD_AREA with FFW_AREA in AC. rewrite La in AC. symmetry in AC.
    destruct (cam_w_cb ge m (lvl_w_cam ge m HL) ga bad o Sg AC) as (cb & co & Lc & _).
    exists bad, o, cb, co. split; [exact La | split; [exact Lc |]]. exists ga, bad, o. auto.
  Qed.

  (* set_camera_mode on m->area->camera *)
  Theorem scm_hole : forall m m' fd bad o c md fr t vr, resolves lp camera._set_camera_mode fd -> W0 m ->
    Mem.load Mint32 m bm FFW_AREA = Some (Vptr bad o) ->
    Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some c ->
    eval_funcall function_entry2 ge m fd [c; Vint md; Vint fr] t m' vr -> args m [c; Vint md; Vint fr] -> holeP m m'.
  Proof.
    intros m m' fd bad o c md fr t vr (b & Hs & Hff) HW La Lc Hev Ha.
    pose proof HW as (HF & HP). pose proof HF as (_ & _ & _ & _ & (Hgn & _) & _ & _ & HL).
    destruct (area_cam m HW) as (bad' & o' & cb & co & La' & Lc' & CB).
    rewrite La in La'. injection La' as <- <-. rewrite Lc in Lc'. injection Lc' as ->.
    destruct (SfRow.lu_sym lp H12 level_update._gCurrentArea ltac:(intros X; vm_compute in X; discriminate X)) as (ga & Sg).
    destruct (scm_call lp H12 Hsq bm m bad o Hgn (lvl_w_cam ge m HL) HP ltac:(congruence) La)
      as (cb1 & co1 & L1 & _ & _ & _ & K). rewrite Lc in L1. injection L1 as <- <-.
    destruct (K b fd md fr t m' vr Hs Hff Hev) as (PK & _ & LD).
    apply (hc_holeP scm_FP scm_strict m m' cb co HW CB (FlagBit.scm_flg lp H12 Hsq Hlsai m cb co b fd md fr t m' vr Hgn HL CB Hs Hff Hev) (proj1 PK)).
    - intros b0 z k p Hp. exact (proj1 (proj1 (proj2 PK) b0 z k p (Mem.perm_valid_block _ _ _ _ _ Hp)) Hp).
    - intros ch b0 z N R. apply LD; [| exact R]. intros (g & Hg & Hsg). apply N. exists g. split; [| exact Hsg].
      apply existsb_exists in Hg as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x. exact Ix.
    - intros gp HC0 HS0 _. destruct Ha as (g0 & HG & _ & HV).
      pose proof (H.junion_l gp g0) as Jl. pose proof (H.junion_r gp g0 (proj1 HC0) (proj1 HG)) as Jr.
      destruct (CC.funcall_closed ge m _ _ t m' vr (H.junion gp g0) Hev (H.closed_union _ _ _ HC0 HG)
                  (CC.syms_incr _ _ _ Jl HS0)) as (gp' & I' & HC' & HS' & _).
      { eapply Forall_impl; [| exact HV]. intros v V. exact (CC.vok_incr _ _ _ Jr V). }
      pose proof (inject_incr_trans _ _ _ Jl I') as J. exists gp'. split; [| exact (conj HC' HS')].
      intros b1 Hb1. destruct (gp b1) as [[b2 d]|] eqn:E0; [| congruence]. rewrite (J _ _ _ E0). discriminate.
  Qed.

  (* gCameraMovementFlags = an integer *)
  Lemma gcmf_hole : forall m m' b v, W0 m -> Genv.find_symbol ge gcmf = Some b ->
    Mem.store Mint16signed m b 0 v = Some m' -> MarioFoot.flg_ok ge m m' -> holeP m m'.
  Proof.
    intros m m' b v HW Hs Hst FL. destruct (area_cam m HW) as (_ & _ & cb & co & _ & _ & CB).
    apply (hc_holeP [gcmf] gcmf_strict m m' cb co HW CB FL).
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). apply Ple_refl.
    - intros b0 o k p Hp. exact (Mem.perm_store_1 _ _ _ _ _ _ Hst _ _ _ _ Hp).
    - intros ch b0 z N _. apply (Mem.load_store_other _ _ _ _ _ _ Hst). left. intros ->. apply N.
      exists gcmf. split; [left; reflexivity | exact Hs].
    - intros gp HC HS _. exists gp. split; [auto |]. split; [| exact HS].
      refine (store_closed gp m m' Mint16signed b 0 v Hst HC _ (or_introl eq_refl)).
      exact (CC.closed_mapped_flat _ _ _ HC (HS _ _ Hs)).
  Qed.

  (* ---- the walker is sound ---- *)
  Notation xs := (exec_stmt function_entry2 ge empty_env).
  Definition kval (m : mem) (le : temp_env) (y : ident * bool) : Prop :=
    exists v, le ! (fst y) = Some v /\
      if snd y then exists bad o, Mem.load Mint32 m bm FFW_AREA = Some (Vptr bad o)
                    /\ Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some v
      else Mem.load Mint32 m bm FFW_AREA = Some v.
  Definition kok (m : mem) (le : temp_env) (k : kenv) : Prop := forall y, In y k -> kval m le y.

  Lemma kok_del : forall m le k x v, kok m le k -> kok m (PTree.set x v le) (kdel k x).
  Proof.
    intros m le k x v K y I. apply filter_In in I as [I N]. destruct (K y I) as (w & L & R). exists w. split; [| exact R].
    rewrite PTree.gso; [exact L |]. intros E. apply negb_true_iff in N. apply Pos.eqb_neq in N. exact (N (eq_sym E)).
  Qed.

  Lemma ev_area : forall le m v, le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
    eval_expr ge empty_env le m (fe mario._m mario._MarioState mario._area mario._Area) v ->
    Mem.load Mint32 m bm FFW_AREA = Some v.
  Proof.
    intros le m v Hm E. refine (proj2 (ev_fld lp H12 bm mario._m le m _ mario._area (tptr (Tstruct mario._Area noattr)) Mint32 144 v Hm _ fo_area _ eq_refl E));
      [exact (conj eq_refl eq_refl) | lia].
  Qed.
  Lemma ev_camera : forall x le m a v, le ! x = Some a ->
    eval_expr ge empty_env le m (fe x mario._Area mario._camera mario._Camera) v ->
    exists bad o, a = Vptr bad o /\ Mem.load Mint32 m bad (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some v.
  Proof.
    intros x le m a v Hle E. apply eval_expr_Efield_load in E as (loc & ofs & bf & L & D).
    destruct (lv_field lp (linked12_LO_mario lp H12) _ _ _ _ _ _ _ _ _ _ L eq_refl fo_camera) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst bf.
    destruct (ex_agg lp _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0. rewrite Hle in L0. injection L0 as ->.
    exists loc, o0. split; [reflexivity |].
    inv D; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => exact Hl end.
  Qed.

  Lemma int_cast : forall a v m v', int_ty a = true -> sem_cast v (typeof a) tshort m = Some v' -> exists i, v' = Vint i.
  Proof.
    intros a v m v' T C. unfold int_ty in T.
    destruct (type_eq (typeof a) tint) as [E |]; [| destruct (type_eq (typeof a) tuchar) as [E |]; [| discriminate T]];
      rewrite E in C; destruct v; cbn in C; try discriminate C; injection C as <-; eauto.
  Qed.

  Lemma el3 : forall le m y a b vs, eval_exprlist ge empty_env le m [Etempvar y (tptr (Tstruct mario._Camera noattr)); a; b] scm_sig vs ->
    int_ty a = true -> int_ty b = true ->
    forall w, le ! y = Some w -> (exists b0 o0, w = Vptr b0 o0) -> exists i j, vs = [w; Vint i; Vint j].
  Proof.
    intros le m y a b vs E Ta Tb w Ly (b0 & o0 & ->). unfold scm_sig in E. inv E.
    match goal with Hr : eval_exprlist _ _ _ _ [_; _] _ _ |- _ =>
      destruct (SfRow.el2_inv _ _ _ _ _ _ _ _ Hr) as (w1 & w1' & w2 & w2' & _ & C1 & _ & C2 & ->) end.
    match goal with Hq : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in Hq; rewrite Ly in Hq; injection Hq as <- end.
    match goal with Hq : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hq; injection Hq as <- end.
    destruct (int_cast _ _ _ _ Ta C1) as (i & ->). destruct (int_cast _ _ _ _ Tb C2) as (j & ->). eauto.
  Qed.

  Theorem hw_sound : forall s k k', hw k s = Some k' -> forall le m t le' m' out,
    xs le m s t le' m' out -> W0 m -> le ! mario._m = Some (Vptr bm Ptrofs.zero) -> StCut.Cl lp le m -> kok m le k ->
    (out = Out_normal \/ exists r, out = Out_return r) /\ holeP m m' /\ le' ! mario._m = Some (Vptr bm Ptrofs.zero)
    /\ (out = Out_normal -> kok m' le' k').
  Proof.
    induction s as [ | l e | x e | optid f al | | a IHa b IHb | c a IHa b IHb | | | | r | | | ];
      intros k k' Hh le m t le' m' out X HW Hm HC HK; cbn [hw] in Hh; try discriminate Hh.
    - injection Hh as <-. inv X. split; [auto | split; [exact (holeP_refl _ HW) | auto]].
    - (* x = e *)
      inv X. destruct (Pos.eqb x mario._m) eqn:Ex; [discriminate Hh |]. apply Pos.eqb_neq in Ex.
      match goal with E : eval_expr _ _ _ _ e ?w |- _ => rename E into Ev; rename w into wv end.
      split; [auto | split; [exact (holeP_refl _ HW) | split; [rewrite PTree.gso by congruence; exact Hm |]]]. intros _.
      pose proof (kok_del m' le k x wv HK) as KD.
      destruct (is_fe e mario._MarioState mario._area mario._Area) as [y |] eqn:F1.
      { destruct (Pos.eqb y mario._m) eqn:Ey; [| injection Hh as <-; exact KD].
        apply Pos.eqb_eq in Ey. subst y. apply is_fe_ok in F1. subst e. injection Hh as <-.
        intros y [<- | I]; [| exact (KD y I)]. exists wv. cbn [fst snd]. split; [apply PTree.gss | exact (ev_area _ _ _ Hm Ev)]. }
      destruct (is_fe e mario._Area mario._camera mario._Camera) as [y |] eqn:F2; [| injection Hh as <-; exact KD].
      destruct (kin k y false) eqn:Ky; [| injection Hh as <-; exact KD].
      apply is_fe_ok in F2. subst e. injection Hh as <-. intros z [<- | I]; [| exact (KD z I)].
      destruct (HK _ (kin_in _ _ _ Ky)) as (a & La & Ra). cbn [fst snd] in La, Ra.
      destruct (ev_camera _ _ _ _ _ La Ev) as (bad & o & -> & Lc).
      exists wv. cbn [fst snd]. split; [apply PTree.gss | exists bad, o; exact (conj Ra Lc)].
    - (* the calls *)
      destruct optid; [discriminate Hh |]. destruct f as [| | | | f tf | | | | | | | | |]; try discriminate Hh.
      destruct tf as [| | | | | | tyl rt cc | |]; try discriminate Hh.
      destruct (SfRow.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ X) as (b & fd & vargs & vres & Hs & Hfd & Hal & Hev & -> & ->).
      cbn [set_opttemp]. assert (R : resolves lp f fd) by (exists b; split; assumption).
      destruct HC as (g & Cg & Sg & Tg).
      assert (HE : CC.env_mapped g empty_env) by (intros id b' ty E; rewrite PTree.gempty in E; discriminate E).
      pose proof (CC.eval_exprlist_ok ge g empty_env le m Cg Sg HE Tg _ _ _ Hal) as V.
      assert (Ar : args m vargs) by (exists g; auto).
      assert (HH : holeP m m' /\ k' = []).
      { destruct (snd_call f) eqn:Sc.
        - injection Hh as <-. exact (conj (snd_holeP f Sc m m' fd vargs t vres R HW Hev Ar) eq_refl).
        - destruct (Pos.eqb f camera._set_camera_mode) eqn:Ef; [| discriminate Hh]. apply Pos.eqb_eq in Ef. subst f.
          destruct (scm_args k al tyl) eqn:Sa; [| discriminate Hh]. injection Hh as <-. split; [| reflexivity].
          unfold scm_args in Sa. destruct al as [| [ | | | | | y ty | | | | | | | | ] [| a1 [| a2 [| ? ?]]]]; try discriminate Sa.
          apply andb_prop in Sa as [Sa S5]. apply andb_prop in Sa as [Sa S4]. apply andb_prop in Sa as [Sa S3]. apply andb_prop in Sa as [S1 S2].
          destruct (type_eq ty _) as [-> |]; [| discriminate S2]. destruct (list_eq_dec type_eq tyl scm_sig) as [-> |]; [| discriminate S5].
          destruct (HK _ (kin_in _ _ _ S1)) as (w & Lw & (bad & o & La & Lc)). cbn [fst] in Lw.
          assert (Pw : exists b0 o0, w = Vptr b0 o0).
          { destruct (area_cam m HW) as (bad' & o' & cb & co & La' & Lc' & _). rewrite La in La'. injection La' as <- <-.
            rewrite Lc in Lc'. injection Lc' as ->. eauto. }
          destruct (el3 _ _ _ _ _ _ Hal S3 S4 w Lw Pw) as (i & j & ->).
          exact (scm_hole m m' fd bad o w i j t vres R HW La Lc Hev Ar). }
      destruct HH as (HH & ->). split; [auto | split; [exact HH | split; [exact Hm | intros _ y []]]].
    - (* sequence *)
      destruct (flg_pr a b) eqn:Ep.
      { injection Hh as <-. unfold flg_pr in Ep. apply andb_prop in Ep as (En & Ep). destruct a as [| | x e | | | | | | | | | | |]; try discriminate En.
        apply negb_true_iff, Pos.eqb_neq in En. inv X; [| match goal with X1 : xs _ _ (Sset _ _) _ _ _ _ |- _ => inv X1 end; congruence].
        match goal with X1 : xs _ _ (Sset _ _) _ _ _ _, X2 : exec_stmt _ _ _ _ _ b _ _ _ _ |- _ =>
          pose proof (FlagBit.pair_flg _ _ _ _ _ _ _ _ _ _ _ _ _ Ep X1 X2) as FL; inv X1; rename X2 into Y end.
        cbn [CamHoleTab.fl_pair] in Ep. destruct e as [| | | | g1 ty1 | | | | | | | | |]; try discriminate Ep. destruct b as [| l r | | | | | | | | | | | |]; try discriminate Ep.
        destruct l as [| | | | g ty | | | | | | | | |]; try discriminate Ep. repeat (apply andb_prop in Ep as [Ep ?]). unfold CamHoleTab.ch_spc in *.
        repeat match goal with Q : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Q; subst end.
        destruct (type_eq ty Ctypesdefs.tshort) as [-> |]; [| match goal with Q : _ = true |- _ => discriminate Q end]. inv Y.
        match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L;
          [match goal with Q : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in Q; discriminate Q end |] end.
        match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A;
          match goal with Q : access_mode _ = _ |- _ => cbn in Q; try discriminate Q end end.
        match goal with Q : By_value _ = By_value _ |- _ => injection Q as <- end.
        match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; rewrite Ptrofs.unsigned_zero in S;
          match goal with Q : Genv.find_symbol _ CamHoleTab.FLGID = Some ?bb |- _ => pose proof (gcmf_hole _ _ _ _ HW Q S FL) as HH end end.
        split; [auto | split; [exact HH | split; [rewrite PTree.gso by congruence; exact Hm | intros _ y []]]]. }
      destruct (hw k a) as [k1 |] eqn:H1; [| discriminate Hh]. inv X.
      + match goal with X1 : xs le m a _ _ _ Out_normal, X2 : exec_stmt _ _ _ _ _ b _ _ _ _ |- _ =>
          destruct (IHa _ _ H1 _ _ _ _ _ _ X1 HW Hm HC HK) as (_ & P1 & M1 & K1);
          destruct (IHb _ _ Hh _ _ _ _ _ _ X2 (holeP_W _ _ P1) M1 (StCut.cl_exec lp _ _ _ _ _ _ _ X1 HC) (K1 eq_refl)) as (O2 & P2 & M2 & K2) end.
        split; [exact O2 | split; [exact (holeP_trans _ _ _ P1 P2) | exact (conj M2 K2)]].
      + match goal with X1 : xs le m a _ _ _ out |- _ => destruct (IHa _ _ H1 _ _ _ _ _ _ X1 HW Hm HC HK) as (O1 & P1 & M1 & _) end.
        split; [exact O1 | split; [exact P1 | split; [exact M1 | intros E; congruence]]].
    - (* if *)
      destruct (hw k a) as [k1 |] eqn:H1; [| discriminate Hh]. destruct (hw k b) as [k2 |] eqn:H2; [| discriminate Hh].
      injection Hh as <-. inv X.
      match goal with X1 : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => destruct q;
        [ destruct (IHa _ _ H1 _ _ _ _ _ _ X1 HW Hm HC HK) as (O1 & P1 & M1 & K1)
        | destruct (IHb _ _ H2 _ _ _ _ _ _ X1 HW Hm HC HK) as (O1 & P1 & M1 & K1) ] end;
        (split; [exact O1 | split; [exact P1 | split; [exact M1 |]]]); intros E y I; apply filter_In in I as [I N].
      + exact (K1 E y I).
      + destruct y as [y q]. exact (K1 E _ (kin_in _ _ _ N)).
    - (* return *) injection Hh as <-. inv X; (split; [eauto | split; [exact (holeP_refl _ HW) | split; [exact Hm | intros E; discriminate E]]]).
  Qed.

  (* ---- update_mario_sound_and_camera(m) ---- *)
  Theorem usc_hole : forall m m' fd t vr, resolves lp mario._update_mario_sound_and_camera fd -> W0 m ->
    eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero] t m' vr -> args m [Vptr bm Ptrofs.zero] -> holeP m m'.
  Proof.
    intros m m' fd t vr Hr HW Hev (g & Cg & Sg & Vg).
    pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_mario lp H12) dm_usc Hr) as ->.
    destruct (hw [] (fn_body mario.f_update_mario_sound_and_camera)) as [k' |] eqn:Hh; [| destruct (usc_walk Hh)].
    destruct (fc_entry ge m mario.f_update_mario_sound_and_camera [Vptr bm Ptrofs.zero] t m' vr eq_refl Hev)
      as (le0 & le' & t' & out & Hb & X).
    change (fn_params mario.f_update_mario_sound_and_camera) with [(mario._m, tyMSp)] in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as Hb.
    refine (proj1 (proj2 (hw_sound _ _ _ Hh le0 m t' le' m' out X HW _ _ _))).
    - rewrite <- Hb. apply PTree.gss.
    - exists g. split; [exact Cg | split; [exact Sg |]]. rewrite <- Hb. inv Vg.
      apply CC.temps_set; [exact (CC.create_undef_ok _ (fn_temps mario.f_update_mario_sound_and_camera)) | assumption].
    - intros y [].
  Qed.
End SH.
