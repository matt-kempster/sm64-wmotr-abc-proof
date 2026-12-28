(* ======================================================================= *)
(* FlagBit.v -- MarioFoot.flg_ok (bit 11, CAM_MOVE_INIT_CAMERA, of           *)
(* gCameraMovementFlags is never turned on) for the three places Mario's    *)
(* action code writes that word:                                            *)
(*   pair_flg   `t = flags; flags = t & e` or `t | k` (CamHole.fl_pair)      *)
(*   scm_flg    the real set_camera_mode on the area's Camera (CamHole)     *)
(*   fw_flg     the end of update_mario_inputs: UmiFoot's footprint walk,    *)
(*              the flags written by such pairs only                        *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Clight ClightBigstep Clightdefs.
From SM64.Generated Require camera level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable CamFlag CamHoleTab CamHole.
From SM64.Proofs.WMotRRequiresA Require FfWorld AudioInv MarioFoot UmiFoot LsContract.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Notation FLG := camera._gCameraMovementFlags.

Lemma fkf_flg : forall ge m m', FKF ge m m' -> MarioFoot.flg_ok ge m m'.
Proof.
  intros ge m m' K b f S L. destruct (K b f S L) as (f' & L' & I). exists f'. split; [ exact L' | ].
  intros X. destruct (Int.testbit f' 11) eqn:Y; [ rewrite (I eq_refl) in X; discriminate X | reflexivity ].
Qed.

Theorem pair_flg : forall ge le m a b t1 le1 m1 o1 t2 le2 m2 o2, fl_pair [] a b = true ->
  exec_stmt function_entry2 ge empty_env le m a t1 le1 m1 o1 -> exec_stmt function_entry2 ge empty_env le1 m1 b t2 le2 m2 o2 -> MarioFoot.flg_ok ge m m2.
Proof.
  intros ge le m a b t1 le1 m1 o1 t2 le2 m2 o2 H D1 D2. apply fkf_flg.
  assert (Q : HK ge (Genv.genv_next ge) 0 m m2).
  { eapply (fl_pair_ok ge (Genv.genv_next ge) 0); [ .. | exact H | exact D1 | exact D2 ].
    - intros g b0 S E. subst b0. exact (Plt_strict _ (Genv.genv_symb_range _ _ S)).
    - split; [ intros x b0 ty E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]. }
  exact (proj1 (proj2 Q)).
  Unshelve. all: exact 1%positive.
Qed.

(* ---- a walk: no store of the flags but in such a pair ---- *)
Section FW.
Variables (ge : genv) (g : ident) (bm : block) (cells : list (Z * Z)) (call_ok : expr -> list expr -> bool).
Hypothesis Hbm : forall b, Genv.find_symbol ge FLG = Some b -> b <> bm.
Hypothesis HS : forall optid a al le m t le' m' out, call_ok a al = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t le' m' out -> UmiFoot.fpx ge bm cells [] m m'.
Notation fpx_chk0 := (UmiFoot.fpx_chk ge g cells [] call_ok).
Notation chkF := (UmiFoot.fpx_chk ge g cells [FLG] call_ok).
Fixpoint fw (s : statement) : bool :=
  fpx_chk0 s || match s with
  | Ssequence a b => (fl_pair [] a b || (fw a && chkF a && fw b))
  | Sifthenelse _ a b => fw a && fw b
  | _ => false end.
Lemma fpx0_flg : forall m m', (forall b, Genv.find_symbol ge FLG = Some b -> Mem.valid_block m b) -> UmiFoot.fpx ge bm cells [] m m' -> MarioFoot.flg_ok ge m m'.
Proof.
  intros m m' V (U & _). apply MarioFoot.flg_same. intros b S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V b S)).
  intros i _. split; [ intros K; destruct K as (E & _); exact (Hbm b S E) | intros (x & [] & _) ].
Qed.
Hypothesis HSF : forall optid a al le m t le' m' out, call_ok a al = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t le' m' out -> UmiFoot.fpx ge bm cells [FLG] m m'.
Theorem fw_flg : forall s le m t le' m' out, exec_stmt function_entry2 ge empty_env le m s t le' m' out -> fw s = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  (forall b, Genv.find_symbol ge FLG = Some b -> Mem.valid_block m b) -> MarioFoot.flg_ok ge m m'.
Proof.
  assert (B : forall s le m t le' m' out, exec_stmt function_entry2 ge empty_env le m s t le' m' out -> fpx_chk0 s = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
    (forall b, Genv.find_symbol ge FLG = Some b -> Mem.valid_block m b) -> MarioFoot.flg_ok ge m m').
  { intros s le m t le' m' out X C L V. exact (fpx0_flg m m' V (proj1 (UmiFoot.fpx_walk ge g bm cells [] _ HS _ _ _ _ _ _ _ _ X eq_refl C L))). }
  induction s as [ | l r | x r | oi f al | oi ef tl al | s1 IH1 s2 IH2 | c s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | | | r | c sl | lb s IH | lb ];
    intros le m t le' m' out X C L V; cbn [fw] in C; apply orb_prop in C as [C | C]; try exact (B _ _ _ _ _ _ _ X C L V); try discriminate C.
  - apply orb_prop in C as [C | C].
    + inv X.
      * match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _, X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ => exact (pair_flg _ _ _ _ _ _ _ _ _ _ _ _ _ C X1 X2) end.
      * destruct s1; try discriminate C. match goal with X1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X1 end. congruence.
    + apply andb_prop in C as (C & C2). apply andb_prop in C as (C1 & Cf). inv X.
      * match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _, X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
          pose proof (IH1 _ _ _ _ _ _ X1 C1 L V) as F1; destruct (UmiFoot.fpx_walk ge g bm cells [FLG] _ HSF _ _ _ _ _ _ _ _ X1 eq_refl Cf L) as ((_ & N1 & _) & L1);
          refine (MarioFoot.flg_trans ge _ _ _ F1 (IH2 _ _ _ _ _ _ X2 C2 L1 _)) end.
        intros b S. unfold Mem.valid_block in *. rewrite N1. exact (V b S).
      * match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => exact (IH1 _ _ _ _ _ _ X1 C1 L V) end.
  - apply andb_prop in C as (C1 & C2). inv X.
    match goal with X1 : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => destruct q; [ exact (IH1 _ _ _ _ _ _ X1 C1 L V) | exact (IH2 _ _ _ _ _ _ X1 C2 L V) ] end.
Qed.
End FW.

(* ---- set_camera_mode ---- *)
Lemma scm_pin : forall x c, pin_of x ch_pins = Some c -> (x = camera._gCamera /\ c = fC cf_SZ) \/ ((x = camera._sMarioCamState \/ x = camera._sLuigiCamState) /\ c = fF)
  \/ (x = camera._gSecondCameraFocus /\ c = fN).
Proof.
  intros x c H. unfold ch_pins in H. cbn [pin_of] in H.
  repeat match type of H with (if Pos.eqb ?a x then _ else _) = _ => let E := fresh in destruct (Pos.eqb a x) eqn:E; [ apply Pos.eqb_eq in E; subst x; injection H as <- | clear E ] end; try discriminate H.
  - left; split; reflexivity.
  - right; left; split; [ left | ]; reflexivity.
  - right; left; split; [ right | ]; reflexivity.
  - right; right; split; reflexivity.
Qed.
Lemma scm_sig : ft_find camera._set_camera_mode ch_tab = Some ([fC cf_SZ; fN; fN], fN).
Proof. vm_compute. reflexivity. Qed.
Lemma scm_pcs : mem_idf camera._gPlayerCameraState ch_FP = true.
Proof. vm_compute. reflexivity. Qed.

Theorem scm_flg : forall lp, linked12 lp -> FpuFloor.sqrtf_spec -> AudioInv.ls_frame_ai lp -> forall m cb co b fd md fr t m' vr,
  Ple (Genv.genv_next (lp_ge lp)) (Mem.nextblock m) -> FfWorld.lvl_w (lp_ge lp) m -> FfWorld.cam_cb (lp_ge lp) m cb co ->
  Genv.find_symbol (lp_ge lp) camera._set_camera_mode = Some b -> Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 (lp_ge lp) m fd [Vptr cb co; Vint md; Vint fr] t m' vr -> MarioFoot.flg_ok (lp_ge lp) m m'.
Proof.
  intros lp H12 Hsq Hls m cb co b fd md fr t m' vr Hgn Lw CB Sf Ff Ev. set (G := lp_ge lp) in *. pose proof (FfWorld.lvl_w_cam _ _ Lw) as CW.
  destruct CB as (ga & bad & o & Sga & Lga & Lc). destruct (FfWorld.cam_w_cb G m CW ga bad o Sga Lga) as (cb1 & co1 & Lc1 & Hcb & _ & (n & Ln & _) & Hco & _).
  rewrite Lc in Lc1. injection Lc1 as <- <-. change FfWorld.CAM_SZ with cf_SZ in Hco.
  assert (Hsym : forall g b0, Genv.find_symbol G g = Some b0 -> Plt b0 (Genv.genv_next G)) by (intros g b0 S; exact (Genv.genv_symb_range _ _ S)).
  assert (HSZ : 0 <= Ptrofs.unsigned co /\ Ptrofs.unsigned co + cf_SZ <= Ptrofs.max_unsigned) by (pose proof (Ptrofs.unsigned_range co); lia).
  assert (Hgcb : forall g b0, Genv.find_symbol G g = Some b0 -> b0 <> cb) by (intros g b0 S E; subst b0; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Hsym _ _ S) Hcb))).
  assert (Hcn : Plt cb (Mem.nextblock m)) by (apply Mem.load_valid_access in Ln; apply (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Ln (perm_any_N _)))).
  assert (HG : forall g b0, Genv.find_symbol G g = Some b0 -> Plt b0 (Mem.nextblock m)) by (intros g b0 S; exact (Plt_Ple_trans _ _ _ (Hsym _ _ S) Hgn)).
  assert (S : CamFootSound.St G ch_FP ch_pins cb (Ptrofs.unsigned co) cf_SZ (Mem.nextblock m) (AudioInv.AudioInv G) m).
  { split; [ | apply Ple_refl ]. split; [ | exact (proj1 (AudioInv.aud_w_eq G m) (FfWorld.lvl_w_aud _ _ Lw)) ].
    destruct (FfWorld.cam_w_pins _ _ CW) as (Pg & Pcs & Psf).
    intros x c b0 Hpn Hs u Hlu bb oo Eu. subst u. destruct (scm_pin x c Hpn) as [(-> & ->) | [(Hx & ->) | (-> & ->)]].
    - destruct (Pg b0 Hs bb oo Hlu) as (ga' & bad' & o' & Sg' & Lg' & Lc'). rewrite Sga in Sg'. injection Sg' as <-. rewrite Lga in Lg'. injection Lg' as <- <-.
      rewrite Lc in Lc'. injection Lc' as <- <-. cbn [fpc]. split; [ reflexivity | lia ].
    - pose proof (Pcs x b0 ltac:(destruct Hx as [-> | ->]; cbn; auto) Hs bb oo Hlu) as Hpc. cbn [fpc]. left. exists camera._gPlayerCameraState. split; [ exact scm_pcs | exact Hpc ].
    - exact (Psf b0 Hs bb oo Hlu). }
  assert (A : Forall2 (CamFootSound.vokm G ch_FP cb (Ptrofs.unsigned co) cf_SZ (Mem.nextblock m) m) [fC cf_SZ; fN; fN] [Vptr cb co; Vint md; Vint fr]).
  { constructor; [ | constructor; [ apply fvok_np; intros bb oo E; discriminate E | constructor; [ apply fvok_np; intros bb oo E; discriminate E | constructor ] ] ].
    intros bb oo E. injection E as <- <-. cbn [fpc]. split; [ reflexivity | lia ]. }
  destruct (ch_spec lp H12 Hsq Hls cb (Ptrofs.unsigned co) HSZ Hgcb (Mem.nextblock m) HG Hcn _ _ _ scm_sig b fd Sf Ff m _ t m' vr Ev A S) as (_ & _ & _ & (_ & K & _)).
  exact (fkf_flg _ _ _ K).
Qed.
