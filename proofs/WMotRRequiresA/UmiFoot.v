(* ======================================================================= *)
(* UmiFoot (GOAL 2, 2026-11-30): update_mario_inputs around its geometry   *)
(* call, from the generated body.                                          *)
(*                                                                         *)
(* NaSplit's open row for update_mario_inputs asks the whole call to keep  *)
(* the frame world and leave the floor NULL or fresh.  The real body       *)
(* (mario.c) is                                                            *)
(*   prefix:  particleFlags := 0; input := 0;                              *)
(*            collidedObjInteractTypes := marioObj->...; flags &= 0xFFFFFF;*)
(*            update_mario_button_inputs(m); update_mario_joystick_inputs; *)
(*   update_mario_geometry_inputs(m);                                      *)
(*   suffix:  debug_print_speed_action_normal(m); the C-up / first-person  *)
(*            bit (input |= 0x10 or gCameraMovementFlags &= ~0x2000);      *)
(*            input |= 0x20 (no analog, no A); input |= 0x400 (stomped);   *)
(*            stub_mario_step_1(m); wallKickTimer--, doubleJumpTimer--.    *)
(* THIS FILE PROVES, from the generated Clight:                            *)
(*   - umi_split: every run of the real body IS prefix ; one run of the    *)
(*     real update_mario_geometry_inputs on Mario ; suffix;                 *)
(*   - umi_pre_fp: the prefix changes only Mario's cells input,           *)
(*     flags, particleFlags, intendedMag / intendedYaw, framesSinceA / B   *)
(*     and collidedObjInteractTypes (button / joystick bodies walked:      *)
(*     FpWalk), and leaves input with none of INPUT_A_PRESSED,             *)
(*     INPUT_SQUISHED, INPUT_A_DOWN, INPUT_INTERACT_OBJ_GRABBABLE (0x8C2)  *)
(*     set, given the controller's A clear (NoA_real's buttonPressed,      *)
(*     fworld's a_down_real);                                              *)
(*   - umi_suf_fp: with gShowDebugText FALSE (FfWorld.env_w) the suffix    *)
(*     changes only Mario's input / wallKickTimer / doubleJumpTimer and    *)
(*     gCameraMovementFlags, and adds no 0x8C2 bit to input.               *)
(* The input-bits walk (ib_walk) is generic: every store to the input      *)
(* cell is a constant or the `t = m->input; m->input = t | c` idiom with   *)
(* c inside the allowed bits.                                              *)
(* NOT here: update_mario_geometry_inputs itself (walls, find_floor, the   *)
(* OOB copy, find_ceil, water / gas level, the squish test, the DEATH     *)
(* warp).                                                                  *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario math_util mario_step camera.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv MarioModel.MathGeomGated
  MarioModel.MathBodies MarioModel.RealFrameValue WMotRRequiresA.AirXc WMotRRequiresA.FpWalk.
From SM64.Proofs.WMotRRequiresA Require BodyFrame.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Ltac am_eq := match goal with
  H1 : access_mode ?t = By_value ?c1, H2 : access_mode ?t = By_value ?c2 |- _ =>
    rewrite H1 in H2; let E := fresh in injection H2 as E; subst end.

(* ---------------------------------------------------------------------- *)
(* 1. Bits.                                                                *)
(* ---------------------------------------------------------------------- *)

Lemma and_not_zext : forall K x, Int.and x (Int.not K) = Int.zero ->
  Int.and (Int.zero_ext 16 x) (Int.not K) = Int.zero.
Proof.
  intros K x H. rewrite Int.zero_ext_and by lia.
  rewrite Int.and_assoc, (Int.and_commut (Int.repr _)), <- Int.and_assoc, H.
  rewrite Int.and_commut. apply Int.and_zero.
Qed.

Lemma and_not_or : forall K x c, Int.and x (Int.not K) = Int.zero ->
  Int.and c (Int.not K) = Int.zero -> Int.and (Int.or x c) (Int.not K) = Int.zero.
Proof. intros K x c H1 H2. rewrite Int.and_or_distrib_l, H1, H2. apply Int.or_zero. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The input-bits walk.                                                 *)
(* ---------------------------------------------------------------------- *)

Section IB.
Variable ge : genv.
Variable g : ident.          (* the MarioState parameter *)
Variable bm : block.         (* Mario's state block; the parameter is &bm[0] *)
Variable K : int.            (* the bits input may hold *)
Variable gl : list ident.    (* globals the walk may store (any value) *)
Hypothesis Hgl : forall x b, In x gl -> Genv.find_symbol ge x = Some b -> b <> bm.

(* m->input (u16 at byte 2) holds only bits of K *)
Definition ib (m : mem) : Prop :=
  forall i, Mem.load Mint16unsigned m bm 2 = Some (Vint i) -> Int.and i (Int.not K) = Int.zero.

Definition bits_ok (c : int) : bool := Int.eq (Int.and c (Int.not K)) Int.zero.
Lemma bits_ok_e : forall c, bits_ok c = true -> Int.and c (Int.not K) = Int.zero.
Proof. intros c H. exact (Int.same_if_eq _ _ H). Qed.

Definition is_tus (ty : type) : bool :=
  match ty with Tint I16 Unsigned a => negb (attr_volatile a) | _ => false end.
Definition is_ti (ty : type) : bool :=
  match ty with Tint I32 Signed _ => true | _ => false end.

(* p->input, an unsigned short *)
Definition inp_lv (lv : expr) : bool :=
  match lv_cell ge g lv with Some (d, s) => Z.eqb d 2 && Z.eqb s 2 | None => false end
  && is_tus (typeof lv).
(* a store off the input cell: another cell of *p, or a listed global *)
Definition off_lv (lv : expr) : bool :=
  match lv_cell ge g lv with
  | Some (d, s) => (0 <=? d) && (d <=? 4096) && ((d + s <=? 2) || (4 <=? d))
  | None => false
  end
  || match lv with Evar x _ => existsb (Pos.eqb x) gl | _ => false end.
(* the read t = p->input *)
Definition inp_rd (a : expr) : bool :=
  match mfield ge g a with Some (d, ty) => Z.eqb d 2 && is_tus ty | None => false end.

(* t = p->input; p->input = t | c *)
Definition ior_chk (s1 s2 : statement) : bool :=
  match s1, s2 with
  | Sset t a1, Sassign lv (Ebinop Oor (Etempvar t' tq) (Econst_int c tc) tr) =>
      negb (Pos.eqb t g) && Pos.eqb t t' && inp_rd a1 && inp_lv lv && bits_ok c
      && is_tus tq && is_ti tc && is_ti tr
  | _, _ => false
  end.

Variable call_ok : expr -> list expr -> bool.
Hypothesis Hcall : forall optid a al le m t le' m' out,
  call_ok a al = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t le' m' out -> ib m -> ib m'.

Fixpoint ib_chk (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => true
  | Sset id _ => negb (Pos.eqb id g)
  | Sassign lv rhs =>
      off_lv lv
      || (inp_lv lv && match rhs with Econst_int c tc => bits_ok c && is_ti tc | _ => false end)
  | Scall optid a al =>
      call_ok a al && match optid with Some ti => negb (Pos.eqb ti g) | None => true end
  | Ssequence s1 s2 => ior_chk s1 s2 || (ib_chk s1 && ib_chk s2)
  | Sifthenelse _ s1 s2 => ib_chk s1 && ib_chk s2
  | Sloop s1 s2 => ib_chk s1 && ib_chk s2
  | _ => false
  end.

Lemma cbase0 : forall d, 0 <= d <= 4096 -> cbase Ptrofs.zero d = d.
Proof.
  intros d H. unfold cbase. rewrite Ptrofs.add_zero_l.
  apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
Qed.

Lemma ofs2 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 2)) = 2.
Proof. exact (cbase0 2 ltac:(lia)). Qed.

Lemma ib_store : forall m m' i,
  Mem.store Mint16unsigned m bm 2 (Vint i) = Some m' -> Int.and i (Int.not K) = Int.zero -> ib m'.
Proof.
  intros m m' i Hs Hi j L. rewrite (Mem.load_store_same _ _ _ _ _ _ Hs) in L.
  cbn in L. injection L as <-. exact (and_not_zext K i Hi).
Qed.

Lemma tus_mode : forall ty, is_tus ty = true ->
  access_mode ty = By_value Mint16unsigned /\ type_is_volatile ty = false.
Proof.
  intros ty H. destruct ty as [| [] [] a | | | | | | |]; try discriminate H.
  cbn in H |- *. split; [reflexivity |]. destruct (attr_volatile a); [discriminate H | reflexivity].
Qed.

(* a store off the input cell keeps ib *)
Lemma off_store_ib : forall le m lv rhs t le' m' out,
  off_lv lv = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> ib m -> ib m'.
Proof.
  intros le m lv rhs t le' m' out Ho Hg Hx Hib.
  unfold off_lv in Ho. apply orb_true_iff in Ho as [Ho | Ho].
  - destruct (lv_cell ge g lv) as [[d s] |] eqn:Hc; [| discriminate Ho].
    apply andb_true_iff in Ho as [Ho Hdis]. apply andb_true_iff in Ho as [H0 Hs].
    apply Z.leb_le in H0, Hs.
    assert (Hok : store_ok ge g [(d, s)] lv = true).
    { unfold store_ok. rewrite Hc. unfold cell_ok. cbn. rewrite !Z.eqb_refl. reflexivity. }
    destruct (store_fp ge g bm Ptrofs.zero [(d, s)] _ _ _ _ _ _ _ _ _ Hok Hg Hx) as (U & N & P).
    intros i L.
    assert (V : Mem.valid_block m bm).
    { pose proof (Mem.load_valid_access _ _ _ _ _ L) as VA.
      apply (Mem.valid_access_implies _ _ _ _ _ Nonempty) in VA; [| constructor].
      apply Mem.valid_access_valid_block in VA.
      unfold Mem.valid_block in *. rewrite N in VA. exact VA. }
    erewrite Mem.load_unchanged_on_1 in L; [exact (Hib i L) | exact U | exact V |].
    intros j Hj (_ & d' & s' & Hin & Hr). destruct Hin as [E | []]. injection E as <- <-.
    rewrite cbase0 in Hr by lia. cbn [size_chunk] in Hj.
    apply orb_true_iff in Hdis as [Hd | Hd]; apply Z.leb_le in Hd; lia.
  - destruct lv; try discriminate Ho. apply existsb_exists in Ho as (x & Hin & Ex).
    apply Pos.eqb_eq in Ex. subst x.
    inv Hx.
    match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H end;
      [match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end |].
    match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (BodyFrame.al_gen _ _ _ _ _ _ _ _ H) as (U & N & P) end.
    match goal with H : Genv.find_symbol _ _ = Some ?l |- _ => pose proof (Hgl _ _ Hin H) as Hne end.
    intros iv L.
    assert (V : Mem.valid_block m bm).
    { pose proof (Mem.load_valid_access _ _ _ _ _ L) as VA.
      apply (Mem.valid_access_implies _ _ _ _ _ Nonempty) in VA; [| constructor].
      apply Mem.valid_access_valid_block in VA.
      unfold Mem.valid_block in *. rewrite N in VA. exact VA. }
    erewrite Mem.load_unchanged_on_1 in L; [exact (Hib iv L) | exact U | exact V |].
    intros j _. exact (not_eq_sym Hne).
Qed.

(* input := c *)
Lemma inp_const_ib : forall le m lv c tc t le' m' out,
  inp_lv lv = true -> bits_ok c = true -> is_ti tc = true -> le ! g = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 ge empty_env le m (Sassign lv (Econst_int c tc)) t le' m' out -> ib m'.
Proof.
  intros le m lv c tc t le' m' out Hi Hb Ht Hg Hx.
  unfold inp_lv in Hi. apply andb_true_iff in Hi as [Hi Hu].
  destruct (lv_cell ge g lv) as [[d s] |] eqn:Hc; [| discriminate Hi].
  apply andb_true_iff in Hi as [Hd Hs]. apply Z.eqb_eq in Hd, Hs. subst d s.
  destruct (tus_mode _ Hu) as (Ham & Hvol).
  inv Hx.
  match goal with H : eval_lvalue _ _ _ _ lv _ _ _ |- _ =>
    destruct (lv_cell_sound ge g bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg Hc H) as (-> & -> & -> & _) end.
  match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_expr_Econst_int_val in H; subst end.
  destruct tc as [| [] [] a' | | | | | | |]; try discriminate Ht.
  remember (typeof lv) as tl eqn:Etl.
  destruct tl as [| [] [] a | | | | | | |]; try discriminate Hu.
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H end; try congruence.
  am_eq.
  match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite ofs2 in H; rename H into Hst end.
  exact (ib_store _ _ _ Hst (and_not_zext K c (bits_ok_e c Hb))).
Qed.

Lemma ior_inv : forall s1 s2, ior_chk s1 s2 = true ->
  exists t a1 lv tq c tc tr,
    s1 = Sset t a1 /\ s2 = Sassign lv (Ebinop Oor (Etempvar t tq) (Econst_int c tc) tr)
    /\ Pos.eqb t g = false /\ inp_rd a1 = true /\ inp_lv lv = true /\ bits_ok c = true
    /\ is_tus tq = true /\ is_ti tc = true /\ is_ti tr = true.
Proof.
  intros s1 s2 H. unfold ior_chk in H.
  repeat match type of H with
    | context [match ?x with _ => _ end] => destruct x; try discriminate H
    end.
  repeat match type of H with (_ && _) = true => apply andb_true_iff in H as [H ?] end.
  apply negb_true_iff in H.
  match goal with E : Pos.eqb ?a ?b = true |- _ => apply Pos.eqb_eq in E; subst b end.
  do 7 eexists. split; [reflexivity |]. split; [reflexivity |]. repeat split; assumption.
Qed.

Lemma ior_ib : forall le m t a1 lv tq c tc tr ta le1 m1 out1 tb le2 m2 out2,
  le ! g = Some (Vptr bm Ptrofs.zero) -> Pos.eqb t g = false -> inp_rd a1 = true ->
  inp_lv lv = true -> bits_ok c = true -> is_tus tq = true -> is_ti tc = true -> is_ti tr = true ->
  exec_stmt function_entry2 ge empty_env le m (Sset t a1) ta le1 m1 out1 ->
  exec_stmt function_entry2 ge empty_env le1 m1
    (Sassign lv (Ebinop Oor (Etempvar t tq) (Econst_int c tc) tr)) tb le2 m2 out2 ->
  ib m -> ib m2 /\ le2 ! g = Some (Vptr bm Ptrofs.zero).
Proof.
  intros le m t a1 lv tq c tc tr ta le1 m1 out1 tb le2 m2 out2 Hg Htg Hrd Hlv Hb Htt Htc Htr X1 X2 Hib.
  inv X1.
  match goal with H : eval_expr _ _ _ _ a1 ?v |- _ => rename H into Ea; rename v into v1 end.
  assert (Hg1 : (PTree.set t v1 le) ! g = Some (Vptr bm Ptrofs.zero)).
  { rewrite PTree.gso; [exact Hg |]. intros E. subst. rewrite Pos.eqb_refl in Htg. discriminate Htg. }
  (* the read *)
  unfold inp_rd in Hrd.
  destruct (mfield ge g a1) as [[d ty] |] eqn:Hm; [| discriminate Hrd].
  apply andb_true_iff in Hrd as [Hd Hty]. apply Z.eqb_eq in Hd. subst d.
  destruct a1; try (cbn in Hm; discriminate Hm).
  apply eval_expr_Efield_load in Ea as (loc & ofs & bf & L & D).
  destruct (mfield_sound ge g bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg Hm L) as (-> & -> & -> & Hty').
  cbn [typeof] in Hty'. subst ty.
  destruct (tus_mode _ Hty) as (Ham & Hvol).
  inv D; try congruence.
  am_eq.
  match goal with H : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in H; rewrite ofs2 in H; rename H into Ld end.
  (* the store *)
  unfold inp_lv in Hlv. apply andb_true_iff in Hlv as [Hlv Hu].
  destruct (lv_cell ge g lv) as [[d s] |] eqn:Hc; [| discriminate Hlv].
  apply andb_true_iff in Hlv as [Hd Hs]. apply Z.eqb_eq in Hd, Hs. subst d s.
  destruct (tus_mode _ Hu) as (Ham2 & Hvol2).
  inv X2. split; [| exact Hg1].
  match goal with H : eval_lvalue _ _ _ _ lv _ _ _ |- _ =>
    destruct (lv_cell_sound ge g bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg1 Hc H) as (-> & -> & -> & _) end.
  match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
    apply eval_expr_Ebinop_inv in H as (va & vb & Ea & Eb & Sb) end.
  apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
  apply eval_expr_Econst_int_val in Eb. subst vb.
  destruct tq as [| [] [] at0 | | | | | | |]; try discriminate Htt.
  destruct tc as [| [] [] ac | | | | | | |]; try discriminate Htc.
  destruct tr as [| [] [] ar | | | | | | |]; try discriminate Htr.
  destruct v1; try (cbn in Sb; discriminate Sb).
  cbn in Sb. injection Sb as <-.
  pose proof (Hib _ Ld) as Hi.
  remember (typeof lv) as tl eqn:Etl.
  destruct tl as [| [] [] a | | | | | | |]; try discriminate Hu.
  match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H end; try congruence.
  am_eq.
  match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite ofs2 in H; rename H into Hst end.
  exact (ib_store _ _ _ Hst (and_not_zext K _ (and_not_or K _ c Hi (bits_ok_e c Hb)))).
Qed.

Lemma ib_walk : forall e0 le m s t le' m' out,
  exec_stmt function_entry2 ge e0 le m s t le' m' out -> e0 = empty_env ->
  ib_chk s = true -> le ! g = Some (Vptr bm Ptrofs.zero) -> ib m ->
  ib m' /\ le' ! g = Some (Vptr bm Ptrofs.zero).
Proof.
  intros e0 le m s t le' m' out Hexec.
  induction Hexec; intros He Hchk Hg Hib; subst; cbn [ib_chk] in Hchk; try discriminate Hchk.
  - (* skip *) split; assumption.
  - (* assign *)
    split; [| exact Hg].
    apply orb_true_iff in Hchk as [Ho | Hi].
    + eapply off_store_ib; [exact Ho | exact Hg | econstructor; eassumption | exact Hib].
    + apply andb_true_iff in Hi as [Hi Hr].
      destruct a2; try discriminate Hr. apply andb_true_iff in Hr as [Hb Ht].
      eapply inp_const_ib; [exact Hi | exact Hb | exact Ht | exact Hg | econstructor; eassumption].
  - (* set *)
    split; [exact Hib |]. rewrite PTree.gso; [exact Hg |].
    intro E; subst. rewrite Pos.eqb_refl in Hchk. discriminate Hchk.
  - (* call *)
    apply andb_true_iff in Hchk as [Hc Ho].
    split; [eapply (Hcall optid); [exact Hc | exact Hg | econstructor; eassumption | exact Hib] |].
    destruct optid as [ti |]; cbn [set_opttemp]; [| exact Hg].
    rewrite PTree.gso; [exact Hg |].
    intro E; subst. rewrite Pos.eqb_refl in Ho. discriminate Ho.
  - (* seq, normal *)
    apply orb_true_iff in Hchk as [Hp | Hp].
    + destruct (ior_inv _ _ Hp) as (t0 & a1 & lv & tq & c & tc & tr & -> & -> & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exact (ior_ib _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg H1 H2 H3 H4 H5 H6 H7 Hexec1 Hexec2 Hib).
    + apply andb_true_iff in Hp as [H1 H2].
      destruct (IHHexec1 eq_refl H1 Hg Hib) as [F1 G1].
      exact (IHHexec2 eq_refl H2 G1 F1).
  - (* seq, s1 abnormal *)
    apply orb_true_iff in Hchk as [Hp | Hp].
    + destruct (ior_inv _ _ Hp) as (t0 & a1 & lv & tq & c & tc & tr & -> & -> & _).
      inv Hexec. congruence.
    + apply andb_true_iff in Hp as [H1 _]. exact (IHHexec eq_refl H1 Hg Hib).
  - (* if *)
    apply andb_true_iff in Hchk as [H1 H2].
    apply IHHexec; [reflexivity | destruct b; assumption | exact Hg | exact Hib].
  - split; assumption.
  - split; assumption.
  - split; assumption.
  - split; assumption.
  - (* loop stop 1 *)
    apply andb_true_iff in Hchk as [H1 _]. exact (IHHexec eq_refl H1 Hg Hib).
  - (* loop stop 2 *)
    apply andb_true_iff in Hchk as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hg Hib) as [F1 G1].
    exact (IHHexec2 eq_refl H2 G1 F1).
  - (* loop *)
    pose proof Hchk as Hchk0. apply andb_true_iff in Hchk as [H1 H2].
    destruct (IHHexec1 eq_refl H1 Hg Hib) as [F1 G1].
    destruct (IHHexec2 eq_refl H2 G1 F1) as [F2 G2].
    exact (IHHexec3 eq_refl Hchk0 G2 F2).
Qed.

End IB.
