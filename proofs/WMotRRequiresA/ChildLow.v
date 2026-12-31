(* ChildLow.v -- the height spawn_object_relative gives its child, for the turn of bhvHidden1UpInPoleSpawner (TurnRow.turn_nt): *)
(* from a parent at -7000 or above and an offset (0, dy, 0) with |dy| <= 50 the child is at -8192 or above.                       *)
(*   low_add   the float step: a finite y plus at most 800 does not overflow (top_ok)                                        *)
(*   rot_y     the y column of the rotation is at most 2 in absolute value; nothing is asked of the position (x, z may be NaN)    *)
(*   trl_y     obj_translate_local's store into the child's y                                                                     *)
(*   brt_y     obj_build_relative_transform: the two together, and what it changes                                                *)
From Coq Require Import ZArith Reals Lra Lia List.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events IEEE754_extra.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT Float_prop.
From SM64.Generated Require object_helpers math_util surface_load.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorBound PoleFloat WpKit SurfLeaves SurfFloat SurfXf SurfVerts CtrTov.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.

Section FLOAT.
Local Open Scope R_scope.
Local Transparent Float32.add Float32.cmp Float32.of_int.
Lemma ge_low : forall z f, F32 f = true -> (-16777216 <= z <= 16777216)%Z -> IZR z <= R2 f -> Float32.cmp Cge f (Float32.of_int (Int.repr z)) = true.
Proof.
  intros z f F Z H. assert (Sg : Int.signed (Int.repr z) = z) by (apply Int.signed_repr; change Int.min_signed with (-2147483648)%Z; change Int.max_signed with 2147483647%Z; lia).
  destruct (of_int_val (Int.repr z)) as (V & Fz). { rewrite Sg. destruct Z as (Z1 & Z2). apply IZR_le in Z1, Z2. apply Rabs_le. lra. }
  rewrite Sg in V. unfold Float32.cmp, Float32.compare. rewrite Binary.Bcompare_correct by assumption. rewrite V.
  destruct (Rcompare_spec (R2 f) (IZR z)) as [L | L | L]; [ lra | reflexivity | reflexivity ].
Qed.
(* the largest float32 plus 800 rounds back to a float32 *)
Definition MX : float32 := Float32.of_bits (Int.repr 2139095039).
Definition F800 : float32 := Float32.of_bits (Int.repr 1145569280).
Lemma mx_v : F32 MX = true /\ R2 MX = bpow radix2 128 - bpow radix2 104.
Proof. split; [ reflexivity | ]. unfold MX. vm_compute (Float32.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma f800_v : F32 F800 = true /\ R2 F800 = 800.
Proof. split; [ reflexivity | ]. unfold F800. vm_compute (Float32.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma top_ok : rnd (R2 MX + 800) < bpow radix2 128.
Proof.
  destruct mx_v as (F1 & _), f800_v as (F2 & V2). assert (Fn : Binary.is_finite 24 128 (Float32.add MX F800) = true) by (vm_compute; reflexivity).
  unfold Float32.add in Fn.
  match type of Fn with context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md MX F800] => pose proof (Binary.Bplus_correct p e g1 g2 nan md MX F800 F1 F2) as HB; set (r := Binary.Bplus p e g1 g2 nan md MX F800) in * end.
  rewrite V2 in HB. destruct (Rlt_bool _ _) eqn:Ov.
  - pose proof (Rlt_bool_spec (Rabs (rnd (R2 MX + 800))) (bpow radix2 128)) as Sp.
    assert (Lt : Rabs (rnd (R2 MX + 800)) < bpow radix2 128) by (inversion Sp as [L Q | L Q]; [ exact L | exfalso; pose proof (eq_trans Q Ov) as K; discriminate K ]).
    exact (Rle_lt_trans _ _ _ (Rle_abs _) Lt).
  - exfalso. destruct HB as (V1 & _). destruct r as [| | |]; try discriminate Fn; discriminate V1.
Qed.
Lemma low_add : forall y d s, OW.low_ok OW.H1SP y = true -> s <> OW.H1SP -> fb 800 d -> OW.low_ok s (Float32.add y d) = true.
Proof.
  intros y d s H N (Fd & Bd). unfold OW.low_ok, OW.sink_lo in *. rewrite Pos.eqb_refl in H. rewrite (proj2 (Pos.eqb_neq _ _) N).
  apply andb_prop in H as (Fy & H).
  destruct (of_int_val (Int.repr (-7000))) as (V & Fz). { change (Int.signed (Int.repr (-7000))) with (-7000)%Z. apply Rabs_le. lra. }
  pose proof (cmp_ge_true _ _ Fy Fz H) as L. rewrite V in L. change (Int.signed (Int.repr (-7000))) with (-7000)%Z in L.
  apply Rabs_le_inv in Bd. unfold Float32.add.
  match goal with |- context [Binary.Bplus ?p ?e ?g1 ?g2 ?nan ?md y d] => pose proof (Binary.Bplus_correct p e g1 g2 nan md y d Fy Fd) as HB; set (r := Binary.Bplus p e g1 g2 nan md y d) in * end.
  assert (Lo : IZR (-8192) <= rnd (R2 y + R2 d)) by (apply rnd_ge_int; [ lia | lra ]).
  assert (Up : rnd (R2 y + R2 d) < bpow radix2 128).
  { refine (Rle_lt_trans _ _ _ _ top_ok). apply rnd_mono. destruct mx_v as (_ & M).
    pose proof (Binary.abs_B2R_le_emax_minus_prec 24 128 ltac:(reflexivity) y) as B. apply Rabs_le_inv in B. rewrite M. change (128 - 24)%Z with 104%Z in B. lra. }
  assert (B1 : 9000 < bpow radix2 128) by (simpl; lra).
  assert (Ab : Rabs (rnd (R2 y + R2 d)) < bpow radix2 128) by (apply Rabs_lt; lra).
  destruct (Rlt_bool _ _) eqn:Ov.
  - destruct HB as (V1 & F1 & _). rewrite F1. apply ge_low; [ exact F1 | lia | rewrite V1; exact Lo ].
  - exfalso. rewrite (Rlt_bool_true _ _ Ab) in Ov. discriminate Ov.
Qed.
(* a spawner's height is above every other pinned script's bound *)
Lemma low_sub : forall y s, OW.low_ok OW.H1SP y = true -> OW.low_ok s y = true.
Proof.
  intros y s H. destruct (Pos.eq_dec s OW.H1SP) as [-> | N]; [ exact H | ]. unfold OW.low_ok, OW.sink_lo in *. rewrite Pos.eqb_refl in H. rewrite (proj2 (Pos.eqb_neq _ _) N).
  apply andb_prop in H as (Fy & H). change (Binary.is_finite 24 128 y) with (F32 y) in *. rewrite Fy.
  destruct (of_int_val (Int.repr (-7000))) as (V & Fz). { change (Int.signed (Int.repr (-7000))) with (-7000)%Z. apply Rabs_le. lra. }
  pose proof (cmp_ge_true _ _ Fy Fz H) as L. rewrite V in L. change (Int.signed (Int.repr (-7000))) with (-7000)%Z in L. apply ge_low; [ exact Fy | lia | lra ].
Qed.
End FLOAT.

Ltac sinr ge Sn := stp; stp; stp; intros ? _; stp; let b0 := fresh "b0" in let Eb := fresh "Eb" in intros b0 Eb; evs; apply cst_any; intros; apply bop_any; intros;
    repeat (apply (bop_ptr ge); [ first [ left; reflexivity | right; reflexivity ] | intros ? ]); evs;
    let w := fresh "w" in let Lw := fresh "Lw" in intros w Lw;
    let f := fresh "f" in let Bf := fresh "Bf" in destruct (proj1 (proj2 (Sn _ Eb)) _ _ Lw) as (f & -> & Bf); clear Eb Lw; evs.
Section RUN.
  Variable ge : genv.
  Hypothesis Hcenv : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Definition ycol (m : mem) (b : block) (o : Z) : Prop :=
    forall i, 0 <= i < 3 -> exists f, Mem.load Mfloat32 m b (o + 16 * i + 4) = Some (Vsingle f) /\ fb 2 f.
  Lemma rot_y : forall m t m' vr D d T0 rb ro, 0 <= d -> d + 64 <= 4294967295 -> D <> T0 -> sine_ok ge m ->
    eval_funcall function_entry2 ge m (Internal MU.f_mtxf_rotate_zxy_and_translate) [Vptr D (Ptrofs.repr d); Vptr T0 (Ptrofs.repr 0); Vptr rb ro] t m' vr ->
    fr (rng D d 64) m m' /\ ycol m' D d.
  Proof.
    intros m t m' vr D d T0 rb ro Hd1 Hd2 Ne Sn H. fstart MU.f_mtxf_rotate_zxy_and_translate. do 6 sinr ge Sn. clear Sn.
    fauto. do 2 (stof; fauto). stof.
    do 13 (repeat first [ progress fauto | progress anyl ]; (first [ stof | let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; mv S; evs ])).
    repeat first [ progress fauto | progress anyl ].
    unfold Post; evs. clear Post. split; [ | unfold ycol; apply cases3; eexists; (split; [ kept | fbt ]) ].
    repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
    repeat (eapply fr_trans; [ eapply fr_store; [ eassumption | cbn [size_chunk]; intros ? ?; split; [ reflexivity | lia ] ] | ]). apply fr_refl.
  Qed.

  Variables (Ob : block) (oo : Z).
  Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
  Hypothesis SinOb : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob.
  Hypothesis Frot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate.
  Hypothesis Fbld : is_fn ge OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle.
  Hypothesis Ftrl : is_fn ge OH._obj_translate_local OH.f_obj_translate_local.
  Ltac cadg := repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
  Ltac cadh S := repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b) in S; cbn [Z.add Pos.add Pos.succ] in S end.

  (* what a call changes: blocks made since m, and the region R of Ob *)
  Definition NW (m : mem) (R : reg) : reg := fun b z => ~ Mem.valid_block m b \/ R b z.
  Lemma nw_free : forall m R l m1 m2, Forall (fun x => ~ Mem.valid_block m (fst (fst x))) l -> Mem.free_list m1 l = Some m2 -> fr (NW m R) m m1 -> fr (NW m R) m m2.
  Proof using Type.
    induction l as [| [[b lo] hi] l IH]; intros m1 m2 F H K; cbn [Mem.free_list] in H; [ injection H as <-; exact K | ].
    inversion F as [| x l' H1 H2 ]; subst. destruct (Mem.free m1 b lo hi) as [mf |] eqn:E; [ | discriminate H ].
    refine (IH mf m2 H2 H (fr_trans _ _ _ _ K _)). split; [ rewrite (Mem.nextblock_free _ _ _ _ _ E); apply Ple_refl | ].
    eapply Mem.free_unchanged_on; [ exact E | ]. intros i _ (_ & N). exact (N (or_introl H1)).
  Qed.
  Lemma nw_alloc : forall m R m1 lo hi m2 b, fr (NW m R) m m1 -> Mem.alloc m1 lo hi = (m2, b) -> fr (NW m R) m m2 /\ ~ Mem.valid_block m b.
  Proof using Type.
    intros m R m1 lo hi m2 b K A. split.
    - refine (fr_trans _ _ _ _ K _). split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A) ].
    - intros V. exact (Mem.fresh_block_alloc _ _ _ _ _ A (fr_valid _ _ _ _ K V)).
  Qed.
  Lemma bld_y : forall m t m' vr v1 v2, Mem.valid_block m Ob -> sine_ok ge m ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_transform_from_pos_and_angle) [Vptr Ob (Ptrofs.repr oo); v1; v2] t m' vr ->
    fr (NW m (rng Ob (oo + 540) 64)) m m' /\ ycol m' Ob (oo + 540).
  Proof using All.
    intros m t m' vr v1 v2 VO Sn H. pose proof rot_y as RK. fstartv OH.f_obj_build_transform_from_pos_and_angle.
    match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b') |- _ =>
      destruct (nw_alloc m (rng Ob (oo + 540) 64) m _ _ _ _ (fr_refl _ m) A1) as (Ka & Na); destruct (nw_alloc _ _ _ _ _ _ _ Ka A2) as (Kb & Nb); clear Ka A1 A2 end.
    Ltac kst := strt; cadg; evs; stp; cadg; (split; [ reflexivity | ]); evs; anyl; let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; cadh S; ofs S; evs;
      match type of S with Mem.store ?ch ?m0 ?b ?z ?v = Some m1 => match goal with K : fr (NW ?m ?R) ?m m0 |- _ =>
        let K1 := fresh "K" in assert (K1 : fr (NW m R) m m1) by (refine (fr_trans _ _ _ _ K (fr_store _ _ _ _ _ _ _ S (fun i _ => or_introl _))); assumption); clear S K end end.
    do 6 kst.
    strt. stp. repeat first [ pcast | rewrite padd_repr ].
    intros vr0 m5 (b & fd & t0 & F1 & F2 & EV). rewrite (Frot _ _ F1 F2) in EV. clear F1 F2 b fd.
    apply RK in EV; [ | lia | lia | intros E; subst; contradiction | ].
    2: { match goal with K : fr _ m ?x |- sine_ok ge ?x => refine (sine_keep ge _ _ _ K _ Sn) end. intros b z Eb [N | (E & _)]; [ exact (N (proj1 (Sn b Eb))) | exact (SinOb b Eb E) ]. }
    destruct EV as (F5 & Y5). unfold Post; evs. intros mf Hf.
    match goal with K : fr (NW m ?R) m ?x |- _ => assert (K5 : fr (NW m R) m m5) by (refine (fr_trans _ _ _ _ K (fr_impl _ _ _ _ _ F5)); intros b z _ Q; right; exact Q) end.
    match type of Hf with Mem.free_list _ ?l = _ => assert (Fl : Forall (fun x => ~ Mem.valid_block m (fst (fst x))) l) end.
    { apply Forall_forall. intros x I. vm_compute in I. repeat match type of I with _ \/ _ => destruct I as [<- | I]; [ cbn [fst]; assumption | ] | False => destruct I end. }
    split; [ exact (nw_free _ _ _ _ _ Fl Hf K5) | ].
    assert (K6 : fr (NW m (fun _ _ => False)) m5 mf).
    { clear - Fl Hf. revert m5 Hf Fl. match goal with |- forall m5, Mem.free_list m5 ?l = _ -> _ => generalize l end. induction l as [| [[b lo] hi] l IH]; intros m5 Hf Fl; cbn [Mem.free_list] in Hf; [ injection Hf as <-; apply fr_refl | ].
      inversion Fl as [| x l' H1 H2 ]; subst. destruct (Mem.free m5 b lo hi) as [mg |] eqn:E; [ | discriminate Hf ].
      refine (fr_trans _ _ _ _ _ (IH mg Hf H2)). split; [ rewrite (Mem.nextblock_free _ _ _ _ _ E); apply Ple_refl | ].
      eapply Mem.free_unchanged_on; [ exact E | ]. intros i _ (_ & N). exact (N (or_introl H1)). }
    intros i Hi. destruct (Y5 i Hi) as (f & L & B). exists f. split; [ | exact B ]. apply (fr_keep _ _ _ _ _ _ _ K6 L). intros z _ [N | []]. exact (N VO).
  Qed.

  Lemma trl_y : forall m t m' vr y d0 d1 d2 s, ycol m Ob (oo + 540) -> OW.low_ok OW.H1SP y = true -> s <> OW.H1SP ->
    Mem.load Mfloat32 m Ob (oo + 164) = Some (Vsingle y) ->
    Mem.load Mfloat32 m Ob (oo + 312) = Some (Vsingle d0) -> Mem.load Mfloat32 m Ob (oo + 316) = Some (Vsingle d1) -> Mem.load Mfloat32 m Ob (oo + 320) = Some (Vsingle d2) ->
    fb 0 d0 -> fb 100 d1 -> fb 0 d2 ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_translate_local) [Vptr Ob (Ptrofs.repr oo); Vint (Int.repr 6); Vint (Int.repr 44)] t m' vr ->
    fr (rng Ob (oo + 160) 12) m m' /\ exists y', Mem.load Mfloat32 m' Ob (oo + 164) = Some (Vsingle y') /\ OW.low_ok s y' = true.
  Proof using Hcenv Hoo.
    intros m t m' vr y d0 d1 d2 s Yc Ly Ns L0 L1 L2 L3 B1 B2 B3 H.
    destruct (Yc 0 ltac:(lia)) as (t0 & T0 & C0). destruct (Yc 1 ltac:(lia)) as (t1 & T1 & C1). destruct (Yc 2 ltac:(lia)) as (t2 & T2 & C2). clear Yc.
    fstart OH.f_obj_translate_local.
    Ltac ldc := let v := fresh "v" in let E := fresh "E" in intros v E; cadh E; ofs E;
      match type of E with Mem.load ?ch ?m ?b ?z = Some v => first [ match goal with K : Mem.load ch m b ?z' = Some ?w |- _ => unify K K; lazymatch K with E => fail | _ => idtac end;
        replace z with z' in E by lia; rewrite K in E; injection E as <- end | clear E ] end; evs.
    Ltac fld := repeat first [ stp | progress cadg | gl | ldc | fop | progress anyl | (split; [ reflexivity | ]); evs ].
    Ltac stk := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; cadh S; ofs S; mv S; evs.
    fld. stk. fld.
    intros mb Sb. cadh Sb. ofs Sb.
    assert (Lb : Mem.load Mfloat32 mb Ob (oo + 164) = Some (Vsingle (Float32.add y (Float32.add (Float32.add (Float32.mul t0 d0) (Float32.mul t1 d1)) (Float32.mul t2 d2))))).
    { replace (oo + 164) with (oo + 136 + 0 + 4 * 7) by lia. rewrite (Mem.load_store_same _ _ _ _ _ _ Sb). reflexivity. }
    mv Sb. evs. fld. stk. unfold Post; evs. split.
    - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end.
      repeat (eapply fr_trans; [ eapply fr_store; [ eassumption | cbn [size_chunk]; intros ? ?; split; [ reflexivity | lia ] ] | ]). apply fr_refl.
    - eexists. split; [ eassumption | ]. apply low_add; [ exact Ly | exact Ns | ]. apply (fb_le 200 800); [ lia | ].
      apply (add_fb 200 0); [ lia | apply (add_fb 0 200); [ lia | apply (mul_fb 2 0); [ lia | assumption | assumption ] | apply (mul_fb 2 100); [ lia | assumption | assumption ] ] | apply (mul_fb 2 0); [ lia | assumption | assumption ] ].
  Qed.

  Theorem brt_y : forall m t m' vr y d0 d1 d2 s, Mem.valid_block m Ob -> sine_ok ge m -> OW.low_ok OW.H1SP y = true -> s <> OW.H1SP ->
    Mem.load Mfloat32 m Ob (oo + 164) = Some (Vsingle y) ->
    Mem.load Mfloat32 m Ob (oo + 312) = Some (Vsingle d0) -> Mem.load Mfloat32 m Ob (oo + 316) = Some (Vsingle d1) -> Mem.load Mfloat32 m Ob (oo + 320) = Some (Vsingle d2) ->
    fb 0 d0 -> fb 100 d1 -> fb 0 d2 ->
    eval_funcall function_entry2 ge m (Internal OH.f_obj_build_relative_transform) [Vptr Ob (Ptrofs.repr oo)] t m' vr ->
    fr (NW m (fun b z => rng Ob (oo + 540) 64 b z \/ rng Ob (oo + 160) 12 b z)) m m'
    /\ exists y', Mem.load Mfloat32 m' Ob (oo + 164) = Some (Vsingle y') /\ OW.low_ok s y' = true.
  Proof using All.
    intros m t m' vr y d0 d1 d2 s VO Sn Ly Ns L0 L1 L2 L3 B1 B2 B3 H. pose proof bld_y as BY. pose proof trl_y as TY.
    fstart OH.f_obj_build_relative_transform. stp. stp. repeat pcast. callee Fbld m1 Hr1. apply BY in Hr1; [ | exact VO | exact Sn ]. destruct Hr1 as (F1 & Y1). evs.
    assert (Kp : forall z v, z + 4 <= oo + 540 -> Mem.load Mfloat32 m Ob z = Some v -> Mem.load Mfloat32 m1 Ob z = Some v).
    { intros z v Hz L. apply (fr_keep _ _ _ _ _ _ _ F1 L). cbn [size_chunk]. intros i Hi [N | (_ & N)]; [ exact (N VO) | lia ]. }
    stp. repeat pcast. callee Ftrl m2 Hr2. rewrite !sext_small in Hr2 by lia. unfold Post; evs.
    destruct (TY _ _ _ _ _ _ _ _ _ Y1 Ly Ns (Kp (oo + 164) _ ltac:(lia) L0) (Kp (oo + 312) _ ltac:(lia) L1) (Kp (oo + 316) _ ltac:(lia) L2) (Kp (oo + 320) _ ltac:(lia) L3) B1 B2 B3 Hr2) as (F2 & R).
    split; [ | exact R ].
    refine (fr_trans _ _ _ _ (fr_impl _ _ _ _ _ F1) (fr_impl _ _ _ _ _ F2)); intros b z _ Q; [ destruct Q as [Q | Q]; [ left; exact Q | right; left; exact Q ] | right; right; exact Q ].
  Qed.
End RUN.
