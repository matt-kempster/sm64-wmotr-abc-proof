(* StarCount.v -- bhv_hidden_red_coin_star_init, the count exact enough for ObjWorld.rcount_ok: StarNat.cnt_run / init_run
   with "at least the slots of ring 6 marked by P" in place of "at least 1". *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors object_list_processor behavior_script object_helpers behavior_data area.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FpuValue.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyCalls.
From SM64.Proofs.WMotRRequiresA Require BuddyFloat BuddyNear NearAny.
Import BuddyNear.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.

From SM64.Proofs.WMotRRequiresA Require StarNat.
Import BuddyNear.
Local Open Scope Z_scope.
Local Opaque CM.load.

Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Let Hoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := cenv_of lp _ (linked12_LO_object_helpers lp H12).
Section CNT.
Variables (pool la bl : block) (m : mem) (R6 : list Z) (P : Z -> bool).
Hypothesis Npl : pool <> la.
Hypothesis Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero).
Hypothesis Lbl : Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 393216)).
Hypothesis R6_ring : ring_i m pool la 6 = Some R6.
Hypothesis B2 : forall k, In k R6 -> P k = true -> Mem.load Mint32 m pool (k * OSZ + 524) = Some (Vptr bl Ptrofs.zero).
Notation HD := (Vptr la (Ptrofs.repr 624)).
Definition cenv (cur : val) (c : Z) : lenv := [(OH._obj, cur); (OH._listHead, HD); (OH._behaviorAddr, Vptr bl Ptrofs.zero); (OH._count, Vint (Int.repr c))].
Definition CI (L : lenv) (mm : mem) : Prop :=
  mm = m /\ exists prev cur n l c pre, ring_from m pool la 624 prev cur n = Some l /\ R6 = pre ++ l /\ 0 <= c <= Z.of_nat (length pre) /\ Z.of_nat (length (filter P pre)) <= c /\ lsub (cenv cur c) L.
Theorem cnt_run : forall t m' vr, eval_funcall function_entry2 G m (Internal OH.f_count_objects_with_behavior) [Vptr bl Ptrofs.zero] t m' vr ->
  m' = m /\ exists c, vr = Vint (Int.repr c) /\ Z.of_nat (length (filter P R6)) <= c <= 300.
Proof.
  intros t m' vr H. pose proof R6_ring as Rg. unfold ring_i, ld32 in Rg. rewrite CM.load_eq in Rg. change (Z.of_nat 6 * NODESZ) with 624 in Rg.
  destruct (Mem.load Mint32 m la (624 + O_NEXT)) as [nx|] eqn:Ln; [ | discriminate Rg ]. change (624 + O_NEXT) with (624 + 96) in Ln.
  assert (Len : (length R6 < 300)%nat) by (eapply StarNat.ring_len; [ exact Npl | exact Rg ]).
  fstart OH.f_count_objects_with_behavior.
  stp. stp. stp. intros w m1 C. apply (NearAny.seg6 lp H12) in C as (-> & ->). evs. stp. apply NearAny.cst_pp || idtac. evs. stp. stp. stp.
  intros w m1 C. apply (NearAny.lst6 lp H12 _ _ _ _ Lbl) in C as (-> & ->). evs. stp. stp. intros bgl Sg. evs. pose proof (Lgl bgl Sg) as Lg. ldk. evs. stp.
  intros v E. apply (NearAny.add_head lp H12) in E; [ | reflexivity ]. subst v. evs.
  stp. eapply (wp_setl G empty_env _ _ Mint32 la (Ptrofs.repr (624 + 96))).
  { intros le A. apply (NearAny.lv_next lp H12) with (pool := pool) (la := la); [ exact Npl | apply A; cbn [fnd]; clo; reflexivity | lia | lia ]. }
  { exact I. } { reflexivity. }
  intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by num. rewrite Ln in Lv. injection Lv as <-. evs. stp. stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists c, Z.of_nat (length (filter P R6)) <= c <= 300 /\ lsub [(OH._count, Vint (Int.repr c))] L).
  - unfold Swhile. apply (wp_loop G empty_env CI).
    + split; [ reflexivity | ]. exists HD, nx, WFUEL, R6, 0, []. split; [ exact Rg | split; [ reflexivity | split; [ cbn [length]; lia | split; [ cbn [filter length]; lia | unfold cenv; known ] ] ] ].
    + clear nx Ln Rg. intros L mm (-> & prev & cur & n & l & c & pre & Rf & Er & Bc & Ip & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold cenv.
      assert (Lp : (length pre + length l < 300)%nat) by (rewrite Er, app_length in Len; exact Len).
      destruct (NearAny.ring_step _ _ _ Npl _ _ _ _ Rf) as [(-> & ->) | (k & l' & nx & n' & -> & Rk & -> & Ln & Rf')].
      * stp. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vfalse. evs. stp.
        split; [ reflexivity | split; [ reflexivity | ] ]. exists c. rewrite app_nil_r in Er. subst R6. split; [ lia | known ].
      * pose proof Rk as Rk'. unfold NSLOT, OSZ in Rk', Ln. cbn [length] in Lp.
        stp. unfold slot_v at 1. stp. cp. rewrite (proj2 (Pos.eqb_neq _ _) (not_eq_sym Npl)). cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp.
        apply wp_mid with (R := fun o L1 mm => o = Out_normal /\ mm = m /\ exists c', c <= c' <= c + 1 /\ (P k = true -> c' = c + 1) /\ lsub (cenv (slot_v pool k) c') L1).
        { stp. eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 524))).
          { intros le A. replace (Ptrofs.repr (k * OSZ + 524)) with (padd (Ptrofs.repr (k * OSZ)) 524) by (unfold padd; rewrite Ptrofs.unsigned_repr by (unfold OSZ; num); reflexivity).
            eapply lv_fld; [ apply StarNat.lv_dc; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | exact StarNat.fo_bhv | exact Hoh ]. }
          { exact I. } { reflexivity. }
          intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). evs. destruct (P k) eqn:Pk.
          - rewrite (B2 k ltac:(rewrite Er; apply in_or_app; right; left; reflexivity) Pk) in Lv. injection Lv as <-. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp. try (cmpv; evs). rewrite add_repr.
            split; [ reflexivity | split; [ reflexivity | ] ]. exists (c + 1). split; [ lia | split; [ auto | unfold cenv, slot_v; known ] ].
          - apply wp_if_any; evs.
            + stp. try (cmpv; evs). rewrite add_repr. split; [ reflexivity | split; [ reflexivity | ] ]. exists (c + 1). split; [ lia | split; [ auto | unfold cenv, slot_v; known ] ].
            + stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists c. split; [ lia | split; [ intros X; discriminate X | unfold cenv, slot_v; known ] ]. }
        intros o L1 mm (-> & -> & c' & Bc' & Ek & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L. unfold cenv, slot_v.
        eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 96))).
        { intros le A. apply (NearAny.lv_next lp H12) with (pool := pool) (la := la); [ exact Npl | apply A; cbn [fnd]; clo; reflexivity | unfold OSZ; lia | unfold OSZ; lia ]. }
        { exact I. } { reflexivity. }
        intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). change (k * OSZ) with (k * 608) in Lv. rewrite Ln in Lv. injection Lv as <-. evs.
        stp. split; [ reflexivity | ]. exists (slot_v pool k), nx, n', l', c', (pre ++ [k]).
        split; [ exact Rf' | split; [ rewrite <- app_assoc; exact Er | split; [ rewrite app_length; cbn [length]; lia | split; [ | unfold cenv; known ] ] ] ].
        rewrite filter_app, app_length. cbn [filter]. destruct (P k); cbn [length]; [ rewrite (Ek eq_refl) | ]; lia.
  - intros o L mm (-> & -> & c & Bc & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. stp. unfold Post. evs.
    split; [ reflexivity | ]. exists c. split; [ reflexivity | exact Bc ].
Qed.
End CNT.
Theorem init_run : forall (P : mem -> Prop) gB pool z la bl (PP : mem -> Z -> bool) m t m' vr, Genv.find_symbol G OB._gCurrentObject = Some gB -> Genv.find_symbol G OB._bhvRedCoin = Some bl -> 0 <= z -> z + 608 <= 4294967295 ->
  pool <> la -> P m -> (forall bk w mA, Genv.find_symbol G OB._bhvRedCoinStarMarker = Some bk -> calls G OB._spawn_object [Vptr pool (Ptrofs.repr z); Vint (Int.repr 121); Vptr bk Ptrofs.zero] m w mA -> P mA) ->
  (forall mA, P mA -> Mem.load Mint32 mA gB 0 = Some (Vptr pool (Ptrofs.repr z))
     /\ (forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 mA b 0 = Some (Vptr la Ptrofs.zero))
     /\ Mem.load Mint32 mA bl 0 = Some (Vint (Int.repr 393216)) /\ (exists R6, ring_i mA pool la 6 = Some R6 /\ 1 <= Z.of_nat (length (filter (PP mA) R6))
          /\ forall k, In k R6 -> PP mA k = true -> Mem.load Mint32 mA pool (k * OSZ + 524) = Some (Vptr bl Ptrofs.zero))) ->
  eval_funcall function_entry2 G m (Internal OB.f_bhv_hidden_red_coin_star_init) [] t m' vr ->
  exists mA c R6, P mA /\ ring_i mA pool la 6 = Some R6 /\ 1 <= Z.of_nat (length (filter (PP mA) R6)) <= c /\ c <= 300 /\ Mem.store Mint32 mA pool (z + 244) (Vint (Int.repr (8 - c))) = Some m'.
Proof.
  intros P gB pool z la bl PP m t m' vr Sg Sb Z0 Z1 Npl Pm Sp Pf H. destruct (Pf m Pm) as (Lg & _).
  fstart OB.f_bhv_hidden_red_coin_star_init.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ P mm).
  { stp. sany. apply wp_if_any; evs; [ | stp; split; [ reflexivity | exact Pm ] ].
    repeat first [ stp | gl; evs | ldk; evs ]. intros bk Sk. evs. intros a Ea. cbn in Ea. injection Ea as <-. evs. intros w m1 C. split; [ reflexivity | exact (Sp bk w m1 Sk C) ]. }
  intros o L mA (-> & PA). destruct (Pf mA PA) as (LgA & Lo & Lw & (R6 & Rg & I2 & B2)). apply (wp_weak _ _ _ _ _ _ _ (lsub_nil L)). clear Lg.
  stp. stp. stp. gl. evs. try (intros a Ea; cbn in Ea; injection Ea as <-; evs). intros w m1 (bf & fd & t1 & S1 & F1 & Ev). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) StarNat.dm_cnt _ _ S1 F1) in Ev.
  destruct (cnt_run pool la bl mA R6 (PP mA) Npl Lo Lw Rg B2 t1 m1 w Ev) as (-> & c & -> & Bc). evs. stp. try (intros v Ev1; cbn in Ev1; injection Ev1 as <-). rewrite sext_small by lia. evs. stp. stp. try cmpv.
  replace (Int.eq (Int.repr c) (Int.repr 0)) with false by (symmetry; apply Int.eq_false; intros X; apply (f_equal Int.unsigned) in X; rewrite !Int.unsigned_repr in X by num; lia).
  try unfold Val.of_bool, Vfalse. evs. repeat first [ stp | gl; evs | ldk; evs ]. split; [ reflexivity | ]. evs. try (intros v Ev2; cbn in Ev2; injection Ev2 as <-; evs).
  intros m2 S. ofs S. rewrite ?sub_repr in S. unfold Post. evs. exists mA, c, R6. split; [ exact PA | split; [ exact Rg | split; [ lia | split; [ lia | ] ] ] ].
  replace (z + 244) with (z + 136 + 4 * 27) by lia. first [ exact S | match type of S with Mem.store _ _ _ ?q _ = _ => replace q with (z + 136 + 4 * 27) in S by lia; exact S end ].
Qed.
End RUN.
