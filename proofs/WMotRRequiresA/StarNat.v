(* ======================================================================= *)
(* StarNat.v -- the two natives of the hidden red-coin star.                 *)
(*   cnt_real    count_objects_with_behavior of a list-6 script: writes      *)
(*               nothing; >= 1 when a slot of the ring has that behavior     *)
(*   init_run    the init: maybe the marker's spawn, then one store: the     *)
(*               counter gets 8 - count, count >= 1 (coin #2 is on ring 6),  *)
(*               so the star's own spawn (count 0) is not reached            *)
(*   loop_run    the loop with action 0 and a counter other than 8: one      *)
(*               store, gRedCoinsCollected                                   *)
(*   star_init_w the init in SpawnWalk's terms: the action cell and coin     *)
(*               #2's behavior are kept through the spawn                    *)
(* ======================================================================= *)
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

Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Let Hoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := cenv_of lp _ (linked12_LO_object_helpers lp H12).
Lemma dm_cnt : (prog_defmap OH.prog) ! OB._count_objects_with_behavior = Some (Gfun (Internal OH.f_count_objects_with_behavior)).
Proof. vm_compute. reflexivity. Qed.
Lemma fo_bhv : fo1 (prog_comp_env OH.prog) OH._Object OH._behavior 524 = true. Proof. vm_compute. reflexivity. Qed.
Lemma lv_dc : forall ge e le m t s1 a1 s2 a2 ty' b o, le ! t = Some (Vptr b o) -> LV ge e le m (Ederef (Ecast (Etempvar t (Tpointer s1 a1)) (Tpointer s2 a2)) ty') b o.
Proof.
  intros ge e le m t s1 a1 s2 a2 ty' b o L b' o' bf' H. inv H.
  match goal with K : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Q end ] end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply RenderAnim.ev_temp in K; rewrite L in K; injection K as <- end.
  match goal with K : sem_cast _ _ _ _ = Some _ |- _ => cbn in K; injection K as <- <- end. repeat split; reflexivity.
Qed.

Section CNT.
Variables (pool la bl : block) (m : mem) (R6 : list Z) (k2 : Z).
Hypothesis Npl : pool <> la.
Hypothesis Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero).
Hypothesis Lbl : Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 393216)).
Hypothesis R6_ring : ring_i m pool la 6 = Some R6.
Hypothesis I2 : In k2 R6.
Hypothesis B2 : Mem.load Mint32 m pool (k2 * OSZ + 524) = Some (Vptr bl Ptrofs.zero).
Notation HD := (Vptr la (Ptrofs.repr 624)).
Lemma ring_len : forall n prev cur l, ring_from m pool la 624 prev cur n = Some l -> (length l < n)%nat.
Proof.
  induction n as [| n IH]; intros prev cur l H; [ discriminate H | ]. cbn [ring_from] in H. destruct cur as [| | | | | b o]; try discriminate H.
  destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) 624).
  - destruct (veqb _ _); [ | discriminate H ]. injection H as <-. cbn [length]. lia.
  - destruct (eq_block b pool); [ | discriminate H ]. destruct (slot_of (Ptrofs.unsigned o)); [ | discriminate H ].
    destruct (ld32 m pool (Ptrofs.unsigned o + O_PREV)) as [p|]; [ | discriminate H ]. destruct (ld32 m pool (Ptrofs.unsigned o + O_NEXT)) as [nx|]; [ | discriminate H ].
    destruct (veqb p prev); [ | discriminate H ]. destruct (ring_from m pool la 624 (Vptr b o) nx n) as [l'|] eqn:E; [ | discriminate H ]. injection H as <-.
    cbn [length]. pose proof (IH _ _ _ E). lia.
Qed.
Definition cenv (cur : val) (c : Z) : lenv := [(OH._obj, cur); (OH._listHead, HD); (OH._behaviorAddr, Vptr bl Ptrofs.zero); (OH._count, Vint (Int.repr c))].
Definition CI (L : lenv) (mm : mem) : Prop :=
  mm = m /\ exists prev cur n l c pre, ring_from m pool la 624 prev cur n = Some l /\ R6 = pre ++ l /\ 0 <= c <= Z.of_nat (length pre) /\ (In k2 pre -> 1 <= c) /\ lsub (cenv cur c) L.
Theorem cnt_run : forall t m' vr, eval_funcall function_entry2 G m (Internal OH.f_count_objects_with_behavior) [Vptr bl Ptrofs.zero] t m' vr ->
  m' = m /\ exists c, vr = Vint (Int.repr c) /\ 1 <= c <= 300.
Proof.
  intros t m' vr H. pose proof R6_ring as Rg. unfold ring_i, ld32 in Rg. rewrite CM.load_eq in Rg. change (Z.of_nat 6 * NODESZ) with 624 in Rg.
  destruct (Mem.load Mint32 m la (624 + O_NEXT)) as [nx|] eqn:Ln; [ | discriminate Rg ]. change (624 + O_NEXT) with (624 + 96) in Ln.
  assert (Len : (length R6 < 300)%nat) by exact (ring_len _ _ _ _ Rg).
  fstart OH.f_count_objects_with_behavior.
  stp. stp. stp. intros w m1 C. apply (NearAny.seg6 lp H12) in C as (-> & ->). evs. stp. apply NearAny.cst_pp || idtac. evs. stp. stp. stp.
  intros w m1 C. apply (NearAny.lst6 lp H12 _ _ _ _ Lbl) in C as (-> & ->). evs. stp. stp. intros bgl Sg. evs. pose proof (Lgl bgl Sg) as Lg. ldk. evs. stp.
  intros v E. apply (NearAny.add_head lp H12) in E; [ | reflexivity ]. subst v. evs.
  stp. eapply (wp_setl G empty_env _ _ Mint32 la (Ptrofs.repr (624 + 96))).
  { intros le A. apply (NearAny.lv_next lp H12) with (pool := pool) (la := la); [ exact Npl | apply A; cbn [fnd]; clo; reflexivity | lia | lia ]. }
  { exact I. } { reflexivity. }
  intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by num. rewrite Ln in Lv. injection Lv as <-. evs. stp. stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists c, 1 <= c <= 300 /\ lsub [(OH._count, Vint (Int.repr c))] L).
  - unfold Swhile. apply (wp_loop G empty_env CI).
    + split; [ reflexivity | ]. exists HD, nx, WFUEL, R6, 0, []. split; [ exact Rg | split; [ reflexivity | split; [ cbn [length]; lia | split; [ intros [] | unfold cenv; known ] ] ] ].
    + clear nx Ln Rg. intros L mm (-> & prev & cur & n & l & c & pre & Rf & Er & Bc & Ip & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold cenv.
      assert (Lp : (length pre + length l < 300)%nat) by (rewrite Er, app_length in Len; exact Len).
      destruct (NearAny.ring_step _ _ _ Npl _ _ _ _ Rf) as [(-> & ->) | (k & l' & nx & n' & -> & Rk & -> & Ln & Rf')].
      * stp. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vfalse. evs. stp.
        split; [ reflexivity | split; [ reflexivity | ] ]. exists c. rewrite app_nil_r in Er. subst R6. split; [ pose proof (Ip I2); lia | known ].
      * pose proof Rk as Rk'. unfold NSLOT, OSZ in Rk', Ln. cbn [length] in Lp.
        stp. unfold slot_v at 1. stp. cp. rewrite (proj2 (Pos.eqb_neq _ _) (not_eq_sym Npl)). cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp.
        apply wp_mid with (R := fun o L1 mm => o = Out_normal /\ mm = m /\ exists c', c <= c' <= c + 1 /\ (k = k2 -> c' = c + 1) /\ lsub (cenv (slot_v pool k) c') L1).
        { stp. eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 524))).
          { intros le A. replace (Ptrofs.repr (k * OSZ + 524)) with (padd (Ptrofs.repr (k * OSZ)) 524) by (unfold padd; rewrite Ptrofs.unsigned_repr by (unfold OSZ; num); reflexivity).
            eapply lv_fld; [ apply lv_dc; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | exact fo_bhv | exact Hoh ]. }
          { exact I. } { reflexivity. }
          intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). evs. destruct (Z.eq_dec k k2) as [-> | Nk].
          - rewrite B2 in Lv. injection Lv as <-. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp. try (cmpv; evs). rewrite add_repr.
            split; [ reflexivity | split; [ reflexivity | ] ]. exists (c + 1). split; [ lia | split; [ auto | unfold cenv, slot_v; known ] ].
          - apply wp_if_any; evs.
            + stp. try (cmpv; evs). rewrite add_repr. split; [ reflexivity | split; [ reflexivity | ] ]. exists (c + 1). split; [ lia | split; [ auto | unfold cenv, slot_v; known ] ].
            + stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists c. split; [ lia | split; [ intros X; destruct (Nk X) | unfold cenv, slot_v; known ] ]. }
        intros o L1 mm (-> & -> & c' & Bc' & Ek & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L. unfold cenv, slot_v.
        eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 96))).
        { intros le A. apply (NearAny.lv_next lp H12) with (pool := pool) (la := la); [ exact Npl | apply A; cbn [fnd]; clo; reflexivity | unfold OSZ; lia | unfold OSZ; lia ]. }
        { exact I. } { reflexivity. }
        intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). change (k * OSZ) with (k * 608) in Lv. rewrite Ln in Lv. injection Lv as <-. evs.
        stp. split; [ reflexivity | ]. exists (slot_v pool k), nx, n', l', c', (pre ++ [k]).
        split; [ exact Rf' | split; [ rewrite <- app_assoc; exact Er | split; [ rewrite app_length; cbn [length]; lia | split; [ | unfold cenv; known ] ] ] ].
        intros Ik. apply in_app_or in Ik as [Ik | [-> | []]]; [ pose proof (Ip Ik); lia | rewrite (Ek eq_refl); lia ].
  - intros o L mm (-> & -> & c & Bc & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. stp. unfold Post. evs.
    split; [ reflexivity | ]. exists c. split; [ reflexivity | exact Bc ].
Qed.
End CNT.
Lemma dm_ini : (prog_defmap OB.prog) ! OB._bhv_hidden_red_coin_star_init = Some (Gfun (Internal OB.f_bhv_hidden_red_coin_star_init)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_lop : (prog_defmap OB.prog) ! OB._bhv_hidden_red_coin_star_loop = Some (Gfun (Internal OB.f_bhv_hidden_red_coin_star_loop)).
Proof. vm_compute. reflexivity. Qed.
Theorem loop_run : forall gB grc pool z c m t m' vr, Genv.find_symbol G OB._gCurrentObject = Some gB -> Genv.find_symbol G OB._gRedCoinsCollected = Some grc ->
  gB <> grc -> pool <> grc -> 0 <= z -> z + 608 <= 4294967295 -> Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr z)) ->
  Mem.load Mint32 m pool (z + 332) = Some (Vint (Int.repr 0)) -> Mem.load Mint32 m pool (z + 244) = Some (Vint c) -> Int.signed c < 8 ->
  eval_funcall function_entry2 G m (Internal OB.f_bhv_hidden_red_coin_star_loop) [] t m' vr -> exists v, Mem.store Mint8signed m grc 0 v = Some m'.
Proof.
  intros gB grc pool z c m t m' vr Sg Sr Ng Np Z0 Z1 Lg La Lc C8 H.
  assert (E8 : Int.eq c (Int.repr 8) = false) by (apply Int.eq_false; intros ->; change (Int.signed (Int.repr 8)) with 8 in C8; lia).
  fstart OB.f_bhv_hidden_red_coin_star_loop.
  repeat first [ stp | gl; evs | ldk; evs ]. split; [ reflexivity | ]. evs. intros m1 S. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S.
  carry S. repeat first [ stp | gl; evs | ldk; evs ].
  apply wp_switch; [ assumption | ]; evs. repeat first [ stp | gl; evs | ldk; evs ]. intros n En. cbn in En. injection En as <-. change (Int.unsigned (Int.repr 0)) with 0.
  unfold select_switch. cbn [select_switch_case]. rewrite zeq_true. cbn [seq_of_labeled_statement].
  repeat first [ stp | gl; evs | ldk; evs ]. try cmpv. rewrite E8. try unfold Val.of_bool, Vfalse. evs. repeat stp. cbn [outcome_switch]. unfold Post. evs. eexists. exact S.
Qed.
(* the init, over what the spawn keeps (P) *)
Theorem init_run : forall (P : mem -> Prop) gB pool z la bl k2 m t m' vr, Genv.find_symbol G OB._gCurrentObject = Some gB -> Genv.find_symbol G OB._bhvRedCoin = Some bl -> 0 <= z -> z + 608 <= 4294967295 ->
  pool <> la -> P m -> (forall bk w mA, Genv.find_symbol G OB._bhvRedCoinStarMarker = Some bk -> calls G OB._spawn_object [Vptr pool (Ptrofs.repr z); Vint (Int.repr 121); Vptr bk Ptrofs.zero] m w mA -> P mA) ->
  (forall mA, P mA -> Mem.load Mint32 mA gB 0 = Some (Vptr pool (Ptrofs.repr z))
     /\ (forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 mA b 0 = Some (Vptr la Ptrofs.zero))
     /\ Mem.load Mint32 mA bl 0 = Some (Vint (Int.repr 393216)) /\ (exists R6, ring_i mA pool la 6 = Some R6 /\ In k2 R6)
     /\ Mem.load Mint32 mA pool (k2 * OSZ + 524) = Some (Vptr bl Ptrofs.zero)) ->
  eval_funcall function_entry2 G m (Internal OB.f_bhv_hidden_red_coin_star_init) [] t m' vr ->
  exists mA c, P mA /\ 1 <= c <= 300 /\ Mem.store Mint32 mA pool (z + 244) (Vint (Int.repr (8 - c))) = Some m'.
Proof.
  intros P gB pool z la bl k2 m t m' vr Sg Sb Z0 Z1 Npl Pm Sp Pf H. destruct (Pf m Pm) as (Lg & _).
  fstart OB.f_bhv_hidden_red_coin_star_init.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ P mm).
  { stp. sany. apply wp_if_any; evs; [ | stp; split; [ reflexivity | exact Pm ] ].
    repeat first [ stp | gl; evs | ldk; evs ]. intros bk Sk. evs. intros a Ea. cbn in Ea. injection Ea as <-. evs. intros w m1 C. split; [ reflexivity | exact (Sp bk w m1 Sk C) ]. }
  intros o L mA (-> & PA). destruct (Pf mA PA) as (LgA & Lo & Lw & (R6 & Rg & I2) & B2). apply (wp_weak _ _ _ _ _ _ _ (lsub_nil L)). clear Lg.
  stp. stp. stp. gl. evs. try (intros a Ea; cbn in Ea; injection Ea as <-; evs). intros w m1 (bf & fd & t1 & S1 & F1 & Ev). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_cnt _ _ S1 F1) in Ev.
  destruct (cnt_run pool la bl mA R6 k2 Npl Lo Lw Rg I2 B2 t1 m1 w Ev) as (-> & c & -> & Bc). evs. stp. try (intros v Ev1; cbn in Ev1; injection Ev1 as <-). rewrite sext_small by lia. evs. stp. stp. try cmpv.
  replace (Int.eq (Int.repr c) (Int.repr 0)) with false by (symmetry; apply Int.eq_false; intros X; apply (f_equal Int.unsigned) in X; rewrite !Int.unsigned_repr in X by num; lia).
  try unfold Val.of_bool, Vfalse. evs. repeat first [ stp | gl; evs | ldk; evs ]. split; [ reflexivity | ]. evs. try (intros v Ev2; cbn in Ev2; injection Ev2 as <-; evs).
  intros m2 S. ofs S. rewrite ?sub_repr in S. unfold Post. evs. exists mA, c. split; [ exact PA | split; [ exact Bc | ] ].
  replace (z + 244) with (z + 136 + 4 * 27) by lia. first [ exact S | match type of S with Mem.store _ _ _ ?q _ = _ => replace q with (z + 136 + 4 * 27) in S by lia; exact S end ].
Qed.
End RUN.

(* ---- the init in the walk's terms ---- *)
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require Import LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require ListRel.
Local Open Scope Z_scope.
Definition STAR : ident := OW.HSTARS.
Definition INI : ident := OB._bhv_hidden_red_coin_star_init.
Definition LOP : ident := OB._bhv_hidden_red_coin_star_loop.
(* the action and the counter *)
Definition Wa : list (Z * Z) := [(332, 336); (244, 248)].
Lemma Wa_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) Wa = true.
Proof. reflexivity. Qed.
Fixpoint shr (n : nat) (T : list (ident * nat * list ak)) : list (ident * nat * list ak) :=
  match n with O => T | S n' => shr n' (filter (w_ent_ok Wa (tof T)) T) end.
Definition stab : list (ident * nat * list ak) := Eval vm_compute in shr 4 ltab.
Lemma stab_ok : forallb (w_ent_ok Wa (tof stab)) stab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma stab_sp : a_find OB._spawn_object (tof stab) = Some [any; any; AB].
Proof. vm_compute. reflexivity. Qed.
Lemma mk_b : ObjSelf.mem_i OB._bhvRedCoinStarMarker bset = true.
Proof. vm_compute. reflexivity. Qed.
Lemma red_n : In OB._bhvRedCoin nset.
Proof. unfold nset. cbn [In]. auto. Qed.

Section INIT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables R9 R4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Variable k2 : Z.
  Hypothesis N2 : k2 <> k0.
  Hypothesis Rk2 : 0 <= k2 < OW.NSLOT.
  Definition Q1 (j : Z) : Prop := Q j \/ j = k2.
  Notation oo := (k0 * OW.OSZ).
  Notation WI q := (WInv lp pool gB la fl gol k0 nb0 q R9 R4).
  Lemma q1_0 : ~ Q1 k0. Proof. intros [X | X]; [ exact (HQ X) | exact (N2 (eq_sym X)) ]. Qed.
  Lemma wi_up : forall m rs1, OW.rings m pool la = Some rs1 -> In k2 (nth 6 rs1 []) -> WI Q m -> WI Q1 m.
  Proof.
    intros m rs1 R I [A B C D E F Co]. constructor; try assumption.
    2:{ exact (ListRel.r6_mono _ _ _ _ _ (fun j X => or_introl X) Co). }
    intros rs R'. rewrite R in R'. injection R' as <-. destruct (B rs1 R) as (B1 & B2 & B3).
    split; [ exact B1 | split; [ exact B2 | ] ]. intros j [X | ->]; [ exact (B3 j X) | split; [ exact Rk2 | exists 6%nat; split; [ lia | exact I ] ] ].
  Qed.
  Lemma wi_dn : forall m, ListRel.R6 G (ListRel.oth k0) Q m -> WI Q1 m -> WI Q m.
  Proof.
    intros m Co [A B C D E F _]. constructor; try assumption. intros rs R'. destruct (B rs R') as (B1 & B2 & B3).
    split; [ exact B1 | split; [ exact B2 | ] ]. intros j X. exact (B3 j (or_introl X)).
  Qed.
  Lemma wr_dn : forall m m', WRel lp pool k0 nb0 Q1 Wa m m' -> WRel lp pool k0 nb0 Q [] m m'.
  Proof.
    intros m m' (A & B & C). split; [ exact A | split; [ | exact C ] ]. refine (Mem.unchanged_on_implies _ _ _ _ B _).
    intros b z (Eb & [(j & d & X & Y) | (r & [] & _)]) _. split; [ exact Eb | left; exists j, d; split; [ left; exact X | exact Y ] ].
  Qed.
  Theorem star_init_w : forall m t m' vr bl rs1, WI Q m -> OW.rings m pool la = Some rs1 -> In k2 (nth 6 rs1 []) ->
    Genv.find_symbol G OB._bhvRedCoin = Some bl -> Mem.load Mint32 m pool (k2 * OW.OSZ + 524) = Some (Vptr bl Ptrofs.zero) ->
    eval_funcall function_entry2 G m (Internal OB.f_bhv_hidden_red_coin_star_init) [] t m' vr ->
    exists mA c, WI Q mA /\ WRel lp pool k0 nb0 Q [] m mA /\ (forall d v, d = 332 \/ d = 244 -> Mem.load Mint32 m pool (oo + d) = Some v -> Mem.load Mint32 mA pool (oo + d) = Some v)
      /\ Mem.load Mint32 mA pool (k2 * OW.OSZ + 524) = Some (Vptr bl Ptrofs.zero) /\ 1 <= c <= 300 /\ Mem.store Mint32 mA pool (oo + 244) (Vint (Int.repr (8 - c))) = Some m'.
  Proof.
    intros m t m' vr bl rs1 H R I2 Sb B2 Ev. pose proof (w_nb _ _ _ _ _ _ _ _ _ _ _ m H) as N. pose proof (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (Ple_trans _ _ _ Hnb0 N)) as Vp.
    pose proof (wi_up m rs1 R I2 H) as H1.
    set (P := fun mm => WI Q1 mm /\ WRel lp pool k0 nb0 Q1 Wa m mm).
    assert (Kc : forall mm, P mm -> Mem.load Mint32 mm pool (k2 * OW.OSZ + 524) = Some (Vptr bl Ptrofs.zero)).
    { intros mm (_ & _ & B & _). rewrite <- B2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ B Vp). cbn [size_chunk]. intros i Hi. split; [ reflexivity | left ].
      exists k2, (i - k2 * OW.OSZ). split; [ right; reflexivity | split; [ exact Rk2 | split; [ unfold Dq; lia | lia ] ] ]. }
    destruct (init_run lp H12 P gB pool oo la bl k2 m t m' vr HgB Sb ltac:(change OW.OSZ with 608; lia) ltac:(change OW.OSZ with 608; change OW.NSLOT with 240 in Hk0; lia) (ne_g lp _ _ _ _ Hp Hl eq_refl)
      (conj H1 (wrel_refl lp pool k0 nb0 Q1 Wa m))) as (mA & c & PA & Bc & S).
    - intros bk w mA Sk (b & fd & t1 & S1 & F1 & E1).
      destruct (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q1 R9 R4 q1_0 Wa Wa_ok stab stab_ok _ _ stab_sp b fd S1 F1 m _ t1 mA w E1) as (A & B & _); [ | exact H1 | exact (conj A B) ].
      constructor; [ exact I | constructor; [ exact I | constructor; [ | constructor ] ] ]. exact (ex_intro _ _ (ex_intro _ bk (conj (ObjSelf.mem_i_true _ _ mk_b) (conj Sk eq_refl)))).
    - intros mm PM. pose proof (Kc mm PM) as K2. destruct PM as (Hm & _ & _ & _ & RM & _). pose proof (j_l _ _ _ _ _ _ _ _ _ _ _ mm Hm) as HL.
      split; [ exact (i_co _ _ _ _ _ _ _ _ _ HL) | split; [ | split; [ exact (j_n _ _ _ _ _ _ _ _ _ _ _ mm Hm _ bl red_n Sb) | split; [ | exact K2 ] ] ] ].
      + intros b S1. change (Genv.find_symbol G OLP._gObjectLists = Some b) in S1. rewrite Hgl in S1. injection S1 as <-. exact (i_go _ _ _ _ _ _ _ _ _ HL).
      + destruct (RM pool la rs1 Hp Hl R) as (rs2 & R2 & K). exists (nth 6 rs2 []). split; [ exact (ObjLoop.rings_nth _ _ _ _ R2 6%nat ltac:(unfold OW.NLIST; lia)) | exact (K 6%nat k2 ltac:(lia) I2) ].
    - exact Ev.
    - exists mA, c. pose proof (Kc mA PA) as K2. destruct PA as (HA & WA). split; [ exact (wi_dn mA (ListRel.lsr_r6 _ _ _ _ _ (proj2 (proj2 WA)) (j_c _ _ _ _ _ _ _ _ _ _ _ m H)) HA) | split; [ exact (wr_dn m mA WA) | split; [ | split; [ exact K2 | split; [ exact Bc | exact S ] ] ] ] ].
      intros d v Hd L. destruct WA as (_ & B & _). refine (Mem.load_unchanged_on _ _ _ _ _ _ _ B _ L). cbn [size_chunk]. intros i Hi. split; [ reflexivity | right ].
      destruct Hd as [-> | ->]; [ exists (332, 336) | exists (244, 248) ]; (split; [ cbn [Wa In]; tauto | cbn [fst snd]; lia ]).
  Qed.
End INIT.
