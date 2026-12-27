From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase RenderKeep FfWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold HoldFrame HoldSame.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Set Default Timeout 60.

(* ---- 1. the relation, on views ---- *)
Definition cmk (v : view) (t cut ctm shot obj rec : Z) : view :=
  {| v_unl := v_unl v; v_act := v_act v; v_st := v_st v; v_sx := v_sx v; v_sz := v_sz v; v_ox := v_ox v; v_oz := v_oz v;
     v_time := t; v_cut := cut; v_ctm := ctm; v_shot := shot; v_obj := obj; v_rec := rec;
     v_lids := v_lids v; v_buds := v_buds v |}.
Record CAM (v w : view) : Prop := {
  c_mk : w = cmk v (v_time w) (v_cut w) (v_ctm w) (v_shot w) (v_obj w) (v_rec w);
  c_new : v_cut w <> v_cut v -> v_ctm w = 0 /\ v_shot w = 0;
  c_idle : v_cut v = 0 -> v_cut w = 0 -> v_ctm w = v_ctm v /\ v_shot w = v_shot v;
  c_prep : v_cut v = PREP -> v_shot v = 0 -> 0 <= v_ctm v < 169 ->
    v_cut w = PREP /\ v_shot w = 0 /\ v_ctm w = v_ctm v + 1;
  c_rec : v_rec w = PREP -> v_rec v = PREP \/ v_cut v = PREP;
  c_src : (isin (v_cut w) STOPC = true -> isin (v_cut v) STOPC = true \/ isin (v_obj v) STOPC = true)
    /\ (isin (v_obj w) STOPC = true -> isin (v_obj v) STOPC = true);
  c_pos : 0 <= v_cut w;
  c_req : Z.testbit (v_time w) T_REQ = true ->
    isin (v_cut w) STOPC = true \/ Z.testbit (v_time v) T_REQ = true /\ isin (v_cut v) STOPC = false;
  c_act : Z.testbit (v_time w) T_ACT = Z.testbit (v_time v) T_ACT }.

(* what the objects phase leaves, and HH's last stage does not say: no lid is
   still at its start, and the lid's clock is one ahead of the shot's *)
Definition lead (v : view) : bool :=
  negb (v_unl v && (v_cut v =? PREP)) || forallb (fun l => match lclk l with Some c => v_ctm v + 1 <=? c | None => true end) (v_lids v).
Definition ready (v : view) : bool := nod0 v && lead v.

Section PURE.
Variables v w : view.
Hypothesis C : CAM v w.
Hypothesis Hv : holdv v = true.
Hypothesis Al : alive v = true.
Hypothesis Rd : ready v = true.

Lemma c_v : forall P : view -> Prop, P (cmk v (v_time w) (v_cut w) (v_ctm w) (v_shot w) (v_obj w) (v_rec w)) -> P w.
Proof. intros P H. rewrite (c_mk _ _ C). exact H. Qed.
Lemma c_eq : v_unl w = v_unl v /\ v_act w = v_act v /\ v_st w = v_st v /\ v_sx w = v_sx v /\ v_sz w = v_sz v /\ v_ox w = v_ox v
  /\ v_oz w = v_oz v /\ v_lids w = v_lids v /\ v_buds w = v_buds v.
Proof. rewrite (c_mk _ _ C). cbn. repeat split; reflexivity. Qed.

(* an unlocked lid at the camera: Mario is held, and the shot is behind *)
Lemma c_lid : forall l, In l (v_lids v) -> v_unl v = true -> held v = true /\ exists c, lclk l = Some c /\ 0 <= c <= 142 /\ cam v c = true
  /\ (v_cut v = PREP -> v_ctm v + 1 <= c).
Proof.
  intros l I U. pose proof (holdv_lid v l Hv I) as K. unfold lid_ok in K. rewrite U in K.
  pose proof (proj1 (forallb_forall _ _) Al l I) as L. unfold gone in K. rewrite L in K.
  unfold ready, nod0, lead in Rd. rewrite U in Rd. cbn [negb orb andb] in Rd. apply andb_prop in Rd as [N Ld].
  pose proof (proj1 (forallb_forall _ _) N l I) as N0. cbv beta in N0. apply negb_true_iff in N0. rewrite N0 in K. cbn [negb orb andb] in K.
  unfold d2 in K. apply andb_prop in K as [H K]. split; [ exact H | ].
  destruct (lclk l) as [c|] eqn:Ec; [ | discriminate K ]. exists c. split; [ reflexivity | ].
  assert (Rc : 0 <= c <= 142) by (unfold lclk in Ec; rewrite L in Ec; exact (clk_le _ _ _ _ Ec)).
  split; [ exact Rc | split; [ exact K | ] ]. intros E. rewrite E, Z.eqb_refl in Ld. cbn [negb orb] in Ld.
  pose proof (proj1 (forallb_forall _ _) Ld l I) as M. cbv beta in M. rewrite Ec in M. apply Z.leb_le. exact M.
Qed.
Lemma c_held : held v = true -> held w = true.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold held. rewrite E2, E3, E4, E5, E6, E7, E9. intros H.
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with K : negb _ = true |- _ => apply negb_true_iff in K end.
  destruct (c_src _ _ C) as (S1 & S2).
  assert (Cw : isin (v_cut w) STOPC = false) by (destruct (isin (v_cut w) STOPC); [ destruct (S1 eq_refl); congruence | reflexivity ]).
  assert (Ow : isin (v_obj w) STOPC = false) by (destruct (isin (v_obj w) STOPC); [ pose proof (S2 eq_refl); congruence | reflexivity ]).
  assert (Tw : bitoff (v_time w) T_REQ = true).
  { unfold bitoff in *. destruct (Z.testbit (v_time w) T_REQ) eqn:T; [ | reflexivity ]. destruct (c_req _ _ C T) as [X | (X & _)]; [ congruence | ].
    match goal with K : Z.testbit (v_time v) T_REQ = false |- _ => congruence | K : negb (Z.testbit (v_time v) T_REQ) = true |- _ => rewrite X in K; discriminate K end. }
  rewrite Cw, Ow, Tw, (proj2 (Z.leb_le _ _) (c_pos _ _ C)).
  repeat match goal with K : ?a = true |- context [ ?a ] => rewrite K end. reflexivity.
Qed.
Lemma c_cam : forall c, 0 <= c <= 142 -> cam v c = true -> (v_cut v = PREP -> v_ctm v + 1 <= c) -> cam w c = true.
Proof.
  intros c Rc K Ld. unfold cam in *. destruct (Z.eqb_spec (v_cut v) PREP) as [E | N].
  - apply andb_prop in K as [K K2]. apply andb_prop in K as [K0 K1]. apply Z.eqb_eq in K0. apply Z.leb_le in K1, K2. specialize (Ld E).
    destruct (c_prep _ _ C E K0 ltac:(lia)) as (-> & -> & ->). rewrite Z.eqb_refl.
    rewrite (proj2 (Z.leb_le 0 (v_ctm v + 1))) by lia. rewrite (proj2 (Z.leb_le (v_ctm v + 1) c)) by lia. reflexivity.
  - destruct (Z.eqb_spec (v_cut w) PREP) as [E' | N'].
    + destruct (c_new _ _ C ltac:(congruence)) as (-> & ->). rewrite (proj2 (Z.leb_le 0 c)) by lia. reflexivity.
    + apply negb_true_iff in K. apply Z.eqb_neq in K. apply negb_true_iff, Z.eqb_neq. intros R. destruct (c_rec _ _ C R); contradiction.
Qed.
Theorem cam_holdv : holdv w = true.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). pose proof Hv as H. unfold holdv in H |- *.
  repeat (apply andb_prop in H as [H ?]). rewrite E8, E9, E2.
  assert (Tk : talk w = talk v) by (unfold talk; rewrite E2, E3, E4, E5, E6, E7; reflexivity). rewrite Tk.
  repeat (apply andb_true_intro; split); try assumption.
  - destruct (Z.eqb_spec (v_cut w) 0) as [E | N]; [ | reflexivity ]. cbn [implb].
    assert (Q : v_ctm w = 0 /\ v_shot w = 0); [ | destruct Q as (-> & ->); reflexivity ].
    destruct (Z.eq_dec (v_cut v) 0) as [E0 | N0]; [ | apply (c_new _ _ C); congruence ].
    destruct (c_idle _ _ C E0 E) as (-> & ->). rewrite E0 in H. cbn [Z.eqb implb] in H. apply andb_prop in H as [A B].
    apply Z.eqb_eq in A, B. exact (conj A B).
  - destruct (Z.testbit (v_time w) T_REQ) eqn:T; [ | reflexivity ]. cbn [implb].
    destruct (c_req _ _ C T) as [X | (X & Y)]; [ rewrite X; apply orb_true_r | ].
    match goal with K : implb (Z.testbit (v_time v) T_REQ) _ = true |- _ => rewrite X, Y in K; cbn [implb] in K; rewrite orb_false_r in K; rewrite K end. reflexivity.
  - apply forallb_forall. intros l I. pose proof (holdv_lid v l Hv I) as K. unfold lid_ok in *. rewrite E1.
    destruct (v_unl v) eqn:U; [ | exact K ]. destruct (c_lid l I U) as (Hd & c & Ec & Rc & Kc & Ld).
    apply orb_true_iff. right. unfold d2. rewrite (c_held Hd), Ec. exact (c_cam c Rc Kc Ld).
Qed.
(* no lid is at its start before or after, so the gate is the buddy's place *)
Lemma c_nod : (v_unl v && existsb (fun l => d0 w l || gone l) (v_lids v) = false \/ entry v = false)
  /\ (v_unl v && existsb (fun l => d0 v l || gone l) (v_lids v) = false \/ entry v = false).
Proof.
  destruct (v_unl v) eqn:U; [ | split; left; reflexivity ]. destruct (v_lids v) as [| l r] eqn:L; [ split; left; reflexivity | ].
  destruct (c_lid l ltac:(rewrite L; left; reflexivity) U) as (H & _). assert (E : entry v = false).
  { unfold held in H. repeat (apply andb_prop in H as [H ?]). unfold entry. apply Z.eqb_eq in H. rewrite H. reflexivity. }
  split; right; exact E.
Qed.
Lemma cam_gate : gate w = gate v.
Proof.
  destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). unfold gate. rewrite E1, E6, E7, E8. f_equal.
  assert (Ee : entry w = entry v) by (unfold entry; rewrite E2, E6, E7; reflexivity). rewrite Ee.
  assert (Q : forall e b x, b && x = false \/ e = false -> e && b && x = false)
    by (intros e b x [K | ->]; [ rewrite <- andb_assoc, K; apply andb_false_r | reflexivity ]).
  destruct c_nod as (N1 & N2). rewrite (Q _ _ _ N1), (Q _ _ _ N2). reflexivity.
Qed.
Lemma cam_stage : weq w = weq v /\ alive w = alive v /\ tsoff w = tsoff v /\ nod0 w = true.
Proof.
  pose proof cam_gate as Ga. destruct c_eq as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  split; [ unfold weq; rewrite Ga, E4, E5, E6, E7; reflexivity | ]. split; [ unfold alive; rewrite E8; reflexivity | ].
  split; [ unfold tsoff, bitoff; rewrite E1, E8, (c_act _ _ C); reflexivity | ].
  unfold nod0. rewrite E1, E8. destruct (v_unl v) eqn:U; [ cbn [negb orb] | reflexivity ].
  apply forallb_forall. intros l I. destruct (c_lid l I U) as (H & _). apply negb_true_iff.
  unfold held in H. repeat (apply andb_prop in H as [H ?]). apply Z.eqb_eq in H.
  unfold d0, entry. rewrite E2, H. change (A_READ =? 6450) with false. cbn [andb]. rewrite andb_false_r. reflexivity.
Qed.
End PURE.
(* without the lead the step is FALSE: shot and lid both at 5 is a state H
   allows, and one camera frame later the shot is past the lid *)
Lemma no_lead : forall v w, CAM v w -> v_cut v = PREP -> v_shot v = 0 -> v_ctm v = 5 -> cam v 5 = true /\ cam w 5 = false.
Proof.
  intros v w C E S T. unfold cam. rewrite E, S, T. split; [ reflexivity | ]. destruct (c_prep v w C E S ltac:(lia)) as (-> & -> & ->). rewrite T. reflexivity.
Qed.
