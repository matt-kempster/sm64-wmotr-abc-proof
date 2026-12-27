(* ======================================================================= *)
(* AirStay.v -- perform_air_step(m, 0) in ACT_SPAWN_NO_SPIN_AIRBORNE keeps    *)
(* x and z, from the entry point with vel x, z = +-0 and no wall pushing.    *)
(*   qy_step   four quarter steps keep y finite (within 25 each)             *)
(*   as_run    the run: pos x, z are kept, y >= -8000 (so the water, at     *)
(*             -11000, is never reached); what else may change is FA         *)
(*             and with 1669 the floor under the entry point (LO0), y >= 1669  *)
(*             stays so                                                       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario math_util mario_step level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EntryFloor QStep GravStep.
Import ListNotations.
Module MU := math_util.
Module MS := mario_step.
Module SC := surface_collision.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation f0 := (Float32.of_bits (Int.repr 0)).
Definition f4 : float32 := Float32.of_bits (Int.repr 1082130432).
Definition fq4 : float32 := Float32.of_bits (Int.repr 1048576000).

(* ---- 1. y through the quarter steps ---- *)
(* 2026-12-27: from -7900, now from 2600 (SavePin.low_y at the entry): the walls of
   the entry's cell are off his way at 2500 or more only (HoldMore.at_gate) *)
Definition yk (k : Z) (y : float32) : Prop := btw (2600 - 25 * k) (8000 + 25 * k) y = true.
Definition vk (v : float32) : Prop := btw (-100) 100 v = true.
Lemma div4 : forall v, Float32.div v f4 = Float32.mul v fq4.
Proof.
  intros v. apply Float32.div_mul_inverse.
  assert (E : option_map (fun g => Int.unsigned (Float32.to_bits g)) (Float32.exact_inverse f4) = Some 1048576000) by (vm_compute; reflexivity).
  destruct (Float32.exact_inverse f4) as [g|]; [ | discriminate E ]. injection E as E. f_equal. apply bits_inj.
  rewrite <- (Int.repr_unsigned (Float32.to_bits g)), E. vm_compute. reflexivity.
Qed.
Lemma iin_btw : forall k lo hi i f, iin k i f -> F32 (fi lo) = true -> F32 (fi hi) = true ->
  Float32.cmp Cle (fi lo) (fst i) = true -> Float32.cmp Cle (snd i) (fi hi) = true -> btw lo hi f = true.
Proof.
  intros k lo hi i f ((Fa & _) & (Fb & _) & (Ff & _) & (A & B)) Fl Fh L H.
  apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle) in H; [ | assumption .. ].
  unfold btw. apply andb_true_intro. split; apply (cmp_R Cle); try assumption; lra.
Qed.
Lemma q_bk : bk 0 fq4.
Proof.
  destruct (btw_v 0 1 fq4 ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity)) as (F & R1 & R2). split; [ exact F | ].
  change (Raux.bpow Zaux.radix2 0) with 1%R. apply Rabs_le. lra.
Qed.
Lemma y_plus : forall lo hi l2 h2 y v, Z.abs lo <= 20000 -> Z.abs hi <= 20000 -> btw lo hi y = true -> vk v ->
  F32 (fi l2) = true -> F32 (fi h2) = true ->
  (let i := iadd (fi lo, fi hi) (imur (fi (-100), fi 100) fq4) in Float32.cmp Cle (fi l2) (fst i) && Float32.cmp Cle (snd i) (fi h2)) = true ->
  btw l2 h2 (Float32.add y (Float32.div v f4)) = true.
Proof.
  intros lo hi l2 h2 y v Al Ah Hy Hv F1 F2 C. rewrite div4. cbv zeta in C. apply andb_prop in C as (C1 & C2).
  eapply (iin_btw 16); [ | exact F1 | exact F2 | exact C1 | exact C2 ].
  apply (iin_add 15); [ unfold kr; lia | unfold kr; lia | exact (btw_iin _ _ _ Al Ah Hy) | ].
  apply (iin_mur 0 15); [ unfold kr; lia | | exact (btw_iin (-100) 100 v ltac:(lia) ltac:(lia) Hv) ].
  exact q_bk.
Qed.
Lemma qy_step : forall k y v, 0 <= k <= 3 -> yk k y -> vk v -> yk (k + 1) (Float32.add y (Float32.div v f4)).
Proof.
  intros k y v K Hy Hv. unfold yk in *.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia. destruct E as [-> | [-> | [-> | ->]]];
    (eapply y_plus; [ | | exact Hy | exact Hv | .. ]; [ lia | lia | vm_compute; reflexivity .. ]).
Qed.
Lemma yk_le : forall j k y, 0 <= j <= k -> k <= 4 -> yk j y -> yk k y.
Proof.
  intros j k y J K H. unfold yk in *. destruct (btw_v (2600 - 25 * j) (8000 + 25 * j) y ltac:(lia) ltac:(lia) H) as (F & A & B).
  destruct (fi_v (2600 - 25 * k) ltac:(lia)) as ((F1 & _) & V1). destruct (fi_v (8000 + 25 * k) ltac:(lia)) as ((F2 & _) & V2).
  unfold btw. apply andb_true_intro. split; apply (cmp_R Cle); try assumption; rewrite ?V1, ?V2.
  - eapply Rle_trans; [ | exact A ]. apply IZR_le. lia.
  - eapply Rle_trans; [ exact B | ]. apply IZR_le. lia.
Qed.
(* the wall tests' height is finite *)
Lemma yk_fin : forall k y c, 0 <= k <= 4 -> yk k y -> c = f150 \/ c = f30 -> F32 (Float32.add y c) = true.
Proof.
  intros k y c K H C. assert (I : iin 15 (ic c) c).
  { apply iin_c. assert (B : btw 0 200 c = true) by (destruct C as [-> | ->]; vm_compute; reflexivity).
    destruct (btw_v 0 200 c ltac:(lia) ltac:(lia) B) as (F & R1 & R2). split; [ exact F | ]. rewrite <- ev15. apply Rabs_le. lra. }
  destruct (iin_add 15 _ _ _ _ ltac:(unfold kr; lia) ltac:(unfold kr; lia) (btw_iin (2600 - 25 * k) (8000 + 25 * k) y ltac:(lia) ltac:(lia) H) I) as (_ & _ & (F & _) & _). exact F.
Qed.
(* one quarter step from 1669 or more is still in floor_lo's range *)
Lemma lo_step : forall k y v, 0 <= k <= 3 -> yk k y -> vk v -> lo y -> btw 1640 8200 (Float32.add y (Float32.div v f4)) = true.
Proof.
  intros k y v K Hy Hv L. apply (yk_le k 3 y ltac:(lia) ltac:(lia)) in Hy. unfold yk, btw in Hy. apply andb_prop in Hy as (_ & Hi). change (8000 + 25 * 3) with 8075 in Hi.
  assert (B : btw 1669 8075 y = true) by (unfold btw; rewrite Hi, andb_true_r; exact L).
  eapply (y_plus 1669 8075); [ lia | lia | exact B | exact Hv | vm_compute; reflexivity .. ].
Qed.
Lemma vk0 : vk f0.
Proof. vm_compute. reflexivity. Qed.

Lemma yk_lo : forall k y, 0 <= k <= 4 -> yk k y -> Float32.cmp Cle (fi (-8000)) y = true.
Proof.
  intros k y K H. unfold yk in H. destruct (btw_v (2600 - 25 * k) (8000 + 25 * k) y ltac:(lia) ltac:(lia) H) as (F & A & _). destruct (fi_v (-8000) ltac:(lia)) as ((F1 & _) & V1).
  apply (cmp_R Cle); [ exact F1 | exact F | ]. rewrite V1. eapply Rle_trans; [ | exact A ]. apply IZR_le. lia.
Qed.
(* the wall tests are at 2500 or more *)
Lemma yk_up : forall k y c, 0 <= k <= 4 -> yk k y -> c = f150 \/ c = f30 -> Float32.cmp Cle (fi 2500) (Float32.add y c) = true.
Proof.
  intros k y c K H C. apply (yk_le k 4 y ltac:(lia) ltac:(lia)) in H. unfold yk in H. change (2600 - 25 * 4) with 2500 in H. change (8000 + 25 * 4) with 8100 in H.
  assert (B : btw 0 200 c = true) by (destruct C as [-> | ->]; vm_compute; reflexivity).
  assert (Q : btw 2500 8400 (Float32.add y c) = true).
  { eapply (iin_btw 16); [ apply (iin_add 15); [ unfold kr; lia | unfold kr; lia | exact (btw_iin 2500 8100 y ltac:(lia) ltac:(lia) H) | exact (btw_iin 0 200 c ltac:(lia) ltac:(lia) B) ] | vm_compute; reflexivity .. ]. }
  unfold btw in Q. apply andb_prop in Q as (Q & _). exact Q.
Qed.
(* y1 <= g lets g be +infinity *)
Lemma cle_up : forall k y1 g, 0 <= k <= 4 -> yk k y1 -> Float32.cmp Cle y1 g = true -> Float32.cmp Cle (fi (-8000)) g = true.
Proof.
  intros k y1 g K H C. pose proof (yk_lo _ _ K H) as L. unfold yk in H. destruct (btw_v (2600 - 25 * k) (8000 + 25 * k) y1 ltac:(lia) ltac:(lia) H) as (F1 & _).
  assert (F0 : F32 (fi (-8000)) = true) by (vm_compute; reflexivity).
  destruct (F32 g) eqn:Fg.
  - apply (cmp_R Cle) in C; [ | assumption .. ]. apply (cmp_R Cle) in L; [ | assumption .. ]. apply (cmp_R Cle); [ assumption .. | ]. lra.
  - destruct g as [s | [|] | s pl e | s mm e Hb]; try discriminate Fg; [ | vm_compute; reflexivity | ]; exfalso; destruct y1; try discriminate F1; discriminate C.
Qed.

(* ---- 2. a field path from a pointer temp ---- *)
Lemma fld_lv : forall ge e le m a sn at_ f ty b o bf d, typeof a = Tstruct sn at_ -> fo1 (prog_comp_env mario.prog) sn f d = true ->
  (forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  eval_lvalue ge e le m (Efield a f ty) b o bf -> exists o1, eval_expr ge e le m a (Vptr b o1) /\ o = Ptrofs.add o1 (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m a sn at_ f ty b o bf d T F Hcm H. inv H; [ | congruence ].
  match goal with K : typeof a = _ |- _ => rewrite T in K; injection K as <- <- end.
  match goal with C : _ ! sn = Some ?co, K : field_offset _ _ _ = OK _ |- _ => pose proof (fo1_lift _ _ _ _ _ co F Hcm C) as Fo; rewrite Fo in K; injection K as <- <- end.
  eauto.
Qed.
Lemma ev_struct : forall ge e le m a sn at_ b o, typeof a = Tstruct sn at_ -> match a with Efield _ _ _ | Ederef _ _ => True | _ => False end ->
  eval_expr ge e le m a (Vptr b o) -> exists bf, eval_lvalue ge e le m a b o bf.
Proof.
  intros ge e le m a sn at_ b o T Sh H. inv H; cbv iota in Sh; try (destruct Sh; fail). match goal with K : deref_loc _ _ _ _ _ _ |- _ => rewrite T in K; inv K end;
    try match goal with K : access_mode _ = _ |- _ => discriminate K end; try match goal with K : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv K end; eexists; eassumption.
Qed.
Lemma gfx_arg : forall ge e le m X f ty n v bo oo d,
  (forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  fo1 (prog_comp_env mario.prog) mario._GraphNodeObject f d = true -> 0 <= d <= 1000 -> 0 <= oo <= 100000000 -> le ! X = Some (Vptr bo (Ptrofs.repr oo)) ->
  eval_expr ge e le m (Efield (Efield (Efield (Ederef (Etempvar X (tptr (Tstruct MS._Object noattr))) (Tstruct MS._Object noattr)) MS._header (Tstruct MS._ObjectNode noattr))
     MS._gfx (Tstruct MS._GraphNodeObject noattr)) f (tarray ty n)) v -> v = Vptr bo (Ptrofs.repr (oo + d)).
Proof.
  intros ge e le m X f ty n v bo oo d Hcm F Rd Ro T H.
  assert (F1 : fo1 (prog_comp_env mario.prog) mario._Object MS._header 0 = true) by (vm_compute; reflexivity).
  assert (F2 : fo1 (prog_comp_env mario.prog) mario._ObjectNode MS._gfx 0 = true) by (vm_compute; reflexivity).
  eapply lv_arr with (P := fun b o => b = bo /\ o = Ptrofs.repr (oo + d)) in H; [ destruct H as (b & o & -> & -> & ->); reflexivity | reflexivity | exact I | ].
  intros b o bf K. eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ d T0 F Hcm) in K; [ | reflexivity ]; destruct K as (o1 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf1 & K). eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ 0 T0 F2 Hcm) in K; [ | reflexivity ]; destruct K as (o2 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf2 & K). eapply (fun T0 => fld_lv _ _ _ _ _ _ _ _ _ _ _ _ 0 T0 F1 Hcm) in K; [ | reflexivity ]; destruct K as (o3 & K & -> & ->).
  eapply ev_struct in K; [ | reflexivity | exact I ]; destruct K as (bf3 & K). inv K.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with K : le ! X = Some (Vptr b _) |- _ => rewrite T in K; injection K as <- <- end.
  split; [ reflexivity | split; [ reflexivity | ] ]. rewrite !Ptrofs.add_zero. unfold Ptrofs.add. rewrite !Ptrofs.unsigned_repr by num. reflexivity.
Qed.

(* ---- 3. perform_air_step ---- *)
Section A.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rfl : resolves_to ge surface_collision._find_wall_collisions_from_list surface_collision.f_find_wall_collisions_from_list.
Hypothesis Hnc : exists bn, Genv.find_symbol ge surface_collision._gNumCalls = Some bn.
Record a_pins : Prop := {
  p_q : q_pins ge;
  p_qs : resolves_to ge MS._perform_air_quarter_step MS.f_perform_air_quarter_step;
  p_ts : resolves_to ge MS._mario_get_terrain_sound_addend mario.f_mario_get_terrain_sound_addend;
  p_gr : resolves_to ge MS._apply_gravity MS.f_apply_gravity;
  p_ss : resolves_to ge MS._should_strengthen_gravity_for_jump_ascent MS.f_should_strengthen_gravity_for_jump_ascent;
  p_wi : resolves_to ge MS._apply_vertical_wind MS.f_apply_vertical_wind;
  p_vs : resolves_to ge MS._vec3s_set MU.f_vec3s_set }.
Hypothesis PI : a_pins.
Variables (bm bb bo : block) (ob : ptrofs) (oo : Z).
Hypothesis Nst : ~ is_static ge bm.
Hypothesis Nbb : bb <> bm.
Hypothesis Nbo : bo <> bm.
Hypothesis Sbo : ~ is_static ge bo.
Hypothesis Ro : 0 <= oo <= 900000.

(* what the step may change *)
Definition FA : reg := fun b i =>
  b = bm /\ (20 <= i < 24 \/ 60 <= i < 72 \/ 76 <= i < 80 \/ 96 <= i < 100 \/ 104 <= i < 108 \/ 112 <= i < 116 \/ 188 <= i < 192)
  \/ is_static ge b \/ b = bb \/ b = bo /\ oo + 26 <= i < oo + 44.
Local Notation x := (fi (-67)).
Local Notation z := (fi (-16)).

Variable m : mem.
Variables (y v vx vz : float32).
Hypothesis WO : world ge bm m.
Hypothesis QU : quiet ge m x (fi 2500) z.
Hypothesis Lx : Mem.load Mfloat32 m bm 60 = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bm 64 = Some (Vsingle y).
Hypothesis Lz : Mem.load Mfloat32 m bm 68 = Some (Vsingle z).
Hypothesis Lvx : Mem.load Mfloat32 m bm 72 = Some (Vsingle vx).
Hypothesis Lv : Mem.load Mfloat32 m bm 76 = Some (Vsingle v).
Hypothesis Lvz : Mem.load Mfloat32 m bm 80 = Some (Vsingle vz).
Hypothesis La : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)).
Hypothesis Lo : Mem.load Mint32 m bm 136 = Some (Vptr bo (Ptrofs.repr oo)).
Hypothesis Lb : Mem.load Mint32 m bm 152 = Some (Vptr bb ob).
Hypothesis Vo : Mem.valid_block m bo.
Hypothesis Hy : btw 2600 8000 y = true.
Hypothesis Hv : vk v.
Hypothesis Zx : isz vx.
Hypothesis Zz : isz vz.

(* at the entry, y at 1669 or more *)
Definition LO0 : Prop := etop ge m /\ lo y.
Ltac gt d := fgt ge Hcm bm MS._m d.
Ltac gte d0 i := fgte ge Hcm bm MS._m d0 i.
Ltac pt d := fpt ge Hcenv Hcm bm MS._m d.
Ltac fop := let w := fresh "w" in let E := fresh "E" in intros w E; lazymatch type of E with
  | sem_binary_operation _ Odiv (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.div a b)) = Some w) in E
  | sem_binary_operation _ Oadd (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.add a b)) = Some w) in E end; injection E as <-; evs.

(* the loop: k quarter steps are done *)
Record J (k : Z) (mk : mem) : Prop := {
  j_fr : fr (FQ ge bm) m mk;
  j_x : Mem.load Mfloat32 mk bm 60 = Some (Vsingle x);
  j_z : Mem.load Mfloat32 mk bm 68 = Some (Vsingle z);
  j_y : exists yy vv, Mem.load Mfloat32 mk bm 64 = Some (Vsingle yy) /\ yk k yy /\ Mem.load Mfloat32 mk bm 76 = Some (Vsingle vv) /\ vk vv /\ (LO0 -> lo yy) }.
Lemma j_ld : forall mk ch d w, fr (FQ ge bm) m mk -> Mem.load ch m bm d = Some w ->
  (d + size_chunk ch <= 60 \/ 72 <= d /\ d + size_chunk ch <= 76 \/ 80 <= d /\ d + size_chunk ch <= 96 \/ 116 <= d) -> Mem.load ch mk bm d = Some w.
Proof using All.
  intros mk ch d w F L R. eapply fr_keep; [ exact F | exact L | ]. intros i Hi [(_ & K) | K]; [ lia | exact (Nst K) ].
Qed.
Lemma fq_W : forall mk, fr (FQ ge bm) m mk -> fr (fun b _ => W ge bm b) m mk.
Proof using. intros mk F. eapply fr_impl; [ | exact F ]. intros b i _ [(-> & _) | K]; [ left; reflexivity | right; exact K ]. Qed.

(* after the loop *)
Definition P (mk : mem) : Prop := fr FA m mk /\ Mem.load Mfloat32 mk bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 mk bm 68 = Some (Vsingle z)
  /\ exists yy, Mem.load Mfloat32 mk bm 64 = Some (Vsingle yy) /\ Float32.cmp Cle (fi (-8000)) yy = true /\ (LO0 -> lo yy).
Lemma P_step : forall (F : reg) mk mk', P mk -> fr F mk mk' -> (forall b i, F b i -> FA b i /\ (b = bm -> i < 60 \/ 72 <= i)) -> P mk'.
Proof using All.
  intros F mk mk' (A & B & C & yy & D & Cy) H I. split; [ eapply fr_trans; [ exact A | eapply fr_impl; [ | exact H ]; intros b i _ K; exact (proj1 (I b i K)) ] | ].
  split; [ | split; [ | exists yy; split; [ | exact Cy ] ] ]; (eapply fr_keep; [ exact H | eassumption | intros i Hi K; destruct (proj2 (I _ _ K) eq_refl); cbn [size_chunk] in Hi; lia ]).
Qed.
Lemma P_ld : forall mk ch d w, P mk -> Mem.load ch m bm d = Some w -> d = 12 \/ d = 136 \/ d = 152 -> size_chunk ch <= 4 -> Mem.load ch mk bm d = Some w.
Proof using All.
  intros mk ch d w (F & _) L D S. eapply fr_keep; [ exact F | exact L | ]. intros i Hi [(_ & K) | [K | [K | (K & _)]]]; [ lia | exact (Nst K) | congruence | congruence ].
Qed.
Ltac icast := let v := fresh "v" in let E := fresh "E" in intros v E; match type of E with sem_cast (Vint ?i) _ _ _ = _ => change (Some (Vint i) = Some v) in E end; injection E as <-; evs.
Ltac r1 := lazymatch goal with
  | |- wp _ _ (Scall _ _ _) _ _ _ => fail
  | |- wp _ _ (Sassign _ _) _ _ _ => fail
  | |- wp _ _ (Sset _ (Ederef _ _)) _ _ _ => fail
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => fail
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- _ /\ _ => fail
  | |- _ => any1
  end.

Theorem as_run : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal MS.f_perform_air_step) [Vptr bm (Ptrofs.repr 0); Vint (Int.repr 0)] t m' vr ->
  fr FA m m' /\ Mem.load Mfloat32 m' bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z)
  /\ exists yy, Mem.load Mfloat32 m' bm 64 = Some (Vsingle yy) /\ Float32.cmp Cle (fi (-8000)) yy = true /\ (LO0 -> lo yy).
Proof using All.
  intros t m' vr H. fstartv MS.f_perform_air_step.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bi, A1 into Al, M1 into mA end.
  assert (Ni : ~ Mem.valid_block m bi) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (Vi : Mem.valid_block mA bi) by exact (Mem.valid_new_block _ _ _ _ _ Al).
  assert (F0 : fr (FQ ge bm) m mA) by (eapply fr_alloc; exact Al).
  assert (Vm : Mem.valid_block m bm) by exact (load_valid _ _ _ _ _ Lx).
  assert (Nib : bi <> bm) by (intros ->; exact (Ni Vm)). assert (Nib' : bm <> bi) by congruence.
  assert (Nis : ~ is_static ge bi) by (intros K; exact (Ni (w_st _ _ _ WO _ K))).
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (En : e ! MS._intendedPos = Some (bi, tarray tfloat 3)) by reflexivity.
  assert (Fre : forall mk mf, Mem.free_list mk (blocks_of_env ge e) = Some mf -> fr (fun b _ => b = bi) mk mf).
  { intros mk mf Hf. eapply fr_impl; [ | exact (fr_frees _ _ _ Hf) ]. intros b i _ I. inb I; congruence. }
  stp. stp. stp. pt 96. evs. intros m1 S1.
  assert (J0 : J 0 m1).
  { assert (F1 : fr (FQ ge bm) m m1).
    { eapply fr_trans; [ exact F0 | eapply fr_store; [ exact S1 | ] ]. cbn [size_chunk]. intros i Hi. left. split; [ reflexivity | lia ]. }
    assert (K : forall ch d w, Mem.load ch m bm d = Some w -> d + size_chunk ch <= 96 -> Mem.load ch m1 bm d = Some w).
    { intros ch d w L R. rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (right; left; exact R). exact (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ L). }
    split; [ exact F1 | apply K; [ exact Lx | cbn; lia ] | apply K; [ exact Lz | cbn; lia ] | ].
    exists y, v. split; [ apply K; [ exact Ly | cbn; lia ] | ]. split; [ exact Hy | ]. split; [ apply K; [ exact Lv | cbn; lia ] | split; [ exact Hv | intros (_ & K0); exact K0 ] ]. }
  assert (V1 : Mem.valid_block m1 bi) by (eapply Mem.store_valid_block_1; eassumption).
  clear S1 F0 Vi Al mA. pose proof PI as [PQ Pqs Pts Pgr Pss Pwi Pvs].
  apply wp_mid with (R := fun o L mk => o = Out_normal /\ lsub [(MS._m, Vptr bm (Ptrofs.repr 0))] L /\ Mem.valid_block mk bi /\ fr (FQ ge bm) m mk
    /\ Mem.load Mfloat32 mk bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 mk bm 68 = Some (Vsingle z)
    /\ exists yy, Mem.load Mfloat32 mk bm 64 = Some (Vsingle yy) /\ Float32.cmp Cle (fi (-8000)) yy = true /\ (LO0 -> lo yy)).
  { stp. stp.
    apply wp_loop with (I := fun L mk => exists k, 0 <= k <= 4 /\ Mem.valid_block mk bi /\ J k mk
      /\ lsub [(MS._m, Vptr bm (Ptrofs.repr 0)); (MS._stepArg, Vint (Int.repr 0)); (MS._i, Vint (Int.repr k))] L).
    { exists 0. split; [ lia | split; [ exact V1 | split; [ exact J0 | known ] ] ]. }
    clear J0 V1 m1. intros L m1 (k & Rk & V1 & [F1 X1 Z1 (yy & vv & Y1 & Hyy & Vv1 & Hvv & Hlo)] & HL).
    eapply wp_weak; [ exact HL | ]. clear HL L.
    pose proof (j_ld _ _ _ _ F1 Lvx ltac:(cbn; lia)) as Wx. pose proof (j_ld _ _ _ _ F1 Lvz ltac:(cbn; lia)) as Wz.
    pose proof (j_ld _ _ _ _ F1 La ltac:(cbn; lia)) as Wa.
    stp. stp. rewrite lt_repr by lia. destruct (k <? 4) eqn:Ek; cbn [b2i]; ck; stp.
    2: { pose proof (yk_lo _ _ Rk Hyy). split; [ reflexivity | ]. split; [ known | eauto 12 ]. }
    apply Z.ltb_lt in Ek.
    stp. stp. gte 60 0; gkn. stp. gte 72 0; gkn. stp. vk. rewrite En. evs. split; [ reflexivity | ]. evs. fop. fop. fcast.
    rewrite (step_same (-67) vx ltac:(cbn; auto) Zx). intros m2 S2. ofs S2. keepst S2.
    stp. stp. gte 60 1; gkn. stp. gte 72 1; gkn. stp. vk. rewrite En. evs. split; [ reflexivity | ]. evs. fop. fop. fcast.
    intros m3 S3. ofs S3. keepst S3.
    stp. stp. gte 60 2; gkn. stp. gte 72 2; gkn. stp. vk. rewrite En. evs. split; [ reflexivity | ]. evs. fop. fop. fcast.
    rewrite (step_same (-16) vz ltac:(cbn; auto) Zz). intros m4 S4. ofs S4. keepst S4.
    assert (F4 : fr (FQ ge bm) m m4).
    { apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; intros b i _ K; left; exact K | ].
      repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; right; exact Ni. }
    assert (V4 : Mem.valid_block m4 bi) by (do 3 (eapply Mem.store_valid_block_1; [ eassumption | ]); exact V1).
    repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m4 => fail | m => fail | _ => clear K end end.
    clear S2 S3 S4 F1 V1.
    stp. stp. stp. vk. rewrite En. evs. pcast. icast. callee (res_f ge _ _ Pqs) m5 EV. fold f4 in *. set (yn := Float32.add yy (Float32.div vv f4)) in *.
    assert (Hyn : yk (k + 1) yn) by (apply qy_step; [ lia | exact Hyy | exact Hvv ]).
    apply (qs_run ge HC Hcenv Hcm Rfl Hnc PQ bm Nst m4 bi x yy yn z vv) with (lb := fi 2500) in EV; try assumption.
    2: exact (tr_world ge bm m m4 WO (fq_W _ F4)).
    2: exact (tr_quiet ge bm m m4 WO (fq_W _ F4) _ _ _ QU).
    2: exact (yk_fin (k + 1) yn f150 ltac:(lia) Hyn (or_introl eq_refl)).
    2: exact (yk_fin (k + 1) yn f30 ltac:(lia) Hyn (or_intror eq_refl)).
    2: exact (yk_up (k + 1) yn f150 ltac:(lia) Hyn (or_introl eq_refl)).
    2: exact (yk_up (k + 1) yn f30 ltac:(lia) Hyn (or_intror eq_refl)).
    destruct EV as (F5 & X5 & Z5 & C5 & LW).
    assert (NL : LO0 -> exists y6, Mem.load Mfloat32 m5 bm 64 = Some (Vsingle y6) /\ lo y6).
    { intros LO. apply LW. split; [ exact (etop_fr ge bm m m4 WO (fq_W _ F4) (proj1 LO)) | ].
      split; [ reflexivity | split; [ reflexivity | split; [ exact (Hlo LO) | exact (lo_step k yy vv ltac:(lia) Hyy Hvv (Hlo LO)) ] ] ]. }
    clear LW. assert (V5 := fr_valid _ _ _ _ F5 V4). assert (F6 := fr_trans _ _ _ _ F4 F5).
    repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m5 => fail | m => fail | _ => clear K end end.
    assert (NX : (exists y5 v5, (y5 = yy \/ y5 = yn) /\ (v5 = vv \/ v5 = f0) /\ Mem.load Mfloat32 m5 bm 64 = Some (Vsingle y5) /\ Mem.load Mfloat32 m5 bm 76 = Some (Vsingle v5)) -> J (k + 1) m5).
    { intros (y5 & v5 & E5 & E5' & Y5 & W5). split; [ exact F6 | exact X5 | exact Z5 | ]. exists y5, v5. split; [ exact Y5 | split; [ | split; [ exact W5 | split; [ | intros LO; destruct (NL LO) as (y6 & Y6 & L6); rewrite Y5 in Y6; injection Y6 as <-; exact L6 ] ] ] ].
      - destruct E5 as [-> | ->]; [ exact (yk_le k (k + 1) yy ltac:(lia) ltac:(lia) Hyy) | exact Hyn ].
      - destruct E5' as [-> | ->]; [ exact Hvv | exact vk0 ]. }
    destruct C5 as [(-> & yl & Yl & Cl) | ([-> | ->] & E5)].
    { apply (cle_up (k + 1) _ _ ltac:(lia) Hyn) in Cl.
      assert (Ll : LO0 -> lo yl) by (intros LO; destruct (NL LO) as (y6 & Y6 & L6); rewrite Yl in Y6; injection Y6 as <-; exact L6). repeat r1. split; [ reflexivity | ]. split; [ known | eauto 12 ]. }
    all: specialize (NX E5); repeat r1; rewrite add_repr; exists (k + 1); split; [ lia | split; [ exact V5 | split; [ exact NX | known ] ] ]. }
  intros o L m2 (-> & HL & V2 & F2 & X2 & Z2 & Y2). eapply wp_weak; [ exact HL | ]. clear HL L J0 V1 m1 V2.
  assert (P2 : P m2).
  { split; [ | split; [ exact X2 | split; [ exact Z2 | exact Y2 ] ] ]. eapply fr_impl; [ | exact F2 ]. unfold FQ, FA. intros b i _ [(-> & K) | K]; [ left; split; [ reflexivity | lia ] | right; left; exact K ]. }
  clear F2 X2 Z2 Y2.
  assert (Ea : e ! MS._vec3f_copy = None) by reflexivity. assert (Eb : e ! MS._vec3s_set = None) by reflexivity.
  apply wp_mid with (R := fun o L mk => o = Out_normal /\ lsub [(MS._m, Vptr bm (Ptrofs.repr 0))] L /\ P mk).
  { stp. apply wp_seta. intros ?. evs. repeat r1.
    - apply wp_seta. intros ?. evs. pt 188. evs. apply cst_any. intros ? ms Ss.
      split; [ reflexivity | split; [ known | ] ]. apply (P_step (rgn bm 188 4) _ _ P2); [ eapply fr_store; [ exact Ss | intros i Hi; split; [ reflexivity | exact Hi ] ] | ].
      cbn [size_chunk]. intros b i (-> & Hi). split; [ left; split; [ reflexivity | lia ] | intros _; right; lia ].
    - split; [ reflexivity | split; [ known | exact P2 ] ]. }
  intros o L m3 (-> & HL & P3). eapply wp_weak; [ exact HL | ]. clear HL L m2 P2.
  stp. stp. stp. callee (res_f ge _ _ Pts) m4 EV. apply terrain_sound_value_contract in EV as (-> & (i4 & ->)). evs.
  pt 20. evs. icast. intros m4 S4.
  assert (P4 : P m4).
  { apply (P_step (rgn bm 20 4) _ _ P3); [ eapply fr_store; [ exact S4 | intros i Hi; split; [ reflexivity | exact Hi ] ] | ].
    cbn [size_chunk]. intros b i (-> & Hi). split; [ left; split; [ reflexivity | lia ] | intros _; left; lia ]. }
  clear S4 P3 m3.
  pose proof (P_ld _ _ _ _ P4 La ltac:(auto) ltac:(cbn; lia)) as A4.
  assert (GF : forall mk mk', P mk -> fr (FG bm bb) mk mk' -> P mk').
  { intros mk mk' A B. eapply P_step; [ exact A | exact B | ]. intros b i [(-> & Hi) | ->].
    - split; [ left; split; [ reflexivity | lia ] | intros _; right; lia ].
    - split; [ right; right; left; reflexivity | intros E; destruct (Nbb E) ]. }
  stp. stp. gt 12. gkn. repeat r1. stp. callee (res_f ge _ _ Pgr) m5 EV.
  apply (grav_fr ge Hcenv Hcm bm bb ob Nbb Pss m4 A4 (P_ld _ _ _ _ P4 Lb ltac:(auto) ltac:(cbn; lia))) in EV.
  assert (P5 := GF _ _ P4 EV). clear EV P4 A4 m4.
  stp. stp. callee (res_f ge _ _ Pwi) m6 EV.
  apply (wind_fr ge Hcenv Hcm bm bb ob Nbb Pss m5 (P_ld _ _ _ _ P5 La ltac:(auto) ltac:(cbn; lia)) (P_ld _ _ _ _ P5 Lb ltac:(auto) ltac:(cbn; lia))) in EV.
  assert (P6 := GF _ _ P5 EV). clear EV P5 m5.
  assert (BF : forall mk mk' d sz, P mk -> fr (rgn bo (oo + d) sz) mk mk' -> 26 <= d -> d + sz <= 44 -> P mk').
  { intros mk mk' d sz A B R1 R2. eapply P_step; [ exact A | exact B | ]. intros b i (-> & Hi).
    split; [ right; right; right; split; [ reflexivity | lia ] | intros E; destruct (Nbo E) ]. }
  pose proof (P_ld _ _ _ _ P6 Lo ltac:(auto) ltac:(cbn; lia)) as O6.
  assert (G1 : fo1 (prog_comp_env mario.prog) mario._GraphNodeObject MS._pos 32 = true) by (vm_compute; reflexivity).
  assert (G2 : fo1 (prog_comp_env mario.prog) mario._GraphNodeObject MS._angle 26 = true) by (vm_compute; reflexivity).
  stp. stp. gt 136. gkn.
  eapply wp_call_ev; [ exact Ea | ]. intros le vargs Ag Ev vr7 m7 (b7 & fd & t7 & Sb & Fb7 & EV).
  rewrite (res_f ge _ _ (p_cp ge PQ) _ _ Sb Fb7) in EV. clear b7 fd Sb Fb7.
  inv Ev. match goal with K : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv K end. match goal with K : eval_exprlist _ _ _ _ [] _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => eapply (gfx_arg ge _ _ _ MS._t'8 _ _ _ _ bo oo 32 Hcm G1 ltac:(lia) ltac:(lia)) in K; [ subst | apply Ag; reflexivity ] end.
  match goal with K : sem_cast (Vptr ?b ?o) (typeof (Efield (Efield _ _ _) _ _)) _ _ = Some ?w |- _ => change (Some (Vptr b o) = Some w) in K; injection K as <- end.
  apply (cp_fr ge HC Hcenv) in EV; [ | lia | exact (fr_valid _ _ _ _ (proj1 P6) Vo) ].
  assert (P7 := BF _ _ 32 12 P6 EV ltac:(lia) ltac:(lia)). clear EV Ag P6 O6.
  pose proof (P_ld _ _ _ _ P7 Lo ltac:(auto) ltac:(cbn; lia)) as O7.
  stp. stp. gt 136. gkn. stp. apply wp_seta. intros ?. evs.
  eapply wp_call_ev; [ exact Eb | ]. intros le1 vargs Ag Ev vr8 m8 (b7 & fd & t8 & Sb & Fb7 & EV).
  rewrite (res_f ge _ _ Pvs _ _ Sb Fb7) in EV. clear b7 fd Sb Fb7.
  inv Ev. repeat match goal with K : eval_exprlist _ _ _ _ _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Efield (Efield _ _ _) _ _) _ |- _ => eapply (gfx_arg ge _ _ _ MS._t'6 _ _ _ _ bo oo 26 Hcm G2 ltac:(lia) ltac:(lia)) in K; [ subst | apply Ag; reflexivity ] end.
  match goal with K : sem_cast (Vptr ?b ?o) (typeof (Efield (Efield _ _ _) _ _)) _ _ = Some ?w |- _ => change (Some (Vptr b o) = Some w) in K; injection K as <- end.
  apply (sset_run ge HC Hcenv) in EV; [ | lia | exact (fr_valid _ _ _ _ (proj1 P7) Vo) ].
  assert (P8 := BF _ _ 26 6 P7 EV ltac:(lia) ltac:(lia)). clear EV Ag P7 O7.
  stp. unfold Post. evs. intros ?. apply cst_any. intros ?. intros mf Hf. apply Fre in Hf. destruct P8 as (F8 & X8 & Z8 & y8 & Y8 & C8).
  split; [ | split; [ | split; [ | exists y8; split; [ | exact C8 ] ] ]; (eapply fr_keep; [ exact Hf | eassumption | intros i _ E; exact (Nib (eq_sym E)) ]) ].
  apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F8 ]; intros b i _ K; left; exact K | ].
  eapply fr_impl; [ | exact Hf ]. intros b i _ ->. right. exact Ni.
Qed.
End A.
