(* ======================================================================= *)
(* QStep.v -- perform_air_quarter_step(m, intendedPos, 0) in ACT_SPAWN_NO_    *)
(* SPIN_AIRBORNE keeps x and z when intendedPos has Mario's x and z and no   *)
(* wall of that cell pushes (StepCalls.quiet).                               *)
(*   qs_run   the run: pos x, z are what they were; landing (1) puts y at the  *)
(*            intended height or above;                                     *)
(*            otherwise y is the old or the intended one, vel y the old or 0  *)
(*            At the entry point (LOW: the floor there is 1669 or more), y is 1669 or more after it, landed or not:  *)
(*            a floor is found, he lands on it, or he is over it (EntryFloor)                                         *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario math_util mario_step level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyGeo.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import EntryFloor.
Import ListNotations.
Module MU := math_util.
Module MS := mario_step.
Module SC := surface_collision.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation f0 := (Float32.of_bits (Int.repr 0)).
Definition f150 : float32 := Float32.of_bits (Int.repr 1125515264).
Definition f30 : float32 := Float32.of_bits (Int.repr 1106247680).

(* the two sides of y1 <= g *)
Lemma ole_f2 : forall (ce : composite_env) m a w (A B : Prop), (forall g, w = Vsingle g -> Float32.cmp Cle a g = true -> A) ->
  (forall g, w = Vsingle g -> Float32.cmp Cle a g = false -> B) ->
  forall v, sem_binary_operation ce Ole (Vsingle a) tfloat w tfloat m = Some v -> cond v tint m A B.
Proof.
  intros ce m a w A B HA HB v H. destruct w; try discriminate H.
  match type of H with _ => change (Some (Val.of_bool (Float32.cmp Cle a f)) = Some v) in H end.
  injection H as <-. destruct (Float32.cmp Cle a f) eqn:E; [ exact (HA _ eq_refl E) | exact (HB _ eq_refl E) ].
Qed.
Ltac ole2 := let g := fresh "g" in let Eg := fresh "Eg" in let Cg := fresh "Cg" in intros g Eg Cg; first [ injection Eg as <- | subst ].
Ltac any2 := lazymatch goal with
  | |- bop _ _ Ole _ _ (Vsingle _) _ _ => refine (ole_f2 _ _ _ _ _ _ _ _); ole2
  | |- forall v, sem_binary_operation _ Ole (Vsingle _) _ _ _ _ = Some v -> cond _ _ _ _ _ => apply ole_f2; ole2
  | |- _ => any1 end.
(* a pointer is not NULL *)
Lemma nul_c : forall (ge : composite_env) m fv t (Q : Prop) (A B : Prop), (Q -> exists b o, fv = Vptr b o) -> ((Q -> False) -> A) -> B ->
  forall v, sem_binary_operation ge Oeq fv (tptr t) (Vint (Int.repr 0)) (tptr tvoid) m = Some v -> cond v tint m A B.
Proof.
  intros ge m fv t Q A B HQ HA HB v H. destruct fv as [| | | | | b o]; try (assert (NQ : Q -> False) by (intros K; destruct (HQ K) as (? & ? & E); discriminate E);
    specialize (HA NQ); apply cond_any; [ exact HA | exact HB ]).
  unfold sem_binary_operation, sem_cmp in H. cbn in H. unfold cmp_ptr in H. cbn in H.
  repeat (match type of H with context [if ?c then _ else _] => destruct c end; cbn in H); try discriminate H; injection H as <-; exact HB.
Qed.
Lemma nul_b : forall (ge : genv) m fv sn (Q : Prop) (A B : Prop), (Q -> exists b o, fv = Vptr b o) -> ((Q -> False) -> A) -> B ->
  bop ge m Oeq (tptr (Tstruct sn noattr)) (tptr tvoid) fv (Vint (Int.repr 0)) (fun v => cond v tint m A B).
Proof.
  intros ge m fv sn Q A B HQ HA HB. destruct fv as [| | | | | b o]; try exact (nul_c ge m _ _ Q A B HQ HA HB).
Qed.

Section Q.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rfl : resolves_to ge surface_collision._find_wall_collisions_from_list surface_collision.f_find_wall_collisions_from_list.
Hypothesis Hnc : exists bn, Genv.find_symbol ge surface_collision._gNumCalls = Some bn.
(* the names resolve to the real bodies *)
Record q_pins : Prop := {
  p_fwc : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions;
  p_ffl : ffl_pinned ge; p_fcl : fcl_pinned ge;
  p_fc : resolves_to ge mario._find_ceil SC.f_find_ceil;
  p_cp : resolves_to ge MS._vec3f_copy MU.f_vec3f_copy;
  p_res : resolves_to ge MS._resolve_and_return_wall_collisions mario.f_resolve_and_return_wall_collisions;
  p_ff : resolves_to ge MS._find_floor SC.f_find_floor;
  p_vfc : resolves_to ge MS._vec3f_find_ceil mario.f_vec3f_find_ceil;
  p_wat : resolves_to ge MS._find_water_level SC.f_find_water_level }.
Hypothesis PI : q_pins.
Lemma res_f : forall id f, resolves_to ge id f -> forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof using. intros id f R b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (R _ _ S F). Qed.
Variable bm : block.
Hypothesis Nst : ~ is_static ge bm.
Local Notation world := (world ge bm).
Local Notation quiet := (quiet ge).

(* what the step may change *)
Definition FQ : reg := fun b i => b = bm /\ (60 <= i < 72 \/ 76 <= i < 80 \/ 96 <= i < 100 \/ 104 <= i < 108 \/ 112 <= i < 116) \/ is_static ge b.

Lemma pos_arg : forall e le mk v, le ! MS._m = Some (Vptr bm (Ptrofs.repr 0)) ->
  eval_expr ge e le mk (Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3)) v ->
  v = Vptr bm (Ptrofs.repr 60).
Proof using Hcm.
  intros e le mk v T H.
  assert (F : fo1 (prog_comp_env mario.prog) mario._MarioState MS._pos 60 = true) by (vm_compute; reflexivity).
  eapply lv_arr with (P := fun b o => b = bm /\ o = Ptrofs.repr 60) in H; [ destruct H as (b & o & -> & -> & ->); reflexivity | reflexivity | exact I | ].
  intros b o bf K. destruct (ms_lv ge Hcm e bm MS._m _ _ _ _ _ _ _ _ 60 F T K) as (-> & -> & ->). auto.
Qed.
Lemma cp_args : forall e le mk vargs nb, e ! MS._nextPos = Some (nb, tarray tfloat 3) -> le ! MS._m = Some (Vptr bm (Ptrofs.repr 0)) ->
  eval_exprlist ge e le mk [Efield (Ederef (Etempvar MS._m (tptr (Tstruct MS._MarioState noattr))) (Tstruct MS._MarioState noattr)) MS._pos (tarray tfloat 3);
     Evar MS._nextPos (tarray tfloat 3)] [tptr tfloat; tptr tfloat] vargs -> vargs = [Vptr bm (Ptrofs.repr 60); Vptr nb (Ptrofs.repr 0)].
Proof using Hcm.
  intros e le mk vargs nb En T H. inv H. match goal with K : eval_exprlist _ _ _ _ [_] _ _ |- _ => inv K end.
  match goal with K : eval_exprlist _ _ _ _ [] _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => apply (pos_arg _ _ _ _ T) in K; subst end.
  match goal with K : eval_expr _ _ _ _ (Evar _ _) _ |- _ => eapply lv_arr with (P := fun b o => b = nb /\ o = Ptrofs.repr 0) in K;
    [ destruct K as (b & o & -> & -> & ->) | reflexivity | exact I | ] end.
  - repeat match goal with K : sem_cast (Vptr ?b ?o) _ _ _ = Some ?v |- _ => change (Some (Vptr b o) = Some v) in K; injection K as <- end. reflexivity.
  - intros b o bf K. inv K; [ | congruence ]. split; [ reflexivity | ]. split; [ congruence | reflexivity ].
Qed.
Ltac gt d := fgt ge Hcm bm MS._m d.
Ltac gte d0 i := fgte ge Hcm bm MS._m d0 i.
Ltac pt d := fpt ge Hcenv Hcm bm MS._m d.
Ltac pte d0 i := fpte ge Hcenv Hcm bm MS._m d0 i.
Ltac fq := repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end; frs;
  left; (split; [ reflexivity | cbn [size_chunk] in *; lia ]).
Ltac q1 := lazymatch goal with
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) _ _) _)) _ _ _ =>
      stp; vk; match goal with K : ?e ! MS._nextPos = Some _ |- _ => rewrite K end; evs; ldk; evs
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) _ _) _)) _ _ _ => gte 72 1; gkn
  | |- wp _ _ (Sset _ (Efield _ MS._action _)) _ _ _ => gt 12; gkn
  | |- wp _ _ (Sset _ (Efield _ MS._floorHeight _)) _ _ _ => gt 112; first [ gkn | let w := fresh "w" in let Ew := fresh "Ew" in intros w Ew; evs ]
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sset _ (Evar _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr ?i) _) _) _) _) _ _ _ => pte 60 i; evs
  | |- wp _ _ (Sassign (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr ?i) _) _) _) _) _ _ _ => pte 72 i; evs
  | |- wp _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ => pt 104; evs
  | |- wp _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ => pt 112; evs
  | |- wp _ _ (Scall _ _ _) _ _ _ => fail
  | |- wp _ _ (Sreturn _) _ _ _ => fail
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- _ => any2
  end.

Variables (m : mem) (bi : block) (x y0 y1 z v : float32).
Hypothesis WO : world m.
Variable lb : float32.
Hypothesis QU : quiet m x lb z.
Hypothesis Lx : Mem.load Mfloat32 m bm 60 = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m bm 64 = Some (Vsingle y0).
Hypothesis Lz : Mem.load Mfloat32 m bm 68 = Some (Vsingle z).
Hypothesis Lv : Mem.load Mfloat32 m bm 76 = Some (Vsingle v).
Hypothesis La : Mem.load Mint32 m bm 12 = Some (Vint (Int.repr 6450)).
Hypothesis Ix : Mem.load Mfloat32 m bi 0 = Some (Vsingle x).
Hypothesis Iy : Mem.load Mfloat32 m bi 4 = Some (Vsingle y1).
Hypothesis Iz : Mem.load Mfloat32 m bi 8 = Some (Vsingle z).
Hypothesis Fy1 : F32 (Float32.add y1 f150) = true.
Hypothesis Fy2 : F32 (Float32.add y1 f30) = true.
Hypothesis By1 : Float32.cmp Cle lb (Float32.add y1 f150) = true.
Hypothesis By2 : Float32.cmp Cle lb (Float32.add y1 f30) = true.

(* at the entry point, y0 at 1669 or more, and the step no longer than 29 *)
Definition LOW : Prop := etop ge m /\ x = fi (-67) /\ z = fi (-16) /\ lo y0 /\ btw 1640 8200 y1 = true.
Lemma low_fy : LOW -> F32 y1 = true.
Proof using. intros (_ & _ & _ & _ & B). exact (proj1 (btw_v 1640 8200 y1 ltac:(lia) ltac:(lia) B)). Qed.
Lemma low_y0 : LOW -> lo y0.
Proof using. intros (_ & _ & _ & L & _). exact L. Qed.
Ltac los LO := first [ exact (low_y0 LO)
  | match goal with HL : LOW -> lo ?h |- lo ?h => exact (HL LO) end
  | match goal with HL : LOW -> lo ?h, C : Float32.cmp Cle y1 ?h = false |- lo y1 => exact (lo_over _ _ (low_fy LO) (HL LO) C) end
  | match goal with HL : LOW -> lo ?h, C : Float32.cmp Cle y1 ?h = false, D : Float32.cmp Cle y1 ?g = true |- lo ?g =>
      exact (lo_up _ _ (low_fy LO) (lo_over _ _ (low_fy LO) (HL LO) C) D) end ].
Ltac fin P MF m5 := lazymatch goal with |- wp _ _ (Sreturn _) _ _ _ => stp; unfold P; evs end; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf;
  match type of Hf with Mem.free_list ?mk _ = _ =>
    let Q1 := fresh "Q" in let Q2 := fresh "Q" in let Q3 := fresh "Q" in let Q4 := fresh "Q" in
    let G := fresh "G" in assert (G : fr FQ m5 mk) by fq; destruct (MF mf mk Hf G ltac:(eassumption) ltac:(eassumption)) as (Q1 & Q2 & Q3 & Q4);
    split; [ exact Q1 | split; [ exact Q2 | split; [ exact Q3 | ] ] ];
    split; [ | let LO := fresh "LO" in intros LO; first [ exfalso; match goal with N : LOW -> False |- _ => exact (N LO) end
      | eexists; split; [ apply Q4; eassumption | los LO ] ] ];
    first [ left; split; [ reflexivity | eexists; split; [ apply Q4; eassumption | assumption ] ]
          | right; split; [ first [ left; reflexivity | right; reflexivity ] | do 2 eexists; split; [ | split; [ | split ] ]; [ .. | apply Q4; eassumption | apply Q4; eassumption ]; auto ] ] end.
Definition q_post (vr : val) (m' : mem) : Prop :=
  fr FQ m m' /\ Mem.load Mfloat32 m' bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z)
  /\ ((vr = Vint (Int.repr 1) /\ (exists y, Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Float32.cmp Cle y1 y = true)
      \/ (vr = Vint (Int.repr 0) \/ vr = Vint (Int.repr 2)) /\ exists y v', (y = y0 \/ y = y1) /\ (v' = v \/ v' = f0)
      /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Mem.load Mfloat32 m' bm 76 = Some (Vsingle v'))
  /\ (LOW -> exists y, Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ lo y)).

(* during the searches: the statics and new blocks only *)
Definition sfr (mk : mem) : Prop := fr (fun b _ => is_static ge b) m mk.
Lemma sfr_step : forall (F : reg) mk mk', sfr mk -> fr F mk mk' -> (forall b i, F b i -> is_static ge b \/ ~ Mem.valid_block m b) -> sfr mk'.
Proof using.
  intros F mk mk' A B I. apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact A ]; intros b i _ K; left; exact K | ].
  eapply fr_impl; [ | exact B ]. intros b i _ K. exact (I b i K).
Qed.
Lemma sfr_W : forall mk, sfr mk -> fr (fun b _ => W ge bm b) m mk.
Proof using. intros mk A. eapply fr_impl; [ | exact A ]. intros b i _ K. right. exact K. Qed.
Lemma sfr_bm : forall mk ch d w, sfr mk -> Mem.load ch m bm d = Some w -> Mem.load ch mk bm d = Some w.
Proof using Nst. intros mk ch d w A L. eapply fr_keep; [ exact A | exact L | ]. intros i _. exact Nst. Qed.
Definition np (nb : block) (mk : mem) : Prop :=
  Mem.load Mfloat32 mk nb 0 = Some (Vsingle x) /\ Mem.load Mfloat32 mk nb 4 = Some (Vsingle y1) /\ Mem.load Mfloat32 mk nb 8 = Some (Vsingle z).
Lemma np_keep : forall (F : reg) nb mk mk', np nb mk -> fr F mk mk' -> (forall i, ~ F nb i) -> np nb mk'.
Proof using. intros F nb mk mk' (A & B & C) H N. repeat split; (eapply fr_keep; [ exact H | eassumption | intros i _; apply N ]). Qed.

(* a wall test at nextPos *)
Lemma res_np : forall mk nb oy t m' vr, sfr mk -> np nb mk -> ~ Mem.valid_block m nb -> F32 (Float32.add y1 oy) = true -> Float32.cmp Cle lb (Float32.add y1 oy) = true ->
  eval_funcall function_entry2 ge mk (Internal mario.f_resolve_and_return_wall_collisions) [Vptr nb (Ptrofs.repr 0); Vsingle oy; Vsingle f50] t m' vr ->
  vr = Vint (Int.repr 0) /\ sfr m' /\ np nb m' /\ Ple (Mem.nextblock mk) (Mem.nextblock m').
Proof using WO QU Rfl Hnc PI HC Hcenv.
  intros mk nb oy t m' vr S N Nn Fy Hb EV. pose proof N as (N0 & N4 & N8).
  assert (GN : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> is_static ge bn).
  { intros bn E. exists SC._gNumCalls. split; [ | exact E ]. unfold ff_statics. cbn [In]. auto. }
  eapply (res_stay ge HC Hcenv Rfl Hnc (p_fwc PI) mk nb 0 x y1 z oy f50) in EV; [ | lia | assumption .. | | | | | ].
  - destruct EV as (-> & F & A & B & C). split; [ reflexivity | ]. split; [ | split; [ split; [ exact A | split; [ exact B | exact C ] ] | exact (proj1 F) ] ].
    eapply sfr_step; [ exact S | exact F | ]. intros b i [(-> & _) | K]; [ right; exact Nn | left; exact (GN _ K) ].
  - vm_compute. reflexivity.
  - exact (tr_lists ge bm m mk WO (sfr_W _ S)).
  - intros bn E. split; [ exact (fr_valid _ _ _ _ S (w_st _ _ _ WO _ (GN _ E))) | intros ->; exact (Nn (w_st _ _ _ WO _ (GN _ E))) ].
  - exact (proj1 QU).
  - apply (quiet_clean ge) with (b := lb); [ exact (tr_quiet ge bm m mk WO (sfr_W _ S) _ _ _ QU) | exact Hb | exact Fy | vm_compute; reflexivity | vm_compute; reflexivity ].
Qed.

Lemma F50 : Float32.of_bits (Int.repr 1112014848) = f50.
Proof using. apply bits_inj. vm_compute. reflexivity. Qed.

Theorem qs_run : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal MS.f_perform_air_quarter_step)
    [Vptr bm (Ptrofs.repr 0); Vptr bi (Ptrofs.repr 0); Vint (Int.repr 0)] t m' vr -> q_post vr m'.
Proof using All.
  intros t m' vr H. fstartv MS.f_perform_air_quarter_step.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
    rename b1 into nb, b2 into bc, b3 into bf, A1 into Al1, A2 into Al2, A3 into Al3, M1 into mA1, M2 into mA2, M3 into mA end.
  assert (V1 := fr_alloc (fun _ _ => False) _ _ _ _ Al1). assert (V2 := fr_alloc (fun _ _ => False) _ _ _ _ Al2). assert (V3 := fr_alloc (fun _ _ => False) _ _ _ _ Al3).
  assert (Nn : ~ Mem.valid_block m nb) by (eapply Mem.fresh_block_alloc; exact Al1).
  assert (Nc : ~ Mem.valid_block m bc) by (intros K; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (fr_valid _ _ _ _ V1 K))).
  assert (Nf : ~ Mem.valid_block m bf) by (intros K; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (fr_valid _ _ _ _ V2 (fr_valid _ _ _ _ V1 K)))).
  assert (Nnc : nb <> bc) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (Ncf : bc <> bf) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_new_block _ _ _ _ _ Al2))).
  assert (Nnf : nb <> bf) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (fr_valid _ _ _ _ V2 (Mem.valid_new_block _ _ _ _ _ Al1)))).
  assert (Vn : Mem.valid_block mA nb) by exact (fr_valid _ _ _ _ V3 (fr_valid _ _ _ _ V2 (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (Vc : Mem.valid_block mA bc) by exact (fr_valid _ _ _ _ V3 (Mem.valid_new_block _ _ _ _ _ Al2)).
  assert (Vf : Mem.valid_block mA bf) by exact (Mem.valid_new_block _ _ _ _ _ Al3).
  assert (S0 : sfr mA).
  { eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; [ eapply fr_alloc; exact Al2 | eapply fr_alloc; exact Al3 ] ]. }
  assert (St : forall b, is_static ge b -> Mem.valid_block m b) by exact (w_st _ _ _ WO).
  assert (Vm : Mem.valid_block m bm) by exact (load_valid _ _ _ _ _ Lx). assert (Vi : Mem.valid_block m bi) by exact (load_valid _ _ _ _ _ Ix).
  assert (Ai : np bi mA).
  { repeat split; (eapply fr_keep; [ eapply fr_trans; [ exact V1 | eapply fr_trans; [ exact V2 | exact V3 ] ] | eassumption | intros i _ [] ]). }
  destruct Ai as (A0 & A4 & A8). clear V1 V2 V3 Al1 Al2.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (En : e ! MS._nextPos = Some (nb, tarray tfloat 3)) by reflexivity.
  assert (Ec : e ! MS._ceil = Some (bc, tptr (Tstruct MS._Surface noattr))) by reflexivity.
  assert (Ef : e ! MS._floor = Some (bf, tptr (Tstruct MS._Surface noattr))) by reflexivity.
  stp. stp. vk. rewrite En. evs.
  pcast. callee (res_f _ _ (p_cp PI)) m1 EV.
  eapply (cp_run ge HC Hcenv mA nb bi 0 0 x y1 z) in EV as (F1 & N0 & N4 & N8); [ | lia | lia | exact Vn | intros ->; exact (Nn Vi) | assumption .. ].
  assert (S1 : sfr m1) by (eapply sfr_step; [ exact S0 | exact F1 | intros b i (-> & _); right; exact Nn ]).
  assert (P1 : np nb m1) by (split; [ exact N0 | split; [ exact N4 | exact N8 ] ]).
  assert (Gc : Mem.valid_block m1 bc) by exact (fr_valid _ _ _ _ F1 Vc). assert (Gf : Mem.valid_block m1 bf) by exact (fr_valid _ _ _ _ F1 Vf).
  clear F1 N0 N4 N8 A0 A4 A8.
  stp. stp. stp. vk. rewrite En. evs. pcast. fcast. fcast. rewrite F50. callee (res_f _ _ (p_res PI)) m2 EV.
  apply (res_np m1 nb _ _ _ _ S1 P1 Nn Fy1 By1) in EV as (-> & S2 & P2 & L2). evs. stp.
  assert (Hc2 : Mem.valid_block m2 bc) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  assert (Hf2 : Mem.valid_block m2 bf) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  clear S1 P1 Gc Gf L2.
  stp. stp. stp. vk. rewrite En. evs. pcast. fcast. fcast. try rewrite F50. callee (res_f _ _ (p_res PI)) m3 EV.
  apply (res_np m2 nb _ _ _ _ S2 P2 Nn Fy2 By2) in EV as (-> & S3 & P3 & L3). evs. stp.
  assert (Hc3 : Mem.valid_block m3 bc) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  assert (Hf3 : Mem.valid_block m3 bf) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  clear S2 P2 Hc2 Hf2 L3. pose proof P3 as (N0 & N4 & N8).
  stp. stp. stp. stp. vk. rewrite En. evs. ldk. evs. stp. stp. vk. rewrite En. evs. ldk. evs. stp. stp. vk. rewrite En. evs. ldk. evs.
  stp. fcast. fcast. fcast. vk. rewrite Ef. evs. callee (res_f _ _ (p_ff PI)) m4 EV.
  match type of EV with eval_funcall _ _ _ _ _ _ _ ?r => assert (FL : LOW -> exists h, r = Vsingle h /\ lo h /\ exists b o, Mem.load Mint32 m4 bf 0 = Some (Vptr b o)) end.
  { intros (T & Ex & Ez & _ & By). pose proof EV as EV'. rewrite Ex, Ez in EV'. exact (floor_lo ge HC (p_ffl PI) bm m m3 bf WO (sfr_W _ S3) Nf Hf3 y1 _ _ _ T By EV'). }
  apply (ff_fr ge HC Hcenv bm (p_ffl PI) (p_fcl PI) (p_fc PI) m m3 bf 0 WO (sfr_W _ S3) Nf Hf3 ltac:(lia)) in EV as ((h1 & ->) & F4). evs. stp.
  assert (HL : LOW -> lo h1) by (intros LO; destruct (FL LO) as (h & Eh & Lh & _); injection Eh as ->; exact Lh).
  assert (FV : LOW -> exists b o, Mem.load Mint32 m4 bf 0 = Some (Vptr b o)) by (intros LO; destruct (FL LO) as (_ & _ & _ & K); exact K). clear FL.
  assert (P4 : np nb m4) by (apply (np_keep _ _ _ _ P3 F4); intros i [(E & _) | E]; [ exact (Nnf E) | exact (Nn (St _ E)) ]).
  assert (S4 : sfr m4) by (eapply sfr_step; [ exact S3 | exact F4 | intros b i [(-> & _) | E]; [ right; exact Nf | left; exact E ] ]).
  assert (Hc4 := fr_valid _ _ _ _ F4 Hc3). clear F4 N0 N4 N8 P3 S3 Hc3 Hf3.
  stp. stp. stp. vk. rewrite En. evs. pcast. fcast. vk. rewrite Ec. evs. callee (res_f _ _ (p_vfc PI)) m5 EV.
  apply (vfc_fr ge HC Hcenv bm (p_ffl PI) (p_fcl PI) (p_fc PI) m m4 bc 0 WO (sfr_W _ S4) Nc Hc4 ltac:(lia)) in EV. rename EV into F5. evs. stp.
  assert (P5 : np nb m5) by (apply (np_keep _ _ _ _ P4 F5); intros i [(E & _) | E]; [ exact (Nnc E) | exact (Nn (St _ E)) ]).
  assert (S5 : sfr m5) by (eapply sfr_step; [ exact S4 | exact F5 | intros b i [(-> & _) | E]; [ right; exact Nc | left; exact E ] ]).
  assert (FV5 : LOW -> exists b o, Mem.load Mint32 m5 bf 0 = Some (Vptr b o)).
  { intros LO. destruct (FV LO) as (b & o & K). exists b, o. eapply fr_keep; [ exact F5 | exact K | ]. intros i _ [(E & _) | E]; [ exact (Ncf (eq_sym E)) | exact (Nf (St _ E)) ]. }
  clear FV F5 P4 S4 Hc4. destruct P5 as (N0 & N4 & N8).
  stp. stp. stp. stp. vk. rewrite En. evs. ldk. evs. stp. stp. vk. rewrite En. evs. ldk. evs.
  stp. fcast. fcast. callee (res_f _ _ (p_wat PI)) m6 EV. apply (wat_same ge) in EV. subst m6. evs. stp.
  assert (B0 := sfr_bm _ _ _ _ S5 Lx). assert (B4 := sfr_bm _ _ _ _ S5 Ly). assert (B8 := sfr_bm _ _ _ _ S5 Lz).
  assert (Bv := sfr_bm _ _ _ _ S5 Lv). assert (Ba := sfr_bm _ _ _ _ S5 La).
  assert (Nb : nb <> bm) by (intros ->; exact (Nn Vm)). assert (Nb' : bm <> nb) by congruence.
  assert (Fb : bf <> bm) by (intros ->; exact (Nf Vm)). assert (Fb' : bm <> bf) by congruence.
  assert (Cb : bc <> bm) by (intros ->; exact (Nc Vm)).
  assert (MF : forall mf mk, Mem.free_list mk (blocks_of_env ge e) = Some mf -> fr FQ m5 mk ->
    Mem.load Mfloat32 mk bm 60 = Some (Vsingle x) -> Mem.load Mfloat32 mk bm 68 = Some (Vsingle z) ->
    fr FQ m mf /\ Mem.load Mfloat32 mf bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 mf bm 68 = Some (Vsingle z)
    /\ forall ch d w, Mem.load ch mk bm d = Some w -> Mem.load ch mf bm d = Some w).
  { intros mf mk Hf Fk K0 K8. apply fr_frees in Hf.
    assert (Kp : forall ch d w, Mem.load ch mk bm d = Some w -> Mem.load ch mf bm d = Some w).
    { intros ch d w L. eapply fr_keep; [ exact Hf | exact L | ]. intros i _ I. inb I; congruence. }
    split; [ | split; [ exact (Kp _ _ _ K0) | split; [ exact (Kp _ _ _ K8) | exact Kp ] ] ].
    apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact S5 ]; intros b i _ K; left; right; exact K | ].
    eapply fr_trans; [ eapply fr_impl; [ | exact Fk ]; intros b i _ K; left; exact K | ].
    eapply fr_impl; [ | exact Hf ]. intros b i _ I. inb I; subst; right; assumption. }
  clear S5 Lx Ly Lz Lv La Ix Iy Iz St. assert (Eg : e ! MS._vec3f_copy = None) by reflexivity. unfold e in MF. clearbody e.
  stp. pt 96. evs. intros m6 S6. carry S6.
  assert (FV6 : LOW -> exists b o, Mem.load Mint32 m6 bf 0 = Some (Vptr b o)).
  { intros LO. destruct (FV5 LO) as (b & o & K). exists b, o. rewrite (Mem.load_store_other _ _ _ _ _ _ S6) by (left; exact Fb). exact K. }
  clear FV5. stp. stp. stp. vk. rewrite Ef. evs. intros fv Efv. ofs Efv.
  assert (FV : LOW -> exists b o, fv = Vptr b o) by (intros LO; destruct (FV6 LO) as (b & o & K); rewrite K in Efv; injection Efv as <-; eauto). clear FV6 Efv.
  evs. stp. evs. apply (nul_b _ _ _ _ _ _ _ FV); [ intros NL | ].
  all: repeat q1; try fin Post MF m5.
  eapply wp_call_ev; [ exact Eg | ]. intros le vargs Ag Ev vr7 m7 (b7 & fd & t7 & Sb & Fb7 & EV).
  rewrite (res_f _ _ (p_cp PI) _ _ Sb Fb7) in EV. clear b7 fd Sb Fb7.
  match type of Ag with agree ?L _ => assert (Tm : le ! MS._m = Some (Vptr bm (Ptrofs.repr 0))) by (apply Ag; reflexivity) end.
  apply (cp_args _ _ _ _ _ En Tm) in Ev. subst vargs. clear Ag Tm.
  assert (Vm6 : Mem.valid_block m6 bm) by (eapply load_valid; eassumption).
  eapply (cp_run ge HC Hcenv m6 bm nb 60 0 x y1 z) in EV as (F7 & D0 & D4 & D8); [ | lia | lia | exact Vm6 | exact Nb' | assumption .. ].
  assert (F56 : fr FQ m5 m7).
  { eapply fr_trans; [ eapply fr_store; [ exact S6 | ] | eapply fr_impl; [ | exact F7 ] ].
    - cbn [size_chunk]. intros i Hi. left. split; [ reflexivity | lia ].
    - intros b i _ (-> & Hi). left. split; [ reflexivity | lia ]. }
  match goal with K : Mem.load Mfloat32 m6 bm 76 = _ |- _ => assert (Dv : Mem.load Mfloat32 m7 bm 76 = Some (Vsingle v)) by
    (eapply fr_keep; [ exact F7 | exact K | intros i Hi (_ & R); cbn [size_chunk] in Hi; lia ]) end.
  change (60 + 4) with 64 in D4. change (60 + 8) with 68 in D8.
  repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m7 => fail | _ => clear K end end.
  clear S6 F7 Vm6.
  assert (MF7 := fun mf mk Hf (Fk : fr FQ m7 mk) => MF mf mk Hf (fr_trans _ _ _ _ F56 Fk)). clear MF F56.
  repeat q1.
  fin Post MF7 m7.
Qed.
End Q.
