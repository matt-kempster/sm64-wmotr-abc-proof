(* ======================================================================= *)
(* QStep.v -- perform_air_quarter_step(m, intendedPos, 0) in ACT_SPAWN_NO_    *)
(* SPIN_AIRBORNE keeps x and z when intendedPos has Mario's x and z and no   *)
(* wall of that cell pushes (StepCalls.quiet).                               *)
(*   qs_run   the run: pos x, z are what they were; the landing result is 1; *)
(*            otherwise y is the old or the intended one, vel y the old or 0  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario math_util mario_step level_update.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfXf SurfVerts LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls.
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

(* a call whose arguments are read by hand *)
Lemma wp_call_ev : forall ge e opt g targs tres cc al (Q : post) L m, e ! g = None ->
  (forall le vargs, agree L le -> eval_exprlist ge e le m al targs vargs -> forall vres m', calls ge g vargs m vres m' ->
     Q Out_normal (match opt with Some x => up x vres L | None => L end) m') ->
  wp ge e (Scall opt (Evar g (Tfunction targs tres cc)) al) Q L m.
Proof.
  intros ge e opt g targs tres cc al Q L m He H le t le' m' out A X. inv X.
  match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
  exists (match opt with Some x => up x vres L | None => L end). split.
  - destruct opt; [ exact (agree_up _ _ _ _ A) | exact A ].
  - match goal with E : eval_exprlist _ _ _ _ _ _ _ |- _ => apply (H _ _ A E) end.
    match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
    match goal with E : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E; [ congruence | ] end.
    match goal with E : deref_loc _ _ _ _ _ _ |- _ => inv E; cbn in *; try discriminate end.
    eexists _, _, _. eauto.
Qed.
(* an array read as a pointer *)
Lemma lv_arr : forall ge e le m a ty n v (P : block -> ptrofs -> Prop), typeof a = tarray ty n ->
  match a with Efield _ _ _ | Evar _ _ => True | _ => False end ->
  (forall b o bf, eval_lvalue ge e le m a b o bf -> bf = Full /\ P b o) -> eval_expr ge e le m a v -> exists b o, v = Vptr b o /\ P b o.
Proof.
  intros ge e le m a ty n v P T Sh LV H. destruct H; try contradiction. destruct (LV _ _ _ H) as (-> & K). rewrite T in H0.
  inv H0; match goal with A : access_mode _ = _ |- _ => try discriminate A end. eauto.
Qed.

Section Q.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis FWC : forall m bd x y0 z oy r t m' vr,
  Mem.load Mfloat32 m bd 0 = Some (Vsingle x) -> Mem.load Mfloat32 m bd 4 = Some (Vsingle y0) ->
  Mem.load Mfloat32 m bd 8 = Some (Vsingle z) -> Mem.load Mfloat32 m bd 12 = Some (Vsingle oy) ->
  Mem.load Mfloat32 m bd 16 = Some (Vsingle r) -> Float32.cmp Cle r f50 = true -> clean ge m x (Float32.add y0 oy) z r ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_wall_collisions) [Vptr bd (Ptrofs.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ fr (fun b i => b = bd /\ 22 <= i < 24 \/ numcalls ge b i) m m'.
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

Ltac vk := unfold vK; evs.
Ltac flat := change Archi.ptr64 with false in *; cbv iota in *.
Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Ltac keepst S := match type of S with Mem.store Mfloat32 _ ?b ?z (Vsingle ?f) = Some ?m' =>
    assert (Mem.load Mfloat32 m' b z = Some (Vsingle f)) by exact (Mem.load_store_same _ _ _ _ _ _ S) | _ => idtac end; carry S.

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
Ltac gt d := eapply (get_g ge _ bm MS._m _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm _ bm MS._m); [ vm_compute; reflexivity | assumption ] | exact I | reflexivity | lia | clo; reflexivity | ].
Ltac gte d0 i := eapply (get_g ge _ bm MS._m _ (d0 + 4 * i)); [ intros ? ? ? ? ? ?; eapply (el_lv ge Hcm _ bm MS._m); [ vm_compute; reflexivity | lia | lia | assumption ] | exact I | reflexivity | lia | clo; reflexivity | ].
Ltac pt d := eapply (put_g ge Hcenv _ bm MS._m _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm _ bm MS._m); [ vm_compute; reflexivity | assumption ] | reflexivity | lia | clo; reflexivity | ].
Ltac pte d0 i := eapply (put_g ge Hcenv _ bm MS._m _ (d0 + 4 * i)); [ intros ? ? ? ? ? ?; eapply (el_lv ge Hcm _ bm MS._m); [ vm_compute; reflexivity | lia | lia | assumption ] | reflexivity | lia | clo; reflexivity | ].

(* closed integer tests *)
Ltac ck := repeat match goal with |- context [Int.eq ?a ?b] =>
  let r := eval vm_compute in (Int.eq a b) in lazymatch r with true => idtac | false => idtac end; change (Int.eq a b) with r end; cbn [negb andb orb]; evs.
Ltac mk d w := match goal with K : Mem.load _ ?mm ?b d = Some w |- _ => idtac end.
Ltac gkn := let v := fresh "v" in let E := fresh "E" in intros v E;
  match type of E with Mem.load _ _ _ ?z = _ => let z' := eval vm_compute in z in change z with z' in E end;
  match goal with K : Mem.load ?ch ?m ?b ?z = Some _ |- _ => match type of E with Mem.load ch m b z = _ => rewrite K in E; injection E as <- end end; evs.
Ltac zst S := match type of S with Mem.store _ _ _ ?z _ = _ => let z' := eval vm_compute in z in change z with z' in S end.
Ltac bv := let b := fresh "b" in let E := fresh "E" in intros b E;
  match type of E with bool_val (Vint ?i) _ _ = _ => change (Some (negb (Int.eq i Int.zero)) = Some b) in E;
    let r := eval vm_compute in (negb (Int.eq i Int.zero)) in change (negb (Int.eq i Int.zero)) with r in E end; injection E as <-; cbv iota.
Ltac any1 := lazymatch goal with
  | |- cst _ _ _ _ _ => first [ apply cst_any; intros ? ]
  | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros ?
  | |- cond _ _ _ _ _ => apply cond_any
  | |- forall v, sem_binary_operation _ Oshl _ _ _ _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.shl (Int.repr 1) (Int.repr 16))) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ Oand (Vint ?a) _ (Vint ?b) _ _ = Some v -> _ =>
      let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.and a b)) = Some v) in E; injection E as <-; evs
  | |- forall v, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v, sem_cast (Vsingle _) _ _ _ = Some v -> _ => fcast
  | |- forall b, bool_val (Vint _) _ _ = Some b -> _ => bv
  | |- forall m', Mem.store _ _ _ _ _ = Some m' -> _ => let m1 := fresh "ms" in let S := fresh "S" in intros m1 S; zst S; keepst S
  | |- _ /\ _ => split
  end; evs.
Ltac fq := repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end; frs;
  left; (split; [ reflexivity | cbn [size_chunk] in *; lia ]).
Ltac fin P MF m5 := lazymatch goal with |- wp _ _ (Sreturn _) _ _ _ => stp; unfold P; evs end; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf;
  match type of Hf with Mem.free_list ?mk _ = _ =>
    let Q1 := fresh "Q" in let Q2 := fresh "Q" in let Q3 := fresh "Q" in let Q4 := fresh "Q" in
    let G := fresh "G" in assert (G : fr FQ m5 mk) by fq; destruct (MF mf mk Hf G ltac:(eassumption) ltac:(eassumption)) as (Q1 & Q2 & Q3 & Q4);
    split; [ exact Q1 | split; [ exact Q2 | split; [ exact Q3 | ] ] ];
    first [ left; reflexivity
          | right; split; [ first [ left; reflexivity | right; reflexivity ] | do 2 eexists; split; [ | split; [ | split ] ]; [ .. | apply Q4; eassumption | apply Q4; eassumption ]; auto ] ] end.
Ltac q1 := lazymatch goal with
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Evar MS._nextPos _) _ _) _)) _ _ _ =>
      stp; vk; match goal with K : ?e ! MS._nextPos = Some _ |- _ => rewrite K end; evs; ldk; evs
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ MS._vel _) _ _) _)) _ _ _ => gte 72 1; gkn
  | |- wp _ _ (Sset _ (Efield _ MS._action _)) _ _ _ => gt 12; gkn
  | |- wp _ _ (Sset _ (Efield _ _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sset _ (Evar _ _)) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign (Ederef (Ebinop Oadd (Efield _ MS._pos _) (Econst_int (Int.repr ?i) _) _) _) _) _ _ _ => pte 60 i; evs
  | |- wp _ _ (Sassign (Ederef (Ebinop Oadd (Efield _ MS._vel _) (Econst_int (Int.repr ?i) _) _) _) _) _ _ _ => pte 72 i; evs
  | |- wp _ _ (Sassign (Efield _ MS._floor _) _) _ _ _ => pt 104; evs
  | |- wp _ _ (Sassign (Efield _ MS._floorHeight _) _) _ _ _ => pt 112; evs
  | |- wp _ _ (Scall _ _ _) _ _ _ => fail
  | |- wp _ _ (Sreturn _) _ _ _ => fail
  | |- wp _ _ _ _ _ _ => stp; ck
  | |- _ => any1
  end.

Variables (m : mem) (bi : block) (x y0 y1 z v : float32).
Hypothesis WO : world m.
Hypothesis QU : quiet m x z.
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

Definition q_post (vr : val) (m' : mem) : Prop :=
  fr FQ m m' /\ Mem.load Mfloat32 m' bm 60 = Some (Vsingle x) /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z)
  /\ (vr = Vint (Int.repr 1) \/ (vr = Vint (Int.repr 0) \/ vr = Vint (Int.repr 2)) /\ exists y v', (y = y0 \/ y = y1) /\ (v' = v \/ v' = f0)
      /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) /\ Mem.load Mfloat32 m' bm 76 = Some (Vsingle v')).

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
Lemma res_np : forall mk nb oy t m' vr, sfr mk -> np nb mk -> ~ Mem.valid_block m nb -> F32 (Float32.add y1 oy) = true ->
  eval_funcall function_entry2 ge mk (Internal mario.f_resolve_and_return_wall_collisions) [Vptr nb (Ptrofs.repr 0); Vsingle oy; Vsingle f50] t m' vr ->
  vr = Vint (Int.repr 0) /\ sfr m' /\ np nb m' /\ Ple (Mem.nextblock mk) (Mem.nextblock m').
Proof using WO QU FWC PI HC Hcenv.
  intros mk nb oy t m' vr S N Nn Fy EV. pose proof N as (N0 & N4 & N8).
  assert (GN : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> is_static ge bn).
  { intros bn E. exists SC._gNumCalls. split; [ | exact E ]. unfold ff_statics. cbn [In]. auto. }
  eapply (res_stay ge HC Hcenv FWC (p_fwc PI) mk nb 0 x y1 z oy f50) in EV; [ | lia | assumption .. | | | | ].
  - destruct EV as (-> & F & A & B & C). split; [ reflexivity | ]. split; [ | split; [ split; [ exact A | split; [ exact B | exact C ] ] | exact (proj1 F) ] ].
    eapply sfr_step; [ exact S | exact F | ]. intros b i [(-> & _) | K]; [ right; exact Nn | left; exact (GN _ K) ].
  - vm_compute. reflexivity.
  - exact (tr_lists ge bm m mk WO (sfr_W _ S)).
  - intros bn E. split; [ exact (fr_valid _ _ _ _ S (w_st _ _ _ WO _ (GN _ E))) | intros ->; exact (Nn (w_st _ _ _ WO _ (GN _ E))) ].
  - apply (quiet_clean ge); [ exact (tr_quiet ge bm m mk WO (sfr_W _ S) _ _ QU) | exact Fy | vm_compute; reflexivity | vm_compute; reflexivity ].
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
  apply (res_np m1 nb _ _ _ _ S1 P1 Nn Fy1) in EV as (-> & S2 & P2 & L2). evs. stp.
  assert (Hc2 : Mem.valid_block m2 bc) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  assert (Hf2 : Mem.valid_block m2 bf) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  clear S1 P1 Gc Gf L2.
  stp. stp. stp. vk. rewrite En. evs. pcast. fcast. fcast. try rewrite F50. callee (res_f _ _ (p_res PI)) m3 EV.
  apply (res_np m2 nb _ _ _ _ S2 P2 Nn Fy2) in EV as (-> & S3 & P3 & L3). evs. stp.
  assert (Hc3 : Mem.valid_block m3 bc) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  assert (Hf3 : Mem.valid_block m3 bf) by (unfold Mem.valid_block in *; eapply Plt_Ple_trans; eassumption).
  clear S2 P2 Hc2 Hf2 L3. pose proof P3 as (N0 & N4 & N8).
  stp. stp. stp. stp. vk. rewrite En. evs. ldk. evs. stp. stp. vk. rewrite En. evs. ldk. evs. stp. stp. vk. rewrite En. evs. ldk. evs.
  stp. fcast. fcast. fcast. vk. rewrite Ef. evs. callee (res_f _ _ (p_ff PI)) m4 EV.
  apply (ff_fr ge HC Hcenv bm (p_ffl PI) (p_fcl PI) (p_fc PI) m m3 bf 0 WO (sfr_W _ S3) Nf Hf3 ltac:(lia)) in EV as ((h1 & ->) & F4). evs. stp.
  assert (P4 : np nb m4) by (apply (np_keep _ _ _ _ P3 F4); intros i [(E & _) | E]; [ exact (Nnf E) | exact (Nn (St _ E)) ]).
  assert (S4 : sfr m4) by (eapply sfr_step; [ exact S3 | exact F4 | intros b i [(-> & _) | E]; [ right; exact Nf | left; exact E ] ]).
  assert (Hc4 := fr_valid _ _ _ _ F4 Hc3). clear F4 N0 N4 N8 P3 S3 Hc3 Hf3.
  stp. stp. stp. vk. rewrite En. evs. pcast. fcast. vk. rewrite Ec. evs. callee (res_f _ _ (p_vfc PI)) m5 EV.
  apply (vfc_fr ge HC Hcenv bm (p_ffl PI) (p_fcl PI) (p_fc PI) m m4 bc 0 WO (sfr_W _ S4) Nc Hc4 ltac:(lia)) in EV. rename EV into F5. evs. stp.
  assert (P5 : np nb m5) by (apply (np_keep _ _ _ _ P4 F5); intros i [(E & _) | E]; [ exact (Nnc E) | exact (Nn (St _ E)) ]).
  assert (S5 : sfr m5) by (eapply sfr_step; [ exact S4 | exact F5 | intros b i [(-> & _) | E]; [ right; exact Nc | left; exact E ] ]).
  clear F5 P4 S4 Hc4. destruct P5 as (N0 & N4 & N8).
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
  repeat q1; try fin Post MF m5.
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
  let vt := fresh "vt" in let Et := fresh "Et" in intros vt Et; change (Some (Vint Int.zero) = Some vt) in Et; injection Et as <-.
  repeat q1. fin Post MF7 m7.
Qed.
End Q.
