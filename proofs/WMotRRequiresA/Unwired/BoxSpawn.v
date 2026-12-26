(* ======================================================================= *)
(* BoxSpawn.v -- the exclamation box's two spawning actions, cut at their    *)
(* spawns.                                                                   *)
(*   hid_run, del_run   the callees that write only the box's own slot       *)
(*   star_run   exclamation_box_spawn_contents' store for a star: raw 1 |= *)
(*              1 << 14, a bit that does not move the box                    *)
(*   act1_run   intangible; at timer 0 one spawn_object and a model; then    *)
(*              perhaps action 2 and a model                                 *)
(*   act4_run   the four spawning calls (contents, mist, triangles, sound),  *)
(*              then action 5 and hidden (still live), or action 4 and      *)
(*              marked for deletion, its second byte at least 3              *)
(* I: what a spawn asks of a memory; K: what a walked callee keeps (at least *)
(* the running object, its cells 116 .. 140 and 144 .. 392); R: what the action keeps.   *)
(* SpawnHold.SpW and WRel give them in BoxNat.                               *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers save_file behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require LinkBox.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
Import ListNotations.
Local Open Scope Z_scope.

(* the star's branch of exclamation_box_spawn_contents *)
Notation OB1 := (tptr (Tstruct BA._Object noattr)).
Notation RAW1 t := (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar t OB1) (Tstruct BA._Object noattr)) BA._rawData (Tunion BA.__764 noattr))
  BA._asU32 (tarray tuint 80)) (Econst_int (Int.repr 1) tint) (tptr tuint)) tuint).
Definition STB : statement := Ssequence (Sset BA._t'4 (Evar BA._gCurrentObject OB1)) (Ssequence (Sset BA._t'5 (Evar BA._gCurrentObject OB1))
  (Ssequence (Sset BA._t'6 (RAW1 BA._t'5))
    (Sassign (RAW1 BA._t'4) (Ebinop Oor (Etempvar BA._t'6 tuint) (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 14) tint) tint) tuint)))).
Lemma stb_eq : STB = LinkBox.then_s (LinkBox.snd_s (LinkBox.fst_s (LinkBox.snd_s (LinkBox.snd_s (LinkBox.snd_s (LinkBox.snd_s (LinkBox.snd_s LinkBox.BR))))))).
Proof. reflexivity. Qed.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Notation Pdl := (fun d : Z => 116 <= d < 118).
Definition Pow (d : Z) : Prop := 2 <= d < 4 \/ 156 <= d < 160 \/ 332 <= d < 336.

Theorem hid_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_hide) [] t m' vr -> fr (RG Pvs) m m'.
Proof. intros m t m' vr Lc H. pose proof (fr_refl (RG Pvs) m) as F. fstart OH.f_cur_obj_hide. g2. all: unfold Post; evs; assumption. Qed.
Theorem del_run : forall m t m' vr, eval_funcall function_entry2 ge m (Internal OH.f_obj_mark_for_deletion) [Vptr Ob (Ptrofs.repr oo)] t m' vr ->
  fr (RG Pdl) m m' /\ exists g, Mem.load Mint16signed m' Ob (oo + 116) = Some (Vint g) /\ Int.and g (Int.repr 48) = Int.zero.
Proof. intros m t m' vr H. pose proof (fr_refl (RG Pdl) m) as F. fstart OH.f_obj_mark_for_deletion. g2. all: unfold Post; evs; split; [ assumption | eexists; split; [ kept | reflexivity ] ]. Qed.

Theorem star_run : forall m le t le' m' out, cur m -> exec_stmt function_entry2 ge empty_env le m STB t le' m' out ->
  exists v, Mem.store Mint32 m Ob (oo + 140) v = Some m' /\ forall f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) -> v = Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 14))).
Proof.
  intros m le t le' m' out Lc H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  assert (W : wp ge empty_env STB (fun _ _ m2 => exists v, Mem.store Mint32 m Ob (oo + 140) v = Some m2 /\
    forall f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) -> v = Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 14)))) [] m).
  { unfold STB. g3. intros v E. ofs E. replace (oo + 136 + 0 + 4 * 1) with (oo + 140) in E by lia.
    assert (Fin : forall w m2, Mem.store Mint32 m Ob (oo + 140) w = Some m2 -> (forall f, v = Vint f -> w = Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 14)))) ->
      exists v0, Mem.store Mint32 m Ob (oo + 140) v0 = Some m2 /\ forall f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) -> v0 = Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 14)))).
    { intros w m2 S0 X. exists w. split; [ exact S0 | intros f L; apply X; congruence ]. }
    destruct v; repeat (first [ stp | progress (unfold vK at 1; evs) | gl | orr | (split; [ reflexivity | ]) | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
    all: intros mx Sx; ofs Sx; replace (oo + 136 + 0 + 4 * 1) with (oo + 140) in Sx by lia; apply (Fin _ _ Sx); intros g0 Ef; first [ discriminate Ef | injection Ef as <-; reflexivity ]. }
  destruct (W le t le' m' out) as (_ & _ & Q); [ intros x v E; discriminate E | exact H | exact Q ].
Qed.

Hypothesis Fitn : is_fn ge OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Fhid : is_fn ge OH._cur_obj_hide OH.f_cur_obj_hide.
Hypothesis Fdel : is_fn ge OH._obj_mark_for_deletion OH.f_obj_mark_for_deletion.
Hypothesis Fsf : is_fn ge BA._save_file_get_flags save_file.f_save_file_get_flags.
Hypothesis Rsf : forall m t m' vr, eval_funcall function_entry2 ge m (Internal save_file.f_save_file_get_flags) [] t m' vr -> m' = m.
Variables fmd fsp fcn fms ftr fsn : function.
Hypothesis Fmd : is_fn ge OH._cur_obj_set_model fmd.
Hypothesis Fsp : is_fn ge OH._spawn_object fsp.
Hypothesis Fcn : is_fn ge BA._exclamation_box_spawn_contents fcn.
Hypothesis Fms : is_fn ge BA._spawn_mist_particles_variable fms.
Hypothesis Ftr : is_fn ge BA._spawn_triangle_break_particles ftr.
Hypothesis Fsn : is_fn ge BA._create_sound_spawner fsn.

Variable I : mem -> Prop.
Variables K R : mem -> mem -> Prop.
Hypothesis Rr : forall a, R a a.
Hypothesis Rt : forall a b c, R a b -> R b c -> R a c.
Hypothesis Rk : forall a b, K a b -> R a b.
Hypothesis Row : forall a b, fr (RG Pow) a b -> I a -> I b /\ R a b.
Hypothesis Rdl : forall a b, fr (RG Pdl) a b -> (exists g, Mem.load Mint16signed b Ob (oo + 116) = Some (Vint g) /\ Int.and g (Int.repr 48) = Int.zero) -> I a -> I b /\ R a b.
Hypothesis Kc : forall a b, K a b -> cur a -> cur b.
Hypothesis Kl : forall a b ch d v, K a b -> 116 <= d /\ d + size_chunk ch <= 140 \/ 144 <= d /\ d + size_chunk ch <= 392 -> Mem.load ch a Ob (oo + d) = Some v -> Mem.load ch b Ob (oo + d) = Some v.
Variables rb tb : block.
Hypothesis Srb : Genv.find_symbol ge BA._bhvRotatingExclamationMark = Some rb.
Hypothesis Stb : Genv.find_symbol ge BA._sExclamationBoxContents = Some tb.
Hypothesis Ksp : forall m v1 v2 t m' vr, I m ->
  eval_funcall function_entry2 ge m (Internal fsp) [v1; v2; Vptr rb Ptrofs.zero] t m' vr -> I m' /\ K m m'.
Hypothesis Kcn : forall m v t m' vr, I m ->
  eval_funcall function_entry2 ge m (Internal fcn) [Vptr tb Ptrofs.zero; v] t m' vr -> I m' /\ K m m'.
Hypothesis Kms : forall m v1 v2 v3 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fms) [v1; v2; v3] t m' vr -> I m' /\ K m m'.
Hypothesis Ktr : forall m v1 v2 v3 v4 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal ftr) [v1; v2; v3; v4] t m' vr -> I m' /\ K m m'.
Hypothesis Ksn : forall m v1 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fsn) [v1] t m' vr -> I m' /\ K m m'.

Hypothesis Kmd : forall m v1 t m' vr, I m -> eval_funcall function_entry2 ge m (Internal fmd) [v1] t m' vr -> I m' /\ K m m'.

(* after a walked callee: I, R from m on, and the known loads *)
Ltac trl m0 mc mx tac := repeat match goal with L : Mem.load ?ch mc Ob ?z = Some ?v |- _ =>
    lazymatch goal with _ : Mem.load ch mx Ob z = Some v |- _ => fail | _ => assert (Mem.load ch mx Ob z = Some v) by (tac L) end end.
Ltac wk E := match type of E with I ?mx /\ K ?mc ?mx => let I' := fresh "Im" in let K' := fresh "Km" in destruct E as (I' & K');
  match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _ |- _ =>
    pose proof (Rt _ _ _ R0 (Rk _ _ K')); pose proof (Kc _ _ K' C0);
    trl m0 mc mx ltac:(fun L => apply (Kl _ _ _ _ _ K'); [ cbn [size_chunk]; lia | exact L ]); clear R0 end end; evs.
(* after an own-slot run *)
Ltac ow F := match type of F with fr _ ?mc ?mx => 
  match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _, I0 : I mc |- _ =>
    let I' := fresh "Im" in let K' := fresh "Rm" in let W := fresh in assert (W : fr (RG Pow) mc mx) by (refine (fr_impl _ _ _ _ _ F); unfold Rg, Ptg, Pvs, Pow; intros ? ? _ (? & ?); split; [ assumption | lia ]); destruct (Row mc mx W I0) as (I' & K'); clear W;
    pose proof (Rt _ _ _ R0 K'); pose proof (cur_fr _ _ _ Nco _ _ _ F C0);
    trl m0 mc mx ltac:(fun L => apply (fr_keep _ _ _ _ _ _ _ F L); unfold Rg, Ptg, Pvs; cbn [size_chunk]; intros ? ? (? & ?); lia); clear R0 end end; evs.
(* a store into the own slot *)
Ltac stw := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let F := fresh "F" in assert (F : fr (RG (fun d => 332 <= d < 336)) mc m1') by (eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg; intros; split; [ reflexivity | num ] ]);
    let L := fresh "L" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as L; cbn [Val.load_result] in L;
    replace z with (oo + 332) in L by lia;
    match goal with R0 : R ?m0 mc, C0 : Mem.load Mint32 mc bco 0 = _, I0 : I mc |- _ =>
    let I' := fresh "Im" in let K' := fresh "Rm" in let W := fresh in assert (W : fr (RG Pow) mc m1') by (refine (fr_impl _ _ _ _ _ F); unfold Rg, Pow; intros ? ? _ (? & ?); split; [ assumption | lia ]); destruct (Row mc m1' W I0) as (I' & K'); clear W;
    pose proof (Rt _ _ _ R0 K'); pose proof (cur_fr _ _ _ Nco _ _ _ F C0);
    trl m0 mc m1' ltac:(fun L => apply (fr_keep _ _ _ _ _ _ _ F L); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia); clear R0 end end; evs.
Ltac csp := lazymatch goal with |- forall v, sem_cast (Vptr ?b ?o) _ _ _ = Some v -> _ => 
  let p := fresh "p" in let E := fresh "Ep" in intros p E; change (Some (Vptr b o) = Some p) in E; injection E as <- end.
Ltac gw := repeat (first [ stp | csp | progress (unfold vK at 1; evs) | gl | ldk | ldu | orr | (split; [ reflexivity | ]) | stw | progress anyv | apply cond_any | glu | unk | match goal with |- if ?c then _ else _ => destruct c end ]; rewrite ?add_repr; cbn [Z.add]; evs).

Theorem act1_run : forall m t0 t m' vr g6, at_lid Ob bco oo m 1 t -> I m -> Mem.load Mint16signed m Ob (oo + 116) = Some g6 ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_1) [] t0 m' vr ->
  I m' /\ R m m' /\ exists a', (a' = 1 \/ a' = 2) /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')) /\ Mem.load Mint16signed m' Ob (oo + 116) = Some g6.
Proof.
  intros m t0 t m' vr g6 (Lc & La & Lt) HI L6 H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (Rr m) as R0. fstart BA.f_exclamation_box_act_1. gw.
  callee Fitn m1 EV1. apply (itn_run ge Hcenv Ob bco oo Sco Hoo Nco) in EV1; [ | exact Lc ]. ow EV1. gw.
  all: try (callee Fsp m2 EV2; apply Ksp in EV2; [ | assumption ]; wk EV2; gw; callee Fmd m3 EV3; apply Kmd in EV3; [ | assumption ]; wk EV3; gw).
  all: callee Fsf m4 EV4; apply Rsf in EV4; subst m4; evs; gw.
  all: try (callee Fmd m5 EV5; apply Kmd in EV5; [ | assumption ]; wk EV5; gw).
  all: unfold Post; evs; split; [ assumption | split; [ assumption | ] ]; first [ exists 2; split; [ right; reflexivity | split; assumption ] | exists 1; split; [ left; reflexivity | split; assumption ] ].
Qed.
(* the byte's test: the load and the verdict kept *)
Ltac ldp := lazymatch goal with |- forall v, Mem.load _ _ _ _ = Some v -> _ => let p := fresh "p" in let E := fresh "Ep" in intros p E; ofs E end.
Ltac cle := match goal with |- bop _ _ Ole _ _ ?v _ _ => is_var v; destruct v; evs; try (let E := fresh in intros ? E; cbn in E; discriminate E) end.
Ltac gwp := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | ldp | cle ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem act4_run : forall m t0 t m' vr g6, at_lid Ob bco oo m 4 t -> I m -> Mem.load Mint16signed m Ob (oo + 116) = Some g6 ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_4) [] t0 m' vr ->
  I m' /\ R m m' /\ exists a', (a' = 4 /\ (exists p, Mem.load Mint32 m' Ob (oo + 324) = Some (Vint p) /\ 3 <= Int.signed p)
      \/ a' = 5 /\ Mem.load Mint16signed m' Ob (oo + 116) = Some g6 /\ exists p, Mem.load Mint32 m' Ob (oo + 324) = Some (Vint p) /\ Int.signed p <= 2)
    /\ Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr a')).
Proof.
  intros m t0 t m' vr g6 (Lc & La & Lt) HI L6 H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (Rr m) as R0. fstart BA.f_exclamation_box_act_4. gw.
  callee Fcn m1 EV1. apply Kcn in EV1; [ | assumption ]. wk EV1. gw.
  callee Fms m2 EV2. apply Kms in EV2; [ | assumption ]. wk EV2. gw.
  callee Ftr m3 EV3. apply Ktr in EV3; [ | assumption ]. wk EV3. gw.
  callee Fsn m4 EV4. apply Ksn in EV4; [ | assumption ]. wk EV4. gwp.
  match goal with E : Mem.load Mint32 m4 Ob (oo + 136 + 0 + 4 * 47) = Some (Vint ?i) |- _ => replace (oo + 136 + 0 + 4 * 47) with (oo + 324) in E by lia; rename E into Ep; rename i into p end.
  rewrite negb_involutive. destruct (Int.lt (Int.repr 2) p) eqn:El; gw.
  - assert (Pp : 3 <= Int.signed p).
    { unfold Int.lt in El. destruct (zlt (Int.signed (Int.repr 2)) (Int.signed p)) as [Q | Q]; [ | discriminate El ]. change (Int.signed (Int.repr 2)) with 2 in Q. lia. }
    callee Fdel m5 EV5. apply del_run in EV5. destruct EV5 as (F5 & G5).
    match goal with R0 : R m m4, I0 : I m4, L0 : Mem.load Mint32 m4 Ob (oo + 332) = _ |- _ =>
      destruct (Rdl _ _ F5 G5 I0) as (I5 & R5); pose proof (Rt _ _ _ R0 R5) as R6;
      assert (L5 : Mem.load Mint32 m5 Ob (oo + 332) = Some (Vint (Int.repr 4))) by (apply (fr_keep _ _ _ _ _ _ _ F5 L0); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia) end.
    assert (P5 : Mem.load Mint32 m5 Ob (oo + 324) = Some (Vint p)) by (apply (fr_keep _ _ _ _ _ _ _ F5 Ep); unfold Rg; cbn [size_chunk]; intros ? ? (? & ?); lia).
    unfold Post; evs. split; [ assumption | split; [ assumption | exists 4; split; [ left; split; [ reflexivity | exists p; exact (conj P5 Pp) ] | assumption ] ] ].
  - assert (Pp : Int.signed p <= 2).
    { unfold Int.lt in El. destruct (zlt (Int.signed (Int.repr 2)) (Int.signed p)) as [Q | Q]; [ discriminate El | ]. change (Int.signed (Int.repr 2)) with 2 in Q. lia. }
    callee Fhid m5 EV5. apply (hid_run) in EV5; [ | assumption ]. ow EV5.
    unfold Post; evs. split; [ assumption | split; [ assumption | exists 5; split; [ right; split; [ reflexivity | split; [ assumption | exists p; split; assumption ] ] | assumption ] ] ].
Qed.
End B.
