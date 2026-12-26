(* ======================================================================= *)
(* OrientFoot.v -- what obj_orient_graph writes, over the real bodies.       *)
(*   set_fr, norm_fr, cross_fr   the vec3f helpers write only the block of   *)
(*               their first argument (any offset)                          *)
(*   align_fr    mtxf_align_terrain_normal: the blocks of dest and upDir     *)
(*   orient_run  obj_orient_graph: the slot's throwMatrix, gGfxPoolEnd and   *)
(*               the block it points into                                    *)
(*   alloc_run   alloc_display_list: gGfxPoolEnd, which stays in its block;  *)
(*               the result is NULL or a pointer into that block             *)
(* sqrtf changes no memory: a hypothesis (TRUST 3.5).                        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require math_util memory surface_collision obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require RenderAnim.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls.
Import ListNotations.
Module MU := math_util.
Module GM := SM64.Generated.memory.
Module OB := obj_behaviors.
Local Open Scope Z_scope.

(* ---- 1. the block of an address, whatever the offset ---- *)
Section PB.
Variables (ge : genv) (e : env).
Definition PB (le : temp_env) (m : mem) (a : expr) (b : block) : Prop := forall v, eval_expr ge e le m a v -> exists o, v = Vptr b o.
Definition ptrs (t : type) : bool := match t with Tpointer _ _ | Tarray _ _ _ => true | _ => false end.
Lemma pb_temp : forall le m t ty b o, le ! t = Some (Vptr b o) -> PB le m (Etempvar t ty) b.
Proof. intros le m t ty b o L v H. apply RenderAnim.ev_temp in H. rewrite L in H. injection H as <-. eauto. Qed.
Lemma ref_val : forall le m a b v, (forall b' o' bf, eval_lvalue ge e le m a b' o' bf -> b' = b) -> access_mode (typeof a) = By_reference ->
  match a with Evar _ _ | Ederef _ _ => True | _ => False end -> eval_expr ge e le m a v -> exists o, v = Vptr b o.
Proof.
  intros le m a b v L AM Sh K. destruct a; try contradiction; cbn [typeof] in AM; inv K; cbn [typeof] in *;
    match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (L _ _ _ X); subst; inv X end;
    match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D end; try congruence; eauto.
Qed.
Lemma pb_loc : forall le m x ty b ty', e ! x = Some (b, ty') -> access_mode ty = By_reference -> PB le m (Evar x ty) b.
Proof.
  intros le m x ty b ty' L AM v H. refine (ref_val le m (Evar x ty) b v _ AM I H).
  intros b' o' bf K. inv K; congruence.
Qed.
Lemma lvb_deref : forall le m A ty b b' o' bf, PB le m A b -> eval_lvalue ge e le m (Ederef A ty) b' o' bf -> b' = b.
Proof. intros le m A ty b b' o' bf P K. inv K. match goal with X : eval_expr _ _ _ _ _ _ |- _ => apply P in X as (o & X) end. congruence. Qed.
Lemma pb_arr : forall le m A ty b, PB le m A b -> access_mode ty = By_reference -> PB le m (Ederef A ty) b.
Proof. intros le m A ty b P AM v H. refine (ref_val le m (Ederef A ty) b v _ AM I H). intros b' o' bf K. exact (lvb_deref _ _ _ _ _ _ _ _ P K). Qed.
Lemma pb_add : forall le m A i ty b, PB le m A b -> ptrs (typeof A) = true -> typeof i = tint -> PB le m (Ebinop Oadd A i ty) b.
Proof.
  intros le m A i ty b P TA Ti v H. inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ A _ |- _ => apply P in K as (o & ->) end.
  match goal with K : sem_binary_operation _ _ _ _ ?w _ _ = _ |- _ => rewrite Ti in K; destruct (typeof A); try discriminate TA; destruct w; cbn in K; try discriminate K; injection K as <-; eauto end.
Qed.
Lemma wp_asgb : forall a1 a2 b (Q : post) L m, (forall le, agree L le -> forall b' o' bf, eval_lvalue ge e le m a1 b' o' bf -> b' = b) ->
  (forall m', fr (fun b' _ => b' = b) m m' -> Q Out_normal L m') -> wp ge e (Sassign a1 a2) Q L m.
Proof.
  intros a1 a2 b Q L m B H le t le' m' out A X. inv X. exists L. split; [ exact A | ]. apply H.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => pose proof (B _ A _ _ _ K); subst end.
  match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => apply BodyFrame.al_gen in K as (U & N & _) end.
  split; [ rewrite N; apply Ple_refl | ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b' i (_ & K) _. exact K.
Qed.
(* the first argument of a call, a pointer *)
Lemma arg1 : forall le m a al t targs vs b, PB le m a b -> ptrs (typeof a) = true ->
  eval_exprlist ge e le m (a :: al) (Tpointer t noattr :: targs) vs -> exists o vs', vs = Vptr b o :: vs'.
Proof.
  intros le m a al t targs vs b P TA H. inv H. match goal with K : eval_expr _ _ _ _ a _ |- _ => apply P in K as (o & ->) end.
  match goal with K : sem_cast _ _ _ _ = _ |- _ => destruct (typeof a); try discriminate TA; cbn in K; injection K as <- end; eauto.
Qed.
End PB.
(* L's known temps give the block *)
Ltac pbk := lazymatch goal with
  | |- PB _ _ _ _ (Etempvar _ _) _ => eapply pb_temp; match goal with A : agree _ _ |- _ => apply A end; clo; reflexivity
  | |- PB _ _ _ _ (Evar _ _) _ => eapply pb_loc; [ eassumption || reflexivity | reflexivity ]
  | |- PB _ _ _ _ (Ederef _ _) _ => apply pb_arr; [ pbk | reflexivity ]
  | |- PB _ _ _ _ (Ebinop Oadd _ _ _) _ => apply pb_add; [ pbk | reflexivity | reflexivity ] end.
Ltac asb := eapply wp_asgb; [ let le := fresh "le" in let A := fresh "A" in intros le A ? ? ?; apply lvb_deref; pbk | ].

Section FOOT.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hsq : forall va m v m', calls ge MU._sqrtf va m v m' -> m' = m.
Notation evf := (eval_funcall function_entry2 ge).

(* ---- 2. the vec3f helpers ---- *)
(* the shadow of `dest` holds bd's pointer; m0 is the entry *)
Definition sh (m0 : mem) (bd bF : block) (o : ptrofs) (mk : mem) : Prop :=
  fr (fun b _ => b = bd \/ ~ Mem.valid_block m0 b) m0 mk /\ Mem.load Mint32 mk bF 0 = Some (Vptr bd o).
Lemma sh_step : forall m0 bd bF o mk m', sh m0 bd bF o mk -> bF <> bd -> fr (fun b _ => b = bd) mk m' -> sh m0 bd bF o m'.
Proof.
  intros m0 bd bF o mk m' (F & L) N K. split.
  - eapply fr_trans; [ exact F | ]. eapply fr_impl; [ | exact K ]. intros b i _ ->. left. reflexivity.
  - apply (fr_keep _ _ _ _ _ _ _ K L). intros i _. exact N.
Qed.
Ltac vshadow f := fstartv f;
  match goal with Al : Mem.alloc ?m 0 _ = (?M, ?bF), Vd : Mem.valid_block ?m ?bd |- _ =>
    let NF := fresh "NF" in let Nd := fresh "Nd" in
    assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al);
    assert (Nd : bF <> bd) by (intros ->; exact (NF Vd));
    stp; stp; vk; split; [ reflexivity | ]; evs; let m1 := fresh "mp" in let S := fresh "S" in intros m1 S; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S;
    match type of S with Mem.store _ _ _ _ (Vptr _ ?o) = _ => let Sh := fresh "Sh" in
      assert (Sh : sh m bd bF o m1) by (split;
        [ eapply fr_trans; [ eapply fr_alloc; exact Al | apply (fr_store _ _ _ _ _ _ _ S); intros; right; exact NF ]
        | exact (Mem.load_store_same _ _ _ _ _ _ S) ]) end; clear S end.
Ltac vgo := repeat lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ (Evar _ _)) _ _ _ => stp; vk; let v := fresh "v" in let E := fresh "E" in intros v E; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E;
      match goal with Sh : sh _ _ _ _ _ |- _ => rewrite (proj2 Sh) in E end; injection E as <-; evs
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => asb; let m1 := fresh "m" in let K := fresh "K" in intros m1 K;
      match goal with Sh : sh _ _ _ _ _, Nd : _ <> _ |- _ => let Z := fresh "Z" in pose proof (sh_step _ _ _ _ _ _ Sh Nd K) as Z; clear Sh K; rename Z into Sh end; evs
  | |- wp _ _ (Scall _ _ _) _ _ _ => apply wp_call_ev; [ reflexivity | ]; let C := fresh "C" in intros ? ? _ _ ? ? C; apply Hsq in C; subst; evs
  | |- _ => progress evs end.
Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Ltac vend := stp; vk; uP; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf; apply fr_frees in Hf;
  apply fr_new; eapply fr_trans; [ match goal with Sh : sh _ _ _ _ _ |- _ => exact (proj1 Sh) end | ];
  eapply fr_impl; [ | exact Hf ]; let I := fresh "I" in intros ? ? _ I; inb I; subst; right; assumption.

Theorem set_fr : forall m bd o a b c t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_set) [Vptr bd o; a; b; c] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o a b c t m' vr Vd H. vshadow MU.f_vec3f_set. vgo. vend. Qed.
Theorem norm_fr : forall m bd o t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_normalize) [Vptr bd o] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o t m' vr Vd H. vshadow MU.f_vec3f_normalize. vgo. vend. Qed.
Theorem cross_fr : forall m bd o a b t m' vr, Mem.valid_block m bd -> evf m (Internal MU.f_vec3f_cross) [Vptr bd o; a; b] t m' vr -> fr (fun b _ => b = bd) m m'.
Proof. intros m bd o a b t m' vr Vd H. vshadow MU.f_vec3f_cross. vgo. vend. Qed.

(* ---- 3. mtxf_align_terrain_normal ---- *)
Lemma res_f : forall id f, resolves_to ge id f -> forall b fd, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof. intros id f R b fd S F. cbn [Genv.find_funct] in F. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [ | congruence ]. exact (R b fd S F). Qed.
Definition a_pins : Prop := resolves_to ge MU._vec3f_set MU.f_vec3f_set /\ resolves_to ge MU._vec3f_normalize MU.f_vec3f_normalize
  /\ resolves_to ge MU._vec3f_cross MU.f_vec3f_cross.
(* the memory so far: X written, and what was allocated is still valid *)
Definition so (X : reg) (m0 mA mk : mem) : Prop := fr (fun b i => X b i \/ ~ Mem.valid_block m0 b) m0 mk /\ Ple (Mem.nextblock mA) (Mem.nextblock mk).
Lemma so_step : forall (X F : reg) m0 mA mk m', so X m0 mA mk -> fr F mk m' -> (forall b i, F b i -> X b i \/ ~ Mem.valid_block m0 b) -> so X m0 mA m'.
Proof.
  intros X F m0 mA mk m' (A & B) K I. split; [ | eapply Ple_trans; [ exact B | exact (proj1 K) ] ].
  eapply fr_trans; [ exact A | ]. eapply fr_impl; [ | exact K ]. intros b i _. exact (I b i).
Qed.
Lemma so_val : forall X m0 mA mk b, so X m0 mA mk -> Mem.valid_block mA b -> Mem.valid_block mk b.
Proof. intros X m0 mA mk b (_ & B) V. unfold Mem.valid_block in *. eapply Plt_Ple_trans; eassumption. Qed.
Ltac inx := let E := fresh "E" in intros ? ? E; repeat match type of E with _ \/ _ => destruct E as [E | E] end; subst; first [ right; assumption | left; auto ].
Ltac step K := match goal with S0 : so ?X ?m0 ?mA ?mk |- _ => match type of K with fr _ mk ?m' =>
  let Z := fresh "Z" in assert (Z : so X m0 mA m') by (refine (so_step X _ m0 mA mk _ S0 K _); inx); clear S0 K; rename Z into S0 end end.
Ltac call1 R T := apply wp_call_ev; [ reflexivity | ];
  let A := fresh "A" in let Ev := fresh "Ev" in let C := fresh "C" in let vr := fresh "vr" in let m1 := fresh "m" in intros ? ? A Ev vr m1 C;
  let o := fresh "o" in let vs := fresh "vs" in let E := fresh "E" in
  match type of Ev with eval_exprlist ?g0 ?e0 ?l0 ?mm0 (?a :: _) _ _ => let P := fresh "P" in
    eassert (P : PB g0 e0 l0 mm0 a _) by pbk; pose proof (arg1 _ _ _ _ _ _ _ _ _ _ P eq_refl Ev) as (o & vs & E); clear P end;
  subst; repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end;
  let b := fresh "b" in let fd := fresh "fd" in let t := fresh "t" in let F1 := fresh "F1" in let F2 := fresh "F2" in
  destruct C as (b & fd & t & F1 & F2 & C); rewrite (res_f _ _ R _ _ F1 F2) in C; clear F1 F2;
  apply T in C; [ | match goal with S0 : so _ _ _ _ |- _ => apply (so_val _ _ _ _ _ S0); assumption end ]; step C; evs.
Ltac av := repeat lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => asb; let m1 := fresh "m" in let K := fresh "K" in intros m1 K; step K; evs end.

Hypothesis AP : a_pins.
Theorem align_fr : forall m bd od bu ou vp vy t m' vr, Mem.valid_block m bd -> Mem.valid_block m bu ->
  evf m (Internal MU.f_mtxf_align_terrain_normal) [Vptr bd od; Vptr bu ou; vp; vy] t m' vr -> fr (fun b _ => b = bd \/ b = bu) m m'.
Proof.
  intros m bd od bu ou vp vy t m' vr Vd Vu H. destruct AP as (R1 & R2 & R3). fstartv MU.f_mtxf_align_terrain_normal.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2), A3 : Mem.alloc ?M2 0 _ = (?M3, ?b3) |- _ =>
    rename b1 into x1; rename b2 into x2; rename b3 into x3; rename A1 into Al1; rename A2 into Al2; rename A3 into Al3; rename M3 into mA; rename M1 into ma1; rename M2 into ma2 end.
  assert (S0 : so (fun b _ => b = bd \/ b = bu) m mA mA).
  { split; [ | apply Ple_refl ]. eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; eapply fr_alloc; eassumption ]. }
  assert (N1 : ~ Mem.valid_block m x1) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al1).
  assert (N2 : ~ Mem.valid_block m x2) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))).
  assert (N3 : ~ Mem.valid_block m x3) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al3 (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V)))).
  assert (V3 : Mem.valid_block mA x3) by exact (Mem.valid_new_block _ _ _ _ _ Al3).
  assert (V2 : Mem.valid_block mA x2) by exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (Mem.valid_new_block _ _ _ _ _ Al2)).
  assert (V1 : Mem.valid_block mA x1) by exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_new_block _ _ _ _ _ Al1))).
  assert (Vd' : Mem.valid_block mA bd) by exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ Vd))).
  assert (Vu' : Mem.valid_block mA bu) by exact (Mem.valid_block_alloc _ _ _ _ _ Al3 _ (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ Vu))).
  clear Al1 Al2 Al3. av. call1 R1 set_fr.
  stp. call1 R2 norm_fr. stp. call1 R3 cross_fr. stp. call1 R2 norm_fr. stp. call1 R3 cross_fr. stp. call1 R2 norm_fr. av.
  uP. intros mf Hf. apply fr_frees in Hf. apply fr_new. eapply fr_trans; [ exact (proj1 S0) | ].
  eapply fr_impl; [ | exact Hf ]. intros bb i _ I. inb I; subst; right; assumption.
Qed.

(* ---- 4. alloc_display_list ---- *)
Lemma if_any : forall e c a b (Q : post) L m, wp ge e a Q L m -> wp ge e b Q L m -> wp ge e (Sifthenelse c a b) Q L m.
Proof. intros e c a b Q L m Ha Hb le t le' m' out A X. inv X. match goal with X : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [ exact (Ha _ _ _ _ _ A X) | exact (Hb _ _ _ _ _ A X) ] end. Qed.
Lemma sub_blk : forall m b o w v, sem_binary_operation ge Osub (Vptr b o) (tptr tuchar) w tuint m = Some v -> exists o', v = Vptr b o'.
Proof. intros m b o w v H. destruct w; cbn in H; try discriminate H. injection H as <-. eauto. Qed.
Lemma sub_bop : forall m b o w (K : val -> Prop), (forall o', K (Vptr b o')) -> bop ge m Osub (tptr tuchar) tuint (Vptr b o) w K.
Proof.
  intros m b o w K H. assert (G : forall v, sem_binary_operation ge Osub (Vptr b o) (tptr tuchar) w tuint m = Some v -> K v)
    by (intros v E; apply sub_blk in E as (o' & ->); apply H). destruct w; exact G.
Qed.
Theorem alloc_run : forall m bpe bg o va t m' vr, Genv.find_symbol ge GM._gGfxPoolEnd = Some bpe -> Mem.load Mint32 m bpe 0 = Some (Vptr bg o) ->
  evf m (Internal GM.f_alloc_display_list) [va] t m' vr ->
  fr (fun b _ => b = bpe) m m' /\ (exists o', Mem.load Mint32 m' bpe 0 = Some (Vptr bg o')) /\ (vr = Vint Int.zero \/ exists o', vr = Vptr bg o').
Proof.
  intros m bpe bg o va t m' vr Sg L H. fstart GM.f_alloc_display_list.
  stp. stp. evs. stp. apply wp_seta. intros sz. evs. stp. stp. stp. vk. gl. evs. intros v E.
  change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E. rewrite L in E. injection E as <-. evs.
  stp. apply wp_seta. intros hd. evs. apply if_any.
  - stp. stp. stp. vk. gl. evs. intros v E. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E. rewrite L in E. injection E as <-. evs.
    stp. vk. gl. split; [ reflexivity | ]. evs. apply sub_bop. intros o'. evs. intros m1 S. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S.
    assert (L1 : Mem.load Mint32 m1 bpe 0 = Some (Vptr bg o')) by exact (Mem.load_store_same _ _ _ _ _ _ S).
    assert (F1 : fr (fun b _ => b = bpe) m m1) by (apply (fr_store _ _ _ _ _ _ _ S); intros; reflexivity).
    stp. vk. gl. evs. intros v E. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in E. rewrite L1 in E. injection E as <-. evs.
    stp. evs. uP. split; [ exact F1 | split; eauto ].
  - stp. stp. evs. uP. split; [ apply fr_refl | split; eauto ].
Qed.

(* ---- 5. obj_orient_graph ---- *)
Lemma null_if : forall e x T a b (Q : post) L m, fnd L x = Some (Vint Int.zero) -> wp ge e a Q L m ->
  wp ge e (Sifthenelse (Ebinop Oeq (Etempvar x (tptr T)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) a b) Q L m.
Proof.
  intros e x T a b Q L m F Ha le t le' m' out A X. inv X.
  match goal with K : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RenderAnim.ev_binop in K as (v2 & v3 & K1 & K2 & K3) end.
  apply RenderAnim.ev_temp in K1. rewrite (A _ _ F) in K1. injection K1 as <-.
  inv K2; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
  match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K; [ | match goal with K' : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K' end ] end.
  match goal with K : sem_cast _ _ _ _ = _ |- _ => change (Some (Vint Int.zero) = Some v3) in K; injection K as <- end.
  match type of K3 with _ = Some ?w => change (Some Vtrue = Some w) in K3 end. injection K3 as <-.
  match goal with K : bool_val _ _ _ = Some ?bb |- _ => change (Some true = Some bb) in K; injection K as <- end.
  match goal with K : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => exact (Ha _ _ _ _ _ A K) end.
Qed.
Hypothesis Ral : resolves_to ge GM._alloc_display_list GM.f_alloc_display_list.
Hypothesis Rag : resolves_to ge MU._mtxf_align_terrain_normal MU.f_mtxf_align_terrain_normal.
Theorem orient_run : forall m pool oo bpe bg o nx ny nz t m' vr, 0 <= oo -> oo + 608 <= 4294967295 ->
  Genv.find_symbol ge GM._gGfxPoolEnd = Some bpe -> Mem.load Mint32 m bpe 0 = Some (Vptr bg o) -> Mem.valid_block m bg -> Mem.valid_block m pool ->
  bg <> bpe -> pool <> bpe ->
  evf m (Internal OB.f_obj_orient_graph) [Vptr pool (Ptrofs.repr oo); nx; ny; nz] t m' vr ->
  fr (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m m' /\ exists o', Mem.load Mint32 m' bpe 0 = Some (Vptr bg o').
Proof.
  intros m pool oo bpe bg o nx ny nz t m' vr O1 O2 Sg L Vg Vp Ngp Npp H. fstartv OB.f_obj_orient_graph.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
    rename b1 into x1; rename b2 into x2; rename A1 into Al1; rename A2 into Al2; rename M2 into mA; rename M1 into ma1 end.
  assert (S0 : so (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m mA mA).
  { split; [ | apply Ple_refl ]. eapply fr_trans; eapply fr_alloc; eassumption. }
  assert (N1 : ~ Mem.valid_block m x1) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al1).
  assert (N2 : ~ Mem.valid_block m x2) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ Al2 (Mem.valid_block_alloc _ _ _ _ _ Al1 _ V))).
  assert (V2 : Mem.valid_block mA x2) by exact (Mem.valid_new_block _ _ _ _ _ Al2).
  assert (V1 : Mem.valid_block mA x1) by exact (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_new_block _ _ _ _ _ Al1)).
  assert (Vg' : Mem.valid_block mA bg) by exact (Mem.valid_block_alloc _ _ _ _ _ Al2 _ (Mem.valid_block_alloc _ _ _ _ _ Al1 _ Vg)).
  assert (LA : exists o', Mem.load Mint32 mA bpe 0 = Some (Vptr bg o')).
  { exists o. eapply Mem.load_alloc_other; [ exact Al2 | ]. eapply Mem.load_alloc_other; [ exact Al1 | exact L ]. }
  assert (Vb : Mem.valid_block m bpe) by exact (load_valid _ _ _ _ _ L).
  assert (P1 : x1 <> bpe) by (intros ->; exact (N1 Vb)). assert (P2 : x2 <> bpe) by (intros ->; exact (N2 Vb)).
  clear Al1 Al2 L.
  assert (Fin : forall mk, so (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m mA mk -> (exists o', Mem.load Mint32 mk bpe 0 = Some (Vptr bg o')) ->
    forall mf, Mem.free_list mk [(x1, 0, 12); (x2, 0, 12)] = Some mf ->
    fr (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m mf /\ exists o', Mem.load Mint32 mf bpe 0 = Some (Vptr bg o')).
  { intros mk (S1 & _) (o' & L1) mf Hf. apply fr_frees in Hf. cbn [map fst In] in Hf. split.
    - apply fr_new. eapply fr_trans; [ exact S1 | ]. eapply fr_impl; [ | exact Hf ]. intros bb i _ [<- | [<- | []]]; right; assumption.
    - exists o'. apply (fr_keep _ _ _ _ _ _ _ Hf L1). intros i _ [E | [E | []]]; congruence. }
  Ltac fin1 Fin := uP; let mf := fresh "mf" in let Hf := fresh "Hf" in intros mf Hf; eapply Fin; [ eassumption | eassumption | exact Hf ].
  stp. stp. apply wp_seta. intros v8. evs. apply if_any; [ stp; fin1 Fin | ]. stp.
  stp. stp. apply wp_seta. intros v7. evs. apply if_any; [ stp; fin1 Fin | ]. stp.
  stp. stp. apply wp_call_ev; [ reflexivity | ]. intros le va _ Ev w m1 (bf & fd & t1 & F1 & F2 & C).
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end. rewrite (res_f _ _ Ral _ _ F1 F2) in C. clear F1 F2.
  destruct LA as (oA & LA). destruct (alloc_run _ _ _ _ _ _ _ _ Sg LA C) as (K & LA1 & W). clear C LA.
  step K. evs. stp. evs.
  destruct W as [-> | (ow & ->)].
  { stp. apply null_if; [ clo; reflexivity | ]. stp. fin1 Fin. }
  Ltac stL K := match goal with LA : exists o', Mem.load Mint32 ?mk ?bpe 0 = Some (Vptr ?bg o') |- _ => match type of K with fr _ mk ?m' =>
    let Z := fresh "Z" in assert (Z : exists o', Mem.load Mint32 m' bpe 0 = Some (Vptr bg o'))
      by (let o := fresh "o" in let L := fresh "L" in destruct LA as (o & L); exists o; apply (fr_keep _ _ _ _ _ _ _ K L); let E := fresh "E" in intros ? _ E; intuition congruence);
    clear LA; rename Z into LA end end; step K.
  Ltac og := repeat lazymatch goal with
    | |- wp _ _ (Ssequence _ _) _ _ _ => stp
    | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
    | |- wp _ _ (Sassign (Ederef _ _) _) _ _ _ => asb; let m1 := fresh "m" in let K := fresh "K" in intros m1 K; stL K; evs end.
  stp. apply if_any; [ stp; fin1 Fin | ]. stp. og.
  apply wp_call_ev; [ reflexivity | ]. intros lx va A Ev vx my C.
  match type of Ev with eval_exprlist ?g0 ?e0 ?l0 ?mm0 (?a1 :: ?a2 :: _) _ _ =>
    assert (PA : PB g0 e0 l0 mm0 a1 bg) by pbk; assert (PC : PB g0 e0 l0 mm0 a2 x2) by pbk end.
  pose proof (arg1 _ _ _ _ _ _ _ _ _ _ PA eq_refl Ev) as (o1 & vs & Eq1).
  inversion Ev as [| ? ? ? ? ? ? ? _ _ Ev2]; subst. match goal with Y : _ :: _ = Vptr bg o1 :: vs |- _ => injection Y as -> ->  | _ => idtac end.
  pose proof (arg1 _ _ _ _ _ _ _ _ _ _ PC eq_refl Ev2) as (o2 & vs2 & Eq2). subst.
  repeat match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end.
  destruct C as (bf' & fd' & t2 & F1 & F2 & C). rewrite (res_f _ _ Rag _ _ F1 F2) in C. clear F1 F2 PA PC.
  apply align_fr in C; [ | apply (so_val _ _ _ _ _ S0); assumption .. ]. stL C. evs.
  stp. split; [ reflexivity | ]. evs. intros mz S. rewrite !padd_repr in S. rewrite Ptrofs.unsigned_repr in S by num.
  assert (K3 : fr (fun b i => b = pool /\ oo + 80 <= i < oo + 84) my mz)
    by (apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi; split; [ reflexivity | lia ]).
  clear S. match goal with LA : exists o', Mem.load Mint32 my bpe 0 = Some (Vptr bg o') |- _ => destruct LA as (o3 & L3) end.
  assert (L4 : exists o', Mem.load Mint32 mz bpe 0 = Some (Vptr bg o')) by (exists o3; apply (fr_keep _ _ _ _ _ _ _ K3 L3); intros ? _ (E & _); congruence).
  assert (S1 := so_step _ _ _ _ _ _ S0 K3 ltac:(intros ? ? (-> & ?); left; right; auto)). evs. fin1 Fin.
Qed.
End FOOT.
