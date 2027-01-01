(* Copy of DryActSpawn.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActSpawn.v's own mask has the bit. *)
(* FireActSpawn.v -- play_sound_and_spawn_particles keeps FireActSound.Iv in both modes of FireAct.disp_dry. *)
(* Its water arm is dead in mode KA (the sound word is not the water sound); in mode KX any number in particleFlags is allowed. *)
(* Every other statement is covered by the check (run_ok). *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound FireActOne FireAct.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf.
From SM64.Proofs Require LptBody.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Definition FN : function := mario.f_play_sound_and_spawn_particles.
Definition AL : list av := [AP 0; AN; AN].
Definition TS : tenv := infer RET FN AL.
Definition fst_s (s : statement) := match s with Ssequence a _ => a | _ => s end.
Definition snd_s (s : statement) := match s with Ssequence _ b => b | _ => s end.
Definition S7 : statement := fst_s (fst_s (fn_body FN)).
Definition IFS : statement := snd_s (fst_s (fn_body FN)).
Definition REST : statement := snd_s (fn_body FN).
Definition cond (s : statement) : expr := match s with Sifthenelse c _ _ => c | _ => Econst_int Int.zero Ctypesdefs.tint end.
Definition th (s : statement) := match s with Sifthenelse _ a _ => a | _ => s end.
Definition el (s : statement) := match s with Sifthenelse _ _ b => b | _ => s end.
Definition A13 : statement := th (th IFS).
Definition A12 : statement := el (th IFS).
Definition MSt : type := Tstruct mario._MarioState noattr.
Definition mfe (f : ident) : expr := Efield (Ederef (Etempvar mario._m (Ctypesdefs.tptr MSt)) MSt) f Ctypesdefs.tuint.
Lemma body_eq : fn_body FN = Ssequence (Ssequence S7 (Sifthenelse (cond IFS) (Sifthenelse (cond (th IFS)) A13 A12) (el IFS))) REST.
Proof. reflexivity. Qed.
Lemma s7_eq : S7 = Sset mario._t'7 (mfe mario._terrainSoundAddend).
Proof. reflexivity. Qed.
Lemma cond_eq : cond IFS = Ebinop Oeq (Etempvar mario._t'7 Ctypesdefs.tuint) (Ebinop Oshl (Econst_int (Int.repr 2) Ctypesdefs.tint) (Econst_int (Int.repr 16) Ctypesdefs.tint) Ctypesdefs.tint) Ctypesdefs.tint.
Proof. reflexivity. Qed.
Definition arm (x : ident) (n : int) : statement := Ssequence (Sset x (mfe mario._particleFlags)) (Sassign (mfe mario._particleFlags)
  (Ebinop Oor (Etempvar x Ctypesdefs.tuint) (Ebinop Oshl (Econst_int (Int.repr 1) Ctypesdefs.tint) (Econst_int n Ctypesdefs.tint) Ctypesdefs.tint) Ctypesdefs.tuint)).
Lemma a13_eq : A13 = arm mario._t'13 (Int.repr 12) /\ A12 = arm mario._t'12 (Int.repr 8).
Proof. split; reflexivity. Qed.
Definition ckS (s : statement) : res := ck W0 RET AN [] TS s.
Definition parts : list statement := [S7; el IFS; REST; fst_s A13; fst_s A12].
Definition PCL : calls := Eval vm_compute in cls W0 (flat_map (fun s => cl (ckS s)) parts).
Lemma pcl_ok : forallb (fun c => good_c W0 PCL c && negb (memi (fst c) LV)) PCL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma parts_ok : forallb (fun s => match pb (ckS s) with [] => true | _ => false end && forallb (inl PCL) (cl (ckS s))) parts = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ts_c : gt TS mario._m = AP 0 /\ les TS (fn_params FN) AL = true /\ RET SPWN AL = AT /\ fbody SPWN = Some FN.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma fo_c : fo mario._MarioState mario._terrainSoundAddend = Some 20 /\ fo mario._MarioState mario._particleFlags = Some 8.
Proof. split; vm_compute; reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol G mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol G mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol G interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol G mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok G SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Section M.
Variable mk : Z.
Variable K : mem -> Prop.
Hypothesis Mo : (mk = 6496 /\ K = FireActOne.KA bm rb) \/ (mk = 0 /\ exists x, K = FireActOne.KX bm x).
Notation xs := (exec_stmt function_entry2 G empty_env).
Notation Iv := (FireActSound.Iv lp bm gb ab tb rb yx SafeB mk K).
Notation TT := (FireActSound.TT lp bm gb ab tb rb yx SafeB mk).
Notation EE := (FireActSound.EE lp bm gb ab tb rb SafeB).
Lemma Hmk : mk = 6496 \/ mk = 0.
Proof using Mo. destruct Mo as [(E & _) | (E & _)]; auto. Qed.
Lemma Kst0 : FireActOne.Kst bm rb W0 K.
Proof using Mo. destruct Mo as [(_ & ->) | (_ & x & ->)]; [ exact (FireActOne.ka0 bm rb) | exact (FireActOne.kx0 bm rb x) ]. Qed.
Lemma ee0 : EE [] empty_env.
Proof. intros x. cbn. apply PTree.gempty. Qed.
Lemma pok : forall f l, In (f, l) PCL -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W0 RET fn l (RET f l)) = [] /\ forall c, In c (cl (ckf W0 RET fn l (RET f l))) -> In c PCL) \/ FireActSound.FG lp bm gb ab tb rb yx SafeB mk K RET f l fd.
Proof using All.
  intros f l I0 fd R. pose proof (fa _ _ _ _ pcl_ok I0) as Q. cbv beta in Q. apply andb_prop in Q as (Q & N). cbn [fst] in N. apply negb_true_iff in N.
  destruct (good_t W0 PCL f l Q N) as (fn & Fb & A & B). left. exists fn. split; [ exact (fb_res lp H12 f fn Fb fd R) | exact (conj A B) ].
Qed.
Lemma part : forall s, In s parts -> forall le m t le' m' out, xs le m s t le' m' out -> TT TS le -> Iv m -> Iv m' /\ TT TS le'.
Proof using All.
  intros s Is le m t le' m' out X HT I0. pose proof (fa _ _ _ _ parts_ok Is) as Q. cbv beta in Q. apply andb_prop in Q as (Q1 & Q2).
  destruct (proj1 (run_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W0 (or_introl eq_refl) K Kst0 HQ RET (fun c => In c PCL) pok) _ _ _ _ _ _ _ _ X [] TS AN ee0 HT I0) as (A & B & _); [ | exact (conj A B) ].
  split; [ unfold ckS in Q1; destruct (pb (ck W0 RET AN [] TS s)); [ reflexivity | discriminate Q1 ] | intros c Hc; exact (inl_t _ _ (fa _ _ _ _ Q2 Hc)) ].
Qed.
Lemma mf_lv : forall f d le m b o bf, fo mario._MarioState f = Some d -> TT TS le -> eval_lvalue G empty_env le m (mfe f) b o bf -> b = bm /\ o = Ptrofs.repr d /\ bf = Full.
Proof using H12.
  intros f d le m b o bf F HT L. unfold mfe in L. inv L; [ | match goal with Z : typeof _ = Tunion _ _ |- _ => discriminate Z end ].
  match goal with Z : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv Z end. match goal with Z : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Z end.
  match goal with Z : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Z' end ] end.
  match goal with Z : le ! mario._m = Some _ |- _ => pose proof (proj1 (HT _ _ Z) _ _ eq_refl) as X end. rewrite (proj1 ts_c) in X. cbn [pc] in X.
  match goal with Z : deref_loc _ _ _ _ _ _ |- _ => inv Z; try match goal with Y : access_mode _ = _ |- _ => discriminate Y end end.
  match goal with Z : typeof _ = Tstruct _ _ |- _ => cbn [typeof] in Z; injection Z as <- <- end.
  match goal with Z : field_offset _ _ _ = _, Y : _ ! _ = Some _ |- _ => destruct (fo_ok lp H12 _ _ _ _ _ _ F Y Z) as (-> & ->) end.
  destruct X as (Eb & Eo). split; [ exact Eb | split; [ | reflexivity ] ]. rewrite Eo, radd. reflexivity.
Qed.
Lemma arm_ok : mk = 0 -> forall x n, In (fst_s (arm x n)) parts -> forall le m t le' m' out, xs le m (arm x n) t le' m' out -> TT TS le -> Iv m -> Iv m' /\ TT TS le'.
Proof using All.
  intros M0. assert (AD0 : forall p, DPm mk (Vint p)) by (intros p; eexists; split; [ reflexivity | rewrite M0; apply Int.and_zero ]). clear M0.
  intros x n Ip le m t le' m' out X HT I0. unfold arm in X. inv X; [ | match goal with Z : xs _ _ (Sset _ _) _ _ _ _ |- _ => exact (part _ Ip _ _ _ _ _ _ Z HT I0) end ].
  match goal with Z : xs _ _ (Sset _ _) _ _ _ _ |- _ => destruct (part _ Ip _ _ _ _ _ _ Z HT I0) as (I1 & T1); clear Z end.
  match goal with Z : xs _ _ (Sassign _ _) _ _ _ _ |- _ => inv Z end. split; [ | exact T1 ].
  match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (mf_lv _ _ _ _ _ _ _ (proj2 fo_c) T1 Z) as (-> & -> & ->) end.
  match goal with Z : eval_expr _ _ _ _ (Ebinop Oor _ _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Z' end ] end.
  match goal with Z : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct ((fun A B C => andor32 _ _ _ _ _ _ _ _ A B C Z) eq_refl eq_refl (or_intror eq_refl)) as (p & q & -> & -> & ->) end.
  match goal with Z : sem_cast _ _ _ _ = Some _ |- _ => destruct ((fun A B => cast32 _ _ _ _ _ A B Z) eq_refl eq_refl) as (-> & _) end.
  match goal with Z : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Z end.
  match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. match goal with Z : Mem.storev _ _ _ _ = _ |- _ => rename Z into St end. cbn [Mem.storev] in St. change (Ptrofs.unsigned (Ptrofs.repr 8)) with 8 in St.
  eapply (iv_store8 lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W0 (or_introl eq_refl) K Kst0 HQ); [ exact St | apply AD0 | exact I1 ].
Qed.
Lemma water_dead : mk = 6496 -> forall le m t le1 m1 out v b, xs le m S7 t le1 m1 out -> TT TS le -> Iv m -> eval_expr G empty_env le1 m1 (cond IFS) v -> bool_val v (typeof (cond IFS)) m1 = Some b -> b = false.
Proof using All.
  intros M0 le m t le1 m1 out v b X HT I0 E B. destruct Mo as [(_ & EK) | (E0 & _)]; [ | rewrite M0 in E0; discriminate E0 ]. clear M0.
  destruct I0 as (_ & _ & _ & Km & _). rewrite EK in Km. destruct Km as ((i & Li & Ni) & _).
  rewrite s7_eq in X. inv X. match goal with Z : eval_expr _ _ _ _ (mfe _) _ |- _ => inv Z end.
  match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (mf_lv _ _ _ _ _ _ _ (proj1 fo_c) HT Z) as (-> & -> & ->) end.
  match goal with Z : deref_loc _ _ _ _ _ _ |- _ => inv Z; try match goal with Y : access_mode _ = _ |- _ => discriminate Y end end.
  match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. match goal with Z : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Z; change (Ptrofs.unsigned (Ptrofs.repr 20)) with 20 in Z; rewrite Li in Z; injection Z as <- end.
  rewrite cond_eq in E, B. cbn [typeof] in B. inv E; [ | match goal with Z' : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Z' end ].
  match goal with Z : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply LptBody.tempvar_val in Z; rewrite PTree.gss in Z; injection Z as <- end.
  match goal with Z : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Z' end ] end.
  repeat match goal with Z : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Z' end ] end.
  match goal with Z : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => apply FirePf.shl16 in Z; subst end.
  match goal with Z : sem_binary_operation _ Oeq _ _ _ _ _ = Some ?w |- _ => change (Some (Val.of_bool (Int.eq i (Int.shl (Int.repr 2) (Int.repr 16)))) = Some w) in Z; injection Z as <- end.
  change (Int.shl (Int.repr 2) (Int.repr 16)) with FirePf.WSND in B. rewrite (Int.eq_false _ _ Ni) in B. cbn in B. injection B as <-. reflexivity.
Qed.
Theorem spawn_fg : forall fd, resolves lp SPWN fd -> FireActSound.FG lp bm gb ab tb rb yx SafeB mk K RET SPWN AL fd.
Proof using All.
  intros fd R vs m t m' vr Ev F I0. pose proof (fb_res lp H12 SPWN FN (proj2 (proj2 (proj2 ts_c))) fd R) as ->.
  split; [ | rewrite (proj1 (proj2 (proj2 ts_c))); split; [ intros; exact I | discriminate ] ].
  inv Ev. match goal with Z : function_entry2 _ _ _ _ _ _ _ |- _ => inv Z end.
  match goal with Z : alloc_variables _ _ _ _ _ _ |- _ => change (fn_vars FN) with (@nil (ident * type)) in Z; inv Z end.
  match goal with Fr : Mem.free_list _ _ = Some _ |- _ => change (blocks_of_env G empty_env) with (@nil (block * Z * Z)) in Fr; inv Fr end.
  match goal with B : bind_parameter_temps _ _ _ = Some ?L |- _ => assert (HT : TT TS L) end.
  { eapply (bind_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W0 (or_introl eq_refl) K Kst0 HQ RET (fun c => In c PCL) pok TS); [ exact (proj1 (proj2 ts_c)) | exact F | eassumption | apply undef_ok ]. }
  match goal with X : exec_stmt _ _ _ _ _ (fn_body FN) _ _ _ _ |- _ => rewrite body_eq in X; rename X into X0 end.
  assert (P1 : In S7 parts /\ In (el IFS) parts /\ In REST parts /\ In (fst_s A13) parts /\ In (fst_s A12) parts) by (unfold parts; cbn [In]; tauto).
  destruct P1 as (P7 & Pe & Pr & P13 & P12).
  assert (HD : forall le m t le' m' out, xs le m (Ssequence S7 (Sifthenelse (cond IFS) (Sifthenelse (cond (th IFS)) A13 A12) (el IFS))) t le' m' out -> TT TS le -> Iv m -> Iv m' /\ TT TS le').
  { clear - H12 Sbm Sgb Sab Stb Srb Hrb Hsyms HQ Mo P7 Pe P13 P12. intros le m t le' m' out X HT I0. inv X; [ | match goal with Z : xs _ _ S7 _ _ _ _ |- _ => exact (part _ P7 _ _ _ _ _ _ Z HT I0) end ].
    match goal with Z : xs _ _ S7 _ _ _ _ |- _ => pose proof Z as X7; destruct (part _ P7 _ _ _ _ _ _ Z HT I0) as (I1 & T1) end.
    match goal with Z : xs _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Z end.
    match goal with b : bool |- _ => destruct b end; [ | match goal with Z : xs _ _ _ _ le' m' _ |- _ => exact (part _ Pe _ _ _ _ _ _ Z T1 I1) end ].
    destruct Hmk as [M0 | M0].
    - match goal with E : eval_expr _ _ _ _ (Ebinop Oeq _ _ _) _, B : bool_val _ _ _ = Some true |- _ => discriminate (water_dead M0 _ _ _ _ _ _ _ _ X7 HT I0 E B) end.
    - pose proof (arm_ok M0) as AO. clear M0. match goal with Z : xs _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Z end. rewrite (proj1 a13_eq) in *. rewrite (proj2 a13_eq) in *.
      match goal with b : bool, Z : xs _ _ _ _ le' m' _ |- _ => destruct b; [ exact (AO _ _ P13 _ _ _ _ _ _ Z T1 I1) | exact (AO _ _ P12 _ _ _ _ _ _ Z T1 I1) ] end. }
  inv X0; [ | match goal with Z : xs _ _ (Ssequence S7 _) _ _ _ _ |- _ => exact (proj1 (HD _ _ _ _ _ _ Z HT I0)) end ].
  match goal with Z : xs _ _ (Ssequence S7 _) _ _ _ _ |- _ => destruct (HD _ _ _ _ _ _ Z HT I0) as (I1 & T1) end.
  match goal with Z : xs _ _ REST _ _ _ _ |- _ => exact (proj1 (part _ Pr _ _ _ _ _ _ Z T1 I1)) end.
Qed.
End M.
End S.
