(* Copy of DryActStep.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActStep.v's own mask has the bit. *)
(* FireActStep.v -- the two step functions as FireActOne.run1 wants them (FG1): what a step leaves is IvA if its floorHeight is good. *)
(* tsa_dryT: FirePf.tsa_dry (same proof), from the sound table's cells alone instead of TABS. *)
From Coq Require Import ZArith Lia List Bool String Reals Lra.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA Require TabDef TerrainSound FrameSplit SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FirePf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound FireActOne.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
Set Default Timeout 120.
Notation snd_ok := FireActOne.snd_ok.

Section TS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Section TSA.
Variables (m : mem) (fh : float32).
Hypothesis T : forall b z v, Genv.find_symbol G mario._sTerrainSounds = Some b -> Mem.load Mint8signed m b z = Some v -> snd_ok v.
Hypothesis Lw : Mem.load Mint16signed m bm 118 = Some (Vint (Int.repr (-11000))).
Hypothesis Lf : Mem.load Mfloat32 m bm 112 = Some (Vsingle fh).
Hypothesis Ff : F32 fh = true.
Hypothesis Bf : (-11000 <= R2 fh)%R.
Definition NW (v : val) : Prop := v = Vundef \/ exists i, v = Vint i /\ i <> WSND.
Definition T4 (v : val) : Prop := exists i, v = Vint i /\ Int.shl i (Int.repr 16) <> WSND.
Definition PT (le : temp_env) (m0 : mem) : Prop := m0 = m /\ le ! mario._m = Some (Vptr bm Ptrofs.zero) /\ g mario._ret NW le /\ g mario._t'2 (eq (Vint Int.zero)) le
  /\ g mario._t'4 T4 le /\ g mario._t'6 (eq (Vsingle fh)) le /\ g mario._t'7 (eq (Vint (Int.repr (-11000)))) le.
Lemma fo6 : FrameSplit.mario_fo mario._MarioState mario._floorHeight = Some (112, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma fo7 : FrameSplit.mario_fo mario._MarioState mario._waterLevel = Some (118, Full).
Proof. vm_compute. reflexivity. Qed.
Definition TL : list ident := [mario._m; mario._ret; mario._t'2; mario._t'4; mario._t'6; mario._t'7].
Lemma pt_o : forall y v le m0, existsb (Pos.eqb y) TL = false -> PT le m0 -> PT (PTree.set y v le) m0.
Proof using Type.
  intros y v le m0 N (E & Hm & Gr & G2 & G4 & G6 & G7). unfold TL in N. cbn [existsb] in N. repeat (apply orb_false_elim in N as (? & N)).
  repeat match goal with H : Pos.eqb _ _ = false |- _ => apply Pos.eqb_neq in H end.
  split; [ exact E | split; [ rewrite PTree.gso by congruence; exact Hm | ] ].
  split; [ apply g_o; assumption | split; [ apply g_o; assumption | split; [ apply g_o; assumption | split; apply g_o; assumption ] ] ].
Qed.
Lemma pt_s : forall x v le m0, PT le m0 -> (x = mario._ret /\ NW v \/ x = mario._t'2 /\ v = Vint Int.zero \/ x = mario._t'4 /\ T4 v \/ x = mario._t'6 /\ v = Vsingle fh
  \/ x = mario._t'7 /\ v = Vint (Int.repr (-11000))) -> PT (PTree.set x v le) m0.
Proof using Type.
  intros x v le m0 (E & Hm & Gr & G2 & G4 & G6 & G7) K.
  assert (NM : x <> mario._m) by (intros ->; repeat destruct K as [ (K & _) | K ]; try destruct K as (K & _); vm_compute in K; discriminate K).
  split; [ exact E | split; [ rewrite PTree.gso by congruence; exact Hm | ] ].
  assert (Z0 : forall y Q, g y Q le -> (x = y -> Q v) -> g y Q (PTree.set x v le)).
  { intros y Q H1 H2. destruct (Pos.eq_dec x y) as [ X | X ]; [ rewrite X; apply g_s; exact (H2 X) | exact (g_o _ _ _ _ _ X H1) ]. }
  repeat split; apply Z0; try assumption; intros ->;
    repeat destruct K as [ (K & Kv) | K ]; try destruct K as (K & Kv);
    first [ (vm_compute in K; discriminate K) | exact Kv | symmetry; exact Kv ].
Qed.
Ltac oth := intros; apply pt_o; [ vm_compute; reflexivity | assumption ].
Ltac go := repeat match goal with |- _ /\ _ => split | |- True => exact I | |- _ \/ True => right; exact I
  | |- dead _ _ _ (Etempvar mario._t'2 _) true \/ _ => left | |- _ \/ _ => right end.
Lemma tsa_cell : forall le v, eval_expr G empty_env le m (Ederef (Ebinop Oadd (Ederef (Ebinop Oadd (Evar mario._sTerrainSounds (Ctypesdefs.tarray (Ctypesdefs.tarray Ctypesdefs.tschar 6) 7))
    (Etempvar mario._terrainType Ctypesdefs.tshort) (Ctypesdefs.tptr (Ctypesdefs.tarray Ctypesdefs.tschar 6))) (Ctypesdefs.tarray Ctypesdefs.tschar 6))
    (Etempvar mario._floorSoundType Ctypesdefs.tshort) (Ctypesdefs.tptr Ctypesdefs.tschar)) Ctypesdefs.tschar) v ->
  exists b z, Genv.find_symbol G mario._sTerrainSounds = Some b /\ Mem.load Mint8signed m b z = Some v.
Proof using Type.
  intros le v Ev. inv Ev. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ _ (Vptr _ _) |- _ => inv H; [ | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ] end.
  cbn [typeof] in *. match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr _ _) |- _ => apply add_blkA in H as (o1 & ->) end.
  match goal with H : eval_expr _ _ _ _ (Ederef _ _) (Vptr _ _) |- _ => inv H end. match goal with H : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv H end.
  match goal with H : deref_loc _ _ _ _ _ (Vptr loc _) |- _ => cbn [typeof] in H; inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with H : eval_expr _ _ _ _ (Ebinop _ (Evar _ _) _ _) (Vptr _ _) |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv K end ] end.
  cbn [typeof] in *. match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr _ _) |- _ => apply add_blkA in H as (o2 & ->) end.
  match goal with H : eval_expr _ _ _ _ (Evar _ _) (Vptr _ _) |- _ => inv H end.
  match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H; [ match goal with K : empty_env ! _ = _ |- _ => rewrite PTree.gempty in K; discriminate K end | ] end.
  match goal with H : deref_loc _ _ _ _ _ (Vptr loc _) |- _ => cbn [typeof] in H; inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with H : deref_loc Ctypesdefs.tschar _ _ _ _ _ |- _ => inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end. eexists _, _. split; [ eassumption | eassumption ].
Qed.
Lemma tsa_wk : wk G empty_env PT NW (fn_body mario.f_mario_get_terrain_sound_addend).
Proof using All.
  cbn [mario.f_mario_get_terrain_sound_addend fn_body wk wkl]. go.
  all: try (solve [ oth ]).
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | left; split; [ reflexivity | ] ]. kst Ev. cbn [typeof] in *. match goal with H : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => apply shl16 in H as -> end. right. eexists. split; [ reflexivity | vm_compute; discriminate ].
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | do 3 right; left; split; [ reflexivity | ] ]. pose proof Hp as (-> & Hm & _).
    destruct (ProRows.ev_fld lp H12 bm _ le m _ _ Ctypesdefs.tfloat Mfloat32 112 v Hm (conj eq_refl eq_refl) fo6 ltac:(lia) eq_refl Ev) as (_ & L). rewrite Lf in L. injection L as <-. reflexivity.
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | do 4 right; split; [ reflexivity | ] ]. pose proof Hp as (-> & Hm & _).
    destruct (ProRows.ev_fld lp H12 bm _ le m _ _ Ctypesdefs.tshort Mint16signed 118 v Hm (conj eq_refl eq_refl) fo7 ltac:(lia) eq_refl Ev) as (_ & L). rewrite Lw in L. injection L as <-. reflexivity.
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | right; left; split; [ reflexivity | ] ]. pose proof Hp as (_ & _ & _ & _ & _ & G6 & G7).
    kst Ev. cbn [typeof] in *. eapply below_val; [ exact Ff | exact Bf | eapply G6; eassumption | eapply G7; eassumption | eassumption | eassumption | eassumption ].
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | right; left; split; [ reflexivity | ] ]. kst Ev. reflexivity.
  - intros le m0 v (_ & _ & _ & G2 & _) Ev Bv. kst Ev. destruct (G2 v ltac:(assumption)) as [ -> | <- ]; vm_compute in Bv; discriminate Bv.
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | left; split; [ reflexivity | ] ]. kst Ev. cbn [typeof] in *. match goal with H : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => apply shl16 in H as -> end. right. eexists. split; [ reflexivity | vm_compute; discriminate ].
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | do 2 right; left; split; [ reflexivity | ] ]. destruct Hp as (-> & _).
    pose proof (tsa_cell le v Ev) as (b & z & Sb & L). exact (T _ _ _ Sb L).
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | left; split; [ reflexivity | ] ]. pose proof Hp as (_ & _ & _ & _ & G4 & _). kst Ev. cbn [typeof] in *.
    match goal with H : le ! _ = Some ?w |- _ => destruct (G4 w H) as [ -> | (i & -> & N) ] end; [ discriminate | ].
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => apply shl16c in H as -> end. right. eexists. split; [ reflexivity | exact N ].
  - intros le m0 v (_ & _ & Gr & _) Ev. kst Ev. destruct (Gr v ltac:(assumption)) as [ -> | N ]; [ left; reflexivity | exact N ].
Qed.
Theorem tsa_dryT : forall t m' vr, eval_funcall function_entry2 G m (Internal mario.f_mario_get_terrain_sound_addend) [Vptr bm Ptrofs.zero] t m' vr ->
  m' = m /\ exists i, vr = Vint i /\ i <> WSND.
Proof using All.
  intros t m' vr Ev. destruct (TerrainSound.terrain_sound_value_contract G _ _ _ _ _ Ev) as (E & i & ->). split; [ exact E | exists i; split; [ reflexivity | ] ]. clear E.
  destruct (entry0 G m mario.f_mario_get_terrain_sound_addend _ _ _ _ eq_refl Ev) as (le1 & le2 & m2 & out & B & X & O & _). cbn [fn_params mario.f_mario_get_terrain_sound_addend] in B.
  change (Some (PTree.set mario._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps mario.f_mario_get_terrain_sound_addend))) = Some le1) in B.
  revert B. generalize (fn_temps mario.f_mario_get_terrain_sound_addend) as tl. intros tl B. injection B as B.
  assert (P1 : PT le1 m).
  { assert (Z0 : forall x Q, x <> mario._m -> g x Q le1).
    { intros x Q N v E. left. rewrite <- B, PTree.gso in E by exact N. exact (undef_le _ _ _ E). }
    split; [ reflexivity | split; [ rewrite <- B; apply PTree.gss | ] ].
    split; [ | split; [ | split; [ | split ] ] ]; apply Z0; intros Y; vm_compute in Y; discriminate Y. }
  destruct (wk_run _ _ _ _ _ _ _ _ _ _ _ X tsa_wk P1) as (_ & Q). destruct out as [ | | | [ (w & ty) | ] ]; cbn in O; try contradiction; try (destruct O; congruence); try discriminate O.
  destruct O as (_ & O). exact (cast_ui _ _ _ _ (Q w ty eq_refl) O).
Qed.
End TSA.
End TS.

(* ---- the shape: a prefix that ends normally, the sound word's store, the rest ---- *)
Fixpoint nr (s : statement) : bool := match s with Sreturn _ | Sgoto _ | Sswitch _ _ | Slabel _ _ => false | Ssequence a b | Sifthenelse _ a b | Sloop a b => nr a && nr b | _ => true end.
Fixpoint nx (s : statement) : bool := match s with Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true | Ssequence a b | Sifthenelse _ a b => nx a && nx b | Sloop a b => nr a && nr b | _ => false end.
Definition HIT (r : ident) : statement :=
  Ssequence (Scall (Some r) (Evar mario._mario_get_terrain_sound_addend (Tfunction (FrameSplit.tyMSp :: nil) Ctypesdefs.tuint cc_default)) (Etempvar mario._m FrameSplit.tyMSp :: nil))
    (Sassign (Efield (Ederef (Etempvar mario._m FrameSplit.tyMSp) (Tstruct mario._MarioState noattr)) mario._terrainSoundAddend Ctypesdefs.tuint) (Etempvar r Ctypesdefs.tuint)).
Inductive shape : statement -> statement -> Prop :=
  | sh_hit : forall r R, r <> mario._m -> shape (Ssequence (HIT r) R) R
  | sh_pre : forall p q R, nx p = true -> shape q R -> shape (Ssequence p q) R.
Lemma nr_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> nr s = true -> forall v, out <> Out_return v.
Proof.
  intros ge e le m s t le' m' out X. induction X; cbn [nr]; intros N v0; try discriminate; try discriminate N; try (apply andb_prop in N as (N1 & N2)); auto.
  - destruct b; auto.
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ discriminate | exact (IHX N1 v0) ].
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ discriminate | exact (IHX2 N2 v0) ].
  - apply IHX3. cbn [nr]. rewrite N1, N2. reflexivity.
Qed.
Lemma nx_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> nx s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out X. induction X; cbn [nx]; intros N; try reflexivity; try discriminate N; try (apply andb_prop in N as (N1 & N2)); auto.
  - destruct b; auto.
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ reflexivity | destruct (nr_ok _ _ _ _ _ _ _ _ _ X N1 _ eq_refl) ].
  - match goal with O : out_break_or_return _ _ |- _ => inv O end; [ reflexivity | destruct (nr_ok _ _ _ _ _ _ _ _ _ X2 N2 _ eq_refl) ].
  - apply IHX3. cbn [nx]. rewrite N1, N2. reflexivity.
Qed.
Lemma gs_shape : exists R, shape (fn_body mario_step.f_perform_ground_step) R.
Proof. eexists. cbn [fn_body mario_step.f_perform_ground_step]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Defined.
Lemma as_shape : exists R, shape (fn_body mario_step.f_perform_air_step) R.
Proof. eexists. cbn [fn_body mario_step.f_perform_air_step]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Defined.

Section ST.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol ge mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok ge SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Notation evf := (eval_funcall function_entry2 ge).
Notation exs := (exec_stmt function_entry2 ge).
Notation Ld m ch z := (Mem.load ch m bm z).
Notation Iv := (FireActSound.Iv lp bm gb ab tb rb yx SafeB).
Notation vc := (FireActSound.vc lp bm gb ab tb rb yx SafeB).
Notation TT := (FireActSound.TT lp bm gb ab tb rb yx SafeB).
Notation EE := (FireActSound.EE lp bm gb ab tb rb SafeB).
Notation FG := (FireActSound.FG lp bm gb ab tb rb yx SafeB).
Notation KA := (FireActOne.KA bm rb).
Notation KB := (FireActOne.KB bm rb).
Notation Good := (FireActOne.Good bm).
Notation Kst := (FireActOne.Kst bm rb).
(* the rest of a step after the sound word's store: what the store left stays *)
Definition KR (v x : option val) (m : mem) : Prop := (Ld m Mint32 20 = v /\ Ld m Mfloat32 112 = x) /\ KB m.
Lemma kr0 : forall v x, Kst W0 (KR v x).
Proof.
  intros v x m m' E E2 ((A1 & A2) & B1 & B2). split; [ split; [ rewrite (E Mint32 20 ltac:(cbn; auto)); exact A1 | rewrite (E Mfloat32 112 ltac:(cbn; auto)); exact A2 ] | ].
  split; [ rewrite (E Mint16signed 118 ltac:(cbn; auto)); exact B1 | ]. intros z w L. rewrite E2 in L. exact (B2 z w L).
Qed.
Variable RT : ident -> list av -> av.
Variables okB okR : ident * list av -> Prop.
Definition HoksW (W : list (Z * Z)) (K : mem -> Prop) (ok : ident * list av -> Prop) : Prop := forall f l, ok (f, l) -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W RT fn l (RT f l)) = [] /\ forall c, In c (cl (ckf W RT fn l (RT f l))) -> ok c) \/ FG 6496 K RT f l fd.
Hypothesis HokB : HoksW W1 KB okB.
Hypothesis HokR : forall v x, HoksW W0 (KR v x) okR.
Definition runB := run_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W1 (or_intror eq_refl) KB (FireActOne.kb1 bm rb) HQ RT okB HokB.
Definition runR v x := run_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W0 (or_introl eq_refl) (KR v x) (kr0 v x) HQ RT okR (HokR v x).

Lemma ts_store : forall e le m r t le' m' out, exs e le m (Sassign (Efield (Ederef (Etempvar mario._m FrameSplit.tyMSp) (Tstruct mario._MarioState noattr)) mario._terrainSoundAddend Ctypesdefs.tuint) (Etempvar r Ctypesdefs.tuint)) t le' m' out ->
  exists b o v w, le' = le /\ out = Out_normal /\ le ! mario._m = Some (Vptr b o) /\ le ! r = Some v /\ sem_cast v Ctypesdefs.tuint Ctypesdefs.tuint m = Some w /\ (o = Ptrofs.zero -> Mem.store Mint32 m b 20 w = Some m').
Proof using H12.
  intros e le m r t le' m' out X. inv X.
  match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv L end; [ | match goal with K : typeof _ = Tunion _ _ |- _ => discriminate K end ].
  match goal with K : typeof _ = Tstruct _ _ |- _ => cbn in K; injection K as <- <- end.
  match goal with A : (genv_cenv _) ! _ = Some ?co, B : field_offset _ _ _ = Errors.OK _ |- _ => destruct (fo_ok lp H12 mario._MarioState mario._terrainSoundAddend 20 co _ _ ltac:(vm_compute; reflexivity) A B) as (-> & ->) end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end. match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with H : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ] end.
  match goal with H : eval_expr _ _ _ _ (Etempvar r _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ] end.
  match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end.
  do 4 eexists. split; [ reflexivity | split; [ reflexivity | split; [ eassumption | split; [ eassumption | split; [ eassumption | ] ] ] ] ]. intros ->. assumption.
Qed.
Lemma shape_run : forall s R, shape s R -> forall L T r e le m t le' m' out, exs e le m s t le' m' out -> CR okB (ck W1 RT r L T s) -> CR okR (ck W0 RT r L T R) ->
  EE L e -> TT 6496 T le -> gt T mario._m = AP 0 -> Iv 6496 KB m -> Good m' -> Iv 6496 KA m'.
Proof using All.
  intros s R Sh. induction Sh as [ r0 R N | p q R N Sh IH ]; intros L T r e le m t le' m' out X CB CRr HE HT TM I0 Gm.
  - assert (HH : exists t1 le1 m1, exs e le m (HIT r0) t1 le1 m1 Out_normal /\ exists t2, exs e le1 m1 R t2 le' m' out).
    { inv X; [ eauto 10 | ]. match goal with X1 : exec_stmt _ _ _ _ _ (HIT r0) _ _ _ _, Z : _ <> Out_normal |- _ => destruct (Z (nx_ok _ _ _ _ _ _ _ _ _ X1 eq_refl)) end. }
    clear X. destruct HH as (t1 & le1 & m1 & X1 & t2 & X2). cbn [ck] in CB. change (psd L T (HIT r0) R) with false in CB. apply cr_app in CB as (CH & _).
    destruct (proj1 runB _ _ _ _ _ _ _ _ X1 L T r HE HT I0 CH) as (I1 & T1 & _).
    unfold HIT in X1, CH. cbn [ck psd] in CH. apply cr_app in CH as ((CH & _) & _). cbn [pb] in CH. apply chk_nil in CH. apply andb_prop in CH as (CH & _). apply andb_prop in CH as (ML & _). apply negb_true_iff in ML.
    inv X1; [ | match goal with Z : ?o <> Out_normal, X3 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ ?o |- _ => inv X3; congruence end ].
    match goal with Y : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => destruct (ts_store _ _ _ _ _ _ _ _ Y) as (b & o & v & w & <- & _ & Lm & Lr & Ca & St); clear Y end.
    match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end. cbn [set_opttemp] in *. rewrite PTree.gss in Lr. injection Lr as ->. rewrite PTree.gso in Lm by congruence.
    pose proof (HT _ _ Lm) as Vm. rewrite TM in Vm. destruct (proj1 Vm b o eq_refl) as (-> & Eo). change (Ptrofs.repr 0) with Ptrofs.zero in Eo. subst o. specialize (St eq_refl).
    match goal with Y : classify_fun _ = _ |- _ => cbn in Y; injection Y as <- <- <- end.
    match goal with Y : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Y end. match goal with Y : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Y end.
    match goal with Y : eval_expr _ _ _ _ (Etempvar mario._m _) _ |- _ => inv Y; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ] end.
    match goal with Y : le ! mario._m = Some ?u, Z : le ! mario._m = Some (Vptr _ _) |- _ => rewrite Y in Z; injection Z as -> end.
    match goal with Y : sem_cast (Vptr bm _) _ _ _ = Some ?u |- _ => assert (u = Vptr bm Ptrofs.zero) as -> by (cbn in Y; injection Y as <-; reflexivity) end.
    match goal with Y : eval_expr _ _ _ _ (Evar _ _) ?vf, Z : Genv.find_funct _ ?vf = Some ?fd |- _ => assert (fd = Internal mario.f_mario_get_terrain_sound_addend) as -> end.
    { match goal with Y : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Y end. pose proof (HE mario._mario_get_terrain_sound_addend) as Z. change (D.memi mario._mario_get_terrain_sound_addend L = false) in ML. rewrite ML in Z.
      match goal with Y : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Y; [ congruence | ] end.
      match goal with Y : deref_loc _ _ _ _ _ _ |- _ => inv Y; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
      assert (Q : (prog_defmap mario.prog) ! mario._mario_get_terrain_sound_addend = Some (Gfun (Internal mario.f_mario_get_terrain_sound_addend))) by (vm_compute; reflexivity).
      destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_mario lp H12) Q) as (b' & S' & F'). unfold lp_ge in *. match goal with Y : Genv.find_symbol _ mario._mario_get_terrain_sound_addend = Some _ |- _ => rewrite S' in Y; injection Y as <- end.
      match goal with Y : Genv.find_funct _ _ = Some _ |- _ => rewrite F' in Y; injection Y as <-; reflexivity end. }
    pose proof I0 as (_ & _ & _ & (Lw & TB) & _).
    match goal with Y : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Y into Ev end.
    destruct (TerrainSound.terrain_sound_value_contract ge _ _ _ _ _ Ev) as (-> & i & ->). assert (w = Vint i) as -> by (cbn in Ca; injection Ca as <-; reflexivity).
    assert (L20 : Ld m1 Mint32 20 = Some (Vint i)) by exact (Mem.load_store_same _ _ _ _ _ _ St).
    assert (L112 : Ld m1 Mfloat32 112 = Ld m Mfloat32 112) by (eapply Mem.load_store_other; [ exact St | right; cbn; lia ]).
    pose proof I1 as (V1 & P1 & D1 & K1 & A1).
    destruct (proj1 (runR (Some (Vint i)) (Ld m Mfloat32 112)) _ _ _ _ _ _ _ _ X2 L T r HE T1 (conj V1 (conj P1 (conj D1 (conj (conj (conj L20 L112) K1) A1)))) CRr) as ((V2 & P2 & D2 & ((M20 & M112) & K2) & A2) & _).
    refine (conj V2 (conj P2 (conj D2 (conj (conj (ex_intro _ i (conj M20 _)) K2) A2)))).
    destruct Gm as (fh & Lf & Ff & Bf). rewrite M112 in Lf.
    destruct (tsa_dryT lp H12 bm m fh (fun b z v S Lv => TB z v ltac:(rewrite Srb in S; injection S as <-; exact Lv)) Lw Lf Ff Bf _ _ _ Ev) as (_ & j & Ej & Nj). injection Ej as <-. exact Nj.
  - assert (HH : exists t1 le1 m1, exs e le m p t1 le1 m1 Out_normal /\ exists t2, exs e le1 m1 q t2 le' m' out).
    { inv X; [ eauto 10 | ]. match goal with X1 : exec_stmt _ _ _ _ _ p _ _ _ _, Z : _ <> Out_normal |- _ => destruct (Z (nx_ok _ _ _ _ _ _ _ _ _ X1 N)) end. }
    clear X. destruct HH as (t1 & le1 & m1 & X1 & t2 & X2). cbn [ck] in CB. destruct (psd L T p q) eqn:PD.
    { exfalso. clear - Sh PD. unfold psd in PD. repeat match type of PD with match ?x with _ => _ end = true => destruct x; try discriminate PD end.
      inv Sh; match goal with Z : shape (Sassign _ _) _ |- _ => inv Z end. }
    apply cr_app in CB as (CP & CQ). destruct (proj1 runB _ _ _ _ _ _ _ _ X1 L T r HE HT I0 CP) as (I1 & T1 & _).
    exact (IH L T r e le1 m1 t2 le' m' out X2 CQ CRr HE T1 TM I1 Gm).
Qed.
(* a step function: its body has the shape, passes the check of mode B, and its rest passes the check W0 *)
Theorem step_ok : forall f fn R, shape (fn_body fn) R ->
  forall l, pb (ckf W1 RT fn l (RT f l)) = [] -> (forall c, In c (cl (ckf W1 RT fn l (RT f l))) -> okB c) ->
  (let T := infer RT fn l in gt T mario._m = AP 0 /\ CR okR (ck W0 RT (RT f l) (map fst (fn_vars fn)) T R)) ->
  FireActOne.FG1 lp bm gb ab tb rb yx SafeB RT f l (Internal fn).
Proof using All.
  intros f fn R Sh l P Q (TM & CRr) vs m t m3 vr Ev F I0A.
  assert (I0 : Iv 6496 KB m) by (destruct I0A as (V & Pr & D & (_ & K) & A); exact (conj V (conj Pr (conj D (conj K A))))).
  unfold ckf in P, Q. cbn [pb cl] in P, Q. apply app_eq_nil in P as (P1 & P2). apply chk_nil in P1. set (T := infer RT fn l) in *. clearbody T.
  inversion Ev as [ ? ? ? ? e le1 le2 m1 m2 out ? ? En Ex Or Fr | ]; subst. clear Ev. inv En.
  match goal with A : alloc_variables _ _ _ _ _ _ |- _ => destruct (iv_vars lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W1 (or_intror eq_refl) KB (FireActOne.kb1 bm rb) HQ _ _ _ _ _ A I0 (fun x b t H => ltac:(rewrite PTree.gempty in H; discriminate H))) as (I1 & O1 & X1) end.
  assert (HE : EE (map fst (fn_vars fn)) e).
  { intros x. specialize (X1 x). destruct (D.memi x (map fst (fn_vars fn))) eqn:M.
    - destruct (proj1 X1 (or_introl eq_refl)) as ([b t0] & E). exists b, t0. split; [ exact E | exact (O1 x b t0 E) ].
    - destruct (e ! x) as [p | ] eqn:E; [ | reflexivity ]. destruct (proj2 X1 (ex_intro _ p eq_refl)) as [Z1 | (p' & Z1)]; [ discriminate Z1 | rewrite PTree.gempty in Z1; discriminate Z1 ]. }
  match goal with B : bind_parameter_temps _ _ _ = Some _ |- _ =>
    pose proof (bind_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 6496 (or_introl eq_refl) W1 (or_intror eq_refl) KB (FireActOne.kb1 bm rb) HQ RT okB HokB T _ _ _ _ _ P1 F B (undef_ok lp bm gb ab tb rb yx SafeB 6496 T _)) as T1 end.
  destruct (proj1 runB _ _ _ _ _ _ _ _ Ex _ T (RT f l) HE T1 I1 (conj P2 Q)) as (I2 & _ & RR).
  assert (FB : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> bm /\ b <> rb).
  { intros b lo hi X. unfold blocks_of_env in X. apply in_map_iff in X as ([x [b0 t0]] & E & X). unfold block_of_binding in E. injection E as -> _ _.
    apply PTree.elements_complete in X. destruct (proj1 (proj1 (O1 x b t0 X))) as (Y1 & _ & _ & _ & Y2). exact (conj Y1 Y2). }
  pose proof (rv lp bm gb ab tb rb yx SafeB RT 6496 f l fn _ _ _ RR Or) as V.
  pose proof (freeM lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms HQ) as FM.
  assert (IT : Iv 0 (fun _ => True) m2) by exact (FireActOne.iv0 lp bm gb ab tb rb yx SafeB 6496 _ _ m2 (or_introl eq_refl) I I2).
  split; [ split; [ exact (FM 0 (or_intror eq_refl) _ (FireActOne.kt0 bm rb) _ _ _ Fr FB IT) | exact (FireActOne.vc0 lp bm gb ab tb rb yx SafeB _ _ V) ] | ].
  intros Gm. destruct (FM 0 (or_intror eq_refl) _ (FireActOne.kx0 bm rb (Ld m2 Mfloat32 112)) _ _ _ Fr FB (FireActOne.ivk lp bm gb ab tb rb yx SafeB 0 _ _ _ eq_refl IT)) as (_ & _ & _ & K3 & _).
  pose proof (shape_run _ _ Sh _ _ _ _ _ _ _ _ _ _ Ex (conj P2 Q) CRr HE T1 TM I1 (FireActOne.good_eq bm _ _ K3 Gm)) as I4.
  split; [ exact (FM 6496 (or_introl eq_refl) _ (FireActOne.ka0 bm rb) _ _ _ Fr FB I4) | exact V ].
Qed.
End ST.
