(* DryActStep.v -- the two step functions as DryActOne.run1 wants them (FG1): what a step leaves is IvA if its floorHeight is good. *)
(* tsa_dryT: PfDry.tsa_dry (same proof), from the sound table's cells alone instead of TABS. *)
From Coq Require Import ZArith Lia List Bool String Reals Lra.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA Require TabDef TerrainSound FrameSplit SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.PfDry.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound Unwired.DryActOne.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
Set Default Timeout 120.
Notation snd_ok := DryActOne.snd_ok.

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
