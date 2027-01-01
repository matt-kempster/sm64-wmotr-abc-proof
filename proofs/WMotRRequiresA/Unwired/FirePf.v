(* Copy of PfDry.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when PfDry.v's own mask has the bit. *)
(* FirePf.v -- towards MarioLoopJ.PFB: pieces of a walk that carries Mario's words particleFlags (bm, 8) and terrainSoundAddend (bm, 20). *)
(*   wk_run        a walk of a statement with one invariant on temporaries and memory; one obligation per Sset / Sassign / Scall *)
(*   tsa_dry       mario_get_terrain_sound_addend does not return the water sound, if waterLevel is -11000, floorHeight >= -11000, and TABS *)
(*   spawn_dry     play_sound_and_spawn_particles keeps `dry' *)
(*   wat_census    only four functions can set the three bits: play_sound_and_spawn_particles; set_submerged_cam_preset_... (NaSplit.ssc_mem: no store *)
(*                 on R_noA); set_swimming_at_surface_particles and act_credits_cutscene (submerged group; cred_arm: outside R_noA) *)
(*   term_census   terrainSoundAddend is stored by update_mario_geometry_inputs and the two step functions, each time tsa's result *)
(* LEFT: `dry' through execute_mario_action.  Known at the call and at each stage of the chain (fworld): TABS (lvl_w), R_noA, waterLevel (fresh, after *)
(* the inputs).  Not known INSIDE a handler: that no other store hits (bm, 8), (bm, 20) or sTerrainSounds, and floorHeight >= -11000 at the steps. *)
(* The reached Mario code is 405 functions, 1164 stores (345 not to a plain MarioState field), 73 callees outside it: too much to walk again. *)
(* The symbolic walks already have the separation, but reading (bm, 8) at their outcomes (fk_ok) is not enough: SymJoin joins after each statement, and *)
(* the joined cell is a new name without facts (all 92 outcomes of act_backward_ground_kb and of act_ground_bonk, 34 of 62 of act_walking; none of *)
(* act_braking's 65).  MvRun.walkh also forgets (bm, 8).  So: *)
(*  1. the joins of SymExec2 / SymJoin call BitSat.sat on both states first, and walkh keeps `none of the bits WAT' of (bm, 8), as jh_ints keeps `an integer'; *)
(*  2. start facts Fbits (Sinit rM 8) WAT and `(bm, 20) is not WSND', the latter also from the terrain sound contracts (AirXc; MvXc answers it by c_wri); *)
(*     then the walk itself drops the branch of the water sound.  tsa needs TABS, waterLevel -11000 and floorHeight >= -11000 (a hit: GeoStay.fd_lo); *)
(*  3. so these are premises of the walks: `dry' (with those two cells) goes before and after in FrameSplit.seg_okG, not into MFzb as [dry m -> dry m']. *)
(*     It holds at the first handler: update_mario_inputs zeroes (bm, 8) and stores tsa's result. *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From Flocq Require Import Binary.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require audio_external level_update mario mario_step mario_actions_submerged mario_actions_cutscene mario_actions_moving.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import FloorBound PoleFloat.
From SM64.Proofs.WMotRRequiresA Require TabDef Tabs TerrainSound ProRows FrameSplit ParticleBits NoAActions SurfXf FrFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation R2 := (Binary.B2R 24 128).
Local Notation F32 := (Binary.is_finite 24 128).
Set Default Timeout 120.
Definition WAT : Z := 32 + 64 + 256 + 2048 + 4096.   (* and PARTICLE_FIRE *)
Definition WSND : int := Int.repr 131072.   (* SOUND_TERRAIN_WATER << 16 *)

(* ---- 1. the census ---- *)
Module PB := ParticleBits.
Definition badw (s : statement) : bool :=
  match s with Sassign l r => PB.is_pf l && match PB.adds r with Some b => negb (Z.land b WAT =? 0) | None => true end | _ => false end.
Definition sets (f : ident) (s : statement) : bool := match s with Sassign (Efield (Ederef _ (Tstruct sn _)) h _) _ => Pos.eqb sn mario._MarioState && Pos.eqb h f | _ => false end.
Lemma wat_census : PB.names badw = [mario._play_sound_and_spawn_particles; mario._set_submerged_cam_preset_and_spawn_bubbles;
  Ctypesdefs.ident_of_string "act_burning_ground"; Ctypesdefs.ident_of_string "act_burning_jump"; Ctypesdefs.ident_of_string "act_burning_fall"; Ctypesdefs.ident_of_string "act_lava_boost";
  PB.SUB._set_swimming_at_surface_particles; PB.SUB._act_water_plunge; PB.CUT._act_fall_after_star_grab; PB.CUT._act_credits_cutscene]%string.
Proof. vm_compute. reflexivity. Qed.
Lemma term_census : PB.names (sets mario._terrainSoundAddend) = [mario._update_mario_geometry_inputs; mario_step._perform_ground_step; mario_step._perform_air_step].
Proof. vm_compute. reflexivity. Qed.
(* the other two: the level load and the camera's warp, neither called by his action code *)
Lemma lvl_census : PB.names (sets mario._waterLevel) = [mario._update_mario_geometry_inputs; mario._init_mario; Ctypesdefs.ident_of_string "warp_camera"].
Proof. vm_compute. reflexivity. Qed.

(* act_credits_cutscene runs only from the dispatcher's arm of an action outside R_noA *)
Definition CRED : ident := PB.CUT._act_credits_cutscene.
Definition useC (s : statement) : bool := existsb (PB.uses CRED) (PB.st_es s).
Fixpoint armsC (pend : list (option Z)) (l : labeled_statements) : list (option Z) :=
  match l with LSnil => [] | LScons z s r => let p := z :: pend in (if existsb useC (PB.subs s) then p else []) ++ armsC (if PB.leaves s then [] else p) r end.
Lemma cred_arm : PB.names useC = [PB.CUT._mario_execute_cutscene_action]
  /\ (let l := flat_map (fun s => match s with Sswitch _ l => armsC [] l | _ => [] end) (PB.subs (fn_body PB.CUT.f_mario_execute_cutscene_action)) in forallb PB.not_noA l = true /\ length l = 1%nat)
  /\ length (filter useC (PB.subs (fn_body PB.CUT.f_mario_execute_cutscene_action))) = 1%nat.
Proof. vm_compute. repeat split; reflexivity. Qed.

(* ---- 2. the walk ---- *)
Section WK.
Variables (ge : genv) (e : env) (P : temp_env -> mem -> Prop) (R : val -> Prop).
Definition dead (c : expr) (b : bool) : Prop := forall le m v, P le m -> eval_expr ge e le m c v -> bool_val v (typeof c) m = Some b -> False.
Definition stk (s : statement) : Prop := forall le m t le' m' out, P le m -> exec_stmt function_entry2 ge e le m s t le' m' out -> P le' m'.
Fixpoint wk (s : statement) : Prop :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn None | Sgoto _ => True
  | Sset x a => forall le m v, P le m -> eval_expr ge e le m a v -> P (PTree.set x v le) m
  | Sreturn (Some a) => forall le m v, P le m -> eval_expr ge e le m a v -> R v
  | Sassign _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => stk s
  | Ssequence a b | Sloop a b => wk a /\ wk b
  | Sifthenelse c a b => (dead c true \/ wk a) /\ (dead c false \/ wk b)
  | Sswitch _ l => wkl l
  | Slabel _ a => wk a
  end
with wkl (l : labeled_statements) : Prop := match l with LSnil => True | LScons _ s r => wk s /\ wkl r end.
Lemma wk_seq : forall l, wkl l -> wk (seq_of_labeled_statement l).
Proof. induction l as [ | c s l IH ]; cbn; intros H; [ exact I | exact (conj (proj1 H) (IH (proj2 H))) ]. Qed.
Lemma wk_sel : forall n l, wkl l -> wkl (select_switch n l).
Proof.
  intros n l H. unfold select_switch.
  assert (D : wkl (select_switch_default l)).
  { clear n. induction l as [ | [c | ] s l IH ]; cbn in *; [ exact I | exact (IH (proj2 H)) | exact H ]. }
  assert (C : forall l', select_switch_case n l = Some l' -> wkl l').
  { clear D. induction l as [ | [c | ] s l IH ]; intros l' E; cbn in *; [ discriminate E | | exact (IH (proj2 H) l' E) ].
    destruct (zeq c n); [ injection E as <-; exact H | exact (IH (proj2 H) l' E) ]. }
  destruct (select_switch_case n l) as [ l' | ]; [ exact (C l' eq_refl) | exact D ].
Qed.
Definition ro (out : outcome) : Prop := forall v ty, out = Out_return (Some (v, ty)) -> R v.
Theorem wk_run : forall le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> wk s -> P le m -> P le' m' /\ ro out.
Proof using All.
  assert (NR : forall out, (forall v ty, out <> Out_return (Some (v, ty))) -> ro out) by (intros out N v ty E; destruct (N v ty E)).
  assert (Y : forall e0 le m s t le' m' out, exec_stmt function_entry2 ge e0 le m s t le' m' out -> e0 = e -> wk s -> P le m -> P le' m' /\ ro out);
    [ | intros le m s t le' m' out X; exact (Y _ _ _ _ _ _ _ _ X eq_refl) ].
  intros e0 le m s t le' m' out X. induction X; intros Ee W Hp; pose proof W as W0; cbn [wk] in W;
    repeat match goal with IH : _ = e -> _ |- _ => specialize (IH Ee) end; subst;
    try (split; [ exact Hp | apply NR; intros; discriminate ]).
  - split; [ eapply W; [ exact Hp | eapply exec_Sassign; eassumption ] | apply NR; intros; discriminate ].
  - split; [ eapply W; eassumption | apply NR; intros; discriminate ].
  - split; [ eapply W; [ exact Hp | eapply exec_Scall; eassumption ] | apply NR; intros; discriminate ].
  - split; [ eapply W; [ exact Hp | eapply exec_Sbuiltin; eassumption ] | apply NR; intros; discriminate ].
  - destruct W as (A & B). destruct (IHX1 A Hp) as (P1 & _). exact (IHX2 B P1).
  - exact (IHX (proj1 W) Hp).
  - destruct W as (A & B). apply IHX; [ | exact Hp ]. destruct b.
    + destruct A as [ D | A ]; [ destruct (D _ _ _ Hp H H0) | exact A ].
    + destruct B as [ D | B ]; [ destruct (D _ _ _ Hp H H0) | exact B ].
  - split; [ exact Hp | intros v0 ty E; injection E as <- _; exact (W _ _ _ Hp H) ].
  - destruct (IHX (proj1 W) Hp) as (P1 & Q1). split; [ exact P1 | ].
    match goal with H : out_break_or_return _ _ |- _ => destruct H end; [ apply NR; intros; discriminate | exact Q1 ].
  - destruct W as (A & B). destruct (IHX1 A Hp) as (P1 & _). destruct (IHX2 B P1) as (P2 & Q2). split; [ exact P2 | ].
    match goal with H : out_break_or_return _ _ |- _ => destruct H end; [ apply NR; intros; discriminate | exact Q2 ].
  - destruct W as (A & B). destruct (IHX1 A Hp) as (P1 & _). destruct (IHX2 B P1) as (P2 & _). exact (IHX3 W0 P2).
  - destruct (IHX (wk_seq _ (wk_sel n _ W)) Hp) as (P1 & Q1). split; [ exact P1 | ].
    intros v0 ty E. destruct out; cbn in E; try discriminate E. exact (Q1 v0 ty E).
Qed.
End WK.

(* ---- 3. the terrain sound ---- *)
Definition snd_ok (d : init_data) : bool := match d with Init_int8 n => negb (Int.eq (Int.shl (Int.sign_ext 8 (Int.zero_ext 8 n)) (Int.repr 16)) WSND) | _ => false end.
Lemma snd_tab : In mario._sTerrainSounds TabDef.tab_ids /\ TabDef.tini mario._sTerrainSounds = gvar_init mario.v_sTerrainSounds.
Proof. apply Tabs.tini_in. unfold TabDef.tini_tab. repeat (first [ left; reflexivity | right ]). Qed.
Lemma snd_all : forallb snd_ok (gvar_init mario.v_sTerrainSounds) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsi8 : forall (ge : genv) m b l z k, forallb snd_ok l = true -> Genv.load_store_init_data ge m b z l -> z <= k < z + init_data_list_size l ->
  exists n, In (Init_int8 n) l /\ Mem.load Mint8unsigned m b k = Some (Vint (Int.zero_ext 8 n)).
Proof.
  intros ge m b l. induction l as [ | d l IH ]; intros z k A L K; cbn [init_data_list_size] in K; [ lia | ].
  cbn [forallb] in A. apply andb_prop in A as (A1 & A2). destruct d; try discriminate A1. cbn in L. destruct L as (L1 & L2). cbn [init_data_size] in K.
  destruct (Z.eq_dec k z) as [ -> | N ]; [ exists i; split; [ left; reflexivity | exact L1 ] | ].
  destruct (IH (z + 1) k A2 L2 ltac:(lia)) as (n & I & E). exists n. split; [ right; exact I | exact E ].
Qed.
Lemma snd_cell : forall (ge : genv) m b z v, TabDef.TABS ge m -> Genv.find_symbol ge mario._sTerrainSounds = Some b -> Mem.load Mint8signed m b z = Some v ->
  exists i, v = Vint i /\ Int.shl i (Int.repr 16) <> WSND.
Proof.
  intros ge m b z v T S L. destruct snd_tab as (I & E). destruct (T _ b I S) as (L0 & B). rewrite E in L0, B.
  destruct (B _ _ _ L) as (B1 & B2). cbn [size_chunk] in B2.
  destruct (lsi8 ge m b _ 0 z snd_all L0 ltac:(lia)) as (n & J & L1).
  rewrite Mem.load_int8_signed_unsigned, L1 in L. injection L as <-. eexists. split; [ reflexivity | ].
  pose proof (proj1 (forallb_forall _ _) snd_all _ J) as Q. cbn [snd_ok] in Q. intros X. rewrite X, Int.eq_true in Q. discriminate Q.
Qed.
Lemma undef_le : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof.
  induction l as [ | (y & ty) l IH ]; intros x v E; cbn [create_undef_temps] in E; [ rewrite PTree.gempty in E; discriminate E | ].
  destruct (Pos.eq_dec x y) as [ -> | N ]; [ rewrite PTree.gss in E; congruence | rewrite PTree.gso in E by exact N; exact (IH x v E) ].
Qed.
Lemma entry0 : forall (ge : genv) m f vs t m' vr, fn_vars f = nil -> eval_funcall function_entry2 ge m (Internal f) vs t m' vr ->
  exists le1 le2 m2 out, bind_parameter_temps (fn_params f) vs (create_undef_temps (fn_temps f)) = Some le1 /\ exec_stmt function_entry2 ge empty_env le1 m (fn_body f) t le2 m2 out
    /\ outcome_result_value out (fn_return f) vr m2 /\ m' = m2.
Proof.
  intros ge m f vs t m' vr V Ev. inv Ev. match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
  match goal with H : alloc_variables _ _ _ _ _ _ |- _ => rewrite V in H; inv H end.
  match goal with H : Mem.free_list _ _ = _ |- _ => cbn in H; injection H as <- end. do 4 eexists. split; [ eassumption | split; [ eassumption | split; [ eassumption | reflexivity ] ] ].
Qed.
Lemma cast_ui : forall w ty m i, (w = Vundef \/ exists j, w = Vint j /\ j <> WSND) -> sem_cast w ty Ctypesdefs.tuint m = Some (Vint i) -> i <> WSND.
Proof.
  intros w ty m i [ -> | (j & -> & N) ] C; unfold sem_cast in C; change Archi.ptr64 with false in C; destruct ty as [ | [ | | | ] [ | ] ? | [ | ] ? | [ | ] ? | | | | | ]; cbn in C; try discriminate C;
    injection C as <-; exact N.
Qed.
(* floorHeight < waterLevel - 10 is false *)
Lemma above_false : forall y, F32 y = true -> (-11000 <= R2 y)%R -> Float32.cmp Clt y (Float32.of_int (Int.sub (Int.repr (-11000)) (Int.repr 10))) = false.
Proof.
  intros y Fy Hy. destruct (Float32.cmp Clt _ _) eqn:E; [ | reflexivity ].
  assert (Hs : Int.signed (Int.sub (Int.repr (-11000)) (Int.repr 10)) = (-11010)%Z) by (vm_compute; reflexivity).
  destruct (of_int_val (Int.sub (Int.repr (-11000)) (Int.repr 10))) as (R & F). { rewrite Hs. rewrite Rabs_left; lra. }
  pose proof (cmp_lt_true _ _ Fy F E) as L. rewrite R, Hs in L. lra.
Qed.
Lemma below_val : forall ce m fh a b c d v, F32 fh = true -> (-11000 <= R2 fh)%R -> a = Vundef \/ Vsingle fh = a -> b = Vundef \/ Vint (Int.repr (-11000)) = b ->
  sem_binary_operation ce Osub b Ctypesdefs.tshort (Vint (Int.repr 10)) Ctypesdefs.tint m = Some c -> sem_binary_operation ce Olt a Ctypesdefs.tfloat c Ctypesdefs.tint m = Some d ->
  sem_cast d Ctypesdefs.tint Ctypesdefs.tbool m = Some v -> v = Vint Int.zero.
Proof.
  intros ce m fh a b c d v Ff Bf A B S1 S2 S3. destruct B as [ -> | <- ]; [ discriminate S1 | ]. destruct A as [ -> | <- ]; [ destruct c; discriminate S2 | ].
  change (Some (Vint (Int.sub (Int.repr (-11000)) (Int.repr 10))) = Some c) in S1. injection S1 as <-.
  change (Some (Val.of_bool (Float32.cmp Clt fh (Float32.of_int (Int.sub (Int.repr (-11000)) (Int.repr 10))))) = Some d) in S2.
  rewrite (above_false fh Ff Bf) in S2. injection S2 as <-. injection S3 as <-. reflexivity.
Qed.
Lemma shl16 : forall ce m i v, sem_binary_operation ce Oshl (Vint i) Ctypesdefs.tint (Vint (Int.repr 16)) Ctypesdefs.tint m = Some v -> v = Vint (Int.shl i (Int.repr 16)).
Proof. intros ce m i v H. change (Some (Vint (Int.shl i (Int.repr 16))) = Some v) in H. injection H as <-. reflexivity. Qed.
Lemma shl16c : forall ce m i v, sem_binary_operation ce Oshl (Vint i) Ctypesdefs.tschar (Vint (Int.repr 16)) Ctypesdefs.tint m = Some v -> v = Vint (Int.shl i (Int.repr 16)).
Proof. intros ce m i v H. change (Some (Vint (Int.shl i (Int.repr 16))) = Some v) in H. injection H as <-. reflexivity. Qed.
Lemma add_blk : forall ce m v1 t v2 b o a, sem_binary_operation ce Oadd v1 (Tpointer t a) v2 Ctypesdefs.tshort m = Some (Vptr b o) -> exists o', v1 = Vptr b o'.
Proof.
  intros ce m v1 t v2 b o a H. cbn [sem_binary_operation] in H. unfold sem_add in H. change (classify_add (Tpointer t a) Ctypesdefs.tshort) with (add_case_pi t Signed) in H.
  cbv iota beta in H. unfold sem_add_ptr_int in H. change Archi.ptr64 with false in H. cbv iota in H. destruct (complete_type ce t); destruct v1; destruct v2; try discriminate H; injection H as <- _; eauto.
Qed.
Lemma add_blkA : forall ce m v1 t n v2 b o a, sem_binary_operation ce Oadd v1 (Tarray t n a) v2 Ctypesdefs.tshort m = Some (Vptr b o) -> exists o', v1 = Vptr b o'.
Proof. intros ce m v1 t n v2 b o a H. exact (add_blk ce m v1 t v2 b o a H). Qed.
Definition g (x : ident) (Q : val -> Prop) (le : temp_env) : Prop := forall v, le ! x = Some v -> v = Vundef \/ Q v.
Lemma g_o : forall x Q y v le, y <> x -> g x Q le -> g x Q (PTree.set y v le).
Proof. intros x Q y v le N H w E. rewrite PTree.gso in E by congruence. exact (H w E). Qed.
Lemma g_s : forall x (Q : val -> Prop) v le, Q v -> g x Q (PTree.set x v le).
Proof. intros x Q v le H w E. rewrite PTree.gss in E. injection E as <-. right. exact H. Qed.

Ltac lvx := match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H | H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H
  | H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H | H : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv H end.
Ltac kst Ev := inv Ev; try lvx; repeat (match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; try lvx | H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; try lvx
  | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; try lvx end).

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Section TSA.
Variables (m : mem) (fh : float32).
Hypothesis T : TabDef.TABS G m.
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
    pose proof (tsa_cell le v Ev) as (b & z & Sb & L). exact (snd_cell _ _ _ _ _ T Sb L).
  - intros le m0 v Hp Ev. apply pt_s; [ exact Hp | left; split; [ reflexivity | ] ]. pose proof Hp as (_ & _ & _ & _ & G4 & _). kst Ev. cbn [typeof] in *.
    match goal with H : le ! _ = Some ?w |- _ => destruct (G4 w H) as [ -> | (i & -> & N) ] end; [ discriminate | ].
    match goal with H : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => apply shl16c in H as -> end. right. eexists. split; [ reflexivity | exact N ].
  - intros le m0 v (_ & _ & Gr & _) Ev. kst Ev. destruct (Gr v ltac:(assumption)) as [ -> | N ]; [ left; reflexivity | exact N ].
Qed.
Theorem tsa_dry : forall t m' vr, eval_funcall function_entry2 G m (Internal mario.f_mario_get_terrain_sound_addend) [Vptr bm Ptrofs.zero] t m' vr ->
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

(* ---- 4. the store of the bits ---- *)
Definition dry (m : mem) : Prop := (exists p, Mem.load Mint32 m bm 8 = Some (Vint p) /\ Int.and p (Int.repr WAT) = Int.zero) /\ exists i, Mem.load Mint32 m bm 20 = Some (Vint i) /\ i <> WSND.
Lemma dry_same : forall m m', (forall z, z = 8 \/ z = 20 -> Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) -> dry m -> dry m'.
Proof using Type. intros m m' K (A & B). unfold dry. rewrite !K by auto. exact (conj A B). Qed.
Definition DP (v : val) : Prop := exists p, v = Vint p /\ Int.and p (Int.repr WAT) = Int.zero.
Definition NWS (v : val) : Prop := exists i, v = Vint i /\ i <> WSND.
Definition PS (le : temp_env) (m : mem) : Prop := dry m /\ le ! mario._m = Some (Vptr bm Ptrofs.zero) /\ g mario._t'7 NWS le /\ g mario._t'10 DP le /\ g mario._t'11 DP le.
Lemma ps_set : forall y v le m, PS le m -> y <> mario._m -> (y = mario._t'7 -> NWS v) -> (y = mario._t'10 \/ y = mario._t'11 -> DP v) -> PS (PTree.set y v le) m.
Proof using Type.
  intros y v le m (D & Hm & A & B & C) N K1 K2. split; [ exact D | split; [ rewrite PTree.gso by congruence; exact Hm | ] ].
  assert (Z0 : forall x Q, g x Q le -> (y = x -> Q v) -> g x Q (PTree.set y v le)).
  { intros x Q H1 H2. destruct (Pos.eq_dec y x) as [ Y | Y ]; [ rewrite Y; apply g_s; exact (H2 Y) | exact (g_o _ _ _ _ _ Y H1) ]. }
  split; [ | split ]; apply Z0; auto.
Qed.
Lemma fo8 : FrameSplit.mario_fo mario._MarioState mario._particleFlags = Some (8, Full).
Proof. vm_compute. reflexivity. Qed.
Lemma fo20 : FrameSplit.mario_fo mario._MarioState mario._terrainSoundAddend = Some (20, Full).
Proof. vm_compute. reflexivity. Qed.
(* m->particleFlags = v *)
Lemma pf_store : forall le m a t le' m' out, le ! mario._m = Some (Vptr bm Ptrofs.zero) ->
  exec_stmt function_entry2 G empty_env le m (Sassign (Efield (Ederef (Etempvar mario._m FrameSplit.tyMSp) (Tstruct mario._MarioState noattr)) mario._particleFlags Ctypesdefs.tuint) a) t le' m' out ->
  exists v w, le' = le /\ eval_expr G empty_env le m a v /\ sem_cast v (typeof a) Ctypesdefs.tuint m = Some w /\ Mem.store Mint32 m bm 8 w = Some m'.
Proof using H12.
  intros le m a t le' m' out Hm X. inv X.
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (FrameSplit.lv_field lp (linked12_LO_mario lp H12) _ _ _ _ _ _ _ _ _ _ L eq_refl fo8) as (o0 & E0 & -> & Hbf) end.
  cbn [fst snd] in Hbf. subst. destruct (FrameSplit.ex_agg lp _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
  inv L0. match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K end ] end.
  match goal with H : le' ! _ = _ |- _ => rewrite Hm in H; injection H as <- <- end.
  match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  match goal with K : access_mode _ = By_value _ |- _ => injection K as <- end.
  do 2 eexists. split; [ reflexivity | split; [ eassumption | split; [ eassumption | eassumption ] ] ].
Qed.
Lemma or_dry : forall m x k le t le' m' out, k = 15 \/ k = 14 -> PS le m -> g x DP le ->
  exec_stmt function_entry2 G empty_env le m (Sassign (Efield (Ederef (Etempvar mario._m FrameSplit.tyMSp) (Tstruct mario._MarioState noattr)) mario._particleFlags Ctypesdefs.tuint)
    (Ebinop Oor (Etempvar x Ctypesdefs.tuint) (Ebinop Oshl (Econst_int (Int.repr 1) Ctypesdefs.tint) (Econst_int (Int.repr k) Ctypesdefs.tint) Ctypesdefs.tint) Ctypesdefs.tuint)) t le' m' out -> PS le' m'.
Proof using H12.
  intros m x k le t le' m' out Hk P0 Gx X. pose proof P0 as (D & Hm & R0). destruct (pf_store _ _ _ _ _ _ _ Hm X) as (v & w & -> & Ev & C & S).
  split; [ | split; [ exact Hm | exact R0 ] ]. kst Ev. cbn [typeof] in *.
  match goal with H : le ! x = Some ?q |- _ => destruct (Gx q H) as [ -> | (p & -> & W) ] end; [ match goal with H : sem_binary_operation _ Oor Vundef _ _ _ _ = _ |- _ => destruct v2; discriminate H end | ].
  assert (Q : exists c, v2 = Vint c /\ Int.and c (Int.repr WAT) = Int.zero).
  { destruct Hk as [ -> | -> ]; match goal with H : sem_binary_operation _ Oshl _ _ _ _ _ = Some v2 |- _ => vm_compute in H; injection H as <- end; eexists; split; try reflexivity; vm_compute; reflexivity. }
  destruct Q as (c & -> & Wc). match goal with H : sem_binary_operation _ Oor (Vint p) _ (Vint c) _ _ = _ |- _ => change (Some (Vint (Int.or p c)) = Some v) in H; injection H as <- end.
  injection C as <-. destruct D as (_ & i & Li & Ni). split.
  - exists (Int.or p c). split; [ exact (Mem.load_store_same _ _ _ _ _ _ S) | rewrite Int.and_commut, Int.and_or_distrib, !(Int.and_commut (Int.repr WAT)), W, Wc; reflexivity ].
  - exists i. split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; right; cbn; lia); exact Li | exact Ni ].
Qed.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Lemma Hps : forall b fd, Genv.find_symbol G mario._play_sound = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  forall m vs t m' vr, dry m -> eval_funcall function_entry2 G m fd vs t m' vr -> dry m'.
Proof using H12 Hbm.
  intros b fd S F m vs t m' vr D Ev.
  destruct (linkorder_resolves_funct lp audio_external.prog mario._play_sound audio_external.f_play_sound (linked12_LO_audio_external lp H12) ltac:(vm_compute; reflexivity)) as (b' & S' & F').
  unfold lp_ge in S, F. rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
  pose proof (FrFoot.ps_real lp _ _ _ _ _ Ev) as (_ & U). refine (dry_same m m' _ D). intros z Hz.
  assert (V : Mem.valid_block m bm) by (destruct D as ((p & L & _) & _); apply Mem.load_valid_access in L; destruct L as (L & _); exact (Mem.perm_valid_block _ _ _ _ _ (L 8 ltac:(cbn; lia)))).
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. split; [ exact V | ].
  intros (id & Ii & Sy). pose proof (Genv.genv_vars_inj _ _ _ Sy Hbm) as E. subst id.
  assert (N : existsb (Pos.eqb level_update._gMarioStates) SndXc.ps_globals = false) by (vm_compute; reflexivity).
  assert (Y : existsb (Pos.eqb level_update._gMarioStates) SndXc.ps_globals = true) by (apply existsb_exists; exists level_update._gMarioStates; split; [ exact Ii | apply Pos.eqb_refl ]).
  rewrite Y in N. discriminate N.
Qed.
Ltac pset := intros le m v Hp Ev; apply ps_set; [ exact Hp | intros Y; vm_compute in Y; discriminate Y | intros Y | intros Y ].
Lemma snd_stk : forall ty al, stk G empty_env PS (Scall None (Evar mario._play_sound (Tfunction ty Ctypesdefs.tvoid cc_default)) al).
Proof using H12 Hbm.
  intros ty al le m t le' m' out Hp X. inv X. cbn [set_opttemp]. destruct Hp as (D & R0). split; [ | exact R0 ].
  match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end.
  match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H; [ match goal with K : empty_env ! _ = _ |- _ => rewrite PTree.gempty in K; discriminate K end | ] end.
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; try (match goal with K : access_mode _ = _ |- _ => discriminate K end) end.
  eapply Hps; [ eassumption | eassumption | exact D | eassumption ].
Qed.
Lemma spawn_wk : wk G empty_env PS (fun _ => True) (fn_body mario.f_play_sound_and_spawn_particles).
Proof using All.
  cbn [mario.f_play_sound_and_spawn_particles fn_body wk wkl].
  repeat match goal with |- _ /\ _ => split | |- True => exact I | |- _ \/ True => right; exact I | |- dead _ _ _ (Ebinop Oeq (Etempvar mario._t'7 _) _ _) true \/ _ => left | |- _ \/ _ => right end.
  all: try (solve [ pset; first [ vm_compute in Y; discriminate Y | destruct Y as [ Y | Y ]; vm_compute in Y; discriminate Y ] ]).
  - pset; [ | destruct Y as [ Y | Y ]; vm_compute in Y; discriminate Y ]. destruct Hp as ((_ & i & Li & Ni) & Hm & _).
    destruct (ProRows.ev_fld lp H12 bm _ le m _ _ Ctypesdefs.tuint Mint32 20 v Hm (conj eq_refl eq_refl) fo20 ltac:(lia) eq_refl Ev) as (_ & L). exists i. split; [ congruence | exact Ni ].
  - intros le m v (_ & _ & A & _) Ev Bv. kst Ev. cbn [typeof] in *. match goal with H : le ! _ = Some ?q |- _ => destruct (A q H) as [ -> | (i & -> & N) ] end;
      match goal with H : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => vm_compute in H; injection H as <- end; [ discriminate | ].
    match goal with H : sem_binary_operation _ Oeq _ _ (Vint ?c) _ _ = _ |- _ => change (Some (Val.of_bool (Int.eq i WSND)) = Some v) in H; injection H as <- end.
    rewrite (Int.eq_false _ _ N) in Bv. vm_compute in Bv. discriminate Bv.
  - pset; [ vm_compute in Y; discriminate Y | ]. destruct Hp as ((D & _) & Hm & _). destruct D as (p & Lp & Wp).
    destruct (ProRows.ev_fld lp H12 bm _ le m _ _ Ctypesdefs.tuint Mint32 8 v Hm (conj eq_refl eq_refl) fo8 ltac:(lia) eq_refl Ev) as (_ & L). exists p. split; [ congruence | exact Wp ].
  - intros le m t le' m' out Hp X. exact (or_dry m _ 15 le t le' m' out (or_introl eq_refl) Hp (proj2 (proj2 (proj2 (proj2 Hp)))) X).
  - pset; [ vm_compute in Y; discriminate Y | ]. destruct Hp as ((D & _) & Hm & _). destruct D as (p & Lp & Wp).
    destruct (ProRows.ev_fld lp H12 bm _ le m _ _ Ctypesdefs.tuint Mint32 8 v Hm (conj eq_refl eq_refl) fo8 ltac:(lia) eq_refl Ev) as (_ & L). exists p. split; [ congruence | exact Wp ].
  - intros le m t le' m' out Hp X. exact (or_dry m _ 14 le t le' m' out (or_intror eq_refl) Hp (proj1 (proj2 (proj2 (proj2 Hp)))) X).
  - exact (snd_stk _ _).
  - exact (snd_stk _ _).
Qed.
Theorem spawn_dry : forall m a b t m' vr, dry m -> eval_funcall function_entry2 G m (Internal mario.f_play_sound_and_spawn_particles) [Vptr bm Ptrofs.zero; a; b] t m' vr -> dry m'.
Proof using All.
  intros m a b t m' vr D Ev. destruct (entry0 G m mario.f_play_sound_and_spawn_particles _ _ _ _ eq_refl Ev) as (le1 & le2 & m2 & out & B & X & _ & ->).
  change (Some (PTree.set mario._waveParticleType b (PTree.set mario._soundBits a (PTree.set mario._m (Vptr bm Ptrofs.zero) (create_undef_temps (fn_temps mario.f_play_sound_and_spawn_particles))))) = Some le1) in B.
  revert B. generalize (fn_temps mario.f_play_sound_and_spawn_particles) as tl. intros tl B. injection B as B.
  assert (Z0 : forall x Q, x <> mario._m -> x <> mario._soundBits -> x <> mario._waveParticleType -> g x Q le1).
  { intros x Q N1 N2 N3 v E. left. rewrite <- B, !PTree.gso in E by assumption. exact (undef_le _ _ _ E). }
  assert (P1 : PS le1 m).
  { split; [ exact D | split; [ rewrite <- B, !PTree.gso, PTree.gss by (intros Y; vm_compute in Y; discriminate Y); reflexivity | ] ].
    split; [ | split ]; apply Z0; intros Y; vm_compute in Y; discriminate Y. }
  exact (proj1 (proj1 (wk_run _ _ _ _ _ _ _ _ _ _ _ X spawn_wk P1))).
Qed.
End LP.
