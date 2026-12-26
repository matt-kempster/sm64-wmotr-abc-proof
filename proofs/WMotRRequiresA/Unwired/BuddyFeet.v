(* ======================================================================= *)
(* BuddyFeet.v -- the rest of object_step for the cannon buddy.             *)
(*   fric_run   calc_obj_friction on a level floor: his own friction         *)
(*   cy_run     calc_new_obj_vel_and_pos_y over a level floor: y and the     *)
(*              vertical speed stay in BuddyRange.yr, the forward speed      *)
(*              stays +-0; the steep-floor and yaw branches are dead          *)
(* sqrtf: its value (FpuValue.sqrtf_value) and that it changes no memory     *)
(* (TRUST 3.5) are hypotheses.                                              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require math_util memory surface_collision obj_behaviors.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FpuValue HeightFloatSteps.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore CopyHold WallStay SpawnStay StepCalls BuddyRange.
From SM64.Proofs.WMotRRequiresA.Unwired Require OrientFoot WallMiss BuddyCalls BuddyGeo.
Import ListNotations.
Local Open Scope Z_scope.
Module OB := obj_behaviors.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. floats ---- *)
Definition dc (n : Z) : float := Float.of_bits (Int64.repr n).
Definition d75 : float := dc 4634978072750194688.
Definition d17 : float := dc 4625619029774565376.
Definition dtiny : float := dc 4517329193108106637.
Lemma dbits : forall a b, Float.to_bits a = Float.to_bits b -> a = b.
Proof. intros a b H. rewrite <- (Float.of_to_bits a), <- (Float.of_to_bits b), H. reflexivity. Qed.
Lemma d75_s : d75 = Float.of_single f_75. Proof. apply dbits. vm_compute. reflexivity. Qed.
Lemma dm75_s : Float.neg d75 = Float.of_single f_m75. Proof. apply dbits. vm_compute. reflexivity. Qed.
Lemma dm17_s : Float.neg d17 = Float.of_single f_m17. Proof. apply dbits. vm_compute. reflexivity. Qed.
Lemma sm75 : Float.to_single (Float.neg d75) = f_m75. Proof. apply bits_inj. vm_compute. reflexivity. Qed.
Lemma i0_z : Float32.of_int (Int.repr 0) = Float32.zero. Proof. apply bits_inj. vm_compute. reflexivity. Qed.
Lemma yr_f1 : forall y v, yr y v -> F32 (Float32.sub v f_g) = true /\ F32 (vcap v) = true.
Proof.
  intros y v (Fy & Fv & Hy & Hv & _). destruct g_val as (Fg & Vg).
  assert (A : F32 (Float32.sub v f_g) = true).
  { destruct (f32_sub_val v f_g Fv Fg) as (_ & F1); [ | exact F1 ]. rewrite Vg. apply ov2, Rabs_le. lra. }
  split; [ exact A | ]. unfold vcap. cbv zeta. destruct (Float32.cmp Clt _ _); [ exact (proj1 m75_val) | exact A ].
Qed.
(* the slope's push on a level floor: nothing *)
Definition push (v nx ny nz : float32) : float32 :=
  Float32.add v (Float32.mul (Float32.mul (Float32.div (Float32.mul nx (Float32.add (Float32.mul nx nx) (Float32.mul nz nz)))
    (Float32.add (Float32.add (Float32.mul nx nx) (Float32.mul ny ny)) (Float32.mul nz nz))) f_g) (Float32.of_int (Int.repr 2))).
Definition iszb (f : float32) : bool := match f with Binary.B754_zero _ _ _ => true | _ => false end.
Lemma iszb_ok : forall f, iszb f = true <-> isz f.
Proof. intros f. split; [ destruct f as [s| | |]; try discriminate; exists s; reflexivity | intros (s & ->); reflexivity ]. Qed.
Lemma push_z : forall v nx nz, isz v -> isz nx -> isz nz -> isz (push v nx BuddyGeo.f1 nz).
Proof. intros v nx nz (a & ->) (b & ->) (c & ->). apply iszb_ok. destruct a, b, c; vm_compute; reflexivity. Qed.
Lemma push_z' : forall v nx nz, isz v -> isz nx -> isz nz ->
  isz (Float32.add v (Float32.mul (Float32.mul (Float32.div (Float32.mul nz (Float32.add (Float32.mul nx nx) (Float32.mul nz nz)))
    (Float32.add (Float32.add (Float32.mul nx nx) (Float32.mul BuddyGeo.f1 BuddyGeo.f1)) (Float32.mul nz nz))) f_g) (Float32.of_int (Int.repr 2)))).
Proof. intros v nx nz (a & ->) (b & ->) (c & ->). apply iszb_ok. destruct a, b, c; vm_compute; reflexivity. Qed.
Lemma tiny_z : forall w, isz w -> Float.cmp Clt (Float.of_single w) dtiny = true /\ Float.cmp Cgt (Float.of_single w) (Float.neg dtiny) = true.
Proof. intros w (s & ->). destruct s; split; vm_compute; reflexivity. Qed.
Lemma z0 : isz (Float32.of_int (Int.repr 0)). Proof. apply iszb_ok. vm_compute. reflexivity. Qed.
Definition sq00 : float32 := let z := Float32.of_int (Int.repr 0) in Float32.add (Float32.mul z z) (Float32.mul z z).
Lemma sq00_ok : sqrt_in sq00 = true /\ isz (Float32.mul (Float32.sqrt sq00) BuddyPlace.f_fric).
Proof. split; [ vm_compute; reflexivity | apply iszb_ok; vm_compute; reflexivity ]. Qed.
Lemma ceq0_z : forall f, Float32.cmp Ceq f f0 = true -> isz f.
Proof.
  intros f H. destruct f as [s | s | s pl e | s mm e Hb]; [ exists s; reflexivity | exfalso.. ]; destruct s; vm_compute in H; discriminate H.
Qed.

(* ---- 2. operators on known floats ---- *)
Ltac o1 := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with
  | sem_binary_operation _ Omul (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.mul a b)) = Some v) in E
  | sem_binary_operation _ Omul (Vsingle ?a) _ (Vint ?b) _ _ = _ => change (Some (Vsingle (Float32.mul a (Float32.of_int b))) = Some v) in E
  | sem_binary_operation _ Oadd (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.add a b)) = Some v) in E
  | sem_binary_operation _ Osub (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.sub a b)) = Some v) in E
  | sem_binary_operation _ Odiv (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.div a b)) = Some v) in E
  | sem_binary_operation _ Odiv (Vsingle ?a) _ (Vint ?b) _ _ = _ => change (Some (Vsingle (Float32.div a (Float32.of_int b))) = Some v) in E
  | sem_binary_operation _ Ogt (Vsingle ?a) _ (Vfloat ?b) _ _ = _ => change (Some (Val.of_bool (Float.cmp Cgt (Float.of_single a) b)) = Some v) in E
  | sem_binary_operation _ Olt (Vsingle ?a) _ (Vfloat ?b) _ _ = _ => change (Some (Val.of_bool (Float.cmp Clt (Float.of_single a) b)) = Some v) in E
  | sem_binary_operation _ Olt (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Val.of_bool (Float32.cmp Clt a b)) = Some v) in E
  | sem_binary_operation _ Ogt (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Val.of_bool (Float32.cmp Cgt a b)) = Some v) in E
  | sem_binary_operation _ One (Vsingle ?a) _ (Vint ?b) _ _ = _ => change (Some (Val.of_bool (Float32.cmp Cne a (Float32.of_int b))) = Some v) in E
  | sem_unary_operation Oneg (Vsingle ?a) _ _ = _ => change (Some (Vsingle (Float32.neg a)) = Some v) in E
  | sem_unary_operation Oneg (Vfloat ?a) _ _ = _ => change (Some (Vfloat (Float.neg a)) = Some v) in E
  | sem_cast (Vfloat ?a) _ _ _ = _ => change (Some (Vsingle (Float.to_single a)) = Some v) in E
  | sem_cast (Vsingle ?a) _ _ _ = _ => change (Some (Vsingle a) = Some v) in E
  | sem_cast (Vint ?a) _ tfloat _ = _ => change (Some (Vsingle (Float32.of_int a)) = Some v) in E
  | sem_cast (Vint ?a) _ (Tfloat _ _) _ = _ => change (Some (Vsingle (Float32.of_int a)) = Some v) in E
  end; injection E as <-; evs.
Ltac nx1 := try progress cpos; first [ stp | gl | ldk; evs | o1 | progress (unfold vK; evs) | (split; [ reflexivity | ]); evs ].
Ltac dv := change (Float.of_bits (Int64.repr 4634978072750194688)) with d75 in *; change (Float.of_bits (Int64.repr 4625619029774565376)) with d17 in *;
  change (Float.of_bits (Int64.repr 4517329193108106637)) with dtiny in *.

(* a join: after a, the listed temps and P are all that is kept *)
Lemma wp_sub : forall ge e s (Q : post) L0 L m, lsub L0 L -> wp ge e s Q L0 m -> wp ge e s Q L m.
Proof. intros ge e s Q L0 L m S H le t le' m' out A X. refine (H le t le' m' out _ X). intros x v K. exact (A _ _ (S _ _ K)). Qed.
Lemma wp_mono : forall ge e s (Q Q' : post) L m, wp ge e s Q L m -> (forall o L' m', Q o L' m' -> Q' o L' m') -> wp ge e s Q' L m.
Proof. intros ge e s Q Q' L m H I le t le' m' out A X. destruct (H _ _ _ _ _ A X) as (L' & A' & K). exists L'. split; [ exact A' | exact (I _ _ _ K) ]. Qed.
Lemma wp_join : forall ge e a b (Q : post) L0 (P : mem -> Prop) L m,
  wp ge e a (fun o L' m' => o = Out_normal /\ lsub L0 L' /\ P m') L m -> (forall m', P m' -> wp ge e b Q L0 m') -> wp ge e (Ssequence a b) Q L m.
Proof.
  intros ge e a b Q L0 P L m Ha Hb. apply wp_seq. eapply wp_mono; [ exact Ha | ]. intros o L' m' (-> & S & Pm). exact (wp_sub _ _ _ _ _ _ _ S (Hb m' Pm)).
Qed.
(* a float expression over known temps in one go: evs is exponential in its depth *)
Definition isft (t : type) : bool := match t with Tfloat Ctypes.F32 (mk_attr false None) => true | _ => false end.
Definition isit (t : type) : bool := match t with Tint I32 Signed (mk_attr false None) => true | _ => false end.
Definition fop (op : binary_operation) (a b : float32) : option float32 :=
  match op with Oadd => Some (Float32.add a b) | Osub => Some (Float32.sub a b) | Omul => Some (Float32.mul a b) | Odiv => Some (Float32.div a b) | _ => None end.
Fixpoint fx (L : lenv) (a : expr) {struct a} : option float32 :=
  match a with
  | Etempvar x _ => match fnd L x with Some (Vsingle f) => Some f | _ => None end
  | Econst_int n ty => if isit ty then Some (Float32.of_int n) else None
  | Ebinop op a1 a2 _ => if isft (typeof a1) then match fx L a1 with
      | Some f1 => if (isft (typeof a2) || match a2 with Econst_int _ _ => true | _ => false end)%bool then match fx L a2 with Some f2 => fop op f1 f2 | None => None end else None
      | None => None end else None
  | _ => None end.
Lemma isft_e : forall t, isft t = true -> t = tfloat.
Proof. intros t H. destruct t as [| ? ? ? | ? ? | [|] [[|] [?|]] | | | | |]; try discriminate H. reflexivity. Qed.
Lemma isit_e : forall t, isit t = true -> t = tint.
Proof. intros t H. destruct t as [| [| | |] [|] [[|] [?|]] | | | | | | |]; try discriminate H. reflexivity. Qed.
Lemma fop_ok : forall op a b f, fop op a b = Some f -> forall ce m v,
  (sem_binary_operation ce op (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Vsingle f).
Proof. intros op a b f H ce m v E. destruct op; try discriminate H; injection H as <-; injection E as <-; reflexivity. Qed.
Lemma fop_oki : forall op a n f, fop op a (Float32.of_int n) = Some f -> forall ce m v,
  (sem_binary_operation ce op (Vsingle a) tfloat (Vint n) tint m = Some v -> v = Vsingle f).
Proof. intros op a b f H ce m v E. destruct op; try discriminate H; injection H as <-; injection E as <-; reflexivity. Qed.
Lemma fx_ok : forall ge e le m L, (forall x v, fnd L x = Some v -> le ! x = Some v) -> forall a f v, fx L a = Some f -> eval_expr ge e le m a v ->
  match a with Econst_int n _ => v = Vint n /\ f = Float32.of_int n /\ typeof a = tint | _ => v = Vsingle f end.
Proof.
  intros ge e le m L A. induction a; intros f0 v F Ev; try discriminate F; cbn [fx] in F.
  - destruct (isit t) eqn:T; [ | discriminate F ]. injection F as <-. inversion Ev; subst; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion K end ].
    split; [ reflexivity | split; [ reflexivity | exact (isit_e _ T) ] ].
  - destruct (fnd L i) as [[]|] eqn:N; try discriminate F. injection F as <-. apply A in N. inversion Ev; subst; [ congruence | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion K end ].
  - destruct (isft (typeof a1)) eqn:T1; [ | discriminate F ]. destruct (fx L a1) as [g1 |] eqn:X1; [ | discriminate F ].
    destruct (isft (typeof a2) || _)%bool eqn:T2; [ | discriminate F ]. destruct (fx L a2) as [g2 |] eqn:X2; [ | discriminate F ].
    inversion Ev; subst; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion K end ].
    match goal with E1 : eval_expr _ _ _ _ a1 _, E2 : eval_expr _ _ _ _ a2 _ |- _ => specialize (IHa1 _ _ eq_refl E1); specialize (IHa2 _ _ eq_refl E2) end.
    apply isft_e in T1. match goal with K : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ => rename K into Sb end. rewrite T1 in Sb.
    assert (V1 : v1 = Vsingle g1) by (destruct a1; try exact IHa1; cbn [typeof] in T1; destruct IHa1 as (_ & _ & Q); cbn [typeof] in Q; rewrite T1 in Q; discriminate Q). subst v1.
    destruct a2; try (cbn [orb] in T2; rewrite orb_false_r in T2; apply isft_e in T2; rewrite T2 in Sb; subst v2; exact (fop_ok _ _ _ _ F _ _ _ Sb)).
    destruct IHa2 as (-> & -> & Q). rewrite Q in Sb. exact (fop_oki _ _ _ _ F _ _ _ Sb).
Qed.
Lemma wp_setf : forall ge e x a (Q : post) L0 L m f, lsub L0 L -> fx L0 a = Some f -> (match a with Econst_int _ _ => false | _ => true end = true) ->
  Q Out_normal (up x (Vsingle f) L) m -> wp ge e (Sset x a) Q L m.
Proof.
  intros ge e x a Q L0 L m f S F N H le t le' m' out A X. inversion X; subst.
  match goal with E : eval_expr _ _ _ _ _ ?v |- _ => assert (V : v = Vsingle f) by
    (pose proof (fx_ok _ _ _ _ L0 (fun y w K => A _ _ (S _ _ K)) a f v F E) as K; destruct a; try discriminate N; exact K); subst v end.
  exists (up x (Vsingle f) L). exact (conj (agree_up _ _ _ _ A) H).
Qed.
Lemma padd2 : forall o a b, padd (padd o a) b = padd o (a + b).
Proof. intros o a b. rewrite <- !padd_add, Ptrofs.add_assoc. f_equal. rewrite padd_add. unfold padd. apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; [ apply Ptrofs.eqm_unsigned_repr_l | ]; apply Ptrofs.eqm_refl. Qed.

(* ---- 3. calc_obj_friction ---- *)
Section CY.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Notation evf := (eval_funcall function_entry2 ge).
Variables (pool bco bpe bg : block) (oo : Z).
Hypothesis Hco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis O1 : 0 <= oo.
Hypothesis O2 : oo + 608 <= 4294967295.

Theorem fric_run : forall m bF t m' vr, bF <> pool -> bF <> bco -> Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  Mem.load Mfloat32 m pool (oo + 368) = Some (Vsingle BuddyPlace.f_fric) ->
  evf m (Internal OB.f_calc_obj_friction) [Vptr bF Ptrofs.zero; Vsingle BuddyGeo.f1] t m' vr ->
  fr (fun b _ => b = bF) m m' /\ Mem.load Mfloat32 m' bF 0 = Some (Vsingle BuddyPlace.f_fric).
Proof.
  intros m bF t m' vr N1 N2 Lc Lf H. fstart OB.f_calc_obj_friction.
  repeat nx1. all: apply WallMiss.cond_b; intros C; [ exfalso; vm_compute in C; discriminate C | ].
  repeat nx1. intros m1 S. change (Ptrofs.unsigned Ptrofs.zero) with 0 in S. unfold Post. evs.
  split; [ apply (fr_store _ _ _ _ _ _ _ S); intros; reflexivity | exact (Mem.load_store_same _ _ _ _ _ _ S) ].
Qed.

(* ---- 4. calc_new_obj_vel_and_pos_y ---- *)
Hypothesis Hbpe : Genv.find_symbol ge memory._gGfxPoolEnd = Some bpe.
Hypothesis Ngp : bg <> bpe.
Hypothesis Npp : pool <> bpe.
Hypothesis Ngo : pool <> bg.
Hypothesis Ncp : bco <> pool.
Hypothesis Ncg : bco <> bg.
Hypothesis Nce : bco <> bpe.
Hypothesis Ral : resolves_to ge OrientFoot.GM._alloc_display_list OrientFoot.GM.f_alloc_display_list.
Hypothesis Rag : resolves_to ge math_util._mtxf_align_terrain_normal math_util.f_mtxf_align_terrain_normal.
Hypothesis Ror : resolves_to ge OB._obj_orient_graph OB.f_obj_orient_graph.
Hypothesis Rfr : resolves_to ge OB._calc_obj_friction OB.f_calc_obj_friction.
Hypothesis AP : OrientFoot.a_pins ge.
Hypothesis Hsq : forall va m v m', calls ge OB._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge OB._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).
Definition rg (d : Z) : Prop := 80 <= d < 84 \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 184 <= d < 188.
Definition Rg : reg := fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ exists d, rg d /\ i = oo + d).
Definition Rl (m0 : mem) : reg := fun b i => Rg b i \/ ~ Mem.valid_block m0 b.
Lemma Rf : forall id f b fd, resolves_to ge id f -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof. intros id f b fd R S F. cbn [Genv.find_funct] in F. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [ exact (R _ _ S F) | congruence ]. Qed.
Lemma wp_any_if : forall e c a b (Q : post) L m, wp ge e a Q L m -> wp ge e b Q L m -> wp ge e (Sifthenelse c a b) Q L m.
Proof. intros. apply OrientFoot.if_any; assumption. Qed.

(* a store in his slot: the frame grows, the known loads move *)
Ltac sf := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S;
  match type of S with Mem.store _ _ pool ?z _ = _ => first [ replace z with (oo + 164) in S by lia | replace z with (oo + 176) in S by lia | replace z with (oo + 184) in S by lia ] end;
  match goal with Fr : fr (Rl ?m0) ?m0 ?mk |- _ => match type of S with Mem.store _ mk _ _ _ = _ =>
    let F' := fresh "F'" in assert (F' : fr (Rl m0) m0 m1) by (eapply fr_trans; [ exact Fr | apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; intros i Hi;
      first [ (left; right; split; [ reflexivity | exists (i - oo); unfold rg; lia ]) | (right; assumption) ] ]); clear Fr; rename F' into Fr end end;
  match type of S with Mem.store _ _ ?b ?z ?w = _ => assert (Mem.load Mfloat32 m1 b z = Some w) by exact (Mem.load_store_same _ _ _ _ _ _ S);
    repeat match goal with K : Mem.load ?ch' ?m ?b' ?z' = Some ?w' |- _ => match type of S with Mem.store _ m _ _ _ = _ =>
      first [ assert (Mem.load ch' m1 b' z' = Some w') by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | dj ]) | idtac ]; clear K end end end; clear S; evs.
Ltac yb := apply WallMiss.cond_b; let C := fresh "C" in intros C.

Ltac uP := match goal with P := retQ _ _ |- _ => unfold P end; evs.
Theorem cy_run : forall m bs os h vx vz nx nz y v fv op t m' vr,
  Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  Mem.load Mfloat32 m bs (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx) ->
  Mem.load Mfloat32 m bs (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle BuddyGeo.f1) ->
  Mem.load Mfloat32 m bs (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz) ->
  isz nx -> isz nz -> isz vx -> isz vz -> isz fv -> yr y v -> F32 h = true -> (-8200 <= Binary.B2R 24 128 h <= -2700)%R ->
  Mem.load Mfloat32 m pool (oo + 164) = Some (Vsingle y) -> Mem.load Mfloat32 m pool (oo + 176) = Some (Vsingle v) ->
  Mem.load Mfloat32 m pool (oo + 184) = Some (Vsingle fv) -> Mem.load Mfloat32 m pool (oo + 228) = Some (Vsingle BuddyPlace.f_grav) ->
  Mem.load Mfloat32 m pool (oo + 368) = Some (Vsingle BuddyPlace.f_fric) ->
  Mem.load Mint32 m bpe 0 = Some (Vptr bg op) -> Mem.valid_block m bg ->
  evf m (Internal OB.f_calc_new_obj_vel_and_pos_y) [Vptr bs os; Vsingle h; Vsingle vx; Vsingle vz] t m' vr ->
  fr Rg m m' /\ (exists o', Mem.load Mint32 m' bpe 0 = Some (Vptr bg o'))
  /\ exists y' v' fv', Mem.load Mfloat32 m' pool (oo + 164) = Some (Vsingle y') /\ Mem.load Mfloat32 m' pool (oo + 176) = Some (Vsingle v')
       /\ Mem.load Mfloat32 m' pool (oo + 184) = Some (Vsingle fv') /\ yr y' v' /\ isz fv'.
Proof.
  intros m bs os h vx vz nx nz y v fv op t m' vr Lc Lnx Lny Lnz Znx Znz Zvx Zvz Zfv Y Fh Hh Ly Lv Lfv Lg Lf Lp Vg H.
  destruct (yr_step y v h Y Fh Hh) as (C75 & Y'). destruct (yr_f1 y v Y) as (Fv1 & Fv2).
  change BuddyPlace.f_grav with f_g in *. fstartv OB.f_calc_new_obj_vel_and_pos_y.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF; rename A1 into Al; rename M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al).
  assert (F0 : fr none m mA) by (eapply fr_alloc; exact Al).
  assert (Fr : fr (Rl m) m mA) by (eapply fr_impl; [ | exact F0 ]; intros ? ? _ []).
  assert (VF : Mem.valid_block mA bF) by exact (Mem.valid_new_block _ _ _ _ _ Al).
  assert (N1 : bF <> pool) by (intros ->; exact (NF (load_valid _ _ _ _ _ Ly))). assert (N2 : bF <> bco) by (intros ->; exact (NF (load_valid _ _ _ _ _ Lc))).
  assert (N3 : bF <> bpe) by (intros ->; exact (NF (load_valid _ _ _ _ _ Lp))). assert (N4 : bF <> bg) by (intros ->; exact (NF Vg)).
  repeat match goal with K : Mem.load ?ch m ?b ?z = Some ?w |- _ =>
    assert (Mem.load ch mA b z = Some w) by (rewrite (none_ld _ _ _ _ _ F0 (load_valid _ _ _ _ _ K)); exact K); clear K end.
  assert (Vg' : Mem.valid_block mA bg) by exact (fr_valid _ _ _ _ F0 Vg). clear Al F0.
  rewrite !padd_add in *.
  set (Inv := fun (yy vv : float32) (mk : mem) => fr (Rl m) m mk /\ (exists o', Mem.load Mint32 mk bpe 0 = Some (Vptr bg o'))
    /\ Mem.load Mint32 mk bco 0 = Some (Vptr pool (Ptrofs.repr oo)) /\ Mem.load Mfloat32 mk pool (oo + 164) = Some (Vsingle yy)
    /\ Mem.load Mfloat32 mk pool (oo + 176) = Some (Vsingle vv) /\ Mem.load Mfloat32 mk pool (oo + 184) = Some (Vsingle fv)
    /\ Mem.load Mfloat32 mk pool (oo + 228) = Some (Vsingle f_g) /\ Mem.load Mfloat32 mk pool (oo + 368) = Some (Vsingle BuddyPlace.f_fric)).
  set (LN := [(OB._objFloorY, Vsingle h); (OB._objVelX, Vsingle vx); (OB._objVelZ, Vsingle vz);
    (OB._floor_nX, Vsingle nx); (OB._floor_nY, Vsingle BuddyGeo.f1); (OB._floor_nZ, Vsingle nz)] : lenv).
  Ltac nrm := let v := fresh "v" in let E := fresh "E" in intros v E; rewrite ?padd2 in E;
    match goal with K : Mem.load ?ch ?m ?b ?z = Some ?w |- _ => match type of E with Mem.load ch m b _ = _ =>
      let X := fresh "X" in pose proof (eq_trans (eq_sym K) E) as X; injection X as <-; clear E; evs end end.
  Ltac cur1 := stp; stp; vk; gl; evs; ldk; evs; stp; stp; try progress cpos; ldk; evs.
  Ltac nx2 := lazymatch goal with |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ => sf | _ => nx1 end.
  Ltac inv0 := match goal with I : ?Inv _ _ _ |- _ => let Fr := fresh "Fr" in let o' := fresh "op" in destruct I as (Fr & (o' & ?) & ? & ? & ? & ? & ? & ?) end.
  Ltac nrml := lazymatch goal with |- lsub _ _ /\ _ => idtac | _ => split; [ reflexivity | ] end.
  Ltac jend Inv := nrml; split; [ known | unfold Inv; repeat (split; [ first [ assumption | (eexists; eassumption) ] | ]); assumption ].
  do 3 (stp; stp; nrm).
  apply (wp_join _ _ _ _ _ LN (Inv y (Float32.sub v f_g))).
  { repeat nx2. unfold LN. jend Inv. }
  clear Fr. intros m1 I1.
  apply (wp_join _ _ _ _ _ LN (Inv y (Float32.sub v f_g))).
  { unfold LN. inv0. repeat nx2. yb.
    - exfalso. dv. rewrite d75_s, dcmp in C by (first [ exact Fv1 | exact (proj1 p75_val) ]). congruence.
    - repeat nx2. jend Inv. }
  clear m1 I1. intros m1 I1.
  apply (wp_join _ _ _ _ _ LN (Inv y (vcap v))).
  { unfold LN. inv0. repeat nx2. yb; dv; rewrite dm75_s, dcmp in C by (first [ exact Fv1 | exact (proj1 m75_val) ]).
    - assert (Ec : vcap v = f_m75) by (unfold vcap; cbv zeta; rewrite C; reflexivity). rewrite <- sm75 in Ec. repeat nx2. dv. rewrite <- Ec in *. jend Inv.
    - assert (Ec : vcap v = Float32.sub v f_g) by (unfold vcap; cbv zeta; rewrite C; reflexivity). rewrite <- Ec in *. repeat nx2. jend Inv. }
  clear m1 I1. intros m1 I1. unfold ystep in Y'. cbv zeta in Y'. set (v2 := vcap v) in *.
  apply (wp_join _ _ _ _ _ LN (Inv (Float32.add y v2) v2)).
  { unfold LN. inv0. repeat nx2. jend Inv. }
  clear m1 I1. intros m1 I1. set (y1 := Float32.add y v2) in *.
  apply (wp_join _ _ _ _ _ LN (fun mk => exists y' v', yr y' v' /\ Inv y' v' mk)).
  { unfold LN. inv0. repeat nx2. yb; rewrite C in Y'; cbn [fst snd] in Y'.
    - repeat nx2. yb; dv; rewrite dm17_s, dcmp in C0 by (first [ exact Fv2 | exact m17_fin ]); rewrite C0 in Y'; cbv iota in Y'; repeat nx2; change (Float32.of_int (Int.repr 2)) with f_2 in *; rewrite ?i0_z in *;
        (nrml; split; [ known | do 2 eexists; split; [ exact Y' | ] ]); unfold Inv; repeat (split; [ first [ eassumption | (eexists; eassumption) ] | ]); assumption.
    - repeat nx2. nrml. split; [ known | do 2 eexists; split; [ exact Y' | ] ]. unfold Inv. repeat (split; [ first [ eassumption | (eexists; eassumption) ] | ]); assumption. }
  clear m1 I1 Y'. intros m1 (y' & v' & Y' & I1).
  apply (wp_join _ _ _ _ _ LN (Inv y' v')).
  { unfold LN. inv0. cur1. apply wp_any_if.
    - cur1. apply wp_seta. intros w. evs. jend Inv.
    - apply wp_seta. intros w. evs. jend Inv. }
  clear m1 I1. intros m1 I1.
  assert (Fin : forall mk fv', isz fv' -> fr (Rl m) m mk -> (exists o', Mem.load Mint32 mk bpe 0 = Some (Vptr bg o')) -> Mem.load Mfloat32 mk pool (oo + 164) = Some (Vsingle y') ->
    Mem.load Mfloat32 mk pool (oo + 176) = Some (Vsingle v') -> Mem.load Mfloat32 mk pool (oo + 184) = Some (Vsingle fv') -> forall mf, Mem.free_list mk [(bF, 0, 4)] = Some mf ->
    fr Rg m mf /\ (exists o', Mem.load Mint32 mf bpe 0 = Some (Vptr bg o')) /\ exists y' v' fv', Mem.load Mfloat32 mf pool (oo + 164) = Some (Vsingle y')
      /\ Mem.load Mfloat32 mf pool (oo + 176) = Some (Vsingle v') /\ Mem.load Mfloat32 mf pool (oo + 184) = Some (Vsingle fv') /\ yr y' v' /\ isz fv').
  { intros mk fv' Z' Fk (o' & A1) A2 A3 A4 mf Hf. apply fr_frees in Hf. cbn [map fst In] in Hf.
    assert (KF : forall ch b z w, b <> bF -> Mem.load ch mk b z = Some w -> Mem.load ch mf b z = Some w)
      by (intros ch b z w N L; apply (fr_keep _ _ _ _ _ _ _ Hf L); intros i _ [E | []]; congruence).
    split; [ apply fr_new; eapply fr_trans; [ exact Fk | eapply fr_impl; [ | exact Hf ]; intros b i _ [<- | []]; right; exact NF ] | ].
    split; [ exists o'; apply KF; [ congruence | exact A1 ] | ]. exists y', v', fv'. repeat (split; [ first [ exact Y' | exact Z' | (apply KF; [ congruence | assumption ]) ] | ]). exact Z'. }
  unfold LN. inv0. apply wp_any_if; [ | stp; uP; intros mf Hf; eapply Fin; try eassumption; eexists; eassumption ].
  assert (Ro : forall b fd, Genv.find_symbol ge OB._obj_orient_graph = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal OB.f_obj_orient_graph) by (intros b fd; exact (Rf _ _ b fd Ror)).
  assert (Rr : forall b fd, Genv.find_symbol ge OB._calc_obj_friction = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal OB.f_calc_obj_friction) by (intros b fd; exact (Rf _ _ b fd Rfr)).
  match goal with K : Mem.load Mint32 m1 bpe 0 = Some _ |- _ => rename K into Lp1 end.
  assert (Vp1 : Mem.valid_block m1 pool) by (eapply load_valid; match goal with K : Mem.load _ m1 pool _ = Some _ |- _ => exact K end).
  assert (Vg1 : Mem.valid_block m1 bg) by exact (fr_valid _ _ _ _ Fr Vg).
  stp. stp. stp. vk. gl. evs. ldk. evs. stp. repeat first [ pcast | o1 ]. callee Ro m2 EV. evs.
  assert (X : fr (fun b i => (b = bg \/ b = bpe) \/ (b = pool /\ oo + 80 <= i < oo + 84)) m1 m2 /\ exists o', Mem.load Mint32 m2 bpe 0 = Some (Vptr bg o'))
    by (eapply OrientFoot.orient_run; try exact EV; eassumption).
  destruct X as (K2 & o2 & Lp2). clear EV.
  assert (KK : forall ch b z w, b <> bg -> b <> bpe -> (b = pool -> z + size_chunk ch <= oo + 80 \/ oo + 84 <= z) -> Mem.load ch m1 b z = Some w -> Mem.load ch m2 b z = Some w).
  { intros ch b z w A1 A2 A3 L. apply (fr_keep _ _ _ _ _ _ _ K2 L). intros i Hi [[E | E] | (E & R)]; try contradiction. specialize (A3 E). lia. }
  assert (Fr2 : fr (Rl m) m m2).
  { eapply fr_trans; [ exact Fr | ]. eapply fr_impl; [ | exact K2 ]. intros b i _ [E | (E & R)]; left; [ left; exact E | right; split; [ exact E | exists (i - oo); unfold rg; lia ] ]. }
  repeat match goal with K : Mem.load ?ch m1 ?b ?z = Some ?w |- _ =>
    assert (Mem.load ch m2 b z = Some w) by first [ exact Lp2 | (apply KK; [ congruence | congruence | intros _; cbn [size_chunk]; lia | exact K ]) | (apply KK; [ congruence | congruence | intros Q; congruence | exact K ]) ]; clear K end.
  clear KK Vp1 Vg1. match goal with K : fr (Rl m) m m1 |- _ => clear K end. rename Fr2 into Fr.
  (* the slope's push: +-0, set to 0 *)
Ltac cur2 vv := stp; stp; stp; vk; gl; evs; ldk; evs; stp; stp; ldk; evs;
    lazymatch goal with |- wp _ _ _ _ ?L _ => eapply (wp_setf _ _ _ _ _ vv) end;
    [ known | cbv [fx fnd fop isft isit typeof tfloat tint noattr orb Pos.eqb OB._objVelX OB._objVelZ OB._floor_nX OB._floor_nY OB._floor_nZ OB._t'13 OB._t'11]; reflexivity | reflexivity | ]; evs.
  Ltac tst w Z := stp; stp; stp; repeat o1; dv; rewrite (proj1 (tiny_z w Z)); apply WallMiss.cond_b; [ intros _ | (let C := fresh "C" in intros C; discriminate C) ];
    stp; repeat o1; dv; rewrite (proj2 (tiny_z w Z)); apply WallMiss.cst_b; evs; stp; apply WallMiss.cond_b; [ intros _ | (let C := fresh "C" in intros C; discriminate C) ]; stp; repeat o1.
  Ltac zz := repeat match goal with Z : isz ?x |- _ => revert Z end; clear; intros; repeat match goal with Z : isz ?x |- _ => destruct Z as ([] & ->) end; apply iszb_ok; vm_compute; reflexivity.
  cur2 [(OB._objVelX, Vsingle vx); (OB._t'13, Vsingle f_g); (OB._floor_nX, Vsingle nx); (OB._floor_nY, Vsingle BuddyGeo.f1); (OB._floor_nZ, Vsingle nz)]. match goal with |- context [(OB._objVelX, Vsingle (Float32.add ?a ?b))] => set (wx := Float32.add a b) in * end.
  assert (Zx : isz wx) by ((subst wx; clear - Zvx Znx Znz; zz)). clearbody wx.
  cur2 [(OB._objVelZ, Vsingle vz); (OB._t'11, Vsingle f_g); (OB._floor_nX, Vsingle nx); (OB._floor_nY, Vsingle BuddyGeo.f1); (OB._floor_nZ, Vsingle nz)]. match goal with |- context [(OB._objVelZ, Vsingle (Float32.add ?a ?b))] => set (wz := Float32.add a b) in * end.
  assert (Zz : isz wz) by ((subst wz; clear - Zvz Znx Znz; zz)). clearbody wz.
  tst wx Zx. tst wz Zz.
  assert (Ne : Float32.cmp Cne (Float32.of_int (Int.repr 0)) (Float32.of_int (Int.repr 0)) = false) by (vm_compute; reflexivity).
  stp. stp. stp. repeat o1. rewrite Ne. apply WallMiss.cond_b; intros C; [ discriminate C | clear C ].
  stp. repeat o1. rewrite Ne. apply WallMiss.cst_b. evs. stp. apply WallMiss.cond_b; intros C; [ discriminate C | clear C ]. stp.
  stp. stp. repeat first [ gl | pcast | o1 ]. callee Rr m3 EV. evs.
  destruct (fric_run m2 bF _ m3 _ N1 N2 ltac:(assumption) ltac:(assumption) EV) as (K3 & LF). clear EV.
  assert (Fr3 : fr (Rl m) m m3) by (eapply fr_trans; [ exact Fr | eapply fr_impl; [ | exact K3 ]; intros b i _ ->; right; exact NF ]).
  repeat match goal with K : Mem.load ?ch m2 ?b ?z = Some ?w |- _ =>
    assert (Mem.load ch m3 b z = Some w) by (apply (fr_keep _ _ _ _ _ _ _ K3 K); intros ? _ E; congruence); clear K end.
  clear K3 K2 Fr. rename Fr3 into Fr. stp. stp. repeat first [ pcast | o1 ].
  intros w m4 C. pose proof (Hsq _ _ _ _ C). subst m4. apply (Hsv sq00 _ _ _ (proj1 sq00_ok)) in C. subst w. evs.
  destruct sq00_ok as (_ & Zs). cur1.
  repeat nx2. uP. intros mf Hf. eapply Fin; [ exact Zs | eassumption | eexists; eassumption | eassumption.. ].
Qed.
End CY.
