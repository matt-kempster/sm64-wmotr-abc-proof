(* ======================================================================= *)
(* SpawnStay.v -- 6450 (the entry fall) keeps x and z: the pieces proved.    *)
(*   ms_get, ms_put, ms_get_el, ms_put_el   WpKit rules for m->f and         *)
(*               m->f[i] (WpKit's table has no MarioState)                  *)
(*   fwd0_run    mario_set_forward_vel(m, 0) leaves vel[0], vel[2] +0 or -0  *)
(*   step_same   the quarter step's pos + vel / 4 is then pos, exactly       *)
(*   at_entry_eq a point at the entry IS (-67, -16)                         *)
(* LEFT (6450's handler, launch_mario_until_land(m, 4915, 86, 0)):           *)
(*   perform_air_quarter_step: vec3f_copy; two resolve_and_return_wall_      *)
(*     collisions (WallStay.res_stay, WallStay.entry_clean); find_floor,     *)
(*     vec3f_find_ceil, find_water_level (frames only); every store to pos   *)
(*     x, z then writes back what was there, and no wall is found;           *)
(*   perform_air_step: 4 of them (wp_loop), then gravity and wind (vel[1]);  *)
(*   set_mario_animation, set_mario_action, set_water_plunge_action: frames. *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario surface_load.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts LidHold LidPlat HoldMore CopyHold.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation f0 := (Float32.of_bits (Int.repr 0)).
Definition MS : type := Tstruct mario._MarioState noattr.
Definition isz (f : float32) : Prop := exists s, f = Binary.B754_zero 24 128 s.

(* ---- 1. floats ---- *)
Lemma mul_isz : forall f, fb 1 f -> isz (Float32.mul f f0).
Proof.
  intros f (F & _). assert (E0 : f0 = Binary.B754_zero 24 128 false) by (vm_compute; reflexivity). rewrite E0.
  destruct f as [s | s | s pl e | s mm e Hb]; try discriminate F; exists (xorb s false); reflexivity.
Qed.
Lemma bits_inj : forall a b, Float32.to_bits a = Float32.to_bits b -> a = b.
Proof. intros a b H. rewrite <- (Float32.of_to_bits a), <- (Float32.of_to_bits b), H. reflexivity. Qed.
Lemma step_same : forall k v, In k [-67; -16] -> isz v ->
  Float32.add (fi k) (Float32.div v (Float32.of_bits (Int.repr 1082130432))) = fi k.
Proof.
  intros k v I (s & ->). cbn [In] in I. destruct I as [<- | [<- | []]]; destruct s;
    apply bits_inj; vm_compute; reflexivity.
Qed.
Lemma feq_eq : forall f k, In k [-67; -16] -> feq f k = true -> f = fi k.
Proof.
  intros f k I H. apply feq_btw in H.
  assert (Fk : Binary.is_finite_strict 24 128 (fi k) = true) by (cbn [In] in I; destruct I as [<- | [<- | []]]; vm_compute; reflexivity).
  assert (Fk' : Binary.is_finite 24 128 (fi k) = true) by (destruct (fi k); try discriminate Fk; reflexivity).
  pose proof (btw_fin _ _ _ Fk' Fk' H) as Ff. unfold btw in H. apply andb_prop in H as (H1 & H2).
  assert (E : Binary.B2R 24 128 f = Binary.B2R 24 128 (fi k)) by (apply Rle_antisym; [ exact (le_R _ _ Ff Fk' H2) | exact (le_R _ _ Fk' Ff H1) ]).
  apply Binary.B2R_inj; [ | exact Fk | exact E ].
  destruct f as [s | s | s pl e | s mm e Hb]; try discriminate Ff; [ | reflexivity ].
  exfalso. cbn [Binary.B2R] in E. symmetry in E. destruct (fi k) as [s1 | s1 | s1 pl e | s1 m1 e1 Hb1]; try discriminate Fk.
  cbn [Binary.B2R] in E. apply Float_prop.eq_0_F2R in E. destruct s1; discriminate E.
Qed.
Lemma at_entry_eq : forall x z, at_entry x z = true -> x = fi (-67) /\ z = fi (-16).
Proof. intros x z H. unfold at_entry in H. apply andb_prop in H as (A & B). split; apply feq_eq; try assumption; cbn; auto. Qed.

(* ---- 2. MarioState's fields ---- *)
Section MSF.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable e : env.
Variables (bm : block) (X : ident) (ty0 : type).
Notation fld f ty := (Efield (Ederef (Etempvar X ty0) MS) f ty).
Notation el f n i := (Ederef (Ebinop Oadd (fld f (tarray tfloat n)) (Econst_int (Int.repr i) tint) (tptr tfloat)) tfloat).
Notation fo_ms f d := (fo1 (prog_comp_env mario.prog) mario._MarioState f d).
Lemma ms_ofs : forall f d co, fo_ms f d = true -> (genv_cenv ge) ! mario._MarioState = Some co -> field_offset ge f (co_members co) = OK (d, Full).
Proof. intros f d co F C. exact (fo1_lift _ _ _ _ _ co F Hcm C). Qed.

Lemma ms_lv : forall le m f ty b o bf d, fo_ms f d = true -> le ! X = Some (Vptr bm (Ptrofs.repr 0)) ->
  eval_lvalue ge e le m (fld f ty) b o bf -> b = bm /\ o = Ptrofs.repr d /\ bf = Full.
Proof.
  intros le m f ty b o bf d F T H. inv H; [ | match goal with K : typeof _ = _ |- _ => discriminate K end ].
  match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; injection K as <- <- end.
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : le ! X = Some (Vptr _ _), K2 : le ! X = Some _ |- _ => rewrite T in *; injection K as <- <- end || idtac.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end.
  match goal with C : _ ! mario._MarioState = Some ?co, K : field_offset _ _ _ = OK _ |- _ =>
    pose proof (ms_ofs f d co F C) as Fo; clear F; assert (Eo : OK (d, Full) = OK (delta, bf)) by congruence; injection Eo as <- <- end.
  repeat match goal with K : le ! X = Some _ |- _ => rewrite T in K; injection K as <- <- end.
  rewrite Ptrofs.add_zero_l. auto.
Qed.
Lemma el_lv : forall le m f n i b o bf d, fo_ms f d = true -> 0 <= d <= 1000 -> 0 <= i <= 2 -> le ! X = Some (Vptr bm (Ptrofs.repr 0)) ->
  eval_lvalue ge e le m (el f n i) b o bf -> b = bm /\ o = Ptrofs.repr (d + 4 * i) /\ bf = Full.
Proof.
  intros le m f n i b o bf d F Rd Ri T H. inv H.
  match goal with K : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K; [ | match goal with Q : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Q end ] end.
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => destruct (ms_lv _ _ _ _ _ _ _ d F T K) as (-> & -> & ->) end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end.
  match goal with K : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    change (Some (Vptr bm (Ptrofs.add (Ptrofs.repr d) (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed (Int.repr i))))) = Some (Vptr b o)) in K;
    rewrite padd_mul in K; injection K as <- <- end.
  split; [ reflexivity | split; [ | reflexivity ] ]. unfold padd. rewrite Int.signed_repr, Ptrofs.unsigned_repr by num. reflexivity.
Qed.

Section RULES.
Variables (a : expr) (d : Z) (ch : memory_chunk).
Hypothesis LV : forall le m b o bf, le ! X = Some (Vptr bm (Ptrofs.repr 0)) -> eval_lvalue ge e le m a b o bf -> b = bm /\ o = Ptrofs.repr d /\ bf = Full.
Hypothesis Shp : match a with Efield _ _ _ | Ederef _ _ => True | _ => False end.
Hypothesis AM : access_mode (typeof a) = By_value ch.
Hypothesis Rd : 0 <= d <= 4000.
Lemma get_g : forall x (Q : post) L m, fnd L X = Some (Vptr bm (Ptrofs.repr 0)) ->
  (forall v, Mem.load ch m bm d = Some v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof.
  intros x Q L m T H le t le' m' out A Y. inv Y. eexists. split; [ apply agree_up; exact A | ]. apply H.
  match goal with K : eval_expr _ _ _ _ a _ |- _ => inv K; try contradiction end.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (LV _ _ _ _ _ (A _ _ T) K) as (-> & -> & ->) end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; match goal with K : access_mode _ = _ |- _ => rewrite AM in K; try discriminate K; injection K as <- end.
  match goal with K : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in K; rewrite Ptrofs.unsigned_repr in K by num; exact K end.
Qed.
Lemma put_g : forall a2 (Q : post) L m, fnd L X = Some (Vptr bm (Ptrofs.repr 0)) ->
  evP ge e m L a2 (fun v2 => cst m v2 (typeof a2) (typeof a) (fun v => forall m', Mem.store ch m bm d v = Some m' -> Q Out_normal L m')) ->
  wp ge e (Sassign a a2) Q L m.
Proof.
  intros a2 Q L m T H le t le' m' out A Y. inv Y. exists L. split; [ exact A | ].
  match goal with E1 : eval_lvalue _ _ _ _ a _ _ _ |- _ => destruct (LV _ _ _ _ _ (A _ _ T) E1) as (-> & -> & ->) end.
  lazymatch goal with E2 : eval_expr _ _ _ _ a2 _, K : sem_cast _ _ _ _ = Some _ |- _ =>
    pose proof (cst_ok _ _ _ _ _ _ K (proj1 (ev_ok ge Hcenv e _ L _ A) _ _ E2 _ H)) as K3 end.
  cbv beta in K3. match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => inv K end;
    match goal with K : access_mode _ = _ |- _ => rewrite AM in K; try discriminate K; injection K as <- end.
  apply K3. match goal with K : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in K; rewrite Ptrofs.unsigned_repr in K by num; exact K end.
Qed.
End RULES.
End MSF.

(* ---- 3. mario_set_forward_vel(m, 0) ---- *)
Section FWD.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (bm bs : block).
Hypothesis Hbs : Genv.find_symbol ge mario._gSineTable = Some bs.
Hypothesis Nbs : bs <> bm.

Notation TAB := (Evar mario._gSineTable (tarray tfloat 0)).
Lemma add_blk : forall m o t2 v2 b o' t1, t1 = tarray tfloat 0 \/ t1 = tptr tfloat -> t2 = tint ->
  sem_binary_operation ge Oadd (Vptr bs o) t1 v2 t2 m = Some (Vptr b o') -> b = bs.
Proof.
  intros m o t2 v2 b o' t1 [-> | ->] -> H; destruct v2; try discriminate H;
    match type of H with sem_binary_operation _ _ (Vptr bs ?oo) _ (Vint ?i) _ _ = _ =>
      change (Some (Vptr bs (Ptrofs.add oo (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed i)))) = Some (Vptr b o')) in H end; congruence.
Qed.
Lemma tab_ev : forall le m v, eval_expr ge empty_env le m TAB v -> v = Vptr bs Ptrofs.zero.
Proof.
  intros le m v H. inv H. match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end;
    [ match goal with K : empty_env ! _ = _ |- _ => rewrite PTree.gempty in K; discriminate K end | ].
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => discriminate K end. congruence.
Qed.
Lemma sin_get : forall x A I (Q : post) L m,
  A = TAB \/ (exists c, A = Ebinop Oadd TAB (Econst_int c tint) (tptr tfloat)) -> typeof I = tint ->
  (forall v z, Mem.load Mfloat32 m bs z = Some v -> Q Out_normal (up x v L) m) ->
  wp ge empty_env (Sset x (Ederef (Ebinop Oadd A I (tptr tfloat)) tfloat)) Q L m.
Proof.
  intros x A I Q L m HA TI H le t le' m' out Ag Y. inv Y. eexists. split; [ apply agree_up; exact Ag | ].
  assert (AV : forall w, eval_expr ge empty_env le m' A w -> exists o, w = Vptr bs o \/ forall b' o', w <> Vptr b' o').
  { intros w Ew. destruct HA as [-> | (c & ->)]; [ rewrite (tab_ev _ _ _ Ew); eauto | ].
    inv Ew; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
    match goal with K : eval_expr _ _ _ _ TAB _ |- _ => apply tab_ev in K; subst end.
    match goal with K : sem_binary_operation _ _ _ _ _ _ _ = Some w |- _ => rename K into Sb end.
    destruct w as [| | | | | b' o']; try (exists Ptrofs.zero; right; congruence).
    exists o'. left. f_equal. exact (add_blk _ _ _ _ _ _ _ (or_introl eq_refl) eq_refl Sb). }
  assert (TA : typeof A = tarray tfloat 0 \/ typeof A = tptr tfloat) by (destruct HA as [-> | (c & ->)]; auto).
  match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end.
  match goal with K : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv K2 end ] end.
  match goal with Ea : eval_expr _ _ _ _ A ?w, Sb : sem_binary_operation _ _ ?w _ _ _ _ = Some (Vptr ?b1 _), D : deref_loc _ _ ?b2 _ _ _ |- _ =>
    destruct (AV _ Ea) as (o1 & [-> | Nw]);
    [ pose proof (add_blk _ _ _ _ _ _ _ TA TI Sb); subst b1
    | exfalso; rewrite TI in Sb; destruct TA as [TA | TA]; rewrite TA in Sb; destruct w; try (exact (Nw _ _ eq_refl)); clear -Sb;
      match type of Sb with sem_binary_operation _ _ _ _ ?w2 _ _ = _ => destruct w2; discriminate Sb end ];
    inv D; match goal with K : access_mode _ = _ |- _ => try discriminate K; injection K as <- end end.
  match goal with K : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in K; exact (H _ _ K) end.
Qed.

Definition Fv : reg := fun b z => b = bm /\ (72 <= z < 76 \/ 80 <= z < 96).
Ltac gt d := eapply (get_g ge empty_env bm mario._m _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm empty_env bm mario._m); [ vm_compute; reflexivity | assumption ] | exact I | reflexivity | lia | clo; reflexivity | ].
Ltac pt d := eapply (put_g ge Hcenv empty_env bm mario._m _ d); [ intros ? ? ? ? ? ?; eapply (ms_lv ge Hcm empty_env bm mario._m); [ vm_compute; reflexivity | assumption ] | reflexivity | lia | clo; reflexivity | ].
Ltac pte d0 i := eapply (put_g ge Hcenv empty_env bm mario._m _ (d0 + 4 * i)); [ intros ? ? ? ? ? ?; eapply (el_lv ge Hcm empty_env bm mario._m); [ vm_compute; reflexivity | lia | lia | assumption ] | reflexivity | lia | clo; reflexivity | ].

Ltac gk d := gt d; let v := fresh "v" in let E := fresh "E" in intros v E;
  match goal with K : Mem.load Mfloat32 ?m bm d = Some _ |- _ => match type of E with Mem.load _ m _ _ = _ => rewrite K in E; injection E as <- end end; evs.
Lemma so_st : forall m ch z v m1, Mem.store ch m bm z v = Some m1 -> sine_ok ge m -> sine_ok ge m1.
Proof.
  intros m ch z v m1 S. apply (sine_keep ge (fun b _ => b = bm)); [ exact (fr_store _ _ _ _ _ _ _ S (fun _ _ => eq_refl)) | ].
  intros b z0 E ->. apply Nbs. change (Genv.find_symbol ge mario._gSineTable = Some bm) in E. congruence.
Qed.
Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
(* store a known float, carry the known loads and the table *)
Ltac sv := evs; repeat fcast; let m1 := fresh "mc" in let S := fresh "S" in intros m1 S;
  match type of S with Mem.store _ ?m ?b ?z ?w = Some ?m1 => assert (Mem.load Mfloat32 m1 b z = Some w) by exact (Mem.load_store_same _ _ _ _ _ _ S);
    match goal with SO : sine_ok ge m |- _ => pose proof (so_st _ _ _ _ _ S SO) end end; carry S.
Ltac sn A := eapply sin_get; [ A | reflexivity | ]; let v := fresh "v" in let z := fresh "z" in let E := fresh "E" in intros v z E;
  match type of E with Mem.load _ ?m _ _ = _ => match goal with SO : sine_ok ge m |- _ =>
    let f := fresh "f" in let F := fresh "F" in destruct (proj1 (proj2 (SO _ Hbs)) _ _ E) as (f & -> & F) end end; evs.
Ltac ml := let v := fresh "v" in let E := fresh "E" in intros v E;
  match type of E with sem_binary_operation _ _ (Vsingle ?a) _ (Vsingle ?b) _ _ = _ => change (Some (Vsingle (Float32.mul a b)) = Some v) in E end; injection E as <-; evs.

Theorem fwd0_run : forall m t m' vr, sine_ok ge m ->
  eval_funcall function_entry2 ge m (Internal mario.f_mario_set_forward_vel) [Vptr bm (Ptrofs.repr 0); Vsingle f0] t m' vr ->
  fr Fv m m' /\ exists vx vz, Mem.load Mfloat32 m' bm 72 = Some (Vsingle vx) /\ isz vx /\ Mem.load Mfloat32 m' bm 80 = Some (Vsingle vz) /\ isz vz.
Proof.
  intros m t m' vr SO H. fstart mario.f_mario_set_forward_vel.
  stp. pt 84. sv.
  stp. stp. apply wp_seta. intros ?. evs. stp. sn ltac:(left; reflexivity). stp. gk 84. pt 88. evs. ml. sv.
  stp. stp. apply wp_seta. intros ?. evs. stp. sn ltac:(right; eexists; reflexivity). stp. gk 84. pt 92. evs. ml. sv.
  stp. stp. gk 88. pte 72 0. sv. stp. gk 92. pte 72 2. sv.
  unfold Post. evs. split.
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]).
  - do 2 eexists. split; [ eassumption | split; [ apply mul_isz; assumption | split; [ eassumption | apply mul_isz; assumption ] ] ].
Qed.
End FWD.
