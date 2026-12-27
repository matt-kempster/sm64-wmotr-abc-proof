(* ======================================================================= *)
(* BuddyNear.v -- the buddy finds the lid: BuddyCalls.near_ok, from the real *)
(* cur_obj_nearest_object_with_behavior.                                    *)
(*   dist_val    dist_between_objects is the float32 root of the squares     *)
(*   find_real   the loop over ring 9: it writes only *dist, and returns     *)
(*               NULL only if no lid of the ring is live                     *)
(*   near_real   near_ok                                                     *)
(* A lid counts at once: its field `behavior` is the script searched for     *)
(* (ent's e_lids), it is not the buddy, and BuddyFloat.dist_ok puts the root *)
(* below the first bound.                                                   *)
(* Premises (Section hypotheses, not in a capstone): what sqrtf returns      *)
(* (FpuValue.sqrtf_value) and that it changes no memory (TRUST 3.5).         *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers memory.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FpuValue.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require BuddyFloat.
Import ListNotations.
Local Open Scope Z_scope.
Module GM := SM64.Generated.memory.
Local Opaque CM.load.

(* ---- 1. pointers compared ---- *)
Lemma cmp_ptr_ok : forall ge m c b1 o1 b2 o2 (t1 t2 : type) v,
  classify_cmp t1 t2 = cmp_case_pp -> c = Oeq \/ c = One ->
  sem_binary_operation ge c (Vptr b1 o1) t1 (Vptr b2 o2) t2 m = Some v ->
  v = Val.of_bool (match c with Oeq => (Pos.eqb b1 b2 && (Ptrofs.unsigned o1 =? Ptrofs.unsigned o2))%bool | _ => negb (Pos.eqb b1 b2 && (Ptrofs.unsigned o1 =? Ptrofs.unsigned o2)) end).
Proof.
  intros ge m c b1 o1 b2 o2 t1 t2 v Hc Hop H.
  assert (K : forall cc, sem_cmp cc (Vptr b1 o1) t1 (Vptr b2 o2) t2 m = Some v -> cc = Ceq \/ cc = Cne ->
    v = Val.of_bool (match cc with Ceq => (Pos.eqb b1 b2 && (Ptrofs.unsigned o1 =? Ptrofs.unsigned o2))%bool | _ => negb (Pos.eqb b1 b2 && (Ptrofs.unsigned o1 =? Ptrofs.unsigned o2)) end)).
  { intros cc X Hcc. unfold sem_cmp in X. rewrite Hc in X. unfold cmp_ptr in X. change Archi.ptr64 with false in X. cbv iota in X. cbn [Val.cmpu_bool] in X.
    change Archi.ptr64 with false in X. cbv iota in X.
    assert (Eo : Ptrofs.eq o1 o2 = (Ptrofs.unsigned o1 =? Ptrofs.unsigned o2)).
    { unfold Ptrofs.eq. destruct (zeq (Ptrofs.unsigned o1) (Ptrofs.unsigned o2)) as [e | e]; symmetry; [ apply Z.eqb_eq | apply Z.eqb_neq ]; exact e. }
    destruct (eq_block b1 b2) as [-> | N].
    - rewrite Pos.eqb_refl. cbn [andb]. rewrite <- Eo. match type of X with context [if ?q then _ else _] => destruct q end; [ | discriminate X ].
      destruct Hcc as [-> | ->]; cbn in X; injection X as <-; reflexivity.
    - rewrite (proj2 (Pos.eqb_neq _ _) N). cbn [andb]. match type of X with context [if ?q then _ else _] => destruct q end; [ | discriminate X ].
      destruct Hcc as [-> | ->]; cbn in X; injection X as <-; reflexivity. }
  destruct Hop as [-> | ->]; cbn [sem_binary_operation] in H; [ exact (K Ceq H (or_introl eq_refl)) | exact (K Cne H (or_intror eq_refl)) ].
Qed.
Lemma lt_f32 : forall ge m a b v, sem_binary_operation ge Olt (Vsingle a) tfloat (Vsingle b) tfloat m = Some v -> v = Val.of_bool (Float32.cmp Clt a b).
Proof. intros ge m a b v H. change (Some (Val.of_bool (Float32.cmp Clt a b)) = Some v) in H. injection H as <-. reflexivity. Qed.
Ltac cp := lazymatch goal with |- forall v, sem_binary_operation _ _ (Vptr _ _) _ (Vptr _ _) _ _ = Some v -> _ =>
  let E := fresh "E" in intros ? E; apply cmp_ptr_ok in E; [ | reflexivity | auto ]; subst end.
Ltac fsub := lazymatch goal with |- forall v, sem_binary_operation ?g Osub (Vsingle ?a) ?t1 (Vsingle ?b) ?t2 ?m = Some v -> _ =>
  let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vsingle (Float32.sub a b)) = Some v) in E; injection E as <-; evs end.

(* BuddyCalls' tactics (local to its section) *)
(* unread values *)
Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => first [ ldk | intros ? _ ]
  | |- forall (_ : ptrofs) (_ : bitfield), _ => let bf := fresh "bf" in intros ? bf; destruct bf; unfold drf; evs
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- cond _ _ _ _ _ => apply cond_any
  | |- vK _ _ _ _ => unfold vK at 1
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- _ /\ _ => split; [ reflexivity | ]
  | |- dK ?v _ => is_var v; destruct v; try exact I
  | |- fK _ _ ?v _ => is_var v; destruct v; try exact I end.
Ltac u1 := first [ stp | gl | un1 | progress anyv ]; evs.
Ltac us := repeat u1.
(* the same, with no temp looked at *)
Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | u1 ].
Ltac cmpv := lazymatch goal with |- forall v, sem_binary_operation ?g ?op (Vint ?a) ?t1 (Vint ?b) ?t2 ?m = Some v -> _ =>
  let r := lazymatch op with Oeq => constr:(Val.of_bool (Int.eq a b)) | One => constr:(Val.of_bool (negb (Int.eq a b))) | Olt => constr:(Val.of_bool (Int.lt a b))
    | Oand => constr:(Vint (Int.and a b)) | Oor => constr:(Vint (Int.or a b)) | Oadd => constr:(Vint (Int.add a b)) | Oshl => constr:(Vint (Int.shl a b)) end in
  let E := fresh "E" in intros ? E; change (sem_binary_operation g op (Vint a) t1 (Vint b) t2 m) with (Some r) in E; injection E as <- end.
Ltac casb := lazymatch goal with |- forall v, sem_cast (Vint ?a) ?t1 ?t2 ?m = Some v -> _ =>
  let E := fresh "E" in intros ? E; let r := eval vm_compute in (sem_cast (Vint a) t1 t2 Mem.empty) in
  lazymatch r with Some (Vint ?q) => let z := eval vm_compute in (Int.unsigned q) in change (sem_cast (Vint a) t1 t2 m) with (Some (Vint (Int.repr z))) in E; injection E as <- end end.
Ltac ieq := repeat match goal with
  | |- context [Int.sign_ext 16 (Int.repr ?a)] => lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      rewrite (sext_small a) by lia
  | |- context [Int.sign_ext 16 Int.one] => change (Int.sign_ext 16 Int.one) with (Int.repr 1)
  | |- context [Int.eq (Int.repr ?a) (Int.repr ?b)] =>
  lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; lazymatch b with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
  let r := eval vm_compute in (Int.eq (Int.repr a) (Int.repr b)) in change (Int.eq (Int.repr a) (Int.repr b)) with r end.

(* BuddyReal's *)
Ltac nxt R := match type of R with match ?A with Some _ => _ | None => None end = Some _ =>
  let E := fresh "E" in destruct A eqn:E; [ | discriminate R ] end.


Section NEAR.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Let Hoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := cenv_of lp _ (linked12_LO_object_helpers lp H12).
(* sqrtf: its value, and that it changes no memory *)
Hypothesis SV : sqrtf_value.
Hypothesis Hsq : forall va m v m', calls G OH._sqrtf va m v m' -> m' = m.

(* ---- 2. the leaves ---- *)
Lemma dm_seg : (prog_defmap GM.prog) ! OH._segmented_to_virtual = Some (Gfun (Internal GM.f_segmented_to_virtual)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_lst : (prog_defmap OH.prog) ! OH._get_object_list_from_behavior = Some (Gfun (Internal OH.f_get_object_list_from_behavior)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_dst : (prog_defmap OH.prog) ! OH._dist_between_objects = Some (Gfun (Internal OH.f_dist_between_objects)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_fnd : (prog_defmap OH.prog) ! OH._cur_obj_find_nearest_object_with_behavior = Some (Gfun (Internal OH.f_cur_obj_find_nearest_object_with_behavior)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_nst : (prog_defmap OH.prog) ! OB._cur_obj_nearest_object_with_behavior = Some (Gfun (Internal OH.f_cur_obj_nearest_object_with_behavior)).
Proof. vm_compute. reflexivity. Qed.
Lemma fo_nx : fo1 (prog_comp_env OH.prog) OH._ObjectNode OH._next 96 = true. Proof. vm_compute. reflexivity. Qed.
Lemma sz_node : sz1 (prog_comp_env OH.prog) OH._ObjectNode 104 = true. Proof. vm_compute. reflexivity. Qed.
Lemma fo_hd : fo1 (prog_comp_env OH.prog) OH._Object OH._header 0 = true. Proof. vm_compute. reflexivity. Qed.

Lemma seg_real : forall b o m v m', calls G OH._segmented_to_virtual [Vptr b o] m v m' -> m' = m /\ v = Vptr b o.
Proof.
  intros b o m v m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_memory lp H12) dm_seg _ _ S F) in H. clear S F bl fd.
  fstart GM.f_segmented_to_virtual. repeat stp. unfold Post; evs. split; reflexivity.
Qed.
Lemma lst_real : forall b m v m', Mem.load Mint32 m b 0 = Some (Vint (Int.repr 589824)) ->
  calls G OH._get_object_list_from_behavior [Vptr b Ptrofs.zero] m v m' -> m' = m /\ v = Vint (Int.repr 9).
Proof.
  intros b m v m' L (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_lst _ _ S F) in H. clear S F bl fd.
  Ltac shr := lazymatch goal with |- forall v, sem_binary_operation ?g Oshr (Vint ?a) ?t1 (Vint ?b) ?t2 ?m = Some v -> _ =>
    let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Vint (Int.shru a b)) = Some v) in E; injection E as <- end.
  change Ptrofs.zero with (Ptrofs.repr 0) in H. fstart OH.f_get_object_list_from_behavior.
  repeat first [ stp | ldk; evs | shr; evs | cmpv; evs | casb; evs
    | progress (change (Int.shru (Int.repr 589824) (Int.repr 24)) with (Int.repr 0); change (Int.shru (Int.repr 589824) (Int.repr 16)) with (Int.repr 9);
        change (Int.and (Int.repr 9) (Int.repr 65535)) with (Int.repr 9); ieq; unfold Val.of_bool, Vtrue, Vfalse; evs) ].
  all: try (unfold Post; evs; repeat first [ casb; evs ]; split; reflexivity).
Qed.
Lemma dst_mem : forall va m v m', calls G OH._dist_between_objects va m v m' -> m' = m.
Proof.
  intros va m v m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_dst _ _ S F) in H. clear S F bl fd.
  pose proof (arity _ _ _ _ _ _ _ H) as Ar. destruct va as [| v1 [| v2 [| v3 va]]]; try discriminate Ar.
  fstart OH.f_dist_between_objects. ua. intros w m1 C. apply Hsq in C. subst m1. ua. unfold Post; evs; ua; reflexivity.
Qed.
Lemma sqrt_real : forall x m v m', sqrt_in x = true -> calls G OH._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x) /\ m' = m.
Proof. intros x m v m' Hx (b & fd & t & S & F & H). exact (sqrtf_must SV lp H12 b fd x m t v m' Hx S F H). Qed.
Lemma dist_val : forall pool a c m v m' x1 y1 z1 x y z, 0 <= a -> a + 608 <= 4294967295 -> 0 <= c -> c + 608 <= 4294967295 ->
  ldfl m pool (a + 160) x1 -> ldfl m pool (a + 164) y1 -> ldfl m pool (a + 168) z1 ->
  ldfl m pool (c + 160) x -> ldfl m pool (c + 164) y -> ldfl m pool (c + 168) z -> sqrt_in (BuddyFloat.d2of x1 y1 z1 x y z) = true ->
  calls G OH._dist_between_objects [Vptr pool (Ptrofs.repr a); Vptr pool (Ptrofs.repr c)] m v m' ->
  v = Vsingle (Float32.sqrt (BuddyFloat.d2of x1 y1 z1 x y z)).
Proof.
  intros pool a c m v m' x1 y1 z1 x y z A1 A2 C1 C2 L1 L2 L3 L4 L5 L6 Q (bl & fd & t & S & F & H).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_dst _ _ S F) in H. clear S F bl fd. unfold ldfl in *.
  fstart OH.f_dist_between_objects.
  repeat first [ stp | rewrite add_repr; cbn [Z.add]; evs | ldk; evs | fsub | fop ].
  intros w m1 C. change (calls G OH._sqrtf [Vsingle (BuddyFloat.d2of x1 y1 z1 x y z)] m w m1) in C. apply (sqrt_real _ _ _ _ Q) in C as (-> & ->).
  repeat first [ stp | fop ]. unfold Post; evs. repeat first [ stp | fop ]. reflexivity.
Qed.

(* ---- 3. the loop over ring 9, in one memory m ---- *)
Section WALK.
Variables (pool la bco bl : block) (m : mem) (k0 : Z) (R9 : list Z) (x1 y1 z1 : float32).
Hypothesis Npl : pool <> la.
Hypothesis Hco : Genv.find_symbol G OH._gCurrentObject = Some bco.
Hypothesis Lco : Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Hypothesis Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m b 0 = Some (Vptr la Ptrofs.zero).
Hypothesis Lbl : Mem.load Mint32 m bl 0 = Some (Vint (Int.repr 589824)).
Hypothesis R9_ring : ring_i m pool la 9 = Some R9.
Hypothesis R9_rng : forall k, In k R9 -> 0 <= k < NSLOT /\ k <> k0.
Hypothesis K0 : 0 <= k0 < NSLOT.
Hypothesis Px : ldfl m pool (k0 * OSZ + 160) x1.
Hypothesis Py : ldfl m pool (k0 * OSZ + 164) y1.
Hypothesis Qy : SurfFloat.fin (-8200) (-2000) y1.
Hypothesis Pz : ldfl m pool (k0 * OSZ + 168) z1.
Hypothesis Qx : feq x1 3684 = true.
Hypothesis Qz : feq z1 4660 = true.
(* the lids still to be found *)
Variable aim : Z -> Prop.
Hypothesis aim_dec : forall k, {aim k} + {~ aim k}.
Hypothesis Haim : forall k, In k R9 -> aim k -> (exists f, Mem.load Mint16signed m pool (k * OSZ + 116) = Some (Vint f) /\ Int.eq f Int.zero = false)
  /\ Mem.load Mint32 m pool (k * OSZ + 524) = Some (Vptr bl Ptrofs.zero)
  /\ exists x y z, ldfl m pool (k * OSZ + 160) x /\ ldfl m pool (k * OSZ + 164) y /\ ldfl m pool (k * OSZ + 168) z
    /\ (SurfFloat.fin 3700 8000 x \/ SurfFloat.fin (-8000) 3000 x) /\ SurfFloat.fb 8000 y /\ SurfFloat.fb 8000 z.

Notation HD := (Vptr la (Ptrofs.repr 936)).
Definition f0 : float32 := Float32.of_int (Int.repr 131072).
Definition best (l : list Z) (c md : val) : Prop :=
  (c = Vint (Int.repr 0) /\ md = Vsingle f0 /\ forall k, In k R9 -> aim k -> In k l) \/ exists o, c = Vptr pool o.
Definition env0 (dv cur c md : val) : lenv :=
  [(OH._obj, cur); (OH._listHead, HD); (OH._behaviorAddr, Vptr bl Ptrofs.zero); (OH._dist, dv); (OH._closestObj, c); (OH._minDist, md)].
Definition INV (dv : val) (L : lenv) (mm : mem) : Prop :=
  mm = m /\ exists prev cur n l c md, ring_from m pool la 936 prev cur n = Some l /\ (forall k, In k l -> In k R9) /\ best l c md /\ lsub (env0 dv cur c md) L.

Lemma slot_split : forall o k, slot_of o = Some k -> o = k * OSZ /\ 0 <= k < NSLOT.
Proof.
  intros o k H. unfold slot_of in H. destruct ((0 <=? o) && (o <? NSLOT * OSZ) && (o mod OSZ =? 0)) eqn:E; [ | discriminate H ]. injection H as <-.
  apply andb_prop in E as (E & E3). apply andb_prop in E as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Z.eqb_eq in E3.
  unfold OSZ, NSLOT in *. pose proof (Z.div_mod o 608 ltac:(lia)). split; [ lia | ]. split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ].
Qed.
Lemma ring_step : forall prev cur n l, ring_from m pool la 936 prev cur n = Some l ->
  cur = HD /\ l = [] \/ exists k l' nx n', cur = slot_v pool k /\ 0 <= k < NSLOT /\ l = k :: l'
    /\ Mem.load Mint32 m pool (k * OSZ + 96) = Some nx /\ ring_from m pool la 936 cur nx n' = Some l'.
Proof.
  intros prev cur n l H. destruct n as [| n]; [ discriminate H | ]. cbn [ring_from] in H. destruct cur as [| | | | | b o]; try discriminate H.
  destruct (eq_block b la && Z.eqb (Ptrofs.unsigned o) 936) eqn:Eh.
  - apply andb_prop in Eh as (E1 & E2). destruct (eq_block b la) as [-> |]; [ | discriminate E1 ]. apply Z.eqb_eq in E2.
    destruct (veqb _ _); [ | discriminate H ]. injection H as <-. left. split; [ | reflexivity ]. rewrite <- E2, Ptrofs.repr_unsigned. reflexivity.
  - right. destruct (eq_block b pool) as [-> |]; [ | discriminate H ]. destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:Es; [ | discriminate H ].
    apply slot_split in Es as (Eo & Rk). rewrite Eo in H. unfold ld32 in H. rewrite !CM.load_eq in H.
    destruct (Mem.load Mint32 m pool (k * OSZ + O_PREV)) as [p|]; [ | discriminate H ]. destruct (Mem.load Mint32 m pool (k * OSZ + O_NEXT)) as [nx|] eqn:En; [ | discriminate H ].
    destruct (veqb p prev); [ | discriminate H ]. destruct (ring_from _ _ _ _ _ nx n) as [l'|] eqn:Er; [ | discriminate H ]. injection H as <-.
    assert (Ec : Vptr pool o = slot_v pool k) by (unfold slot_v; rewrite <- Eo, Ptrofs.repr_unsigned; reflexivity).
    exists k, l', nx, n. split; [ exact Ec | split; [ exact Rk | split; [ reflexivity | split; [ exact En | exact Er ] ] ] ].
Qed.
Lemma lv_next : forall le t ty b z, le ! t = Some (Vptr b (Ptrofs.repr z)) -> 0 <= z -> z + 96 <= 4294967295 ->
  LV G empty_env le m (Efield (Ederef (Etempvar t ty) (Tstruct OH._ObjectNode noattr)) OH._next (tptr (Tstruct OH._ObjectNode noattr))) b (Ptrofs.repr (z + 96)).
Proof.
  intros le t ty b z L Z0 Z1. replace (Ptrofs.repr (z + 96)) with (padd (Ptrofs.repr z) 96) by (unfold padd; rewrite Ptrofs.unsigned_repr by num; reflexivity).
  eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact fo_nx | exact Hoh ].
Qed.
Lemma lv_onext : forall le t ty b z, le ! t = Some (Vptr b (Ptrofs.repr z)) -> 0 <= z -> z + 96 <= 4294967295 ->
  LV G empty_env le m (Efield (Efield (Ederef (Etempvar t ty) (Tstruct OH._Object noattr)) OH._header (Tstruct OH._ObjectNode noattr)) OH._next (tptr (Tstruct OH._ObjectNode noattr))) b (Ptrofs.repr (z + 96)).
Proof.
  intros le t ty b z L Z0 Z1. replace (Ptrofs.repr (z + 96)) with (padd (padd (Ptrofs.repr z) 0) 96)
    by (unfold padd; rewrite (Ptrofs.unsigned_repr z) by num; rewrite Z.add_0_r, Ptrofs.unsigned_repr by num; reflexivity).
  eapply lv_fld; [ eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact fo_hd | exact Hoh ] | exact I | reflexivity | exact fo_nx | exact Hoh ].
Qed.

Lemma cst_pp : forall mm v t1 a1 t2 a2 (K : val -> Prop), K v -> cst mm v (Tpointer t1 a1) (Tpointer t2 a2) K.
Proof.
  intros mm v t1 a1 t2 a2 K H. unfold cst. destruct v; try (intros v' E; cbn in E; first [ discriminate E | injection E as <-; exact H ]); exact H.
Qed.
Lemma add_head : forall t2 v, sem_binary_operation G Oadd (Vptr la Ptrofs.zero) (tptr (Tstruct OH._ObjectNode noattr)) (Vint (Int.repr 9)) t2 m = Some v ->
  t2 = tuint -> v = HD.
Proof.
  intros t2 v E ->. change (sem_binary_operation G Oadd (Vptr la Ptrofs.zero) (tptr (Tstruct OH._ObjectNode noattr)) (Vint (Int.repr 9)) tuint m)
    with (sem_add_ptr_int G (Tstruct OH._ObjectNode noattr) Unsigned (Vptr la Ptrofs.zero) (Vint (Int.repr 9))) in E.
  unfold sem_add_ptr_int in E.
  assert (Sz : sizeof G (Tstruct OH._ObjectNode noattr) = 104) by exact (sz1_lift _ _ _ _ sz_node Hoh).
  rewrite Sz in E. injection E as <-. reflexivity.
Qed.

(* one object's test: the best so far is kept, or becomes this object *)
Definition after (dv cur c md : val) : post := fun o L mm => o = Out_normal /\ mm = m /\
  exists c' md', lsub (env0 dv cur c' md') L /\ (c' = c /\ md' = md \/ c' = cur).
Ltac fin1 := unfold after; split; [ reflexivity | split; [ reflexivity | do 2 eexists; split; [ known | auto ] ] ].
Ltac sb1 := lazymatch goal with
  | |- wp _ _ (Sset OH._closestObj _) _ _ _ => stp
  | |- wp _ _ (Sset _ _) _ _ _ => sany
  | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs
  | _ => u1 end.
Definition f_test : statement := match fn_body OH.f_cur_obj_find_nearest_object_with_behavior with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Sloop (Ssequence _ (Ssequence s _)) _) _))))) => s | _ => Sskip end.

Lemma test_any : forall dv k c md L, lsub (env0 dv (slot_v pool k) c md) L -> wp G empty_env f_test (after dv (slot_v pool k) c md) L m.
Proof.
  intros dv k c md L Ls. apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold slot_v. let s := eval cbv beta iota delta [f_test fn_body OH.f_cur_obj_find_nearest_object_with_behavior Swhile] in f_test in change f_test with s.
  set (Q := after _ _ _ _). unfold env0. repeat sb1.
  all: try (unfold Q; fin1).
  all: intros w m1 C; apply dst_mem in C; subst m1; evs; repeat sb1; unfold Q; fin1.
Qed.
Lemma test_aim : forall dv k L, In k R9 -> aim k -> lsub (env0 dv (slot_v pool k) (Vint (Int.repr 0)) (Vsingle f0)) L ->
  wp G empty_env f_test (fun o L1 mm => o = Out_normal /\ mm = m /\ exists md', lsub (env0 dv (slot_v pool k) (slot_v pool k) md') L1) L m.
Proof.
  intros dv k L Ik Ak Ls. apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. destruct (Haim k Ik Ak) as ((f & Lf & Nf) & Lb & x & y & z & X & Y & Z0 & D1 & D2 & D3).
  destruct (R9_rng k Ik) as (Rk & Nk). destruct (BuddyFloat.dist_ok x1 y1 z1 x y z Qy Qx Qz D1 D2 D3) as (S1 & S2). unfold NSLOT, OSZ in *.
  assert (Lco' : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr (k0 * 608)))) by exact Lco.
  change Int.zero with (Int.repr 0) in Nf.
  let s := eval cbv beta iota delta [f_test fn_body OH.f_cur_obj_find_nearest_object_with_behavior Swhile] in f_test in change f_test with s. set (Q := fun (o : outcome) (L1 : lenv) (mm : mem) => _). unfold env0, slot_v, OSZ.
  assert (Ek : (Pos.eqb pool pool && (Ptrofs.unsigned (Ptrofs.repr (k * 608)) =? Ptrofs.unsigned (Ptrofs.repr (k0 * 608))))%bool = false).
  { rewrite Pos.eqb_refl. cbn [andb]. apply Z.eqb_neq. rewrite !Ptrofs.unsigned_repr by num. lia. }
  assert (Eb : (Pos.eqb bl bl && (Ptrofs.unsigned Ptrofs.zero =? Ptrofs.unsigned Ptrofs.zero))%bool = true) by (rewrite Pos.eqb_refl; reflexivity).
  repeat first [ stp | gl; evs | ldk; evs | cp; first [ rewrite Eb | rewrite Ek ]; cbn [negb]; unfold Val.of_bool, Vtrue, Vfalse; evs | rewrite Nf; cbn [negb]; evs | casb; evs ].
  intros w m1 C. pose proof (dst_mem _ _ _ _ C) as ->.
  apply (dist_val pool (k0 * 608) (k * 608) m w m x1 y1 z1 x y z) in C; try assumption; try lia. subst w.
  repeat first [ stp | lazymatch goal with |- forall v, sem_binary_operation _ Olt _ _ _ _ _ = Some v -> _ => let E := fresh "E" in intros ? E; apply lt_f32 in E; unfold f0 in E; rewrite S2 in E; subst end;
    unfold Val.of_bool, Vtrue; evs ].
  unfold Q. split; [ reflexivity | split; [ reflexivity | ] ]. eexists. unfold env0. known.
Qed.

Theorem find_real : forall db t m' vr, eval_funcall function_entry2 G m (Internal OH.f_cur_obj_find_nearest_object_with_behavior) [Vptr bl Ptrofs.zero; Vptr db Ptrofs.zero] t m' vr ->
  (exists v, Mem.store Mfloat32 m db 0 v = Some m') /\ (vr = Vint (Int.repr 0) /\ (forall k, In k R9 -> ~ aim k) \/ exists o, vr = Vptr pool o).
Proof.
  intros db t m' vr H. fstart OH.f_cur_obj_find_nearest_object_with_behavior.
  stp. stp. stp. intros w m1 C. apply seg_real in C as (-> & ->). evs. stp. stp. stp. repeat first [ casb; evs | fop | stp ].
  intros w m1 C. apply (lst_real _ _ _ _ Lbl) in C as (-> & ->). evs. stp. stp. intros bgl Sg. evs. pose proof (Lgl bgl Sg) as Lg. ldk. evs. stp.
  intros v E. apply add_head in E; [ | reflexivity ]. subst v. evs.
  (* obj = listHead->next *)
  pose proof R9_ring as Rg. unfold ring_i, ld32 in Rg. rewrite CM.load_eq in Rg. change (Z.of_nat 9 * NODESZ) with 936 in Rg.
  destruct (Mem.load Mint32 m la (936 + O_NEXT)) as [nx|] eqn:Ln; [ | discriminate Rg ]. change (936 + O_NEXT) with (936 + 96) in Ln.
  stp. stp. eapply (wp_setl G empty_env _ _ Mint32 la (Ptrofs.repr (936 + 96))).
  { intros le A. apply lv_next; [ apply A; cbn [fnd]; clo; reflexivity | lia | lia ]. }
  { exact I. } { reflexivity. }
  intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by num. rewrite Ln in Lv. injection Lv as <-. evs.
  stp. apply cst_pp. evs.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ exists c md, best [] c md /\ lsub [(OH._dist, Vptr db Ptrofs.zero); (OH._closestObj, c); (OH._minDist, md)] L).
  - unfold Swhile. apply (wp_loop G empty_env (INV (Vptr db Ptrofs.zero))).
    + split; [ reflexivity | ]. exists HD, nx, WFUEL, R9. do 2 eexists. split; [ exact Rg | split; [ auto | split; [ | known ] ] ].
      left. split; [ reflexivity | split; [ reflexivity | auto ] ].
    + clear nx Ln Rg. intros L mm (-> & prev & cur & n & l & c & md & Rf & Sub & B & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. unfold env0.
      destruct (ring_step _ _ _ _ Rf) as [(-> & ->) | (k & l' & nx & n' & -> & Rk & -> & Ln & Rf')].
      * stp. stp. cp. rewrite Pos.eqb_refl, Z.eqb_refl. cbn [andb negb]. unfold Val.of_bool, Vfalse. evs. stp.
        split; [ reflexivity | split; [ reflexivity | ] ]. exists c, md. split; [ exact B | known ].
      * assert (Ik : In k R9) by (apply Sub; left; reflexivity). pose proof Rk as Rk'. unfold NSLOT, OSZ in Rk', Ln.
        stp. unfold slot_v at 1. stp. cp. rewrite (proj2 (Pos.eqb_neq _ _) Npl). cbn [andb negb]. unfold Val.of_bool, Vtrue. evs. stp.
        apply wp_mid with (R := fun o L1 mm => o = Out_normal /\ mm = m /\ exists c' md', best l' c' md' /\ lsub (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c' md') L1).
        { change (wp G empty_env f_test (fun o L1 mm => o = Out_normal /\ mm = m /\ exists c' md', best l' c' md' /\ lsub (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c' md') L1)
            (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c md) m).
          assert (Bk : best l' (slot_v pool k) (Vint Int.zero)) by (right; eexists; reflexivity).
          assert (Any : (forall c' md', c' = c /\ md' = md \/ c' = slot_v pool k -> best l' c' md') ->
            wp G empty_env f_test (fun o L1 mm => o = Out_normal /\ mm = m /\ exists c' md', best l' c' md' /\ lsub (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c' md') L1) (env0 (Vptr db Ptrofs.zero) (slot_v pool k) c md) m).
          { intros W. eapply wp_impl; [ apply (test_any (Vptr db Ptrofs.zero) k c md); intros x v F; exact F | ]. intros o L1 mm (Eo & Em & c' & md' & Ls & D). repeat (split; [ assumption | ]). exists c', md'. split; [ exact (W _ _ D) | exact Ls ]. }
          destruct B as [(Ec & Emd & B) | (o & Ec)].
          - destruct (aim_dec k) as [Ak | Nk].
            + subst c md. eapply wp_impl; [ apply (test_aim (Vptr db Ptrofs.zero) k); [ exact Ik | exact Ak | intros x v F; exact F ] | ].
              intros o L1 mm (Eo & Em & md' & Ls). repeat (split; [ assumption | ]). exists (slot_v pool k), md'. split; [ right; eexists; reflexivity | exact Ls ].
            + apply Any. intros c' md' [(-> & ->) | ->]; [ left | right; eexists; reflexivity ]. split; [ exact Ec | split; [ exact Emd | ] ].
              intros j Ij Aj. destruct (B j Ij Aj) as [-> | K]; [ contradiction | exact K ].
          - apply Any. intros c' md' [(-> & _) | ->]; right; eexists; [ exact Ec | reflexivity ]. }
        intros o L1 mm (-> & -> & c' & md' & B' & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L B c md. unfold env0, slot_v.
        stp. eapply (wp_setl G empty_env _ _ Mint32 pool (Ptrofs.repr (k * OSZ + 96))).
        { intros le A. apply lv_onext; [ apply A; cbn [fnd]; clo; reflexivity | unfold OSZ; lia | unfold OSZ; lia ]. }
        { exact I. } { reflexivity. }
        intros v Lv. rewrite Ptrofs.unsigned_repr in Lv by (unfold OSZ; num). change (k * OSZ) with (k * 608) in Lv. rewrite Ln in Lv. injection Lv as <-. evs.
        stp. apply cst_pp. evs. stp. split; [ reflexivity | ]. exists (slot_v pool k), nx, n', l', c', md'.
        split; [ exact Rf' | split; [ intros j Ij; apply Sub; right; exact Ij | split; [ exact B' | unfold env0; known ] ] ].
  - intros o L mm (-> & -> & c & md & B & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls. stp. stp.
    split; [ reflexivity | ]. apply cst_any. intros w m1 S. change (Ptrofs.unsigned Ptrofs.zero) with 0 in S. stp. unfold Post. evs.
    assert (Fin : (exists v, Mem.store Mfloat32 m db 0 v = Some m1) /\ (c = Vint (Int.repr 0) /\ (forall k, In k R9 -> ~ aim k) \/ exists o, c = Vptr pool o)).
    { split; [ exists w; exact S | ]. destruct B as [(Ec & _ & B) | R]; [ left | right; exact R ]. split; [ exact Ec | intros k Ik Ak; exact (B k Ik Ak) ]. }
    apply cst_pp. exact Fin.
Qed.
End WALK.

(* ---- 4. from St ---- *)
Variables pool la bco gmo bms bmp bob brc bsv : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hob : Genv.find_symbol G camera._sObjectCutscene = Some bob.
Hypothesis Hrc : Genv.find_symbol G camera._gRecentCutscene = Some brc.
Hypothesis Hsv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv.
Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Context {PL : Prop}.
Hypothesis E : entq (PL := PL) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Variable mV : mem.
Notation St := (Stv lp pool bms bob brc m0 k0 mV).

Definition aimb (k : Z) : bool := runs G pool m0 k LIDS && match rd_lid m0 pool k with Some l => live l | None => false end.
Lemma view_lid : forall l, In l (v_lids v0) -> live l = true -> exists k, In k (nth 9 rs []) /\ aimb k = true.
Proof.
  intros l I Lv. pose proof (e_view _ _ _ _ _ _ _ _ _ _ _ _ E) as R. pose proof (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) as Rg.
  unfold rd_view in R. rewrite Hp, Hl in R.
  assert (R9 : ring_runs G m0 pool la 9 LIDS = Some (filter (fun j => runs G pool m0 j LIDS) (nth 9 rs [])))
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ Rg 9) by (unfold NLIST; lia); reflexivity).
  rewrite R9 in R. cbv beta iota in R. repeat nxt R. match type of R with match ?w with Vptr _ _ => _ | _ => _ end = _ => destruct w; try discriminate R end. repeat nxt R.
  injection R as R. rewrite <- R in I. cbn [v_lids] in I.
  match goal with K : OW.all_some (map (rd_lid m0 pool) ?kz) = Some _ |- _ => assert (X : forall ks ls, OW.all_some (map (rd_lid m0 pool) ks) = Some ls -> In l ls -> exists k, In k ks /\ rd_lid m0 pool k = Some l);
    [ | destruct (X _ _ K I) as (k & J & Rk) ] end.
  { clear. induction ks as [| k ks IH]; intros ls H I; cbn [map OW.all_some] in H; [ injection H as <-; destruct I | ].
    destruct (rd_lid m0 pool k) as [x|] eqn:Ex; [ | discriminate H ]. destruct (OW.all_some _) as [r|] eqn:Er; [ | discriminate H ]. injection H as <-.
    destruct I as [-> | I]; [ exists k; split; [ left; reflexivity | exact Ex ] | ]. destruct (IH _ eq_refl I) as (j & J1 & J2). exists j. split; [ right; exact J1 | exact J2 ]. }
  apply filter_In in J as (J & Rn). exists k. split; [ exact J | ]. unfold aimb. rewrite Rn, Rk. exact Lv.
Qed.

Theorem near_real : near_ok lp pool bms bob brc m0 k0 v0 mV.
Proof.
  intros m u act st ob rc b bl v m' T Pb Sbl (bf & fd & t & S & F & H).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_nst _ _ S F) in H. clear S F bf fd.
  pattern v, m'. match goal with |- ?Q v m' => refine (fn_wpv G OH.f_cur_obj_nearest_object_with_behavior [Vptr bl (Ptrofs.repr 0)] m t m' v Q H _) end. clear H.
  intros e m1 Al. unfold OH.f_cur_obj_nearest_object_with_behavior in Al |- *. cbn [fn_vars fn_body fn_params fn_return] in Al |- *. inv Al.
  match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end. match goal with X : Mem.alloc m 0 _ = (?mm, ?bb) |- _ => rename X into A; rename bb into db; rename mm into m1 end.
  change (sizeof G tfloat) with 4 in A. pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as Nv.
  assert (N0 : ~ Mem.valid_block m0 db) by (intros V; apply Nv; exact (fr_valid _ _ _ _ (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) V)).
  assert (T1 : St m1 u act st ob rc b /\ forall m2 mf u act st ob rc b, St m2 u act st ob rc b -> Mem.free m2 db 0 4 = Some mf -> St mf u act st ob rc b)
    by (eapply st_l; eassumption). destruct T1 as (T1 & Fre).
  assert (Loc : forall ma mb, St ma u act st ob rc b -> fr (fun bx _ => bx = db) ma mb -> St mb u act st ob rc b) by (intros ma mb Ta Fa; eapply st_loc; eassumption).
  match goal with |- wp _ _ _ ?q _ _ => set (Post := q) end. evs. stp. stp. stp. intros w m2 (bf & fd & t2 & S & F & H).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_fnd _ _ S F) in H. clear S F bf fd.
  pose proof (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as F1. pose proof (s_bud _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as Bu. pose proof (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as Pc.
  assert (KG : forall ch id bx z, Genv.find_symbol G id = Some bx -> offid id = true -> Mem.load ch m1 bx z = Mem.load ch m0 bx z).
  { intros ch id bx z Sx N. rewrite <- !(gl_ld lp _ _ _ _ _ Sx). eapply k_gl; eassumption. }
  assert (Npl : pool <> la) by (apply (sym_ne lp _ _ _ _ Hp Hl); RenderAnim.neq).
  pose proof (k0r _ _ _ _ _ _ _ _ _ _ _ _ E) as K0.
  destruct Bu as (_ & _ & _ & _ & Bx & Bz & _). destruct Pc as ((yb & vb & By & _ & Yr) & _). assert (Qy : SurfFloat.fin (-8200) (-2000) yb) by (destruct (BuddyRange.yr_rng _ _ Yr) as (Fy & _ & Ry); exact (conj Fy Ry)).
  assert (Pb' := Pb). unfold placed in Pb'. apply andb_prop in Pb' as (Pb' & _). apply andb_prop in Pb' as (Pb' & _). apply andb_prop in Pb' as (Qx & Qz).
  assert (R9 : ring_i m1 pool la 9 = Some (nth 9 rs [])).
  { erewrite k_ring; [ | eassumption .. ]. exact (ObjLoop.rings_nth _ _ _ _ (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) 9%nat ltac:(unfold NLIST; lia)). }
  assert (R9r : forall k, In k (nth 9 rs []) -> 0 <= k < NSLOT /\ k <> k0) by (intros k I; eapply r9; eassumption).
  assert (Lco : Mem.load Mint32 m1 bco 0 = Some (slot_v pool k0)) by (rewrite (KG _ _ _ _ Hco) by (vm_compute; reflexivity); exact (e_cur _ _ _ _ _ _ _ _ _ _ _ _ E)).
  assert (Lgl : forall b, Genv.find_symbol G OH._gObjectLists = Some b -> Mem.load Mint32 m1 b 0 = Some (Vptr la Ptrofs.zero))
    by (intros bg Sg; rewrite (KG _ _ _ _ Sg) by (vm_compute; reflexivity); exact (e_gol _ _ _ _ _ _ _ _ _ _ _ _ E bg Sg)).
  assert (Lbl : Mem.load Mint32 m1 bl 0 = Some (Vint (Int.repr 589824))) by (rewrite (KG _ _ _ _ Sbl) by (vm_compute; reflexivity); exact (e_scr _ _ _ _ _ _ _ _ _ _ _ _ E bl Sbl)).
  assert (Haim : forall k, In k (nth 9 rs []) -> aimb k = true -> (exists f, Mem.load Mint16signed m1 pool (k * OSZ + 116) = Some (Vint f) /\ Int.eq f Int.zero = false)
    /\ Mem.load Mint32 m1 pool (k * OSZ + 524) = Some (Vptr bl Ptrofs.zero)
    /\ exists x y z, ldfl m1 pool (k * OSZ + 160) x /\ ldfl m1 pool (k * OSZ + 164) y /\ ldfl m1 pool (k * OSZ + 168) z
      /\ (SurfFloat.fin 3700 8000 x \/ SurfFloat.fin (-8000) 3000 x) /\ SurfFloat.fb 8000 y /\ SurfFloat.fb 8000 z).
  { intros k I Ak. unfold aimb in Ak. apply andb_prop in Ak as (Rn & Lv). destruct (R9r k I) as (Kr & Nk).
    assert (Nr : lid_near lp pool m1 k) by (eapply k_near; [ eassumption .. | exact (e_lids _ _ _ _ _ _ _ _ _ _ _ _ E k I Rn) ]).
    destruct Nr as ((bb & Sb & Lb) & Nr). split; [ | split; [ | exact Nr ] ].
    - destruct (rd_lid m0 pool k) as [l|] eqn:Rl; [ | discriminate Lv ]. assert (Kl : rd_lid m1 pool k = rd_lid m0 pool k) by (eapply k_lid; eassumption). rewrite <- Kl in Rl. clear Kl.
      unfold rd_lid in Rl. cbv zeta in Rl. unfold OW.ld32 in Rl. rewrite !CM.load_eq in Rl.
      destruct (Mem.load Mint32 m1 pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b1 w1]|]; try discriminate Rl.
      change OW.O_FLAGS with 116 in Rl. destruct (Mem.load Mint16signed m1 pool (k * OW.OSZ + 116)) as [[| f | | | | ]|] eqn:Lf; try discriminate Rl.
      exists f. split; [ reflexivity | ]. cbn [zs] in Rl. repeat match type of Rl with match ?A with Some _ => _ | None => None end = Some _ => destruct A; [ | discriminate Rl ] end.
      injection Rl as <-. unfold live in Lv. cbn [l_flg] in Lv. pose proof (Int.eq_spec f Int.zero) as Es. destruct (Int.eq f Int.zero); [ | reflexivity ].
      subst f. discriminate Lv.
    - change (Genv.find_symbol G OB._bhvCannonClosed = Some bb) in Sb. rewrite Sbl in Sb. injection Sb as <-. exact Lb. }
  destruct (find_real pool la bco bl m1 k0 (nth 9 rs []) (b_x b) yb (b_z b) Npl Hco Lco Lgl Lbl R9 R9r K0 Bx By Qy Bz Qx Qz (fun k => aimb k = true)
    (fun k => bool_dec (aimb k) true) Haim db t2 m2 w H) as ((vd & Sd) & Res).
  assert (T2 : St m2 u act st ob rc b) by (apply (Loc m1); [ exact T1 | apply (fr_store _ _ _ _ _ _ _ Sd); intros; reflexivity ]).
  evs. stp. stp. unfold Post. evs. apply cst_pp. intros mf Fr.
  assert (Fr' : Mem.free m2 db 0 4 = Some mf).
  { change (blocks_of_env G (PTree.set OH._dist (db, tfloat) empty_env)) with [(db, 0, 4)] in Fr. cbn [Mem.free_list] in Fr. destruct (Mem.free m2 db 0 4); [ exact Fr | discriminate Fr ]. }
  split; [ exact (Fre _ _ _ _ _ _ _ _ T2 Fr') | ].
  destruct Res as [(-> & D) | R]; [ left | right; exact R ]. split; [ reflexivity | ]. apply forallb_forall. intros l I.
  destruct (live l) eqn:Lv; [ exfalso | reflexivity ]. destruct (view_lid l I Lv) as (k & J & Ak). exact (D k J Ak).
Qed.
End NEAR.
