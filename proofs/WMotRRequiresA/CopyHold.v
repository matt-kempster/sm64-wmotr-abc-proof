(* ======================================================================= *)
(* CopyHold.v -- copy_mario_state_to_object, run for real: the object's x    *)
(* and z become the state's, only raw words 6..11, 15..20, 35..37 of his own  *)
(* object change, and H holds after it.                                     *)
(*   copy_run    the run                                                    *)
(*   keep_copy   H through it, on the view                                   *)
(*   copy_hold   H through it, on memory (HoldKeep.hk_hold)                  *)
(* In the frame of an unlocked entry the state's x must be in the box: this  *)
(* is what the move of 6450 (x, z kept) gives.                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor level_update surface_load.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore MarioHold HoldKeep.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Definition posE (k : Z) : expr :=
  Ederef (Ebinop Oadd (Efield (Ederef (Ebinop Oadd (Evar OLP._gMarioStates (tarray (Tstruct OLP._MarioState noattr) 0))
      (Etempvar OLP._i tint) (tptr (Tstruct OLP._MarioState noattr))) (Tstruct OLP._MarioState noattr)) OLP._pos (tarray tfloat 3))
    (Econst_int (Int.repr k) tint) (tptr tfloat)) tfloat.
Lemma pos_60 : fo1 (prog_comp_env OLP.prog) OLP._MarioState OLP._pos 60 = true.
Proof. vm_compute. reflexivity. Qed.

Section COPY.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (bm bco gmo pool : block) (o : Z).
Hypothesis Hbm : Genv.find_symbol ge OLP._gMarioStates = Some bm.
Hypothesis Hco : Genv.find_symbol ge OLP._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol ge OLP._gMarioObject = Some gmo.
Hypothesis Hp : Genv.find_symbol ge OLP._gObjectPool = Some pool.
Hypothesis Ho : 0 <= o /\ o + 608 <= 4294967295.

Lemma wp_seta : forall e x a (Q : post) L m, (forall v, Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof. intros e x a Q L m H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | apply H ]. Qed.
Lemma wp_pos : forall x k (Q : post) L m, 0 <= k <= 2 -> fnd L OLP._i = Some (Vint (Int.repr 0)) ->
  (forall v, Mem.load Mfloat32 m bm (60 + 4 * k) = Some v -> Q Out_normal (up x v L) m) -> wp ge empty_env (Sset x (posE k)) Q L m.
Proof.
  intros x k Q L m Rk Li H le t le' m' out A X. inv X. eexists. split; [ apply agree_up; exact A | ]. apply H. clear H.
  pose proof (A _ _ Li) as Ti. unfold posE in *.
  repeat match goal with
  | K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K
  | K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K
  | K : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv K
  | K : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv K
  | K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K
  | K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K
  | K : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv K
  | K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K
  | K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <-
  | K : deref_loc _ _ _ _ _ _ |- _ => inv K
  | K : access_mode _ = _ |- _ => cbn in K; try discriminate K; first [ injection K as <- | clear K ]
  end.
  all: match goal with C : _ ! OLP._MarioState = Some ?co, F : field_offset _ _ _ = OK _ |- _ =>
      rewrite (fo1_lift _ _ _ _ _ co pos_60 Hcm C) in F; try discriminate F; injection F as <- end.
  match goal with K : le ! _ = Some ?w |- _ => lazymatch w with Vint _ => fail | _ => rewrite Ti in K; injection K as <- end end.
  match goal with K : Genv.find_symbol _ _ = Some ?w |- _ => assert (w = bm) by congruence; subst w end.
  match goal with K : sem_binary_operation _ _ _ _ (Vint (Int.repr 0)) _ _ = Some (Vptr ?bb ?oo) |- _ =>
    change (Some (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (sizeof ge (Tstruct OLP._MarioState noattr))) (ptrofs_of_int Signed (Int.repr 0))))) = Some (Vptr bb oo)) in K;
    change (ptrofs_of_int Signed (Int.repr 0)) with Ptrofs.zero in K; rewrite Ptrofs.mul_zero, Ptrofs.add_zero in K; injection K as <- <- end.
  rewrite Ptrofs.add_zero_l in *.
  match goal with K : sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr ?bb ?oo) |- _ =>
      change (Some (Vptr bm (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (ptrofs_of_int Signed (Int.repr k))))) = Some (Vptr bb oo)) in K;
      rewrite padd_mul in K; injection K as <- <- end.
  match goal with K : Mem.loadv _ _ (Vptr _ ?oo) = _ |- _ => unfold Mem.loadv in K;
    replace (60 + 4 * k) with (Ptrofs.unsigned oo); [ exact K | ] end.
  assert (C : k = 0 \/ k = 1 \/ k = 2) by lia. destruct C as [-> | [-> | ->]]; vm_compute; reflexivity.
Qed.

Hypothesis V : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool.
(* raw words 6..11, 15..20 and 35..37 *)
Definition Fc : reg := fun b z => b = pool /\ (o + 160 <= z < o + 184 \/ o + 196 <= z < o + 220 \/ o + 276 <= z < o + 288).

Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Ltac keepst S := match type of S with Mem.store Mfloat32 _ ?b ?z (Vsingle ?f) = Some ?m' =>
    assert (Mem.load Mfloat32 m' b z = Some (Vsingle f)) by exact (Mem.load_store_same _ _ _ _ _ _ S) | _ => idtac end; carry S.
Ltac anyst := first [ fcast | apply cst_any; intros ? | idtac ];
  let m1 := fresh "mc" in let S := fresh "S" in intros m1 S; ofs S; keepst S; evs.
(* one step: gCurrentObject read, pos[0] or pos[2] read, any other read, a store *)
Ltac one := lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ (Evar OLP._gCurrentObject _)) _ _ _ => stp; gl; evs; ldk; evs
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ OLP._pos _) (Econst_int (Int.repr 0) _) _) _)) _ _ _ =>
      apply (wp_pos _ 0); [ lia | clo; reflexivity | ldk; evs ]
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ OLP._pos _) (Econst_int (Int.repr 2) _) _) _)) _ _ _ =>
      apply (wp_pos _ 2); [ lia | clo; reflexivity | ldk; evs ]
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => stp; (split; [ reflexivity | ]); cpos; anyst
  end.
Lemma one_self : forall ce t t' a a' b z m v, sem_binary_operation ce One (Vptr b z) (Tpointer t a) (Vptr b z) (Tpointer t' a') m = Some v -> v = Vint Int.zero.
Proof.
  intros ce t t' a a' b z m v H.
  change (option_map Val.of_bool (Val.cmpu_bool (Mem.valid_pointer m) Cne (Vptr b z) (Vptr b z)) = Some v) in H.
  unfold Val.cmpu_bool in H. change Archi.ptr64 with false in H. rewrite dec_eq_true in H.
  match type of H with context [if ?c then _ else _] => destruct c; [ | discriminate H ] end.
  unfold Ptrofs.cmpu in H. rewrite Ptrofs.eq_true in H. injection H as <-. reflexivity.
Qed.

Theorem copy_run : forall m t m' vr sx sz, Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  Mem.load Mfloat32 m bm 60 = Some (Vsingle sx) -> Mem.load Mfloat32 m bm 68 = Some (Vsingle sz) ->
  eval_funcall function_entry2 ge m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr ->
  fr Fc m m' /\ Mem.load Mfloat32 m' pool (o + 160) = Some (Vsingle sx) /\ Mem.load Mfloat32 m' pool (o + 168) = Some (Vsingle sz).
Proof.
  intros m t m' vr sx sz Lc Lm Lx Lz H. destruct V as (N1 & N2 & N3 & N4 & N5). fstart OLP.f_copy_mario_state_to_object.
  stp. stp. stp. stp. one. one. stp. gl. evs. ldk. evs. stp. intros v E. apply one_self in E. subst v. evs. stp.
  repeat one.
  unfold Post. evs. split; [ | split ].
  - repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]).
  - match goal with |- Mem.load _ ?M _ ?z = _ => match goal with K : Mem.load _ M pool ?z1 = Some (Vsingle sx) |- _ => replace z with z1 by lia; exact K end end.
  - match goal with |- Mem.load _ ?M _ ?z = _ => match goal with K : Mem.load _ M pool ?z1 = Some (Vsingle sz) |- _ => replace z with z1 by lia; exact K end end.
Qed.
(* the run itself says his x and z are numbers: the cast of anything else to an f32 is stuck *)
Definition Nm (m : mem) : Prop := Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr o)) -> Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  exists sx sz, Mem.load Mfloat32 m bm 60 = Some (Vsingle sx) /\ Mem.load Mfloat32 m bm 68 = Some (Vsingle sz).
(* KB: his state is the start's (L), as every store goes to the pool *)
Ltac kbst KB S := match type of S with Mem.store _ ?m ?b _ _ = Some ?m1 => match type of KB with forall ch z, _ = ?L ch z =>
    let K := fresh "K" in assert (K : forall ch z, Mem.load ch m1 bm z = L ch z)
      by (intros ch z; rewrite <- KB; apply (Mem.load_store_other _ _ _ _ _ _ S); left; congruence);
    clear KB; rename K into KB end end.
Ltac onen KB := lazymatch goal with
  | |- wp _ _ (Ssequence _ _) _ _ _ => stp
  | |- wp _ _ (Sset _ (Evar OLP._gCurrentObject _)) _ _ _ => stp; gl; evs; ldk; evs
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ OLP._pos _) (Econst_int (Int.repr 0) _) _) _)) _ _ _ =>
      apply (wp_pos _ 0); [ lia | clo; reflexivity | let w := fresh "w" in let E := fresh "Lw" in intros w E; rewrite KB in E; change (60 + 4 * 0) with 60 in E; evs ]
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ OLP._pos _) (Econst_int (Int.repr 2) _) _) _)) _ _ _ =>
      apply (wp_pos _ 2); [ lia | clo; reflexivity | let w := fresh "w" in let E := fresh "Lw" in intros w E; rewrite KB in E; change (60 + 4 * 2) with 68 in E; evs ]
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sassign _ _) _ _ _ => stp; (split; [ reflexivity | ]); cpos;
      try (match goal with J : ?L Mfloat32 _ = Some ?w |- context [?w] => is_var w; destruct w end; evs);
      try (let v := fresh "v" in let E := fresh "E" in intros v E; cbn in E; discriminate E);
      first [ fcast | apply cst_any; intros ? | idtac ];
      let m1 := fresh "mc" in let S := fresh "S" in intros m1 S; ofs S; kbst KB S; carry S; evs
  end.
Theorem copy_num : forall m t m' vr, eval_funcall function_entry2 ge m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr -> Nm m.
Proof.
  intros m t m' vr H Lc Lm. destruct V as (N1 & N2 & N3 & N4 & N5).
  assert (KB : exists L, forall ch z, Mem.load ch m bm z = L ch z) by (exists (fun ch z => Mem.load ch m bm z); reflexivity).
  destruct KB as (L & KB). rewrite !KB. fstart OLP.f_copy_mario_state_to_object.
  stp. stp. stp. stp. onen KB. onen KB. stp. gl. evs. ldk. evs. stp. intros v E. apply one_self in E. subst v. evs. stp.
  repeat onen KB.
  unfold Post. evs. do 2 eexists. split; eassumption.
Qed.
(* and his y: `one' that reads pos[1] too *)
Ltac oney := lazymatch goal with
  | |- wp _ _ (Sset _ (Ederef (Ebinop Oadd (Efield _ OLP._pos _) (Econst_int (Int.repr 1) _) _) _)) _ _ _ =>
      apply (wp_pos _ 1); [ lia | clo; reflexivity | ldk; evs ]
  | _ => one
  end.
Theorem copy_run_y : forall m t m' vr sx sy sz, Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  Mem.load Mint32 m gmo 0 = Some (Vptr pool (Ptrofs.repr o)) ->
  Mem.load Mfloat32 m bm 60 = Some (Vsingle sx) -> Mem.load Mfloat32 m bm 64 = Some (Vsingle sy) -> Mem.load Mfloat32 m bm 68 = Some (Vsingle sz) ->
  eval_funcall function_entry2 ge m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr ->
  Mem.load Mfloat32 m' pool (o + 164) = Some (Vsingle sy).
Proof.
  intros m t m' vr sx sy sz Lc Lm Lx Ly Lz H. destruct V as (N1 & N2 & N3 & N4 & N5). fstart OLP.f_copy_mario_state_to_object.
  stp. stp. stp. stp. one. one. stp. gl. evs. ldk. evs. stp. intros v E. apply one_self in E. subst v. evs. stp.
  repeat oney.
  unfold Post. evs.
  match goal with |- Mem.load _ ?M _ ?z = _ => match goal with K : Mem.load _ M pool ?z1 = Some (Vsingle sy) |- _ => replace z with z1 by lia; exact K end end.
Qed.
End COPY.

(* ---- 2. on the view ---- *)
Theorem keep_copy : forall v, holdv v = true ->
  (v_unl v = true -> v_lids v <> [] -> talk v = false ->
     (forall l, In l (v_lids v) -> gone l = true) /\ box v = true /\ btw (-2000) 2000 (v_sx v) = true) ->
  let v' := mput v (v_act v) (v_st v) (v_sx v) (v_sz v) (v_sx v) (v_sz v) (v_time v) (v_buds v) in
  holdv v' = true /\ (v_unl v = true -> v_lids v <> [] -> held v' = false -> held v = false).
Proof.
  intros v H U v'. pose proof H as H0. rewrite holdv_eq in H0. repeat (apply andb_prop in H0 as (H0 & ?)).
  destruct (talk v) eqn:T.
  - pose proof T as T0. unfold talk in T0. apply andb_prop in T0 as (T0 & No). apply andb_prop in T0 as (TA & Ns).
    assert (T' : talk v' = true) by (unfold talk, v'; cbn [mput v_act v_st v_sx v_sz v_ox v_oz]; rewrite TA, Ns; reflexivity).
    assert (HE : held v' = held v) by (unfold held, v'; cbn [mput v_act v_st v_sx v_sz v_ox v_oz v_time v_buds v_cut v_obj]; rewrite Ns, No; reflexivity).
    split; [ | intros _ _ N; congruence ]. rewrite holdv_eq. repeat (apply andb_true_intro; split); try assumption.
    + unfold h_bud in *. rewrite T'. rewrite T in *. assumption.
    + eapply fa_imp; [ | eassumption ]. intros l _ K. unfold lid_ok in *. change (v_unl v') with (v_unl v).
      destruct (v_unl v); [ | exact K ]. apply orb_prop in K as [K | K].
      * exfalso. assert (B : box v = true) by (apply orb_prop in K as [K | K]; apply andb_prop in K as (_ & K); exact K).
        unfold box in B. apply andb_prop in B as (_ & B). unfold near in No. apply andb_prop in No as (No & _). exact (far_near _ B No).
      * apply orb_true_iff. right. unfold d2 in *. rewrite HE. exact K.
  - split; [ | intros _ _ _; destruct (held v) eqn:E; [ rewrite (held_talk v E) in T; discriminate T | reflexivity ] ].
    assert (Q : v_unl v = true /\ v_lids v <> [] \/ no_unl v).
    { unfold no_unl. destruct (v_unl v); [ | right; discriminate ]. destruct (v_lids v); [ right; reflexivity | left; split; [ reflexivity | discriminate ] ]. }
    destruct Q as [(E & L) | N].
    + destruct (U E L eq_refl) as (Go & B & X). exact (keep_box v _ _ _ _ _ _ H T E Go B X).
    + apply keep_quiet; try assumption. intros R. unfold h_stop in *.
      match goal with K : implb (Z.testbit (v_time v) T_REQ) _ = true |- _ => rewrite R in K; apply orb_prop in K; exact K end.
Qed.

(* ---- 3. on memory ---- *)
Section MEM.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (bco pool : block) (km : Z).
Hypothesis Hco : Genv.find_symbol ge OLP._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol ge OLP._gObjectPool = Some pool.
Hypothesis Hk : 0 <= km < OW.NSLOT.
Local Notation o := (km * OW.OSZ).

(* the lists, their surfaces and the camera are not in the pool *)
Definition off_pool (m : mem) : Prop :=
  (forall bc b w, Genv.find_symbol ge CA._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b w) -> b <> pool /\ Mem.valid_block m b)
  /\ (forall hd b w, part_head ge m hd -> node m hd b w -> b <> pool /\ Mem.valid_block m b)
  /\ (forall hd b w, part_head ge m hd -> on_list m hd (Vptr b w) -> b <> pool /\ Mem.valid_block m b).

Lemma fc_hk : forall m m', off_pool m -> Ple (Genv.genv_next ge) (Mem.nextblock m) -> mslot ge m pool (Ptrofs.repr o) -> fr (Fc pool o) m m' -> HK ge m m'.
Proof.
  intros m m' (O1 & O2 & O3) GN M F.
  assert (GB : forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b)
    by (intros id b S; pose proof (Genv.genv_symb_range ge id S); unfold Mem.valid_block, Plt, Ple in *; lia).
  assert (NP : forall ch b z, b <> pool -> Mem.valid_block m b -> same m m' ch b z).
  { intros ch b z N V. apply (fr_load _ _ _ _ _ _ F V). intros i _ (E & _). exact (N E). }
  assert (MS : forall p mo, mslot ge m p mo -> p = pool /\ u mo = o).
  { intros p mo (Sp & g & Sg & L). destruct M as (_ & g' & Sg' & L'). rewrite Sg in Sg'. injection Sg' as <-. rewrite L' in L. injection L as <- <-.
    split; [ reflexivity | ]. apply Ptrofs.unsigned_repr. unfold OW.NSLOT, OW.OSZ in *. num. }
  assert (PO : forall k c ch, 0 <= k < OW.NSLOT -> o <> k * OW.OSZ -> 0 <= c /\ c + size_chunk ch <= 608 -> same m m' ch pool (k * OW.OSZ + c)).
  { intros k c ch R N (C1 & C2). apply (fr_load _ _ _ _ _ _ F (GB _ _ Hp)). intros i I (_ & J). unfold OW.OSZ in *. lia. }
  split; [ split | ].
  - intros id b ch z I S. apply NP; [ | exact (GB id b S) ]. apply (sym_ne ge id OLP._gObjectPool b pool); [ | exact S | exact Hp ].
    intros ->. assert (X : existsb (Pos.eqb OLP._gObjectPool) hk_ids = true) by (apply existsb_exists; eexists; split; [ exact I | apply Pos.eqb_refl ]).
    vm_compute in X. discriminate X.
  - intros b S. left. apply NP; [ | exact (GB _ b S) ]. apply (sym_ne ge CA._sObjectCutscene OLP._gObjectPool b pool); [ vm_compute; discriminate | exact S | exact Hp ].
  - intros bc b w S L. destruct (O1 bc b w S L). apply NP; assumption.
  - intros p mo k d ch Q R N I. destruct (MS p mo Q) as (-> & E). rewrite E in N. apply (PO k d ch R N). clear -I. unfold slot_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; vm_compute; split; discriminate | ]). destruct I.
  - intros p mo Q. destruct (MS p mo Q) as (-> & E). rewrite E. apply (fr_load _ _ _ _ _ _ F (GB _ _ Hp)). intros i I (_ & J). unfold O_HRAD in I. cbn [size_chunk] in I. lia.
  - intros hd b w d P N _. destruct (O2 hd b w P N). apply NP; assumption.
  - intros hd b w ch d P N _ _. destruct (O3 hd b w P N). apply NP; assumption.
  - intros p mo k Q R N _ _. destruct (MS p mo Q) as (-> & E). rewrite E in N. apply (PO k O_INTST Mint32 R N). vm_compute. split; discriminate.
Qed.

Theorem copy_hold : forall m v t m' vr, hold ge m -> rd_view ge m = Some v -> apart ge m -> off_pool m ->
  Ple (Genv.genv_next ge) (Mem.nextblock m) -> mslot ge m pool (Ptrofs.repr o) ->
  Mem.load Mint32 m bco 0 = Some (OW.slot_v pool km) ->
  (v_unl v = true -> v_lids v <> [] -> talk v = false ->
     (forall l, In l (v_lids v) -> gone l = true) /\ box v = true /\ btw (-2000) 2000 (v_sx v) = true) ->
  eval_funcall function_entry2 ge m (Internal OLP.f_copy_mario_state_to_object) [] t m' vr ->
  HK ge m m' /\ hold ge m'
  /\ rd_view ge m' = Some (mput v (v_act v) (v_st v) (v_sx v) (v_sz v) (v_sx v) (v_sz v) (v_time v) (v_buds v)).
Proof.
  intros m v t m' vr H R A OP GN M Lc U EV. destruct M as (M1 & gmo & Sg & Lg).
  assert (Q : exists bm, Genv.find_symbol ge OLP._gMarioStates = Some bm /\ Mem.load Mfloat32 m bm 60 = Some (Vsingle (v_sx v))
    /\ Mem.load Mfloat32 m bm 68 = Some (Vsingle (v_sz v)) /\ zu (Mem.load Mint32 m bm 12) = Some (v_act v)
    /\ zu (Mem.load Mint16unsigned m bm 24) = Some (v_st v) /\ zu (gl ge m Mint32 OLP._gTimeStopState 0) = Some (v_time v)).
  { clear -R. unfold rd_view, gl in R. destruct (Genv.find_symbol ge object_list_processor._gObjectPool); [ | discriminate R ].
    destruct (Genv.find_symbol ge object_list_processor._gObjectListArray); [ | discriminate R ]. destruct (rd_unl ge m); [ | discriminate R ].
    change level_update._gMarioStates with OLP._gMarioStates in R. destruct (Genv.find_symbol ge OLP._gMarioStates) as [bm|]; [ | discriminate R ].
    rewrite !CM.load_eq in R. unfold M_ACT, M_ST, M_PX, M_PZ in R. exists bm. split; [ reflexivity | ]. unfold gl.
    repeat match type of R with match ?X with _ => _ end = Some _ => destruct X eqn:?; try discriminate R end.
    injection R as <-. cbn [v_sx v_sz v_act v_st v_time].
    assert (FS : forall x f, fs x = Some f -> x = Some (Vsingle f)) by (intros xx ff EE; destruct xx as [[]|]; try discriminate EE; injection EE as <-; reflexivity).
    repeat split; first [ apply FS; assumption | assumption ]. }
  destruct Q as (bm & Sb & Lx & Lz & La & Ls & Lt).
  assert (NE : forall i j bi bj, Genv.find_symbol ge i = Some bi -> Genv.find_symbol ge j = Some bj -> Pos.eqb i j = false -> bi <> bj)
    by (intros i j bi bj Si Sj N; apply (sym_ne ge i j bi bj); [ apply Pos.eqb_neq; exact N | exact Si | exact Sj ]).
  assert (Ro : 0 <= o /\ o + 608 <= 4294967295) by (unfold OW.NSLOT, OW.OSZ in *; lia).
  assert (Npool : bm <> pool) by exact (NE _ _ _ _ Sb Hp ltac:(vm_compute; reflexivity)).
  assert (NN : bm <> bco /\ bm <> gmo /\ bm <> pool /\ bco <> pool /\ gmo <> pool).
  { split; [ exact (NE _ _ _ _ Sb Hco ltac:(vm_compute; reflexivity)) | ]. split; [ exact (NE _ _ _ _ Sb Sg ltac:(vm_compute; reflexivity)) | ].
    split; [ exact Npool | ]. split; [ exact (NE _ _ _ _ Hco Hp ltac:(vm_compute; reflexivity)) | exact (NE _ _ _ _ Sg Hp ltac:(vm_compute; reflexivity)) ]. }
  destruct (copy_run ge Hcenv Hcm bm bco gmo pool o Sb Hco Sg Ro NN m t m' vr _ _ Lc Lg Lx Lz EV) as (F & Px & Pz).
  pose proof (fc_hk m m' OP GN (conj M1 (ex_intro _ gmo (conj Sg Lg))) F) as K. split; [ exact K | ].
  assert (KB : forall id b ch z, Genv.find_symbol ge id = Some b -> b <> pool -> Mem.load ch m' b z = Mem.load ch m b z).
  { intros id b ch z S N. apply (fr_load _ _ _ _ _ _ F).
    - pose proof (Genv.genv_symb_range ge id S). unfold Mem.valid_block, Plt, Ple in *; lia.
    - intros i _ (E & _). exact (N E). }
  destruct (keep_copy v (hold_v ge m v H R) U) as (V' & Hh). cbv zeta in V', Hh.
  assert (CS : cut_same ge m m').
  { unfold cut_same, gl. destruct (Genv.find_symbol ge CA._sObjectCutscene) as [b|] eqn:S; [ | reflexivity ].
    rewrite !CM.load_eq. apply (KB CA._sObjectCutscene b _ _ S). exact (NE _ _ _ _ S Hp ltac:(vm_compute; reflexivity)). }
  apply (hk_hold ge m m' K A v _ _ _ _ _ _ _ CS H R); [ | exact V' | exact Hh ].
  split; unfold gl.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Sb, CM.load_eq, (KB _ bm _ _ Sb Npool). exact La.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Sb, CM.load_eq, (KB _ bm _ _ Sb Npool). exact Ls.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Sb, CM.load_eq, (KB _ bm _ _ Sb Npool). unfold M_PX. rewrite Lx. reflexivity.
  - change level_update._gMarioStates with OLP._gMarioStates. rewrite Sb, CM.load_eq, (KB _ bm _ _ Sb Npool). unfold M_PZ. rewrite Lz. reflexivity.
  - exists pool, (Ptrofs.repr o). rewrite Sg, !CM.load_eq, (KB _ gmo _ _ Sg (proj2 (proj2 (proj2 (proj2 NN))))). split; [ exact Lg | ].
    rewrite Ptrofs.unsigned_repr by num. change O_POSX with 160. change O_POSZ with 168. rewrite Px, Pz. split; reflexivity.
  - unfold gl in Lt. destruct (Genv.find_symbol ge OLP._gTimeStopState) as [bt|] eqn:St; [ | exact Lt ]. rewrite CM.load_eq in Lt |- *.
    rewrite (KB _ bt _ _ St (NE _ _ _ _ St Hp ltac:(vm_compute; reflexivity))). exact Lt.
Qed.
End MEM.
