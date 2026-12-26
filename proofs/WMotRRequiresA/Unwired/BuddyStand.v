(* ======================================================================= *)
(* BuddyStand.v -- the cannon buddy stands still: BuddyCalls.step_ok, from   *)
(* the real object_step, by composing its callees over BuddyReal.St.         *)
(*   ff_step     find_floor at his place: St again, and sObjFloor is NULL or *)
(*               a level floor under him (never "which one")                 *)
(*   tail_ok     from obj_update_pos_vel_xz to the end                       *)
(*   step_real   step_ok                                                     *)
(*   buddy_hold1 BuddyCalls.buddy_hold with step_ok and near_ok discharged   *)
(* Premises (Section hypotheses, not in a capstone): what sqrtf returns      *)
(* (FpuValue.sqrtf_value) and that it changes no memory (TRUST 3.5).         *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers memory buffers math_util surface_collision.
From SM64.Proofs Require Import Generic.SymbolicLinking MarioModel.MathGeomGated LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FloorList FloorHeight FpuValue HeightFloatSteps FloorBound.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop MplatKeep GeoVals LsContract.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfRead LidHold LidPlat LidStep LidReal LidView WallOff HoldMore CopyHold WallStay SpawnStay StepCalls
  BuddyRange BuddyStep BuddyPlace BuddyReal BuddyCalls BuddyFeet BuddyWall BuddyObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallMiss BuddyGeo BuddyFloat BuddyNear OrientFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).
Local Opaque CM.load Float32.add Float32.mul Float32.cmp Float32.to_int.

(* ---- 1. floats ---- *)
Section FLT.
Local Transparent Float32.cmp Float32.compare.
Definition mi : float32 := Binary.B754_infinity 24 128 true.
Lemma far : forall p, Float32.cmp Clt p (Float32.neg WallOff.f0) || Float32.cmp Cgt p WallOff.f0 = true ->
  Float32.cmp Clt p (Float32.neg mi) || Float32.cmp Cgt p mi = true.
Proof. intros [s | [] | s pl e | s mm e B] H; try reflexivity; discriminate H. Qed.
End FLT.
Lemma rej_mi : forall w x y z, rej w x y z WallOff.f0 = true -> rej w x y z mi = true.
Proof.
  intros w x y z H. unfold rej in *. set (p := plane x y z (w_nx w) (w_ny w) (w_nz w) (w_oo w)) in *.
  destruct (Float32.cmp Clt y (f32i (w_lo w))); [ reflexivity | ]. destruct (Float32.cmp Cgt y (f32i (w_hi w))); [ reflexivity | ].
  cbn [orb] in *. destruct (Float32.cmp Clt p (Float32.neg WallOff.f0) || Float32.cmp Cgt p WallOff.f0)%bool eqn:F.
  - rewrite (far p F). reflexivity.
  - cbn [orb] in H. rewrite <- !orb_assoc in *. rewrite H, !orb_true_r. reflexivity.
Qed.
(* his radius: at most 100 (LidHold.placed), -inf not excluded there *)
Lemma his_clean' : forall ge m x y z r, BuddyGeo.his_walls ge m -> BuddyGeo.at_bud x z = true -> F32 y = true ->
  Float32.cmp Cle r BuddyGeo.f100 = true -> clean ge m x y z r.
Proof.
  intros ge m x y z r W N Fy Hr. destruct (F32 r) eqn:Fr; [ exact (his_clean ge m x y z r W N Fy Fr Hr) | ].
  destruct r as [s | [] | s pl e | s mm e B]; try discriminate Fr; try (vm_compute in Hr; discriminate Hr).
  intros c hd s C H O b o Es. destruct (his_clean ge m x y z WallOff.f0 W N Fy eq_refl eq_refl c hd s C H O b o Es) as (U & w & Rw & Rj).
  split; [ exact U | ]. exists w. split; [ exact Rw | exact (rej_mi _ _ _ _ Rj) ].
Qed.
Lemma r100 : forall r, Float32.cmp Cle r BuddyGeo.f100 = true -> Float32.cmp Cgt r WallMiss.c200 = false.
Proof.
  intros r H. destruct (F32 r) eqn:F.
  - destruct (Float32.cmp Cgt r WallMiss.c200) eqn:K; [ | reflexivity ]. exfalso.
    assert (A : Float32.cmp Cle BuddyGeo.f100 WallMiss.c200 = true) by (vm_compute; reflexivity).
    apply (cmp_R Cle) in H; [ | exact F | reflexivity ]. apply (cmp_R Cgt) in K; [ | exact F | reflexivity ]. apply (cmp_R Cle) in A; [ | reflexivity | reflexivity ]. lra.
  - destruct r as [ s | [] | s pl e | s mm e B ]; try discriminate F; try (vm_compute in H; discriminate H); vm_compute; reflexivity.
Qed.
Lemma x_eq : forall x, feq x 3684 = true -> x = fi 3684. Proof. intros x H. apply (BuddyFloat.feq_eq x 3684); [ lia | lia | exact H ]. Qed.
Lemma z_eq : forall x, feq x 4660 = true -> x = fi 4660. Proof. intros x H. apply (BuddyFloat.feq_eq x 4660); [ lia | lia | exact H ]. Qed.
Lemma f0_z : forall f, feq f 0 = true -> isz f.
Proof. intros f H. apply ceq0_z. replace WallOff.f0 with (fi 0) by (apply bits_inj; vm_compute; reflexivity). exact H. Qed.
Lemma z_f0 : forall f, isz f -> feq f 0 = true. Proof. intros f ([] & ->); vm_compute; reflexivity. Qed.
Lemma half30 : half f_hbh = fi 30. Proof. apply bits_inj. vm_compute. reflexivity. Qed.
Lemma up30 : forall y v, yr y v -> F32 (Float32.add y (half f_hbh)) = true.
Proof.
  intros y v (Fy & _ & Hy & _). rewrite half30. destruct (BuddyFloat.fi_val 30 ltac:(lia)) as (V & F).
  refine (proj1 (add_fin (-8200) (-2000) 30 30 y (fi 30) ltac:(lia) ltac:(lia) (conj Fy Hy) (conj F _))). rewrite V. lra.
Qed.
Lemma c11 : c11000 = Float32.of_int (Int.repr (-11000)). Proof. apply bits_inj. vm_compute. reflexivity. Qed.
Lemma cast_n : forall n, In n [-11000; -10000] -> Float32.to_int (Float32.of_int (Int.repr n)) = Some (Int.repr n).
Proof. intros n [<- | [<- | []]]; vm_compute; reflexivity. Qed.

Section STAND.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 G).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Let HC : cenv_has G := MplatKeep.cenv_G lp H12.
Hypothesis SV : sqrtf_value.
Hypothesis Hsq : forall va m v m', calls G OH._sqrtf va m v m' -> m' = m.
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
Notation oo := (k0 * OSZ).
Hypothesis E : ent lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Notation St := (St lp pool bms bob brc m0 k0).
Notation WQ := (WQ lp pool k0).
Notation WB := (WB lp pool bms k0).

(* ---- 2. the partition lists, in any memory of St ---- *)
Lemma sfs : forall m u act st ob rc b, St m u act st ob rc b -> exists P, (forall id, Genv.find_symbol G id <> Some P)
  /\ (forall m1 ch z, fr WB m0 m1 -> Mem.valid_block m0 P -> Mem.load ch m1 P z = Mem.load ch m0 P z)
  /\ forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd ->
      (forall A : block -> Prop, ~ A P -> wf_list m A hd) /\ forall s, on_list m hd s -> exists o, s = Vptr P o /\ Mem.valid_block m0 P.
Proof.
  intros m u act st ob rc b T. pose proof (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as F.
  destruct (e_surf _ _ _ _ _ _ _ _ _ _ _ _ E) as (P & no & NP & H).
  assert (NS : forall id, Genv.find_symbol G id <> Some P).
  { intros id S. pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. }
  assert (KP : forall m1 ch z, fr WB m0 m1 -> Mem.valid_block m0 P -> Mem.load ch m1 P z = Mem.load ch m0 P z).
  { intros m1 ch z F1 V. eapply k_ld; [ exact F1 | exact V | ]. intros i _ W. edestruct wb_sym as (id & S); [ .. | exact W | exact (NS _ S) ]; eassumption. }
  exists P. split; [ exact NS | split; [ exact KP | ] ]. intros id bp z hd I S L.
  erewrite k_ld in L; [ | exact F | eapply gv; eassumption | intros i _; eapply wb_gl; [ eassumption .. | destruct I as [<- | [<- | []]]; vm_compute; reflexivity ] ].
  destruct (H id bp z hd I S L) as (l & W & Fa). split.
  - intros A NA. eapply MplatKeep.swalk_wf2; [ intros _; exact NA | exact (swalk_fwd P no m0 m (fun ch z => KP m ch z F) _ _ _ W) ].
  - intros s O. pose proof (swalk_rev P no m0 m (fun ch z => KP m ch z F) _ _ _ _ W O) as O0.
    destruct (proj1 (Forall_forall _ _) Fa s (swalk_on_list _ _ _ _ _ O0 _ _ W)) as (o & v & Es & Lo).
    exists o. split; [ exact Es | exact (load_valid _ _ _ _ _ Lo) ].
Qed.
Lemma st_lists : forall m u act st ob rc b, St m u act st ob rc b -> lists_ok G m.
Proof.
  intros m u act st ob rc b T. destruct (sfs _ _ _ _ _ _ _ T) as (P & NS & _ & K). split.
  - intros id bp _ S. eapply st_vb; eassumption.
  - intros c hd (id & bp & I & S & L). exact (proj1 (K id bp c hd I S L) _ (fun f => f)).
Qed.

(* ---- 3. find_floor at his place ---- *)
Lemma q_id : forall m m' (F : reg), fr F m m' -> (forall bl z, F bl z -> exists id, In id BQ /\ Genv.find_symbol G id = Some bl) -> fr WQ m m'.
Proof. intros m m' F Fr I. eapply fr_impl; [ | exact Fr ]. intros bl z _ W. right. exact (I _ _ W). Qed.
(* the floor's normal, in every memory of the run *)
Definition lvl (P : block) (o : ptrofs) (nx nz : float32) : Prop := forall m1, fr WB m0 m1 ->
  Mem.load Mfloat32 m1 P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 28))) = Some (Vsingle nx)
  /\ Mem.load Mfloat32 m1 P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 32))) = Some (Vsingle BuddyGeo.f1)
  /\ Mem.load Mfloat32 m1 P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vsingle nz).
Theorem ff_step : forall m u act st ob rc b yv bf t m' vr, St m u act st ob rc b -> Genv.find_symbol G obj_behaviors._sObjFloor = Some bf ->
  evf m (Internal surface_collision.f_find_floor) [Vsingle (fi 3684); yv; Vsingle (fi 4660); Vptr bf Ptrofs.zero] t m' vr ->
  St m' u act st ob rc b /\ exists h, vr = Vsingle h /\ (Mem.load Mint32 m' bf 0 = Some (Vint Int.zero)
    \/ exists P o nx nz, Mem.load Mint32 m' bf 0 = Some (Vptr P o) /\ lvl P o nx nz /\ isz nx /\ isz nz /\ F32 h = true /\ (-8200 <= R2 h <= -2700)%R).
Proof.
  intros m u act st ob rc b yv bf t m' vr T Sf H. destruct (sfs _ _ _ _ _ _ _ T) as (P & NS & KP & K).
  assert (V : forall id bl, Genv.find_symbol G id = Some bl -> Mem.valid_block m bl) by (intros; eapply st_vb; eassumption).
  pose (A := fun bl => is_static G bl \/ bl = bf).
  assert (NA : ~ A P) by (intros [(id & _ & S) | ->]; eapply NS; eassumption).
  assert (Sne : forall id bl, In id ff_statics -> Genv.find_symbol G id = Some bl -> bl <> bf).
  { intros id bl I S. apply (sym_ne lp _ _ _ _ S Sf). destruct I as [<- | [<- | [<- | []]]]; RenderAnim.neq. }
  assert (Pne : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.valid_block m bp /\ ~ is_static G bp /\ bp <> bf).
  { intros id bp I S. split; [ exact (V _ _ S) | split ].
    - intros (id' & I' & S'). apply (sym_ne lp id id' bp bp S S'); [ | reflexivity ]. destruct I as [<- | [<- | []]]; destruct I' as [<- | [<- | [<- | []]]]; RenderAnim.neq.
    - apply (sym_ne lp _ _ _ _ S Sf). destruct I as [<- | [<- | []]]; RenderAnim.neq. }
  assert (Wf : forall hd, part_head G m hd -> wf_list m A hd).
  { intros hd (id & bp & o & I & S & L). exact (proj1 (K id bp _ hd I S L) A NA). }
  assert (AS : forall bl, is_static G bl -> A bl /\ bl <> bf) by (intros bl S; split; [ left; exact S | destruct S as (id & I0 & Q); exact (Sne id bl I0 Q) ]).
  assert (AP : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.valid_block m bp /\ ~ A bp).
  { intros id bp I0 S. destruct (Pne id bp I0 S) as (Q1 & Q2 & Q3). split; [ exact Q1 | intros [X | X]; [ exact (Q2 X) | exact (Q3 X) ] ]. }
  destruct (ff_value_contract G A HC (MplatKeep.ffl_pin lp H12) m (Vsingle (fi 3684)) yv (Vsingle (fi 4660)) bf Ptrofs.zero t m' vr (or_intror eq_refl) (V _ _ Sf)
    AS AP Wf H)
    as (fl & FLv & Lf & (U & _) & _).
  destruct (ff_pair G HC (MplatKeep.ffl_pin lp H12) m (Vsingle (fi 3684)) yv (Vsingle (fi 4660)) bf Ptrofs.zero t m' vr (V _ _ Sf) (fun id bl _ S => V id bl S) Pne Wf) as (h & Ev & _ & Pr); [ | exact Sne | exact H | ].
  { intros hd s (id & bp & o & I & S & L) O. destruct (proj2 (K id bp _ hd I S L) s O) as (o' & -> & VP). exists P, o'. split; [ reflexivity | ].
    split; [ exact (fr_valid _ _ _ _ (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) VP) | ]. split; intros Q; apply NA; [ left | right ]; exact Q. }
  cbn [Mem.loadv] in Lf, Pr. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Lf, Pr. split.
  { eapply st_quiet; [ eassumption .. | ]. eapply (q_id m m' (fun bl _ => is_static G bl \/ bl = bf)).
    - split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. eapply Mem.unchanged_on_implies; [ exact U | ].
      intros bl i (Vb & N) _. split; [ exact Vb | ]. intros [(-> & _) | (id & sz & I & S & _)]; apply N; [ right; reflexivity | ].
      left. exists id. split; [ | exact S ]. unfold ff_cells in I. unfold ff_statics. cbn [In] in I |- *. destruct I as [E1 | [E1 | [E1 | []]]]; injection E1 as <- _; auto.
    - intros bl z [(id & I & S) | ->]; [ exists id; split; [ | exact S ]; unfold BQ; apply in_or_app; right; apply in_or_app; right; exact I | ].
      exists obj_behaviors._sObjFloor. split; [ apply in_eqb; vm_compute; reflexivity | exact Sf ]. }
  exists h. split; [ exact Ev | ]. destruct FLv as [-> | (hd & (id & bp & o & I & S & L) & O)]; [ left; exact Lf | right ].
  destruct (proj2 (K id bp _ hd I S L) fl O) as (o' & -> & VP). clear hd id bp o I S L O. change (Val.load_result Mint32 (Vptr P o')) with (Vptr P o') in Lf.
  destruct (Pr _ Lf) as [[N | N] | (hd & Fh & O & (Ht & _))]; [ discriminate N | discriminate N | ].
  assert (Gm : BuddyGeo.geo G m) by (eapply k_geo; [ eassumption .. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]).
  assert (Yx : ycast (Vsingle (fi 3684)) = Vint BuddyGeo.BX) by (vm_compute; reflexivity). assert (Yz : ycast (Vsingle (fi 4660)) = Vint BuddyGeo.BZ) by (vm_compute; reflexivity).
  rewrite Yx, Yz in Ht. destruct (proj2 Gm hd _ Fh O h Ht) as (bs & os & nx & nz & Es & L1 & L2 & L3 & Zx & Zz & Bh). injection Es as <- <-. cbn [Mem.loadv] in L1, L2, L3.
  exists P, o', nx, nz. split; [ exact Lf | split; [ | split; [ exact (ceq0_z _ Zx) | split; [ exact (ceq0_z _ Zz) | ] ] ] ].
  - intros m1 F1. rewrite !(KP m1) by assumption. rewrite (KP m) in L1, L2, L3 by (first [ exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | exact VP ]). auto.
  - unfold btw in Bh. apply andb_prop in Bh as (B1 & B2). destruct (BuddyFloat.fi_val (-8200) ltac:(lia)) as (V1 & F1). destruct (BuddyFloat.fi_val (-2700) ltac:(lia)) as (V2 & F2).
    assert (Fh' : F32 h = true). { destruct h as [ s | [] | s pl e | s mm e B ]; first [ reflexivity | exfalso; vm_compute in B1; discriminate B1 | exfalso; vm_compute in B2; discriminate B2 ]. }
    split; [ exact Fh' | ]. apply (cmp_R Cle) in B1; [ | exact F1 | exact Fh' ]. apply (cmp_R Cle) in B2; [ | exact Fh' | exact F2 ]. rewrite V1 in B1. rewrite V2 in B2. lra.
Qed.

(* ---- 4. from obj_update_pos_vel_xz to the end ---- *)
Lemma fnd_fn : forall q id f, Linking.linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal f)) -> resolves_to G id f.
Proof. intros q id f L D bf g S F. apply (is_fn_of lp q id f L D bf g S). rewrite Genv.find_funct_find_funct_ptr. exact F. Qed.
Lemma o_rng : 0 <= oo /\ oo + 608 <= 4294967295.
Proof. eapply or_; eassumption. Qed.
Lemma n_cp : bco <> pool. Proof. apply (sym_ne lp _ _ _ _ Hco Hp). RenderAnim.neq. Qed.
Lemma dm_sin : (prog_defmap mario.prog) ! mario._gSineTable = Some (Gvar mario.v_gSineTable). Proof. vm_compute. reflexivity. Qed.
Lemma dm_ncl : (prog_defmap SC.prog) ! SC._gNumCalls = Some (Gvar SC.v_gNumCalls). Proof. vm_compute. reflexivity. Qed.
Lemma sinex : exists bs, Genv.find_symbol G mario._gSineTable = Some bs.
Proof. exact (linkorder_resolves_symbol lp mario.prog _ _ (linked12_LO_mario lp H12) dm_sin). Qed.
Lemma ncx : exists bn, Genv.find_symbol G SC._gNumCalls = Some bn.
Proof. exact (linkorder_resolves_symbol lp SC.prog _ _ (linked12_LO_surf lp H12) dm_ncl). Qed.
Fixpoint nsq (n : nat) (s : statement) : statement := match n, s with S n, Ssequence _ b => nsq n b | _, _ => s end.
Definition f_tail : statement := nsq 10 (fn_body OB.f_object_step).
Lemma s2i : forall m f v, sem_cast (Vsingle f) tfloat tint m = Some v -> exists i, Float32.to_int f = Some i /\ v = Vint i.
Proof.
  intros m f v H. change (match Float32.to_int f with Some i => Some (Vint i) | None => None end = Some v) in H.
  destruct (Float32.to_int f) as [i|]; [ injection H as <-; eauto | discriminate H ].
Qed.
Ltac cal LO DM C := let bl := fresh "bl" in let fd := fresh "fd" in let S := fresh "S" in let F := fresh "F" in let t := fresh "t" in
  destruct C as (bl & fd & t & S & F & C); rewrite (is_fn_of lp _ _ _ LO DM _ _ S F) in C; clear bl fd S F.
Lemma dm_xz : (prog_defmap OB.prog) ! OB._obj_update_pos_vel_xz = Some (Gfun (Internal OB.f_obj_update_pos_vel_xz)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_spl : (prog_defmap OB.prog) ! OB._obj_splash = Some (Gfun (Internal OB.f_obj_splash)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_osw : (prog_defmap OB.prog) ! OB._obj_find_wall = Some (Gfun (Internal OB.f_obj_find_wall)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_trn : (prog_defmap OB.prog) ! OB._turn_obj_away_from_steep_floor = Some (Gfun (Internal OB.f_turn_obj_away_from_steep_floor)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_cy : (prog_defmap OB.prog) ! OB._calc_new_obj_vel_and_pos_y = Some (Gfun (Internal OB.f_calc_new_obj_vel_and_pos_y)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_fri : (prog_defmap OB.prog) ! OB._calc_obj_friction = Some (Gfun (Internal OB.f_calc_obj_friction)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_ori : (prog_defmap OB.prog) ! OB._obj_orient_graph = Some (Gfun (Internal OB.f_obj_orient_graph)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_ost : (prog_defmap OB.prog) ! OB._object_step = Some (Gfun (Internal OB.f_object_step)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_flr : (prog_defmap SC.prog) ! OB._find_floor = Some (Gfun (Internal surface_collision.f_find_floor)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_wat : (prog_defmap SC.prog) ! OB._find_water_level = Some (Gfun (Internal surface_collision.f_find_water_level)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_fwc : (prog_defmap SC.prog) ! SC._find_wall_collisions = Some (Gfun (Internal SC.f_find_wall_collisions)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_fwl : (prog_defmap SC.prog) ! SC._find_wall_collisions_from_list = Some (Gfun (Internal SC.f_find_wall_collisions_from_list)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_adl : (prog_defmap OrientFoot.GM.prog) ! OrientFoot.GM._alloc_display_list = Some (Gfun (Internal OrientFoot.GM.f_alloc_display_list)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_atn : (prog_defmap math_util.prog) ! math_util._mtxf_align_terrain_normal = Some (Gfun (Internal math_util.f_mtxf_align_terrain_normal)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_v3 : (prog_defmap math_util.prog) ! math_util._vec3f_set = Some (Gfun (Internal math_util.f_vec3f_set))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_normalize = Some (Gfun (Internal math_util.f_vec3f_normalize))
  /\ (prog_defmap math_util.prog) ! math_util._vec3f_cross = Some (Gfun (Internal math_util.f_vec3f_cross)).
Proof. repeat split; vm_compute; reflexivity. Qed.
Let LOB := linked12_LO_obj_behaviors lp H12.
Let LSC := linked12_LO_surf lp H12.

Ltac sq := repeat (apply wp_seq; evs).
Ltac cur := sq; stp; vk; gl; evs; ldk; evs; sq.
(* nothing here is looked at *)
Ltac any1 := first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | stp; evs ].
Ltac ls := apply fnd_all; repeat constructor; cbn [fst snd fnd up]; clo; reflexivity.
Lemma tail_ok : forall m u act st ob rc b h n (Q : val -> mem -> Prop), St m u act st ob rc b -> placed b = true -> In n [-11000; -10000] ->
  (forall v mf, St mf u act st ob rc b -> Q v mf) ->
  wp G empty_env f_tail (retQ tshort Q) [(OB._floorY, Vsingle h); (OB._waterY, Vsingle (Float32.of_int (Int.repr n)))] m.
Proof.
  intros m u act st ob rc b h n Q T Pb Hn HQ. pose proof o_rng as (O1 & O2).
  let s := eval cbv [f_tail nsq fn_body OB.f_object_step] in f_tail in change f_tail with s.
  assert (Lc : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (edestruct st_rd as (Cu & _); [ .. | exact Cu ]; eassumption).
  pose proof (s_bud _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Bu. pose proof (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Pc.
  assert (Pb' := Pb). unfold placed in Pb'. apply andb_prop in Pb' as (Pb' & _). apply andb_prop in Pb' as (Pb' & Qv). apply andb_prop in Pb' as (Qx & Qz).
  apply wp_seq. evs. stp. intros v1 m1 C. cal LOB dm_xz C.
  destruct Bu as (B1 & B2 & B3 & B4 & Bx & Bz & Bv & Bh & R1 & R2' & R3 & R4).
  destruct (xz_run G Hcenv pool bco oo Hco sinex n_cp O1 O2 m (b_v b) (b_x b) (b_z b) _ m1 v1
    (k_sin lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) Lc Bv (f0_z _ Qv) Bx Bz
    (fun w => add_fix 3684 _ w (or_introl eq_refl) Qx) (fun w => add_fix 4660 _ w (or_intror (or_introl eq_refl)) Qz) C) as (F1 & X1 & Z1). clear C.
  assert (Kp : forall ch d, (forall x, d <= x < d + size_chunk ch -> ~ (160 <= x < 164 \/ 168 <= x < 172)) -> Mem.load ch m1 pool (oo + d) = Mem.load ch m pool (oo + d)).
  { intros ch d Hd. apply (fr_load _ _ _ _ _ _ F1); [ exact (load_valid _ _ _ _ _ Bx) | ]. intros i Hi (_ & Y). apply (Hd (i - oo)); lia. }
  assert (T1 : St m1 u act st ob rc b).
  { eapply st_own; [ eassumption .. | | | ].
    - eapply fr_impl; [ | exact F1 ]. intros bl z _ (-> & Y). split; [ reflexivity | ]. exists (z - oo). unfold ownb. lia.
    - unfold budc. repeat split; first [ assumption | rewrite Kp by (cbn [size_chunk]; lia); assumption | lia ].
    - destruct Pc as ((y & v & P1 & P2 & Y) & P3 & P4 & P5). unfold settled, ldfl in *.
      split; [ exists y, v; split; [ | split; [ | exact Y ] ] | split; [ | split ] ]; try assumption; rewrite Kp by (cbn [size_chunk]; lia); assumption. }
  assert (Lc1 : Mem.load Mint32 m1 bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (edestruct st_rd as (Cu & _); [ .. | exact Cu ]; eassumption).
  destruct (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as ((y & v & P1 & _ & (Fy & _ & Ry & _)) & _). unfold ldfl in P1.
  clear Lc B1 B2 B3 B4 Bx Bz Bv Bh R1 R2' R3 R4 Pc Kp F1 X1 Z1 T.
  set (L0 := [(OB._floorY, Vsingle h); (OB._waterY, Vsingle (Float32.of_int (Int.repr n)))]).
  eapply (wp_join G empty_env _ _ _ L0 (fun mm => mm = m1)).
  { unfold L0. evs. repeat any1; split; [ reflexivity | split; [ ls | reflexivity ] | reflexivity | split; [ ls | reflexivity ] ]. }
  intros mm ->. eapply (wp_join G empty_env _ _ _ L0 (fun mm => mm = m1)).
  { unfold L0. evs. repeat any1; split; [ reflexivity | split; [ ls | reflexivity ] | reflexivity | split; [ ls | reflexivity ] ]. }
  intros mm ->. unfold L0. evs. cur. stp. repeat cpos. ldk. evs. stp.
  intros w Ew. apply s2i in Ew as (i & Ti & ->). rewrite (cast_n n Hn) in Ti. injection Ti as <-. evs.
  intros w Ew. apply s2i in Ew as (i & Ti & ->). evs. intros v2 m2 C. cal LOB dm_spl C.
  apply (splash_run G Hcenv pool bco oo Hco n_cp O1 O2 m1 n i y) in C; [ | destruct Hn as [<- | [<- | []]]; lia | exact Lc1 | exact P1 | exact Fy | exact (proj1 Ry) | exact (y_int y i Fy Ry Ti) ].
  subst m2. stp. evs. intros w0. apply cst_any. intros w. apply HQ. exact T1.
Qed.

(* ---- 5. object_step ---- *)
Ltac sn A := eapply sin_get; [ eassumption | A | reflexivity | ]; let v := fresh "v" in let k := fresh "k" in let E := fresh "E" in intros v k E;
  match goal with Sv : forall z v, Mem.load _ _ _ z = Some v -> _ |- _ => let f := fresh "f" in let F := fresh "F" in destruct (Sv _ _ E) as (f & -> & F); clear E end; evs.
Ltac tl := let s := eval cbv [f_tail nsq fn_body OB.f_object_step] in f_tail in change s with f_tail.
Theorem step_real : step_ok lp pool bms bob brc m0 k0.
Proof.
  intros m u act st ob rc b vr m' T Pb C. cal LOB dm_ost C. pose proof o_rng as (O1 & O2).
  assert (Vs : forall mm bb id bl, St mm u act st ob rc bb -> Genv.find_symbol G id = Some bl -> Mem.valid_block mm bl) by (intros; eapply st_vb; eassumption).
  assert (Lcs : forall mm bb, St mm u act st ob rc bb -> Mem.load Mint32 mm bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (intros mm bb Tm; edestruct st_rd as (Cu & _); [ .. | exact Cu ]; eassumption).
  pose proof (Lcs _ _ T) as Lc. pose proof (s_bud _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Bu. pose proof (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Pc.
  assert (Pb' := Pb). unfold placed in Pb'. apply andb_prop in Pb' as (Pb' & Qh). apply andb_prop in Pb' as (Pb' & Qv). apply andb_prop in Pb' as (Qx & Qz).
  pose proof (f0_z _ Qv) as Zv.
  destruct Bu as (_ & _ & _ & _ & Bx & Bz & Bv & Bh & _). destruct Pc as ((y & v & P1 & P2 & Y) & _ & _ & P5). unfold ldfl in P1, P2, P5.
  assert (Fy : F32 y = true) by exact (proj1 Y). assert (Ry : (-8200 <= R2 y <= -2000)%R) by exact (proj1 (proj2 (proj2 Y))).
  assert (Gm : BuddyGeo.geo G m) by (eapply k_geo; [ eassumption .. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]).
  destruct sinex as (bsi & Hbs).
  pose proof (proj1 (proj2 (k_sin lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) _ Hbs))) as Sv.
  assert (Ax : forall w, isz w -> Float32.add (b_x b) w = b_x b) by (intros w; exact (add_fix 3684 _ w (or_introl eq_refl) Qx)).
  assert (Az : forall w, isz w -> Float32.add (b_z b) w = b_z b) by (intros w; exact (add_fix 4660 _ w (or_intror (or_introl eq_refl)) Qz)).
  assert (ABx : b_x b = fi 3684) by exact (x_eq _ Qx). assert (ABz : b_z b = fi 4660) by exact (z_eq _ Qz).
  pattern vr, m'. match goal with |- ?q vr m' => set (Q := q) end.
  assert (HQ : forall bb, placed bb = true -> b_a bb = b_a b -> b_s bb = b_s b -> b_i bb = b_i b -> b_r bb = b_r b -> forall w mf, St mf u act st ob rc bb -> Q w mf)
    by (intros bb0 A1 A2 A3 A4 A5 w mf Tf; exists bb0; auto 10).
  clearbody Q. fstart OB.f_object_step. match goal with P := retQ _ _ |- _ => subst P end.
  (* the place, and the speed's two components: +-0 *)
  cur. stp. repeat cpos. ldk. evs. cur. stp. repeat cpos. ldk. evs. cur. stp. repeat cpos. ldk. evs. sq. apply wp_seta. intros ?. evs.
  cur. stp. ldk. evs. cur. apply wp_seta. intros ?. evs. sq. sn ltac:(left; reflexivity). stp. o1.
  pose proof (mulz _ _ Zv F) as Zx. revert Zx. generalize (Float32.mul (b_v b) f). intros vx Zx.
  cur. stp. ldk. evs. cur. apply wp_seta. intros ?. evs. sq. sn ltac:(right; eexists; reflexivity). stp. o1.
  pose proof (mulz _ _ Zv F0) as Zz. revert Zz. generalize (Float32.mul (b_v b) f0). intros vz Zz.
  apply wp_seq. apply wp_seta. intros ?. evs.
  Show.
Abort.
End STAND.
