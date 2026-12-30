(* SpawnerRun.v -- the runs of bhvHidden1UpInPoleSpawner's native.                                                             *)
(*   nia_so     spawn_object stores no pointer to a new block (NIA, KidPin.pin_step's premise)                                  *)
(*   so_y       the child starts at the parent's height                                                                        *)
(*   rel_run    spawn_object_relative: spawn_object, then stores into the child's cells KidPin.chr; the child's height by brt_y *)
(*   loop_run   bhv_1up_hidden_in_pole_spawner_loop, for any predicate the two spawns and the deactivation keep                *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor behavior_script object_helpers obj_behaviors math_util behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet BhvStep SpawnNv NativeBulk NativeXf CoinRun KidPin ChildLow.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead CtrTov LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module OB := SM64.Generated.obj_behaviors.
Module MU := SM64.Generated.math_util.
Module XF := NativeXf.
Module CR := CoinRun.

Lemma dm_ipr : (prog_defmap OB.prog) ! OB._is_point_within_radius_of_mario = Some (Gfun (Internal OB.f_is_point_within_radius_of_mario)). Proof. vm_compute. reflexivity. Qed.

(* a run of spawn_object_relative's body: spawn_object's run, then the rest *)
Lemma so_two : forall (ge : genv) e le m R t le' m' out, e ! OH._spawn_object_at_origin = None -> e ! OH._obj_copy_pos_and_angle = None ->
  exec_stmt function_entry2 ge e le m (Ssequence (Ssequence (Scall (Some OH._t'1) XF.SOO XF.SOA) (Sset OH._obj (Etempvar OH._t'1 (tptr XF.TO))))
    (Ssequence (Scall None XF.CPA [Etempvar OH._obj (tptr XF.TO); Etempvar OH._parent (tptr XF.TO)]) R)) t le' m' out ->
  exists vp v0 vm vb v tj tr m2, eval_exprlist ge e le m XF.SOA (tptr XF.TO :: tint :: tuint :: tptr tuint :: nil) [vp; v0; vm; vb]
    /\ (forall i, vm = Vint i -> eval_funcall function_entry2 ge m (Internal OH.f_spawn_object) [vp; vm; vb] tj m2 v)
    /\ exec_stmt function_entry2 ge e (PTree.set OH._obj v (PTree.set OH._t'1 v le)) m2 R tr le' m' out.
Proof.
  intros ge e le m R t le' m' out N1 N2 Ex.
  inv Ex; [ | match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Y end;
       [ match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end; congruence
       | match goal with Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Y end; congruence ] ].
  match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Y end; [ | congruence ].
  match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
    try match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end.
  match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ => inv Y end;
    [ | match goal with Y : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv Y end; congruence ].
  lazymatch goal with X1 : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _, W : _ ! OH._t'1 = Some _, X2 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ =>
    destruct (XF.so_join ge _ _ _ _ _ _ _ _ _ _ _ _ N1 N2 X1 W X2) as (ws1 & wp & w0 & wm & wb & ww & tj & Ev & -> & -> & -> & _ & _ & Run); clear X1 X2 W end.
  exists wp, w0, wm, wb, ww, tj. do 2 eexists. split; [ exact Ev | split; [ exact Run | eassumption ] ].
Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (go pool : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Notation cur m := (Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc))).
  Notation own := (Vptr pool (Ptrofs.repr oc)).
  Definition NIA (m m' : mem) : Prop := forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
    (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S m -> SpawnNv.NI S m m'.

  Lemma nia_so : forall m mdl bsc t m' vr, cur m -> BhvStep.scr_b lp bsc ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [own; Vint mdl; Vptr bsc Ptrofs.zero] t m' vr -> NIA m m'.
  Proof using H12 Hgo.
    intros m mdl bsc t m' vr Hcu Hb Hev S HS HSs HRC.
    destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as (bf & Sf & Ff).
    refine (proj1 (SpawnNv.s2_spawn lp H12 S HS bf _ Sf Ff m m _ t m' vr Hev _ HRC (SpawnNv.NI_refl S m))).
    constructor; [ | constructor; [ | constructor; [ | constructor ] ] ]; intros b o E; try discriminate E; injection E as <- _.
    - apply (proj2 (proj1 HRC) go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
      exact (HS BS._gCurrentObject go ltac:(vm_compute; reflexivity) Hgo).
    - exact (HSs _ Hb).
  Qed.

  Let Fsoo : is_fn G OH._spawn_object_at_origin OH.f_spawn_object_at_origin := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo.
  Let Fcpa : is_fn G OH._obj_copy_pos_and_angle OH.f_obj_copy_pos_and_angle := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa.
  Let Fcp : is_fn G OH._obj_copy_pos OH.f_obj_copy_pos := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cp.
  Let Fca : is_fn G OH._obj_copy_angle OH.f_obj_copy_angle := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_ca.
  Let Fspr : is_fn G OH._obj_set_parent_relative_pos OH.f_obj_set_parent_relative_pos := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_spr.
  Let Fbrt : is_fn G OH._obj_build_relative_transform OH.f_obj_build_relative_transform := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_brt.
  Let Fbld : is_fn G OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_bld.
  Let Ftrl : is_fn G OH._obj_translate_local OH.f_obj_translate_local := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_trl.
  Let Frot : is_fn G MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate := LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) CR.dm_rot.
  Let Frel : is_fn G OB._spawn_object_relative OH.f_spawn_object_relative := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_rel.
  Let Fipr : is_fn G OB._is_point_within_radius_of_mario OB.f_is_point_within_radius_of_mario := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ipr.

  Ltac cadg := repeat match goal with |- context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b); cbn [Z.add Pos.add Pos.succ] end.
  Ltac cadh S := repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b) in S; cbn [Z.add Pos.add Pos.succ] in S end.

  (* ---- the child's height after spawn_object ---- *)
  Section CP.
  Variable ko : Z.
  Hypothesis Hko : 0 <= ko /\ ko + 608 <= 4294967295.
  Hypothesis Dj : ko + 608 <= oc \/ oc + 608 <= ko.
  Lemma cp_run : forall m t m' vr, eval_funcall function_entry2 G m (Internal OH.f_obj_copy_pos) [Vptr pool (Ptrofs.repr ko); own] t m' vr ->
    fr (rng pool (ko + 160) 12) m m' /\ exists y, Mem.load Mfloat32 m pool (oc + 164) = Some y /\ (forall f, y = Vsingle f -> Mem.load Mfloat32 m' pool (ko + 164) = Some y).
  Proof using Hcenv Hoc Hko Dj.
    intros m t m' vr H. fstart OH.f_obj_copy_pos.
    Ltac l1 := let v := fresh "v" in let E := fresh "E" in intros v E; cadh E; ofs E; evs.
    Ltac s1 K := let v := fresh "w" in let E := fresh "E" in try (intros v E); let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; cadh S; ofs S; evs.
    repeat first [ stp | progress cadg | l1 | (split; [ reflexivity | ]); evs ].
  Abort.
  End CP.

  (* ---- spawn_object_relative after spawn_object ---- *)
  Section REST.
  Variables (m0 ms : mem) (k : Z).
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Notation ko := (k * OW.OSZ).
  Hypothesis Vp : Mem.valid_block ms pool.
  Hypothesis Ls : Ple (Mem.nextblock m0) (Mem.nextblock ms).
  Definition NEW (b : block) : Prop := ~ Mem.valid_block ms b.
  Definition KR (m : mem) : Prop := fr (fun b z => NEW b \/ KidPin.chr pool ko b z) ms m /\ NIA m0 m.
  Lemma new_n0 : forall b, NEW b -> ~ Plt b (Mem.nextblock m0).
  Proof using Ls. intros b N H. apply N. exact (Plt_Ple_trans _ _ _ H Ls). Qed.
  Lemma ni_st : forall S m ch b z v m1, SpawnNv.NI S m0 m -> (~ Plt b (Mem.nextblock m0) \/ BhvStep.cvok S ch v) -> Mem.store ch m b z v = Some m1 -> SpawnNv.NI S m0 m1.
  Proof.
    intros S m ch b z v m1 (C & P) Hv St. split; [ exact (SpawnNv.CV_store _ _ _ _ _ _ _ _ St Hv C) | ].
    intros b1 o k1 p Hb. rewrite <- (P b1 o k1 p Hb). split; [ exact (Mem.perm_store_2 _ _ _ _ _ _ St _ _ _ _) | exact (Mem.perm_store_1 _ _ _ _ _ _ St _ _ _ _) ].
  Qed.
  Lemma kr_st : forall m z ch v m1, KR m -> KidPin.chr pool ko pool z -> KidPin.chr pool ko pool (z + size_chunk ch - 1) -> size_chunk ch = 4 -> NativeBulk.nptr ch v ->
    Mem.store ch m pool z v = Some m1 -> KR m1.
  Proof using Ls.
    intros m z ch v m1 (F & N) (_ & Z1) (_ & Z2) Sz Nv S. split.
    - refine (fr_trans _ _ _ _ F (fr_store _ _ _ _ _ _ _ S _)). rewrite Sz in Z2 |- *. intros i Hi. right. split; [ reflexivity | lia ].
    - intros P H1 H2 H3. exact (ni_st P _ _ _ _ _ _ (N P H1 H2 H3) (or_intror (Nv P)) S).
  Qed.
  Lemma kr_lo : forall m ch b z v m1, KR m -> NEW b -> Mem.store ch m b z v = Some m1 -> KR m1.
  Proof using Ls.
    intros m ch b z v m1 (F & N) Hb S. split.
    - exact (fr_trans _ _ _ _ F (fr_store _ _ _ _ _ _ _ S (fun i _ => or_introl Hb))).
    - intros P H1 H2 H3. exact (ni_st P _ _ _ _ _ _ (N P H1 H2 H3) (or_introl (new_n0 b Hb)) S).
  Qed.
  Lemma kr_al : forall m lo hi m1 b, KR m -> Mem.alloc m lo hi = (m1, b) -> KR m1 /\ NEW b.
  Proof using Ls.
    intros m lo hi m1 b (F & N) A.
    assert (Hb : NEW b) by (intros V; exact (Mem.fresh_block_alloc _ _ _ _ _ A (fr_valid _ _ _ _ F V))).
    split; [ split | exact Hb ].
    - refine (fr_trans _ _ _ _ F _). split; [ rewrite (Mem.nextblock_alloc _ _ _ _ _ A); apply Ple_succ | exact (Mem.alloc_unchanged_on _ _ _ _ _ _ A) ].
    - intros P H1 H2 H3. destruct (N P H1 H2 H3) as (C & Q). split; [ exact (SpawnNv.CV_alloc _ _ _ _ _ _ _ A C) | ].
      intros b1 o k1 p Hb1. rewrite <- (Q b1 o k1 p Hb1).
      assert (Ne : b1 <> b) by (intros ->; exact (new_n0 b Hb Hb1)).
      split; [ intros X; exact (Mem.perm_alloc_4 _ _ _ _ _ A _ _ _ _ X Ne) | exact (Mem.perm_alloc_1 _ _ _ _ _ A _ _ _ _) ].
  Qed.
  Lemma kr_fr : forall m b lo hi m1, KR m -> NEW b -> Mem.free m b lo hi = Some m1 -> KR m1.
  Proof using Ls.
    intros m b lo hi m1 (F & N) Hb A. split.
    - refine (fr_trans _ _ _ _ F _). split; [ rewrite (Mem.nextblock_free _ _ _ _ _ A); apply Ple_refl | ].
      eapply Mem.free_unchanged_on; [ exact A | ]. intros i _ X. exact (X (or_introl Hb)).
    - intros P H1 H2 H3. destruct (N P H1 H2 H3) as (C & Q). split; [ exact (SpawnNv.CV_free _ _ _ _ _ _ _ A C) | ].
      intros b1 o k1 p Hb1. rewrite <- (Q b1 o k1 p Hb1).
      assert (Ne : b1 <> b) by (intros ->; exact (new_n0 b Hb Hb1)).
      split; [ exact (Mem.perm_free_3 _ _ _ _ _ A _ _ _ _) | intros X; exact (Mem.perm_free_1 _ _ _ _ _ A _ _ _ _ (or_introl Ne) X) ].
  Qed.
  Lemma kb : 0 <= ko /\ ko + 608 <= 4294967295.
  Proof using Hk. unfold OW.OSZ, OW.NSLOT in *. lia. Qed.
  Ltac kst d := let mm := fresh "mm" in let S := fresh "S" in intros mm S; cadh S; ofs S;
    match type of S with Mem.store ?ch ?mx pool ?z ?v = Some _ => replace z with (ko + d) in S by num;
      match goal with A : KR mx |- _ => let A1 := fresh "HR" in pose proof (kr_st mx (ko + d) ch v mm A ltac:(split; [ reflexivity | cbn [size_chunk]; lia ]) ltac:(split; [ reflexivity | cbn [size_chunk]; lia ]) eq_refl (fun P => I) S) as A1 end end; evs.
  Lemma spr_run : forall m x y z t m' vr, KR m ->
    eval_funcall function_entry2 G m (Internal OH.f_obj_set_parent_relative_pos) [Vptr pool (Ptrofs.repr ko); Vint x; Vint y; Vint z] t m' vr ->
    KR m' /\ Mem.load Mfloat32 m' pool (ko + 312) = Some (Vsingle (Float32.of_int x)) /\ Mem.load Mfloat32 m' pool (ko + 316) = Some (Vsingle (Float32.of_int y))
    /\ Mem.load Mfloat32 m' pool (ko + 320) = Some (Vsingle (Float32.of_int z)) /\ (forall v, Mem.load Mfloat32 m pool (ko + 164) = Some v -> Mem.load Mfloat32 m' pool (ko + 164) = Some v).
  Proof using Hcenv Hk Ls.
    intros m x y z t m' vr HR H. pose proof kb as Kb. fstart OH.f_obj_set_parent_relative_pos.
    stp. stp. split; [ reflexivity | ]. evs. intros w1 E1. change (Some (Vsingle (Float32.of_int x)) = Some w1) in E1. injection E1 as <-. kst 312.
    stp. stp. split; [ reflexivity | ]. evs. intros w2 E2. change (Some (Vsingle (Float32.of_int y)) = Some w2) in E2. injection E2 as <-. kst 316.
    stp. split; [ reflexivity | ]. evs. intros w3 E3. change (Some (Vsingle (Float32.of_int z)) = Some w3) in E3. injection E3 as <-. kst 320.
    unfold Post; evs. split; [ assumption | ].
    assert (LS : forall ma b d v mb d', Mem.store Mfloat32 ma pool (ko + d) (Vsingle v) = Some mb -> d' + 4 <= d \/ d + 4 <= d' -> Mem.load Mfloat32 ma pool (ko + d') = b -> Mem.load Mfloat32 mb pool (ko + d') = b).
    { intros ma b d v mb d' St D <-. apply (Mem.load_store_other _ _ _ _ _ _ St). right. cbn [size_chunk]. lia. }
    split; [ | split; [ | split ] ].
    - eapply LS; [ eassumption | lia | ]. eapply LS; [ eassumption | lia | ]. eapply Mem.load_store_same. eassumption.
    - eapply LS; [ eassumption | lia | ]. eapply Mem.load_store_same. eassumption.
    - eapply Mem.load_store_same. eassumption.
    - intros v L. eapply LS; [ eassumption | lia | ]. eapply LS; [ eassumption | lia | ]. eapply LS; [ eassumption | lia | exact L ].
  Qed.
  (* the height: only the child of the pole spawner needs it *)
  Definition YK (px py pz : int) (m : mem) : Prop := forall y s, sine_ok G ms -> OW.low_ok OW.H1SP y = true -> s <> OW.H1SP ->
    fb 0 (Float32.of_int px) -> fb 100 (Float32.of_int py) -> fb 0 (Float32.of_int pz) -> Mem.load Mfloat32 ms pool (ko + 164) = Some (Vsingle y) ->
    exists y', Mem.load Mfloat32 m pool (ko + 164) = Some (Vsingle y') /\ OW.low_ok s y' = true.
  Hypothesis Hsn : forall b, Genv.find_symbol G MU._gSineTable = Some b -> b <> pool.
  Lemma rest_run : forall m t m' vr p, KR m -> True. Proof. intros. exact I. Qed.
  End REST.

  Theorem rel_run : forall m p px py pz mdl bsc t m' vr, cur m -> BhvStep.scr_b lp bsc ->
    (forall ts ms vs, eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [own; Vint mdl; Vptr bsc Ptrofs.zero] ts ms vs ->
       exists k, vs = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ Mem.valid_block ms pool) ->
    (forall b, Genv.find_symbol G MU._gSineTable = Some b -> b <> pool) ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint px; Vint py; Vint pz; own; Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    exists k ms ts, eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [own; Vint mdl; Vptr bsc Ptrofs.zero] ts ms (OW.slot_v pool k)
      /\ 0 <= k < OW.NSLOT /\ KR m ms k m' /\ YK ms k (Int.sign_ext 16 px) (Int.sign_ext 16 py) (Int.sign_ext 16 pz) m'.
  Proof using Hcenv Hgo Hoc Fspr Fbrt Fbld Ftrl Frot.
    intros m p px py pz mdl bsc t m' vr Hcu Hb SP Hsn H.
    set (J := fun mx : mem => mx = m).
    fstart OH.f_spawn_object_relative.
    match goal with |- wp ?g ?e _ ?Q ?L ?mm => assert (W : wp g e (fn_body OH.f_spawn_object_relative) Q L mm); [ | exact W ] end.
    intros le t1 le' m1 out A X. rewrite XF.rel_body in X.
    destruct (so_two G _ _ _ _ _ _ _ _ eq_refl eq_refl X) as (vp & v0 & vm & vb & v & tj & tr & ms & EL & Run & Xr). clear X.
    assert (EQ : [vp; v0; vm; vb] = [own; Vint (Int.repr 0); Vint mdl; Vptr bsc Ptrofs.zero]).
    { refine (evL_ok G Hcenv empty_env _ _ _ A _ _ _ EL (fun l => l = _) _). unfold XF.SOA. cbn [evPL evP typeof]. evs. reflexivity. }
    injection EQ as -> -> -> ->. specialize (Run _ eq_refl).
    destruct (SP _ _ _ Run) as (k & -> & Kr & Vp).
    pose proof (nia_so _ _ _ _ _ _ Hcu Hb Run) as N0.
    assert (Lms : Ple (Mem.nextblock m) (Mem.nextblock ms)) by exact (next_nia m ms N0).
    assert (K0 : KR m ms k ms) by exact (conj (fr_refl _ _) N0).
    refine ((_ : wp G empty_env XF.REL_REST _ (up OH._obj (OW.slot_v pool k) (up OH._t'1 (OW.slot_v pool k) _)) ms) _ _ _ _ _ _ Xr); [ | apply agree_up, agree_up, A ].
    clear Xr A. unfold XF.REL_REST. cbn [fn_body OH.f_spawn_object_relative].
    pose proof (kb k Kr) as Kb. unfold OW.slot_v.
    stp. stp. repeat pcast.
    callee Fspr m2 E2. destruct (spr_run m ms k Kr Lms _ _ _ _ _ _ _ K0 E2) as (K2 & C0 & C1 & C2 & C3). clear E2.
    stp. stp. repeat pcast. callee Fbrt m3 E3.
    assert (Y3 : YK ms k (Int.sign_ext 16 px) (Int.sign_ext 16 py) (Int.sign_ext 16 pz) m3).
    { intros y s Sn Ly Ns B0 B1 B2 L0.
      assert (V2 : Mem.valid_block m2 pool) by exact (fr_valid _ _ _ _ (proj1 K2) Vp).
      assert (S2 : sine_ok G m2).
      { refine (sine_keep G _ _ _ (proj1 K2) _ Sn). intros b z Sb [N | (E & _)]; [ exact (N (proj1 (Sn b Sb))) | exact (Hsn b Sb E) ]. }
      exact (proj2 (ChildLow.brt_y G Hcenv pool (k * OW.OSZ) Kb Hsn Frot Fbld Ftrl _ _ _ _ y _ _ _ s V2 S2 Ly Ns (C3 _ L0) C0 C1 C2 B0 B1 B2 E3)). }
    pose proof (XF.brt_k G Hcenv pool (k * OW.OSZ) Kb Frot Fbld Ftrl (KR m ms k) (NEW ms)
      ltac:(intros mx z vx my A1 Hx S; refine (kr_st m ms k Lms mx z Mfloat32 vx my A1 _ _ eq_refl (fun P => I) S); (split; [ reflexivity | unfold XF.XR in Hx; cbn [size_chunk]; lia ]))
      (kr_lo m ms k Lms) (kr_al m ms k Lms) (kr_fr m ms k Lms) _ _ _ _ K2 E3) as K3. clear E3 K2 C0 C1 C2 C3.
    assert (YS : forall ma d ch v mb, YK ms k (Int.sign_ext 16 px) (Int.sign_ext 16 py) (Int.sign_ext 16 pz) ma -> d = 324 \/ d = 392 -> size_chunk ch = 4 -> Mem.store ch ma pool (k * OW.OSZ + d) v = Some mb ->
      YK ms k (Int.sign_ext 16 px) (Int.sign_ext 16 py) (Int.sign_ext 16 pz) mb).
    { intros ma d ch v mb Y Hd Sz S y s U1 U2 U3 U4 U5 U6 U7. destruct (Y y s U1 U2 U3 U4 U5 U6 U7) as (y' & L & B). exists y'. split; [ | exact B ].
      rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | ]. right. rewrite Sz. cbn [size_chunk]. lia. }
    Ltac fin k d Lms YS := let mm := fresh "mm" in let S := fresh "S" in intros mm S; cadh S; ofs S;
      match type of S with Mem.store ?ch ?mx pool ?z ?v = Some _ => replace z with (k * OW.OSZ + d) in S by num;
        match goal with A : KR ?m ?ms k mx, B : YK _ _ _ _ _ mx |- _ => let A1 := fresh "HR" in let B1 := fresh "HY" in
          pose proof (kr_st m ms k Lms mx (k * OW.OSZ + d) ch v mm A ltac:(split; [ reflexivity | cbn [size_chunk]; lia ]) ltac:(split; [ reflexivity | cbn [size_chunk]; lia ]) eq_refl (fun P => I) S) as A1;
          pose proof (YS mx d ch v mm B ltac:(lia) eq_refl S) as B1; clear A B S end end; evs.
    stp. stp. split; [ reflexivity | ]. evs. fin k 324 Lms YS.
    stp. stp. split; [ reflexivity | ]. evs.
    intros w1 E1. match type of E1 with ?X = _ => let Y := eval cbv in X in idtac end.
    match goal with |- _ => idtac end.
    fin k 392 Lms YS.
    stp. unfold Post; evs. exists k, ms, tj. repeat (split; [ assumption | ]). assumption.
  Qed.

  (* ---- the native ---- *)
  Variable INV : mem -> Prop.
  Variables b1 bt : block.
  Hypothesis Hb1 : Genv.find_symbol G OB._bhvHidden1UpInPole = Some b1.
  Hypothesis Hbt : Genv.find_symbol G OB._bhvHidden1UpInPoleTrigger = Some bt.
  Hypothesis Icu : forall m, INV m -> cur m.
  Hypothesis I1 : forall m p mdl t m' vr, INV m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint (Int.repr 0); Vint (Int.repr 50); Vint (Int.repr 0); own; Vint mdl; Vptr b1 Ptrofs.zero] t m' vr -> INV m'.
  Hypothesis I2 : forall m p px py pz mdl t m' vr, INV m ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint px; Vint py; Vint pz; own; Vint mdl; Vptr bt Ptrofs.zero] t m' vr -> INV m'.
  Hypothesis I3 : forall m m', INV m -> Mem.store Mint16signed m pool (oc + 116) (Vint Int.zero) = Some m' -> INV m'.
  Lemma ipr_run : forall m vs t m' vr, eval_funcall function_entry2 G m (Internal OB.f_is_point_within_radius_of_mario) vs t m' vr -> m' = m.
  Proof using Hcenv.
    intros m vs t m' vr H. fstart OB.f_is_point_within_radius_of_mario.
  Abort.
End RUN.
