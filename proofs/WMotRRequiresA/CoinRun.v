(* CoinRun.v -- the run of bhv_red_coin_loop, for any predicate J on memories that its middle part keeps: one spawn, stores into
   the spawned slot, play_sound's stores, stores into locals.
     snd_run    play_sound with a global's address as position
     orange_run spawn_orange_number
     loop_run   bhv_red_coin_loop: nothing, or J from the counter's store up to the coin's two last stores *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor behavior_script object_helpers obj_behaviors audio_external math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require AudioBodies SaveFileBody.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjChild ObjDroplet NativeSpawn NativeBulk NativeRun NativeXf SndXc FootWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfAdd SurfFloat SurfXf SurfVerts SurfTov SurfRead CtrTov LidReal.
From SM64.Proofs.WMotRRequiresA Require CoinMid.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module OB := SM64.Generated.obj_behaviors.
Module AX := SM64.Generated.audio_external.
Module MU := SM64.Generated.math_util.
Module XF := NativeXf.

Lemma dm_ps : (prog_defmap AX.prog) ! OB._play_sound = Some (Gfun (Internal AX.f_play_sound)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_rel : (prog_defmap OH.prog) ! OB._spawn_object_relative = Some (Gfun (Internal OH.f_spawn_object_relative)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_spr : (prog_defmap OH.prog) ! OH._obj_set_parent_relative_pos = Some (Gfun (Internal OH.f_obj_set_parent_relative_pos)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_brt : (prog_defmap OH.prog) ! OH._obj_build_relative_transform = Some (Gfun (Internal OH.f_obj_build_relative_transform)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_bld : (prog_defmap OH.prog) ! OH._obj_build_transform_from_pos_and_angle = Some (Gfun (Internal OH.f_obj_build_transform_from_pos_and_angle)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_trl : (prog_defmap OH.prog) ! OH._obj_translate_local = Some (Gfun (Internal OH.f_obj_translate_local)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_rot : (prog_defmap MU.prog) ! MU._mtxf_rotate_zxy_and_translate = Some (Gfun (Internal MU.f_mtxf_rotate_zxy_and_translate)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_orn : (prog_defmap OB.prog) ! OB._spawn_orange_number = Some (Gfun (Internal OB.f_spawn_orange_number)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_col : (prog_defmap OB.prog) ! OB._coin_collected = Some (Gfun (Internal OB.f_coin_collected)). Proof. vm_compute. reflexivity. Qed.

(* play_sound's assignments, by the global written and the source *)
Definition snd_st (lv rhs : expr) : bool :=
  match SaveFileBody.groot_l lv, access_mode (typeof lv) with
  | Some g, By_value Mint8unsigned => Pos.eqb g AX._sSoundRequestCount
  | Some g, By_value Mint32 => Pos.eqb g AX._sSoundRequests && match rhs, typeof lv with
      | Etempvar t (Tint _ _ _), Tint _ _ _ => Pos.eqb t AX._soundBits
      | Etempvar t (Tpointer _ _), Tpointer _ _ => Pos.eqb t AX._pos
      | _, _ => false end
  | _, _ => false end.
Definition snd_set (id : ident) (_ : expr) : bool := negb (Pos.eqb id AX._soundBits || Pos.eqb id AX._pos).
Lemma snd_chk : AudioBodies.lw_chk snd_set snd_st (fun _ _ _ => false) (fn_body AX.f_play_sound) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma kid_o : NativeSpawn.kidc OB._bhvOrangeNumber = true. Proof. vm_compute. reflexivity. Qed.
Lemma kid_g : NativeSpawn.kidc OB._bhvGoldenCoinSparkles = true. Proof. vm_compute. reflexivity. Qed.

Lemma bop_add_np : forall ge m v1 v2 (K : val -> Prop), (forall v, (forall b o, v <> Vptr b o) -> K v) -> bop ge m Oadd tuint tint v1 v2 K.
Proof.
  intros ge m v1 v2 K H.
  assert (N : forall v, sem_binary_operation ge Oadd v1 tuint v2 tint m = Some v -> K v)
    by (intros v S; apply H; exact (NativeRun.npb_ok Oadd tuint tint eq_refl _ _ _ _ _ S)).
  unfold bop. change (classify_add tuint tint) with add_default. cbv beta iota zeta.
  destruct v1, v2; try exact N.
Qed.

(* a spawned slot's cells the runs store into: off its angle velocity too (the terrain stage reads that) *)
Definition okf (d n : Z) : bool := NativeRun.okd d n && ((d + n <=? 276) || (288 <=? d)).
Lemma okf_okd : forall d n, okf d n = true -> NativeRun.okd d n = true.
Proof. intros d n H. apply andb_prop in H as [H _]. exact H. Qed.
Lemma xr_okf : forall d, XF.XR d -> okf d 4 = true.
Proof. intros d H. unfold okf. rewrite (XF.xr_okd d H). apply orb_true_iff. rewrite !Z.leb_le. unfold XF.XR in H. lia. Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (go pool : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  (* KC: the children the caller may spawn *)
  Variable KC : ident -> Prop.
  Hypothesis KCk : forall c, NativeSpawn.kidc c = true -> KC c.
  Variables (J : mem -> Prop) (K : Z -> mem -> Prop) (NEW : block -> Prop).
  Hypothesis Jcu : forall m, J m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Hypothesis Jsp : forall m mdl c b t m' vr, J m -> KC c -> Genv.find_symbol G c = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr ->
    J m' /\ exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ K k m'.
  Hypothesis Jst : forall m k d ch v m1, J m -> K k m -> okf d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
    Mem.store ch m pool (k * OW.OSZ + d) v = Some m1 -> J m1 /\ K k m1.
  Hypothesis Jsn : forall m ch b z v m1, J m -> CoinMid.snd_ok lp SndXc.ps_globals AX._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> J m1.
  Hypothesis Jlo : forall k m ch b z v m1, J m -> K k m -> NEW b -> Mem.store ch m b z v = Some m1 -> J m1 /\ K k m1.
  Hypothesis Jal : forall k m lo hi m1 b, J m -> K k m -> Mem.alloc m lo hi = (m1, b) -> (J m1 /\ K k m1) /\ NEW b.
  Hypothesis Jfr : forall k m b lo hi m1, J m -> K k m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1 /\ K k m1.

  Lemma snd_run : forall m v bg o t m' vr, J m -> (forall P, BhvStep.pvok P v) -> CoinMid.gsym lp bg ->
    eval_funcall function_entry2 G m (Internal AX.f_play_sound) [v; Vptr bg o] t m' vr -> J m'.
  Proof using Hcenv Jsn.
    clear Hoc. intros m v bg o t m' vr HJ Nv Hg H.
    assert (eval_Etempvar_inv : forall ge e le0 mm i ty w, eval_expr ge e le0 mm (Etempvar i ty) w -> le0 ! i = Some w).
    { intros. inversion H0; subst; [ assumption | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end ]. }
    refine (AudioBodies.lw_body_frame G J AX.f_play_sound (fun le => le ! AX._soundBits = Some v /\ le ! AX._pos = Some (Vptr bg o))
              snd_set snd_st (fun _ _ _ => false) eq_refl snd_chk _ _ _ m _ t m' vr H _ HJ).
    - intros id a le m0 w E (A & B) _ _. unfold snd_set in E. apply negb_true_iff, orb_false_iff in E as (E1 & E2). apply Pos.eqb_neq in E1, E2.
      rewrite !PTree.gso by congruence. exact (conj A B).
    - intros lv rhs le m0 t0 le' m1 out E (A & B) X HJ0. unfold snd_st in E. destruct (SaveFileBody.groot_l lv) as [gr |] eqn:Eg; [ | discriminate E ].
      inv X.
      match goal with L : eval_lvalue _ _ _ _ lv _ _ _ |- _ => pose proof (SaveFileBody.groot_l_blk _ _ _ _ _ _ _ _ Eg L) as Sb; clear L end.
      assert (NN : forall ch b0 z v3 m2, (gr = AX._sSoundRequestCount \/ gr = AX._sSoundRequests) -> NativeBulk.nptr ch v3 ->
        Genv.find_symbol G gr = Some b0 -> Mem.store ch m0 b0 z v3 = Some m2 -> J m2).
      { intros ch b0 z v3 m2 Hr N Hs S. refine (Jsn _ _ _ _ _ _ HJ0 _ S). left. split; [ exists gr; split; [ | exact Hs ] | exact N ].
        destruct Hr as [-> | ->]; vm_compute; tauto. }
      assert (Er : gr = AX._sSoundRequestCount \/ gr = AX._sSoundRequests).
      { destruct (access_mode (typeof lv)) as [[] | | | ]; try discriminate E; [ left | right; apply andb_prop in E as (E & _) ]; apply Pos.eqb_eq; exact E. }
      match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inversion X; subst end.
      + match goal with C : access_mode _ = By_value _, S : Mem.storev _ _ _ _ = Some _ |- _ => rewrite C in E; cbn [Mem.storev] in S; rename S into S0 end.
        destruct chunk; try discriminate E.
        * refine (NN _ _ _ _ _ Er _ Sb S0). intros P. exact I.
        * apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. subst gr.
          destruct rhs as [ | | | | | ? ty | | | | | | | | ]; try discriminate E2. destruct ty; try discriminate E2; destruct (typeof lv) eqn:Tl; try discriminate E2; apply Pos.eqb_eq in E2; subst i.
          -- refine (NN _ _ _ _ _ Er _ Sb S0). apply eval_Etempvar_inv in H3. rewrite A in H3. injection H3 as <-.
             intros P. specialize (Nv P). cbn [typeof] in H7. clear - H7 Nv H0. cbn [access_mode] in H0.
             destruct v; destruct i0, i1, s, s0; try discriminate H0; try discriminate H7; injection H7 as <-; exact Nv.
          -- refine (Jsn _ _ _ _ _ _ HJ0 _ S0). right. split; [ exact Sb | ]. exists bg, o. split; [ | exact Hg ].
             apply eval_Etempvar_inv in H3. rewrite B in H3. injection H3 as <-. cbn [typeof] in H7. injection H7 as <-. reflexivity.
      + match goal with C : access_mode _ = By_copy |- _ => rewrite C in E; discriminate E end.
      + match goal with X : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion X; subst end.
        match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; refine (NN _ _ _ _ _ Er _ Sb S) end. intros P. destruct sz; exact I.
    - intros ? ? ? ? ? ? ? ? ? E. discriminate E.
    - intros le1 B. vm_compute in B. injection B as <-. split; reflexivity.
  Qed.

  Let Fso : is_fn G OH._spawn_object OH.f_spawn_object := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) LidReal.dm_so.
  Let Fps : is_fn G OB._play_sound AX.f_play_sound := LidReal.is_fn_of lp _ _ _ (linked12_LO_audio_external lp H12) dm_ps.
  Let Frel : is_fn G OB._spawn_object_relative OH.f_spawn_object_relative := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_rel.
  Let Fspr : is_fn G OH._obj_set_parent_relative_pos OH.f_obj_set_parent_relative_pos := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_spr.
  Let Fbrt : is_fn G OH._obj_build_relative_transform OH.f_obj_build_relative_transform := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_brt.
  Let Fbld : is_fn G OH._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_bld.
  Let Ftrl : is_fn G OH._obj_translate_local OH.f_obj_translate_local := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_trl.
  Let Frot : is_fn G MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate := LidReal.is_fn_of lp _ _ _ (linked12_LO_math lp H12) dm_rot.
  Let Forn : is_fn G OB._spawn_orange_number OB.f_spawn_orange_number := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_orn.
  Let Fcol : is_fn G OB._coin_collected OB.f_coin_collected := LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_col.

  Notation JK k := (fun m => J m /\ K k m).
  (* the first two calls of spawn_object_relative are one spawn_object *)
  Lemma wp_rel : forall (Q : post) L m mdl c b, fnd L OH._parent = Some (Vptr pool (Ptrofs.repr oc)) -> fnd L OH._model = Some (Vint mdl) ->
    fnd L OH._behavior = Some (Vptr b Ptrofs.zero) -> J m -> KC c -> Genv.find_symbol G c = Some b ->
    (forall k m1 w, 0 <= k < OW.NSLOT -> J m1 -> K k m1 -> wp G empty_env XF.REL_REST Q (up OH._obj (OW.slot_v pool k) (up OH._t'1 w L)) m1) ->
    wp G empty_env (fn_body OH.f_spawn_object_relative) Q L m.
  Proof using Hcenv Jsp Fso.
    intros Q L m mdl c b Lp Lm Lb HJ Kc Sc H le t le' m' out A X. rewrite XF.rel_body in X.
    assert (CN : forall opt a al le0 m0 t0 le1 m2 o, exec_stmt function_entry2 G empty_env le0 m0 (Scall opt a al) t0 le1 m2 o -> o = Out_normal)
      by (intros ? ? ? ? ? ? ? ? ? Y; inv Y; reflexivity).
    inv X; [ | match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => inv Y end;
      match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y; congruence | Y : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => apply CN in Y; congruence end ].
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall (Some _) _ _) _) _ _ _ _ |- _ => inv Y; [ | congruence ] end.
    match goal with Y : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Y end.
    match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ] end.
    match goal with Y : exec_stmt _ _ _ _ _ (Ssequence (Scall None _ _) _) _ _ _ _ |- _ => inv Y; [ | match goal with Z : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => apply CN in Z; congruence end ] end.
    match goal with Y1 : exec_stmt _ _ _ _ _ (Scall (Some _) _ _) _ _ _ _, W : _ ! _ = Some ?vv, Y2 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ =>
      pose proof (XF.so_join G empty_env _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl Y1 W Y2) as JN; clear Y1 Y2 end.
    destruct JN as (vs1 & vp & v0 & vm & vb & w & tt & EL & Ev1 & -> & -> & _ & _ & Go).
    subst vs1. unfold XF.SOA in EL.
    assert (EQ : [vp; v0; vm; vb] = [Vptr pool (Ptrofs.repr oc); Vint (Int.repr 0); Vint mdl; Vptr b Ptrofs.zero]).
    { refine (evL_ok G Hcenv empty_env _ L _ A _ _ _ EL (fun l => l = _) _). cbn [evPL evP typeof]. rewrite Lp, Lm, Lb. evs. reflexivity. }
    injection EQ as -> -> -> ->. pose proof (Go _ eq_refl) as Ev. clear Go EL.
    destruct (Jsp _ _ _ _ _ _ _ HJ Kc Sc Ev) as (J1 & k & -> & Kr & K1).
    match goal with Y : exec_stmt _ _ _ _ _ XF.REL_REST _ _ _ _ |- _ => refine (H k _ (OW.slot_v pool k) Kr J1 K1 _ _ _ _ _ _ Y) end.
    apply agree_up, agree_up, A.
  Qed.

  Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
    let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hgo) as Q; injection Q as ->; clear Hb;
    pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.
  Ltac glb Sb := let b := fresh "b" in let Hb := fresh "Hb" in intros b Hb; let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Sb) as Q; injection Q as ->; clear Hb; evs.

  Ltac kst k d := let mm := fresh "mm" in let S := fresh "S" in intros mm S;
    repeat match type of S with context [Int.add (Int.repr ?a) (Int.repr ?b)] => rewrite (add_repr a b) in S; cbn [Z.add Pos.add Pos.succ] in S end;
    ofs S; match type of S with Mem.store ?ch ?m0 pool ?z ?v = Some _ => replace z with (k * OW.OSZ + d) in S by num;
      match goal with A : J m0, B : K k m0 |- _ => let A1 := fresh "HJ" in let B1 := fresh "HK" in
        destruct (Jst _ k d ch v mm A B eq_refl (fun P => I) S) as (A1 & B1); clear S A B end end; evs.

  Ltac atz S z := match type of S with Mem.store _ _ _ ?y _ = _ => replace y with z in S by lia | Mem.load _ _ _ ?y = _ => replace y with z in S by lia end.

  Lemma spr_run : forall m k x y z t m' vr, 0 <= k < OW.NSLOT -> J m -> K k m ->
    eval_funcall function_entry2 G m (Internal OH.f_obj_set_parent_relative_pos) [Vptr pool (Ptrofs.repr (k * OW.OSZ)); Vint x; Vint y; Vint z] t m' vr -> J m' /\ K k m'.
  Proof using Hcenv Jst.
    intros m k x y z t m' vr Kr HJ HK H.
    assert (Kb : 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    fstart OH.f_obj_set_parent_relative_pos.
    stp. stp. split; [ reflexivity | ]. evs. intros ? _. kst k 312.
    stp. stp. split; [ reflexivity | ]. evs. intros ? _. kst k 316.
    stp. split; [ reflexivity | ]. evs. intros ? _. kst k 320.
    unfold Post; evs. split; assumption.
  Qed.
  Lemma rel_gen : forall m p px py pz mdl c b t m' vr, J m -> KC c -> Genv.find_symbol G c = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint px; Vint py; Vint pz;
      Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr -> exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ J m' /\ K k m'.
  Proof using Hcenv Hgo Hoc Jcu Jsp Jst Jlo Jal Jfr Fso Fspr Fbrt Fbld Ftrl Frot.
    intros m p px py pz mdl c b t m' vr HJ Hkc Sb H. fstart OH.f_spawn_object_relative.
    refine (wp_rel _ [(OH._behaviorParam, Vint p); (OH._relativePosX, Vint px); (OH._relativePosY, Vint py); (OH._relativePosZ, Vint pz);
      (OH._parent, Vptr pool (Ptrofs.repr oc)); (OH._model, Vint mdl); (OH._behavior, Vptr b Ptrofs.zero)] _ mdl c b eq_refl eq_refl eq_refl HJ Hkc Sb _).
    intros k m1 w Kr J1 K1. unfold XF.REL_REST. cbn [fn_body OH.f_spawn_object_relative].
    assert (Kb : 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    unfold OW.slot_v. stp. stp. repeat pcast.
    callee Fspr m2 E2. rewrite ?sext_small in E2 by lia. destruct (spr_run _ _ _ _ _ _ _ _ Kr J1 K1 E2) as (J2 & K2). clear E2.
    stp. stp. repeat pcast. callee Fbrt m3 E3.
    assert (P1 : forall mx z vx my, J mx /\ K k mx -> XF.XR (z - k * OW.OSZ) -> Mem.store Mfloat32 mx pool z vx = Some my -> J my /\ K k my).
    { intros mx z vx my (A1 & A2) Hx S. replace z with (k * OW.OSZ + (z - k * OW.OSZ)) in S by lia.
      exact (Jst mx k (z - k * OW.OSZ) Mfloat32 vx my A1 A2 (xr_okf _ Hx) (fun P => I) S). }
    assert (P2 : forall mx ch bx z vx my, J mx /\ K k mx -> NEW bx -> Mem.store ch mx bx z vx = Some my -> J my /\ K k my)
      by (intros mx ch bx z vx my (A1 & A2); exact (Jlo k mx ch bx z vx my A1 A2)).
    assert (P3 : forall mx lo hi my bx, J mx /\ K k mx -> Mem.alloc mx lo hi = (my, bx) -> (J my /\ K k my) /\ NEW bx)
      by (intros mx lo hi my bx (A1 & A2); exact (Jal k mx lo hi my bx A1 A2)).
    assert (P4 : forall mx bx lo hi my, J mx /\ K k mx -> NEW bx -> Mem.free mx bx lo hi = Some my -> J my /\ K k my)
      by (intros mx bx lo hi my (A1 & A2); exact (Jfr k mx bx lo hi my A1 A2)).
    destruct (XF.brt_k G Hcenv pool (k * OW.OSZ) Kb Frot Fbld Ftrl (fun mx => J mx /\ K k mx) NEW P1 P2 P3 P4 _ _ _ _ (conj J2 K2) E3) as (J3 & K3). clear E3 P1 P2 P3 P4 J2 K2 J1 K1.
    stp. stp. split; [ reflexivity | ]. evs. kst k 324.
    stp. stp. split; [ reflexivity | ]. evs.
    intros w1 E1. change (Some (Vint (Int.shl (Int.and p (Int.repr 255)) (Int.repr 16))) = Some w1) in E1. injection E1 as <-. evs. kst k 392.
    stp. unfold Post; evs.
    exists k. split; [ reflexivity | split; [ exact Kr | split; assumption ] ].
  Qed.

  Lemma rel_run : forall m p b t m' vr, J m -> Genv.find_symbol G OB._bhvOrangeNumber = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint (Int.repr 0); Vint (Int.repr 0); Vint (Int.repr 0);
      Vptr pool (Ptrofs.repr oc); Vint (Int.repr 219); Vptr b Ptrofs.zero] t m' vr -> exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ J m' /\ K k m'.
  Proof using All. intros m p b t m' vr HJ Sb. exact (rel_gen m p _ _ _ _ OB._bhvOrangeNumber b t m' vr HJ (KCk _ kid_o) Sb). Qed.

  Lemma orange_run : forall m p t m' vr, J m ->
    eval_funcall function_entry2 G m (Internal OB.f_spawn_orange_number) [Vint p; Vint (Int.repr 0); Vint (Int.repr 0); Vint (Int.repr 0)] t m' vr -> J m'.
  Proof using All.
    intros m p t m' vr HJ H. fstart OB.f_spawn_orange_number.
    stp. stp. destruct (Int.lt p (Int.repr 10)) eqn:Lt; cbn [negb]; [ | stp; unfold Post; evs; exact HJ ].
    stp. stp. stp. stp. stp. cur (Jcu _ HJ). stp. repeat pcast. intros b Sb. repeat pcast.
    callee Frel m1 EV. rewrite sext_small in EV by lia.
    destruct (rel_run _ _ _ _ _ _ HJ Sb EV) as (k & -> & Kr & J1 & K1). clear EV.
    assert (Kb : 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    unfold OW.slot_v. stp. stp. stp. intros ? _. stp. split; [ reflexivity | ]. evs.
    apply bop_any. intros ?. apply cst_any. intros ?. kst k 164.
    unfold Post; evs. assumption.
  Qed.

  Lemma col_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal OB.f_coin_collected) [] t m' vr ->
    exists mB, J mB /\ Mem.store Mint16signed mB pool (oc + 116) (Vint Int.zero) = Some m'.
  Proof using All.
    intros m t m' vr HJ H. fstart OB.f_coin_collected.
    stp. stp. stp. cur (Jcu _ HJ). stp. repeat pcast. intros b Sb. repeat pcast.
    callee Fso m1 EV. destruct (Jsp _ _ OB._bhvGoldenCoinSparkles _ _ _ _ HJ (KCk _ kid_g) Sb EV) as (J1 & _). clear EV.
    stp. stp. cur (Jcu _ J1). stp. split; [ reflexivity | ]. evs. intros m2 S. unfold Post; evs. exists m1. split; [ exact J1 | ].
    ofs S. atz S (oc + 116). exact S.
  Qed.

  Lemma fo_par : fo1 (prog_comp_env SL.prog) OB._Object OB._parentObj 104 = true.
  Proof using Type. vm_compute. reflexivity. Qed.
  Lemma wp_gpar : forall x y (Q : post) L m pv, fnd L y = Some (Vptr pool (Ptrofs.repr oc)) -> Mem.load Mint32 m pool (oc + 104) = Some pv ->
    Q Out_normal (up x pv L) m ->
    wp G empty_env (Sset x (Efield (Ederef (Etempvar y (tptr (Tstruct OB._Object noattr))) (Tstruct OB._Object noattr)) OB._parentObj (tptr (Tstruct OB._Object noattr)))) Q L m.
  Proof using Hcenv Hoc.
    clear Jcu Jsp Jst Jsn Jlo Jal Jfr. intros x y Q L m pv Fy Lpv HQ le t le' m' out A X. inv X. exists (up x pv L). split; [ | exact HQ ].
    replace v with pv; [ apply agree_up, A | ].
    match goal with K : eval_expr _ _ _ _ _ _ |- _ => inv K end.
    match goal with K : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inv K end;
      match goal with K : typeof _ = _ |- _ => cbn [typeof] in K; try discriminate K; injection K as <- <- end.
    match goal with C : _ ! _ = Some ?co, F : field_offset _ _ _ = OK _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ fo_par Hcenv C) in F; injection F as <- <- end.
    match goal with K : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv K end.
    match goal with K : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv K end.
    match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K2 : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv K2 end ] end.
    match goal with K : le ! y = Some _ |- _ => rewrite (A _ _ Fy) in K; injection K as <- <- end.
    match goal with K : deref_loc (typeof (Ederef _ _)) _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end;
      match goal with K : access_mode (Tstruct _ _) = _ |- _ => try discriminate K end.
    match goal with K : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in K; inv K end;
      match goal with K : access_mode _ = _ |- _ => cbn in K; try discriminate K; injection K as <- end.
    match goal with K : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in K; rename K into LL end.
    replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr oc) (Ptrofs.repr 104))) with (oc + 104) in LL.
    - rewrite Lpv in LL. injection LL as <-. reflexivity.
    - rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; [ reflexivity | change Ptrofs.max_unsigned with 4294967295; lia .. | ].
      rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Ltac par L := stp; eapply wp_gpar; [ reflexivity | exact L | ]; evs.

  Notation JR := (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ J m1).
  Lemma lsub_nil : forall L, lsub [] L. Proof. intros L x v F. discriminate F. Qed.
  Lemma loop_run : forall m pv t m' vr, go <> pool ->
    Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)) -> Mem.load Mint32 m pool (oc + 104) = Some pv ->
    (forall m1, J m1 -> Mem.load Mint32 m1 pool (oc + 104) = Some pv) ->
    (pv = Vint Int.zero \/ exists j, 0 <= j < OW.NSLOT /\ pv = OW.slot_v pool j) ->
    let hit := exists i, Mem.load Mint32 m pool (oc + 308) = Some (Vint i) /\ Int.and i (Int.repr 32768) <> Int.zero in
    (hit -> pv = Vint Int.zero -> J m) ->
    (hit -> forall j c mA, 0 <= j < OW.NSLOT -> pv = OW.slot_v pool j -> Mem.load Mint32 m pool (j * OW.OSZ + 244) = Some (Vint c) ->
       Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one)) = Some mA -> J mA) ->
    eval_funcall function_entry2 G m (Internal OB.f_bhv_red_coin_loop) [] t m' vr ->
    m' = m \/ hit /\ exists mB mC, J mB /\ Mem.store Mint16signed mB pool (oc + 116) (Vint Int.zero) = Some mC
      /\ Mem.store Mint32 mC pool (oc + 308) (Vint Int.zero) = Some m'.
  Proof using All.
    intros m pv t m' vr Ngp Lgo Lpv Jpv Dpv hit Hnull Hpar H. fstart OB.f_bhv_red_coin_loop.
    stp. stp. cur Lgo. stp. stp. intros vi Li. ofs Li. rewrite Z.add_0_r in Li.
    stp. intros w1 E1. change (Some (Vint (Int.repr 32768)) = Some w1) in E1. injection E1 as <-.
    destruct vi as [ | iv | | | | ]; try (cbn [bop classify_add]; intros w1 E1; discriminate E1). evs.
    destruct (Int.eq (Int.and iv (Int.repr 32768)) Int.zero) eqn:Eh; [ stp; unfold Post; evs; left; reflexivity | ].
    assert (Hh : hit) by (exists iv; split; [ atz Li (oc + 308); exact Li | intros E; rewrite E in Eh; discriminate Eh ]).
    refine (wp_mid _ _ _ _ JR _ _ _ _ _).
    2: { intros o L1 m1 (-> & J1). apply (wp_weak _ _ _ _ _ [] _ (lsub_nil _)).
      stp. stp. callee Fcol mC EV. apply (col_run _ _ _ _ J1) in EV. destruct EV as (mB & JB & S1).
      assert (Lc : Mem.load Mint32 mC go 0 = Some (Vptr pool (Ptrofs.repr oc)))
        by (rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (left; exact Ngp); exact (Jcu _ JB)).
      stp. stp. cur Lc. stp. split; [ reflexivity | ]. evs. intros m2 S. unfold Post; evs. right. split; [ exact Hh | ].
      exists mB, mC. split; [ exact JB | split; [ exact S1 | ] ]. ofs S. atz S (oc + 308). exact S. }
    stp. stp. cur Lgo. par Lpv.
    stp. destruct Dpv as [-> | (j & Hj & ->)].
    { evs. stp. split; [ reflexivity | exact (Hnull Hh eq_refl) ]. }
    unfold OW.slot_v. evs.
    stp. stp. stp. cur Lgo. par Lpv. stp. stp. cur Lgo. par Lpv.
    assert (Kb : 0 <= j * OW.OSZ /\ j * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    stp. stp. intros vc Lc. cbn [fst snd] in Lc. ofs Lc. atz Lc (j * OW.OSZ + 244).
    stp. split; [ reflexivity | ]. evs.
    destruct vc as [ | c | | | | ]; try (cbn [bop classify_add typeconv]; intros ? E1; discriminate E1). evs.
    intros mA SA. ofs SA. atz SA (j * OW.OSZ + 244). pose proof (Hpar Hh j c mA Hj eq_refl Lc SA) as JA.
    refine (wp_mid _ _ _ _ JR _ _ _ _ _).
    - stp. stp. cur (Jcu _ JA). par (Jpv _ JA). stp. stp. intros v11 _. stp. apply bop_any. intros w. apply cond_any.
      + stp. stp. cur (Jcu _ JA). par (Jpv _ JA). stp. stp. intros v14 _. stp.
        destruct v14 as [ | c14 | | | | ]; try (cbn [cst tschar]; intros v' Ec; discriminate Ec). evs.
        callee Forn m2 EV. rewrite ?sext_small in EV by lia. split; [ reflexivity | exact (orange_run _ _ _ _ _ JA EV) ].
      + stp. exact (conj eq_refl JA).
    - intros o L1 m1 (-> & J1). apply (wp_weak _ _ _ _ _ [] _ (lsub_nil _)).
      stp. stp. cur (Jcu _ J1). par (Jpv _ J1). stp. stp. intros v8 _. stp.
      intros ? _ ? _. apply bop_any. intros ?. intros ? _. do 3 (apply bop_any; intros ?). apply cst_any. intros ?. do 2 (apply bop_any; intros ?).
      apply bop_add_np. intros vb Nb.
      destruct vb as [ | cb | | | | bb ob ]; [ | | | | | exfalso; exact (Nb bb ob eq_refl) ]; try (cbn [cst tint]; intros v' Ec; discriminate Ec).
      evs.
      intros v' Ec. assert (v' = Vint cb) as -> by (cbn in Ec; injection Ec as <-; reflexivity). clear Ec. evs.
      intros bg Sg. evs. intros vg Eg. assert (exists og, vg = Vptr bg og) as (og & ->) by (cbn in Eg; injection Eg as <-; eexists; reflexivity).
      callee Fps m2 EV. split; [ reflexivity | ].
      exact (snd_run _ (Vint cb) _ _ _ _ _ J1 (fun P => I) (ex_intro _ _ Sg) EV).
  Qed.
End RUN.
