(* FormRun.v -- the run of bhv_coin_formation_loop (bhvCoinFormation@5), for any predicate J on memories kept by: a spawn of a
   bhvCoinFormationSpawn with the running slot as parent, stores into that child, the store of oAction, locals, and
   set_object_respawn_info_bits. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor behavior_script object_helpers behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require AudioBodies SaveFileBody.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjLoop ObjDroplet NativeSpawn NativeBulk NativeRun NativeXf CoinRun UnloadRows.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfVerts SurfRead LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Module CR := CoinRun.

Lemma dm_scf : (prog_defmap BA.prog) ! BA._spawn_coin_in_formation = Some (Gfun (Internal BA.f_spawn_coin_in_formation)). Proof. vm_compute. reflexivity. Qed.

(* spawn_coin_in_formation: the position (into the local pos), then the spawn *)
Definition POS : statement := match fn_body BA.f_spawn_coin_in_formation with
  | Ssequence a (Ssequence b (Ssequence c (Ssequence d (Ssequence f _)))) => Ssequence a (Ssequence b (Ssequence c (Ssequence d f))) | _ => Sskip end.
Definition SPAWN : statement := match fn_body BA.f_spawn_coin_in_formation with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ s)))) => s | _ => Sskip end.
Definition pos_st (lv _ : expr) : bool := match SaveFileBody.groot_l lv, access_mode (typeof lv) with
  | Some g, By_value Mint32 => Pos.eqb g BA._pos | _, _ => false end.
Lemma pos_chk : AudioBodies.lw_chk (fun _ _ => true) pos_st (fun _ _ _ => false) POS = true.
Proof. vm_compute. reflexivity. Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
  Variables (go pool : block) (oc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hoc : 0 <= oc /\ oc + 608 <= 4294967295.
  Variables (J : mem -> Prop) (K : Z -> mem -> Prop) (NEW : block -> Prop).
  Hypothesis Jcu : forall m, J m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Hypothesis Jsp : forall m mdl c b t m' vr, J m -> c = OW.COINFS -> Genv.find_symbol G c = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr ->
    J m' /\ exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ K k m'.
  Hypothesis Jst : forall m k d ch v m1, J m -> K k m -> CR.okf d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
    Mem.store ch m pool (k * OW.OSZ + d) v = Some m1 -> J m1 /\ K k m1.
  Hypothesis Jac : forall m i m1, J m -> Mem.store Mint32 m pool (oc + 332) (Vint i) = Some m1 -> J m1.
  Hypothesis Jrs : forall m i t m' vr, J m ->
    eval_funcall function_entry2 G m (Internal OLP.f_set_object_respawn_info_bits) [Vptr pool (Ptrofs.repr oc); Vint i] t m' vr -> J m'.
  Hypothesis Jlo : forall k m ch b z v m1, J m -> K k m -> NEW b -> Mem.store ch m b z v = Some m1 -> J m1 /\ K k m1.
  Hypothesis Jal : forall k m lo hi m1 b, J m -> K k m -> Mem.alloc m lo hi = (m1, b) -> (J m1 /\ K k m1) /\ NEW b.
  Hypothesis Jfr : forall k m b lo hi m1, J m -> K k m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1 /\ K k m1.
  Hypothesis Jlo1 : forall m ch b z v m1, J m -> NEW b -> Mem.store ch m b z v = Some m1 -> J m1.
  Hypothesis Jal1 : forall m lo hi m1 b, J m -> Mem.alloc m lo hi = (m1, b) -> J m1 /\ NEW b.
  Hypothesis Jfr1 : forall m b lo hi m1, J m -> NEW b -> Mem.free m b lo hi = Some m1 -> J m1.

  Let Frel : is_fn G BA._spawn_object_relative OH.f_spawn_object_relative := LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) CR.dm_rel.
  Let Fscf : is_fn G BA._spawn_coin_in_formation BA.f_spawn_coin_in_formation := LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_scf.
  Let Frs : is_fn G BA._set_object_respawn_info_bits OLP.f_set_object_respawn_info_bits := ObjLoop.fun_olp lp H12 _ _ UnloadRows.dm_resp.

  Lemma rel_cf : forall m p px py pz mdl b t m' vr, J m -> Genv.find_symbol G OW.COINFS = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object_relative) [Vint p; Vint px; Vint py; Vint pz;
      Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr -> exists k, vr = OW.slot_v pool k /\ 0 <= k < OW.NSLOT /\ J m' /\ K k m'.
  Proof using All.
    intros m p px py pz mdl b t m' vr HJ Sb.
    exact (CR.rel_gen lp H12 go pool oc Hgo Hoc (fun c => c = OW.COINFS) J K NEW Jcu Jsp Jst Jlo Jal Jfr m p px py pz mdl OW.COINFS b t m' vr HJ eq_refl Sb).
  Qed.

  (* a statement of the position part keeps J *)
  Lemma wp_pos : forall e s (Q : post) L m, (forall b ty, e ! BA._pos = Some (b, ty) -> NEW b) -> e ! BA._pos <> None ->
    AudioBodies.lw_chk (fun _ _ => true) pos_st (fun _ _ _ => false) s = true -> J m ->
    (forall o m1, J m1 -> Q o [] m1) -> wp G e s Q L m.
  Proof using Jlo1.
    intros e s Q L m HN He C HJ HQ le t le' m' out A X. exists []. split; [ intros x v F; discriminate F | ]. apply HQ.
    refine (proj1 (AudioBodies.lw_walk G e J (fun _ => True) (fun _ _ => true) pos_st (fun _ _ _ => false) _ _ _ _ _ _ _ _ _ _ _ X eq_refl C I HJ)).
    - intros; exact I.
    - intros lv rhs le0 m0 t0 le1 m1 out0 E _ Y HJ0. unfold pos_st in E. destruct (SaveFileBody.groot_l lv) as [g |] eqn:Eg; [ | discriminate E ].
      inv Y. match goal with L : eval_lvalue _ _ _ _ lv _ _ _ |- _ => rename L into Lv end.
      assert (Nb : NEW loc).
      { TODO_groot }
      match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inversion X; subst end.
      + match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact (Jlo1 _ _ _ _ _ _ HJ0 Nb S) end.
      + match goal with C0 : access_mode _ = By_copy |- _ => rewrite C0 in E; discriminate E end.
      + match goal with X0 : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion X0; subst end.
        match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact (Jlo1 _ _ _ _ _ _ HJ0 Nb S) end.
    - intros ? ? ? ? ? ? ? ? ? E. discriminate E.
  Qed.

  Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
    let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hgo) as Q; injection Q as ->; clear Hb;
    pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.
  Ltac s16 := let v := fresh "v" in let Ec := fresh "Ec" in
    lazymatch goal with |- cst _ ?v0 tint tshort _ => destruct v0; try (cbn [cst tshort]; intros v Ec; discriminate Ec); evs end.

  Lemma scf_run : forall m v1 v2 t m' vr, J m -> eval_funcall function_entry2 G m (Internal BA.f_spawn_coin_in_formation) [v1; v2] t m' vr -> J m'.
  Proof using All.
    intros m v1 v2 t m' vr HJ H.
    refine (fn_wpv G BA.f_spawn_coin_in_formation [v1; v2] m t m' vr (fun _ m2 => J m2) H _). clear H.
    intros e m1 AL. cbn [fn_vars BA.f_spawn_coin_in_formation] in AL. inv AL.
    match goal with A : Mem.alloc _ _ _ = (?m2, ?b), AL : alloc_variables _ _ _ _ _ _ |- _ => inv AL; destruct (Jal1 _ _ _ _ _ HJ A) as (J1 & N1); clear A HJ;
      rename b into bp end.
    set (Post := retQ _ _).
    assert (HN : forall b ty, (PTree.set BA._pos (bp, tarray tint 3) empty_env) ! BA._pos = Some (b, ty) -> NEW b)
      by (intros b ty E; rewrite PTree.gss in E; injection E as <- _; exact N1).
    assert (He : (PTree.set BA._pos (bp, tarray tint 3) empty_env) ! BA._pos <> None) by (rewrite PTree.gss; discriminate).
    assert (PJ : forall o L m2, J m2 -> (o = Out_normal \/ o = Out_break \/ o = Out_continue \/ o = Out_return None) -> Post o L m2).
    { intros o L m2 J2 Ho. unfold Post, retQ. cbn [fn_return BA.f_spawn_coin_in_formation].
      destruct Ho as [-> | [-> | [-> | ->]]]; try exact I; intros mf F; unfold blocks_of_env in F; cbn in F;
        (destruct (Mem.free m2 bp 0 12) as [m3 |] eqn:Fr; [ injection F as <-; exact (Jfr1 _ _ _ _ _ J2 N1 Fr) | discriminate F ]). }
    unfold BA.f_spawn_coin_in_formation. cbn [fn_body fn_params].
    TODO
  Qed.

  Theorem form5_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal BA.f_bhv_coin_formation_loop) [] t m' vr -> J m'.
  Proof using All.
    intros m t m' vr HJ H. fstart BA.f_bhv_coin_formation_loop.
    refine (wp_mid _ _ _ _ (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ J m1) _ _ _ _ _).
    2: { intros o L1 m1 (-> & J1). apply (wp_weak _ _ _ _ _ [] _ (CR.lsub_nil _)). TODO }
    TODO
  Qed.
End RUN.
