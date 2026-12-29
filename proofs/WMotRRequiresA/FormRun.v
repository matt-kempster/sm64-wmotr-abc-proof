(* FormRun.v -- the run of bhv_coin_formation_loop (bhvCoinFormation@5), for any predicate J on memories kept by: a spawn of a
   bhvCoinFormationSpawn with the running slot as parent, stores into that child, the store of oAction, locals, and
   set_object_respawn_info_bits. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor behavior_script object_helpers behavior_actions behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require AudioBodies.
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
Definition pos_st (lv _ : expr) : bool := match lv with
  | Ederef (Ebinop Oadd (Evar g (Tarray (Tint I32 Signed _) _ _)) (Econst_int _ (Tint I32 Signed _)) _) (Tint I32 Signed _) => Pos.eqb g BA._pos | _ => false end.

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
  Definition gset (id : ident) (a : expr) : bool := if Pos.eqb id BA._onGround then match a with Econst_int _ _ => true | _ => false end else true.
  Lemma wp_pos : forall e s (Q : post) L m gg, (forall b ty, e ! BA._pos = Some (b, ty) -> NEW b) -> e ! BA._pos <> None ->
    AudioBodies.lw_chk gset pos_st (fun _ _ _ => false) s = true -> J m -> fnd L BA._onGround = Some (Vint gg) ->
    (forall o m1 g1, J m1 -> Q o [(BA._onGround, Vint g1)] m1) -> wp G e s Q L m.
  Proof using Jlo1.
    intros e s Q L m gg HN He C HJ Lg HQ le t le' m' out A X.
    unshelve refine (let WALKED := AudioBodies.lw_walk G e J (fun le0 => exists g, le0 ! BA._onGround = Some (Vint g)) gset pos_st (fun _ _ _ => false) _ _ _ _ _ _ _ _ _ _ _ X eq_refl C (ex_intro _ gg (A _ _ Lg)) HJ in _); cycle 3.
    1: { destruct WALKED as (Jm & g1 & Eg). exists [(BA._onGround, Vint g1)]. split; [ | exact (HQ _ _ g1 Jm) ].
      intros x v F. cbn [fnd] in F. destruct (Pos.eqb_spec x BA._onGround) as [-> | N]; [ injection F as <-; exact Eg | discriminate F ]. }
    - intros id a le0 m0 w E (g0 & Eg) _ HE. unfold gset in E. destruct (Pos.eqb_spec id BA._onGround) as [-> | N].
      + destruct a; try discriminate E. inv HE; [ eexists; apply PTree.gss | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      + exists g0. rewrite PTree.gso by congruence. exact Eg.
    - intros lv rhs le0 m0 t0 le1 m1 out0 E _ Y HJ0. unfold pos_st in E. 
      destruct lv as [ | | | | | | a ty | | | | | | | ]; try discriminate E. destruct a as [ | | | | | | | | | op a1 a2 tr | | | | ]; try discriminate E.
      destruct op; try discriminate E. destruct a1 as [ | | | | g ta | | | | | | | | | ]; try discriminate E.
      destruct ta as [ | | | | | ta n0 aa | | | ]; try discriminate E. destruct ta as [ | i0 s0 a0 | | | | | | | ]; try discriminate E.
      destruct i0; try discriminate E. destruct s0; try discriminate E.
      destruct a2 as [ ic ti | | | | | | | | | | | | | ]; try discriminate E. destruct ti as [ | i1 s1 a1 | | | | | | | ]; try discriminate E.
      destruct i1; try discriminate E. destruct s1; try discriminate E. destruct ty as [ | i2 s2 a2 | | | | | | | ]; try discriminate E.
      destruct i2; try discriminate E. destruct s2; try discriminate E. apply Pos.eqb_eq in E. subst g.
      inv Y. cbn [typeof] in *.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      match goal with L : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv L; [ | match goal with L2 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L2 end ] end.
      match goal with L : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv L end.
      match goal with L : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv L; [ | congruence ] end.
      match goal with L : e ! _ = Some _ |- _ => pose proof (HN _ _ L) as Nb end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D; try match goal with Q : access_mode _ = _ |- _ => discriminate Q end end.
      match goal with S : sem_binary_operation _ _ _ _ _ _ _ = Some (Vptr ?l _) |- _ => cbn [typeof] in S;
        match type of S with sem_binary_operation _ _ (Vptr ?l0 _) _ ?ix _ _ = _ =>
          assert (El : l = l0) by (destruct ix; try (cbn in S; discriminate S); cbn in S; congruence); subst l; clear S end end.
      match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => inversion X; subst end.
      all: try match goal with C0 : access_mode _ = By_copy |- _ => discriminate C0 end.
      match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => exact (Jlo1 _ _ _ _ _ _ HJ0 Nb S) end.
    - intros ? ? ? ? ? ? ? ? ? E. discriminate E.
  Qed.

  Ltac cur H := let bc := fresh "bc" in let Hb := fresh "Hb" in let v := fresh "v" in let Lv := fresh "Lv" in intros bc Hb v Lv;
    let Q := fresh "Q" in pose proof (eq_trans (eq_sym Hb) Hgo) as Q; injection Q as ->; clear Hb;
    pose proof (eq_trans (eq_sym Lv) H) as Q; injection Q as ->; clear Lv; evs.
  Ltac s16 := lazymatch goal with |- forall _ : val, cst _ _ _ _ _ => intros ? | _ => idtac end;
    match goal with |- cst _ ?x _ _ _ => destruct x; try (let w := fresh "w" in let Ec := fresh "Ec" in intros w Ec; cbn in Ec; discriminate Ec) end; evs.

  Ltac ug := unfold vK at 1; rewrite PTree.gso, PTree.gempty by discriminate; evs.
  Ltac lda := intros ? _; evs.
  Ltac sj H := let mm := fresh "mm" in let S := fresh "S" in intros mm S; ofs S;
    match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (oc + 332) in S by num end;
    stp; cbn [outcome_switch]; split; [ reflexivity | exact (Jac _ _ _ H S) ].
  (* oAction++, then the break *)
  Ltac inc H := stp; stp; cur (Jcu _ H); stp; stp; cur (Jcu _ H); stp; stp; lda; stp; split; [ reflexivity | ]; evs;
    match goal with |- context [bop _ _ Oadd _ _ ?x _ _] => destruct x end;
    try (let r := fresh "r" in let Er := fresh "Er" in intros r Er; cbn in Er; discriminate Er); evs; sj H.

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
    assert (PJ : forall o L m2, J m2 -> True -> Post o L m2).
    { intros o L m2 J2 Ho. unfold Post, retQ. cbn [fn_return BA.f_spawn_coin_in_formation].
      destruct o as [ | | | [ [ro rt] | ] ]; try exact I; [ | apply cst_any; intros _ | ]; intros mf F; change (blocks_of_env G (PTree.set BA._pos (bp, tarray tint 3) empty_env)) with [(bp, 0, 12)] in F; cbn [Mem.free_list] in F;
        (destruct (Mem.free m2 bp 0 12) as [m3 |] eqn:Fr; [ injection F as <-; exact (Jfr1 _ _ _ _ _ J2 N1 Fr) | discriminate F ]). }
    clearbody Post. unfold BA.f_spawn_coin_in_formation. cbn [fn_body fn_params].
    Ltac prt := apply wp_seq; eapply wp_pos; [ eassumption | eassumption | vm_compute; reflexivity | eassumption | reflexivity | intros o mx ? Jx; cbv beta ].
    evs. stp. stp. stp. stp.
    do 3 (prt; destruct o as [ | | | oo ]; [ | | | apply PJ; [ exact Jx | destruct oo as [ [] | ]; tauto ] ]; [ apply PJ; [ exact Jx | tauto ] | apply PJ; [ exact Jx | tauto ] | clear dependent m1; rename mx into m1; rename Jx into J1 ]).
    stp. intros ?. apply cond_any; [ | stp; apply PJ; [ exact J1 | tauto ] ].
    stp. stp. stp. stp. lda. stp. stp. lda. stp. stp. lda. stp. stp. ug. cur (Jcu _ J1).
    stp. ug. s16. s16. s16. s16. repeat pcast. intros b Sb. repeat pcast. callee Frel m2 EV.
    destruct (rel_cf _ _ _ _ _ _ _ _ _ _ J1 Sb EV) as (k & -> & Kr & J2 & K2). clear EV.
    assert (Kb : 0 <= k * OW.OSZ /\ k * OW.OSZ + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    unfold OW.slot_v. stp. stp. split; [ reflexivity | ]. evs. intros m3 S.
    ofs S. match type of S with Mem.store _ _ _ ?z _ = _ => replace z with (k * OW.OSZ + 248) in S by num end.
    apply PJ; [ exact (proj1 (Jst _ k 248 Mint32 (Vint _) _ J2 K2 eq_refl (fun P => I) S)) | tauto ].
  Qed.

  Theorem form5_run : forall m t m' vr, J m -> eval_funcall function_entry2 G m (Internal BA.f_bhv_coin_formation_loop) [] t m' vr -> J m'.
  Proof using All.
    intros m t m' vr HJ H. fstart BA.f_bhv_coin_formation_loop.
    refine (wp_mid _ _ _ _ (fun (o : outcome) (_ : lenv) (m1 : mem) => o = Out_normal /\ J m1) _ _ _ _ _).
    2: { intros o L1 m1 (-> & J1). apply (wp_weak _ _ _ _ _ [] _ (CR.lsub_nil _)).
      stp. stp. cur (Jcu _ J1). stp. stp. cur (Jcu _ J1). stp. stp. lda. stp. apply bop_any; intros ?. s16. intros w Ew; cbn in Ew; injection Ew as <-. callee Frs m2 EV. unfold Post; evs. exact (Jrs _ _ _ _ _ J1 EV). }
    stp. stp. cur (Jcu _ HJ). stp. stp. intros v5 _. apply wp_switch; [ exact Hcenv | ]; evs. intros n _.
    unfold select_switch. cbn [select_switch_case select_switch_default].
    destruct (zeq 0 n); [ | destruct (zeq 1 n); [ | destruct (zeq 2 n) ] ]; cbn [seq_of_labeled_statement].
    - stp. stp. stp. stp. cur (Jcu _ HJ). stp. stp. lda. stp. apply bop_any; intros ?. apply cond_any; [ | stp; stp; cbn [outcome_switch]; split; [ reflexivity | exact HJ ] ].
      stp. stp. stp.
      match goal with |- wp _ _ _ _ ?L _ => refine (wp_loop _ _ (fun _ m0 => J m0) _ _ _ L _ HJ _) end.
      intros L m1 J1. apply (wp_weak _ _ _ _ _ [] _ (CR.lsub_nil _)).
      stp. stp. intros ci. apply bop_any; intros ?. apply cond_any; stp; [ | inc J1 ].
      stp. stp. cur (Jcu _ J1). stp. stp. lda. stp. intros ?. apply bop_any; intros ?. apply bop_any; intros ?. intros ? _.
      apply cond_any; stp; [ | stp; intros ?; apply bop_any; intros ?; exact J1 ].
      stp. cur (Jcu _ J1). stp. stp. lda. stp. intros ?. apply cst_any; intros ?. apply cst_any; intros ?. callee Fscf m2 EV. pose proof (scf_run _ _ _ _ _ _ J1 EV) as J2.
      stp. intros ?. apply bop_any; intros ?. exact J2.
    - stp. stp. stp. stp. cur (Jcu _ HJ). stp. stp. lda. stp. apply bop_any; intros ?. apply cond_any; [ inc HJ | stp; stp; cbn [outcome_switch]; split; [ reflexivity | exact HJ ] ].
    - stp. stp. stp. stp. cur (Jcu _ HJ). stp. split; [ reflexivity | ]. evs. sj HJ.
    - stp. cbn [outcome_switch]. split; [ reflexivity | exact HJ ].
  Qed.
End RUN.
