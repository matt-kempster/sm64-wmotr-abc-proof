(* BoxMdl.v -- cur_obj_set_model writes gfx.sharedChild (cell 20) of the running slot alone.                                        *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_helpers surface_load.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf BoxUpd.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OH := object_helpers.
Section R.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env surface_load.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Definition Pmd (d : Z) : Prop := 20 <= d < 24.
Lemma fo_sc : fo1 (prog_comp_env surface_load.prog) OH._GraphNodeObject OH._sharedChild 20 = true /\ fo1 (prog_comp_env surface_load.prog) OH._ObjectNode OH._gfx 0 = true
  /\ fo1 (prog_comp_env surface_load.prog) OH._Object OH._header 0 = true.
Proof. vm_compute. auto. Qed.
Ltac sx := match goal with
  | X : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inversion X; clear X; subst
  | X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inversion X; clear X; subst
  | X : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inversion X; clear X; subst
  | X : Out_normal <> Out_normal |- _ => destruct (X eq_refl) end.
Ltac lx := match goal with
  | X : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inversion X; clear X; subst; cbn [typeof] in *
  | X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion X; clear X; subst
  | X : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inversion X; clear X; subst
  | X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion X; clear X; subst
  | X : deref_loc _ _ _ _ _ _ |- _ => inversion X; clear X; subst; try discriminate
  | X : Tstruct _ _ = Tunion _ _ |- _ => discriminate X
  | X : Tstruct _ _ = Tstruct _ _ |- _ => injection X as <- <- end.
Lemma ev_co : forall le m t v2, Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) ->
  eval_expr ge empty_env le m (Evar OH._gCurrentObject (Tpointer t noattr)) v2 -> v2 = Vptr Ob (Ptrofs.repr oo).
Proof using Sco.
  intros le m t v2 Lc X. inversion X; subst.
  match goal with Y : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Y; subst end.
  - match goal with Y : _ = Some (_, Tpointer t noattr) |- _ => unfold empty_env in Y; rewrite PTree.gempty in Y; discriminate Y end.
  - match goal with Y : Genv.find_symbol _ _ = Some _ |- _ => rewrite Sco in Y; injection Y as <- end.
    match goal with Y : deref_loc _ _ _ _ _ _ |- _ => inversion Y; subst end;
      match goal with Y : access_mode _ = _ |- _ => cbn in Y; first [ discriminate Y | injection Y as <- ] end.
    match goal with Y : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Y; change Mptr with Mint32 in Y; rewrite Ptrofs.unsigned_zero, Lc in Y; injection Y as <-; reflexivity end.
Qed.
Lemma st_run : forall m t v m2, assign_loc ge (Tpointer t noattr) m Ob (Ptrofs.add (Ptrofs.add (Ptrofs.add (Ptrofs.repr oo) (Ptrofs.repr 0)) (Ptrofs.repr 0)) (Ptrofs.repr 20)) Full v m2 -> fr (Rg Ob oo Pmd) m m2.
Proof using Hoo.
  intros m t v m2 X. inversion X; clear X; subst; match goal with Y : access_mode _ = _ |- _ => cbn in Y; first [ discriminate Y | injection Y as <- ] end.
  match goal with Y : Mem.storev _ _ _ _ = Some _ |- _ => rename Y into S end. unfold Mem.storev in S. change Mptr with Mint32 in S.
  assert (E : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add (Ptrofs.add (Ptrofs.repr oo) (Ptrofs.repr 0)) (Ptrofs.repr 0)) (Ptrofs.repr 20)) = oo + 20).
  { change (Ptrofs.repr 0) with Ptrofs.zero. rewrite !Ptrofs.add_zero. unfold Ptrofs.add.
    assert (M : Ptrofs.max_unsigned = 4294967295) by reflexivity.
    rewrite (Ptrofs.unsigned_repr oo), (Ptrofs.unsigned_repr 20) by lia. apply Ptrofs.unsigned_repr. lia. }
  rewrite E in S. refine (fr_store _ _ _ _ _ _ _ S _). cbn [size_chunk]. unfold Rg, Pmd. intros. split; [ reflexivity | lia ].
Qed.
Theorem mdl_run : forall m v t m' vr, Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) ->
  eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_set_model) [v] t m' vr -> fr (Rg Ob oo Pmd) m m'.
Proof using All.
  intros m v t m' vr Lc H. inversion H; clear H; subst.
  match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inversion X; clear X; subst end.
  match goal with X : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars OH.f_cur_obj_set_model] in X; inversion X; clear X; subst end.
  match goal with X : Mem.free_list _ _ = Some _ |- _ => cbn in X; injection X as <- end.
  cbn [fn_body OH.f_cur_obj_set_model] in *.
  repeat sx.
  repeat lx.
  all: repeat match goal with Y : access_mode _ = _ |- _ => cbn in Y; first [ discriminate Y | injection Y as <- | clear Y ] end.
  all: destruct fo_sc as (F1 & F2 & F3).
  all: repeat match goal with
    | C : _ ! OH._GraphNodeObject = Some _, X : field_offset _ OH._sharedChild _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F1 Hcenv C) in X; injection X as <- <-
    | C : _ ! OH._ObjectNode = Some _, X : field_offset _ OH._gfx _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F2 Hcenv C) in X; injection X as <-
    | C : _ ! OH._Object = Some _, X : field_offset _ OH._header _ = _ |- _ => rewrite (fo1_lift _ _ _ _ _ _ F3 Hcenv C) in X; injection X as <- end.
  all: match goal with X : eval_expr _ _ _ _ (Evar OH._gCurrentObject _) _ |- _ => apply (ev_co _ _ _ _ Lc) in X end.
  all: subst.
  all: match goal with X : eval_expr _ _ _ _ (Etempvar OH._t'1 _) (Vptr _ _) |- _ => inversion X; subst; [ | match goal with Y : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion Y end ] end.
  all: match goal with Y : (PTree.set _ _ _) ! OH._t'1 = Some _ |- _ => do 2 (rewrite PTree.gso in Y by (intros E; vm_compute in E; discriminate E)); rewrite PTree.gss in Y; injection Y as <- <- end.
  all: first [ match goal with Y : Full = Bits _ _ _ _ |- _ => discriminate Y end | match goal with X : assign_loc _ _ _ _ _ _ _ _ |- _ => exact (st_run _ _ _ _ X) end ].
Qed.
Theorem mdl_int : forall m v t m' vr, eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_set_model) [v] t m' vr -> forall b o, v <> Vptr b o.
Proof using Type.
  intros m v t m' vr H b o ->. inversion H; clear H; subst.
  match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inversion X; clear X; subst end.
  match goal with X : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params OH.f_cur_obj_set_model bind_parameter_temps] in X; injection X as <- end.
  cbn [fn_body OH.f_cur_obj_set_model] in *. repeat sx. repeat lx.
  all: match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inversion X; clear X; subst; [ | match goal with Y : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion Y end ] end.
  all: match goal with X : eval_expr _ _ _ _ (Etempvar OH._modelID _) _ |- _ => inversion X; clear X; subst; [ | match goal with Y : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion Y end ] end.
  all: match goal with Y : _ ! OH._modelID = Some _ |- _ => do 2 (rewrite PTree.gso in Y by (intros E; vm_compute in E; discriminate E)); rewrite PTree.gss in Y; injection Y as <- end.
  all: match goal with Y : sem_binary_operation _ _ ?v1 _ _ _ _ = Some _ |- _ => destruct v1; cbn in Y; discriminate Y end.
Qed.
End R.
