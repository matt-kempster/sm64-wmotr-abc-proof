(* LidPerm.v -- the lid's two natives keep every permission of an old block: CouPerm's table with their call graph added.          *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight Clightdefs ClightBigstep Memory Maps Globalenvs Linking.
From SM64.Generated Require obj_behaviors save_file object_helpers.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked Generic.PermWalk Generic.PermTab.
From SM64.Proofs.WMotRRequiresA Require ObjPhase FpuFloor FpuValue BuddyCalls CouPerm BhvStep.
Import ListNotations.
Module CP := CouPerm.
Definition TB : list (Clight.program * list ident) :=
  (obj_behaviors.prog, [obj_behaviors._bhv_cannon_closed_init; obj_behaviors._bhv_cannon_closed_loop; obj_behaviors._cannon_door_act_opening])
  :: (save_file.prog, [save_file._save_file_is_cannon_unlocked]) :: CP.TB.
Definition IDS : list ident := object_helpers._sqrtf :: flat_map snd TB.
Definition t_ok (p : Clight.program * list ident) : bool :=
  let d := prog_defmap (fst p) in
  forallb (fun id => match d ! id with Some (Gfun (Internal f)) => s_chk IDS (var_names (fn_vars f)) (fn_body f) | _ => false end) (snd p).
Lemma tb_ok : forallb t_ok TB = true.
Proof. vm_compute. reflexivity. Qed.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Definition OK (fd : fundef) : Prop :=
  (exists p id f, In p TB /\ In id (snd p) /\ (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ fd = Internal f)
  \/ fd = External (EF_external "sqrtf" FpuValue.sqrtf_sig) (tfloat :: nil) tfloat cc_default.
Lemma tb_lo : Forall (fun p => linkorder (fst p) lp) TB.
Proof.
  apply Forall_cons; [ exact (linked12_LO_obj_behaviors lp H12) | ].
  apply Forall_cons; [ exact (linked12_LO_save lp H12) | exact (CP.tb_lo lp H12) ].
Qed.
Lemma ent_ok : forall p id, In p TB -> In id (snd p) -> exists f, (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ s_chk IDS (var_names (fn_vars f)) (fn_body f) = true.
Proof.
  intros p id Ip Ii. pose proof (proj1 (forallb_forall _ _) tb_ok p Ip) as Q. unfold t_ok in Q. cbv zeta in Q.
  pose proof (proj1 (forallb_forall _ _) Q id Ii) as R. cbv beta in R.
  destruct ((prog_defmap (fst p)) ! id) as [ [ [ f | ] | ] | ]; try discriminate R. exists f. exact (conj eq_refl R).
Qed.
Lemma ok_sym : forall id b fd, inl_id id IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> OK fd.
Proof.
  intros id b fd I S F. apply inl_id_In in I. unfold IDS in I. destruct I as [<- | I].
  - right. exact (BuddyCalls.sqrtf_res lp b fd H12 S F).
  - left. apply in_flat_map in I as (p & Ip & Ii). destruct (ent_ok p id Ip Ii) as (f & D & _). exists p, id, f.
    split; [ exact Ip | split; [ exact Ii | split; [ exact D | ] ] ].
    exact (ObjPhase.fun_of lp _ _ _ (proj1 (Forall_forall _ _) tb_lo p Ip) D b fd S F).
Qed.
Theorem call_pb : forall id b fd m vs t m' v, inl_id id IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd vs t m' v -> BhvStep.pback m m'.
Proof.
  intros id b fd m vs t m' v I S F H. assert (K : KP m m').
  { refine (proj2 (run_kp G IDS OK _ _ ok_sym) _ _ _ _ _ _ H (ok_sym id b fd I S F)).
    - intros f [(p & i & f' & Ip & Ii & D & E) | E]; [ | discriminate E ]. injection E as ->. destruct (ent_ok p i Ip Ii) as (f & D' & C). rewrite D in D'. injection D' as <-. exact C.
    - intros ef ta tr cc [(p & i & f' & _ & _ & _ & E) | E]; [ discriminate E | ]. injection E as -> _ _ _. intros vs0 m1 t0 v0 m2 X. rewrite (Hsq _ _ _ _ _ _ _ X). apply KP_refl. }
  intros b0 o k p V. symmetry. exact (proj2 K b0 o k p V).
Qed.
End S.
Lemma init_id : inl_id obj_behaviors._bhv_cannon_closed_init IDS = true. Proof. vm_compute. reflexivity. Qed.
Lemma loop_id : inl_id obj_behaviors._bhv_cannon_closed_loop IDS = true. Proof. vm_compute. reflexivity. Qed.
