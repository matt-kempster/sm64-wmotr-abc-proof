(* ======================================================================= *)
(* PoolOff (GOAL 2, 2026-12-25): the two surface-pool pointer cells are off *)
(* every region of ffw, so the extra hypothesis of PoolData.pool_data_keep2 *)
(* follows from keepR wherever the regions are ff_rl_of bm d.  When         *)
(* pool_data goes into FfWorld.world_data, this lemma goes into FfWorld.    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load level_update object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange FfWorld Unwired.PoolData.
Import ListNotations.
Local Open Scope Z_scope.
Lemma pool_ids_regs : forallb (fun id => forallb (fun x => negb (Pos.eqb id x))
  (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids)) pool_ids = true.
Proof. vm_compute. reflexivity. Qed.
(* the pools' pointer cells are off every region of ffw *)
Lemma pool_ids_off : forall (G : genv) bm m d id b, Genv.find_symbol G level_update._gMarioStates = Some bm ->
  ffw_facts G bm m d -> In id pool_ids -> Genv.find_symbol G id = Some b -> ~ rblk (ff_rl_of bm d) b.
Proof.
  intros G bm m d id b Sbm F Hin Hs R.
  pose proof (proj1 (forallb_forall _ _) pool_ids_regs id Hin) as X. cbv beta in X.
  assert (N : forall x, In x (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) ->
            Genv.find_symbol G x <> Some b).
  { intros x Ix Sx. pose proof (proj1 (forallb_forall _ _) X x Ix) as Y.
    rewrite (Genv.genv_vars_inj _ _ _ Sx Hs), Pos.eqb_refl in Y. discriminate Y. }
  destruct (ffw_rl_cases G bm m d b F R) as [-> | [-> | [-> | (x & Ix & Sx)]]].
  - exact (N _ (or_introl eq_refl) Sbm).
  - exact (N _ (or_intror (or_introl eq_refl)) (ff_Spool _ _ _ _ F)).
  - pose proof (ff_Dbt _ _ _ _ F) as D. pose proof (Genv.genv_symb_range _ _ Hs) as L. unfold Plt, Ple in *. lia.
  - exact (N x (or_intror (or_intror Ix)) Sx).
Qed.
