(* SafeSet.v -- the blocks a pointer in the game's objects may point to, as  *)
(* a definition: every global outside nonsafe_all (the protected ones), and  *)
(* the heap blocks `heap` of the start memory (the main pool, the animation  *)
(* buffer).  MWF_real's R7 is then a statement about memory only.            *)
From compcert Require Import Coqlib AST Values Globalenvs Ctypes Clight.
From SM64.Proofs Require Import RealFrameLinked CensusV2 MWFReal SpawnInit BootMWF.
From SM64.Generated Require mario_actions_moving.

Definition safe_set (lp : Clight.program) (heap : block -> Prop) : block -> Prop :=
  SafeB_wit lp heap (fun id => mem_id id nonsafe_all = false).
(* heap blocks are not blocks of globals *)
Definition heap_ok (lp : Clight.program) (heap : block -> Prop) : Prop :=
  forall b, heap b -> Ple (Genv.genv_next (lp_ge lp)) b.

Lemma safe_set_ok : forall lp heap, heap_ok lp heap -> SafeB_syms_ok lp (safe_set lp heap).
Proof.
  intros lp heap Hfresh. split; [ | split; [ | split ] ].
  - intros id b Hs [Hobj | (id' & Hid' & Hs')].
    + exfalso. apply (Plt_strict b).
      eapply Plt_Ple_trans; [ eapply Genv.genv_symb_range; exact Hs | apply Hfresh; exact Hobj ].
    + assert (E : id = id') by (eapply Genv.genv_vars_inj; [ exact Hs | exact Hs' ]).
      subst id'. destruct Hid' as [Hk | ->]; [ exact (nonsafe_all_ns _ Hk) | vm_compute; reflexivity ].
  - intros b Hs. right. exists mario_actions_moving._sFloorAlignMatrix.
    split; [ right; reflexivity | exact Hs ].
  - intros id b Hg Hs. right. exists id.
    split; [ left; exact (gobj_not_nonsafe_all id Hg) | exact Hs ].
  - intros id b Hg Hs. right. exists id.
    split; [ left; exact (bhv_not_nonsafe_all id Hg) | exact Hs ].
Qed.
