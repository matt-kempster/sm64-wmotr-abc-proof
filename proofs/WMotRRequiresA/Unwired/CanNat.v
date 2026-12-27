(* ======================================================================= *)
(* CanNat.v -- the cannon base's one native (bhvCannon), for ScriptHold.      *)
(*   can_cell   an entry of sOpenedCannonActions (TabDef.TABS) is one of its  *)
(*              seven actions, and each is a body of OtherTab.otab            *)
(*   can_run    bhv_cannon_base_loop: one action, then at most two stores to  *)
(*              the running slot (raw words 28 and 43)                        *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Errors.
From SM64.Generated Require behavior_actions object_helpers behavior_data.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjAlloc.
From SM64.Proofs.WMotRRequiresA Require RenderAnim TabDef Tabs LinkWalk ObjAct.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView BuddyCalls.
From SM64.Proofs.WMotRRequiresA.Unwired Require FlgNat SpawnHold OtherTab.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module BA := behavior_actions.
Module OH := object_helpers.
Definition CLOOP : ident := BA._bhv_cannon_base_loop.
Definition CACT : ident := BA._sOpenedCannonActions.

Lemma acts_tab : forallb (fun f => match LinkWalk.a_find f (SpawnHold.tof OtherTab.otab) with Some [] => true | _ => false end) FlgNat.can_acts = true.
Proof. vm_compute. reflexivity. Qed.

Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => first [ ldk | intros ? _ ]
  | |- forall (_ : ptrofs) (_ : bitfield), _ => let bf := fresh "bf" in intros ? bf; destruct bf; unfold drf; evs
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- cond _ _ _ _ _ => apply cond_any
  | |- vK _ _ _ _ => unfold vK at 1
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- _ /\ _ => split; [ reflexivity | ]
  | |- dK ?v _ => is_var v; destruct v; try exact I
  | |- fK _ _ ?v _ => is_var v; destruct v; try exact I end.

Section CAN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Lemma can_cell : forall m bt z v, TabDef.TABS G m -> Genv.find_symbol G CACT = Some bt -> Mem.load Mint32 m bt z = Some v ->
  exists f b, LinkWalk.a_find f (SpawnHold.tof OtherTab.otab) = Some [] /\ Genv.find_symbol G f = Some b /\ v = Vptr b Ptrofs.zero.
Proof.
  intros m bt z v T Sb L.
  destruct (Tabs.tini_in BA._sOpenedCannonActions (gvar_init BA.v_sOpenedCannonActions) (or_intror (or_intror (or_introl eq_refl)))) as (Ht & Et).
  destruct (Tabs.tabs_load4 G m _ bt Mint32 z v T Ht Sb ltac:(rewrite Et; reflexivity) eq_refl L) as (n & d & _ & Hn & C).
  rewrite Et in Hn. apply nth_error_In in Hn. cbn [gvar_init BA.v_sOpenedCannonActions In] in Hn.
  assert (K : forall f, In f FlgNat.can_acts -> LinkWalk.a_find f (SpawnHold.tof OtherTab.otab) = Some []).
  { intros f I. pose proof (proj1 (forallb_forall _ _) acts_tab f I) as Q. cbv beta in Q. destruct (LinkWalk.a_find f (SpawnHold.tof OtherTab.otab)) as [[ | ? ?] | ]; [ reflexivity | discriminate Q | discriminate Q ]. }
  repeat (destruct Hn as [<- | Hn];
    [ cbn [Tabs.cell_val] in C; destruct C as (w & L1 & W); rewrite L in L1; injection L1 as <-;
      destruct W as (b & Sb1 & ->); eexists; exists b; split; [ apply K | split; [ exact Sb1 | reflexivity ] ]; unfold FlgNat.can_acts; cbn [In]; repeat (first [ left; reflexivity | right ]) | ]).
  destruct Hn.
Qed.
Lemma dm_loop : (prog_defmap BA.prog) ! CLOOP = Some (Gfun (Internal BA.f_bhv_cannon_base_loop)).
Proof. vm_compute. reflexivity. Qed.
(* what ONE action of the table gives (Pm), then his own two stores *)
Theorem can_run : forall gB pool z m t m' vr (Pm : mem -> Prop), Genv.find_symbol G BA._gCurrentObject = Some gB -> 0 <= z -> z + 608 <= 4294967295 -> gB <> pool ->
  TabDef.TABS G m ->
  (forall f b fd t1 m1 v1, LinkWalk.a_find f (SpawnHold.tof OtherTab.otab) = Some [] -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
     eval_funcall function_entry2 G m fd [] t1 m1 v1 -> Pm m1) ->
  (forall m1, Pm m1 -> Mem.load Mint32 m1 gB 0 = Some (Vptr pool (Ptrofs.repr z))) ->
  eval_funcall function_entry2 G m (Internal BA.f_bhv_cannon_base_loop) [] t m' vr ->
  exists m1, Pm m1 /\ fr (fun b q => b = pool /\ (248 <= q - z < 252 \/ 308 <= q - z < 312)) m1 m'.
Proof.
  intros gB pool z m t m' vr Pm Sg Z0 Z1 Ngp Tb HP Hc H.
  fstart BA.f_bhv_cannon_base_loop.
  stp. stp. intros bt Sbt. evs. intros va Ea. cbn in Ea. injection Ea as <-. evs. intros w m1 C.
  assert (P1 : Pm m1).
  { destruct C as (bf & fd & t1 & Sf & Ff & Ev). destruct (FlgNat.caf_inv lp H12 bt bf fd m t1 m1 w Sf Ff Ev) as (b3 & z3 & f3 & t3 & v3 & Ld & F3 & Ev3).
    destruct (can_cell m bt z3 _ Tb Sbt Ld) as (f & b & A & S & E). injection E as <-. exact (HP f b3 f3 t3 m1 v3 A S F3 Ev3). }
  pose proof (Hc m1 P1) as Lg.
  evs. repeat first [ stp | gl; evs | ldk; evs | un1; evs | lazymatch goal with |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro; evs | |- cst _ _ _ _ _ => apply cst_any; intro; evs
    | |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ => let m2 := fresh "m2" in let S := fresh "S" in intros m2 S; ofs S; carry S; evs end ].
  all: unfold Post; evs; exists m1; split; [ exact P1 | ].
  - refine (fr_trans _ _ _ _ (fr_store _ _ _ _ _ _ _ S _) (fr_store _ _ _ _ _ _ _ S0 _)); cbn [size_chunk]; intros q Hq; split; try reflexivity; lia.
  - refine (fr_store _ _ _ _ _ _ _ S _); cbn [size_chunk]; intros q Hq; split; try reflexivity; lia.
Qed.
End CAN.
