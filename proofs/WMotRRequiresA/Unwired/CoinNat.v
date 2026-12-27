(* ======================================================================= *)
(* CoinNat.v -- the two natives of a coin formation (ring 11), with          *)
(* SpawnWalk's invariant: they spawn, and keep the tracked slots and the     *)
(* running slot's script cells and behavior (Wc).                            *)
(*   ctab         the bodies of LinkWalk's table that keep Wc (computed)     *)
(*   coin_init_w  bhv_coin_formation_init                                    *)
(*   coin_loop_w  bhv_coin_formation_loop: the walk, then one respawn store, *)
(*                to a level global or BELOW the surface node pool           *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util surface_load wmotr_level_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjMake RenderAnim ObjAlloc UnloadLoop ObjLoop SpawnNv.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk LinkBox.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SpawnWalk SpawnHold.
Import ListNotations.
Local Open Scope Z_scope.
Module RA := RenderAnim.
Module OLP := object_list_processor.

(* oCurBhvCommand .. the stack, oBehavior *)
Definition Wc : list (Z * Z) := [(460, 532)].
Lemma Wc_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) Wc = true.
Proof. reflexivity. Qed.
(* the bodies of the table that keep Wc, and call only such bodies *)
Fixpoint shr (n : nat) (T : list (ident * nat * list ak)) : list (ident * nat * list ak) :=
  match n with O => T | S n' => shr n' (filter (w_ent_ok Wc (tof T)) T) end.
Definition ctab : list (ident * nat * list ak) := Eval vm_compute in shr 4 ltab.
Lemma ctab_ok : forallb (w_ent_ok Wc (tof ctab)) ctab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ctab_init : a_find BO._bhv_coin_formation_init (tof ctab) = Some [].
Proof. vm_compute. reflexivity. Qed.
Notation cfself := [BO._t'1; BO._t'2; BO._t'4; BO._t'6; BO._t'7; BO._t'9; BO._t'10; BO._t'12; BO._t'14; BO._t'15; BO._t'17; BO._t'19].
Lemma chk_cfw : w_chk Wc bset CEB (tof ctab) lrft cfself [] ([], []) [] [] [] false CFW = true.
Proof. vm_compute. reflexivity. Qed.

Section COIN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation INV := (WInv lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation REL := (WRel lp pool k0 nb0 Q Wc).

  Theorem coin_init_w : forall b fd, Genv.find_symbol G BO._bhv_coin_formation_init = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [] t m' vr -> INV m -> INV m' /\ REL m m'.
  Proof.
    intros b fd Hs Hff m t m' vr Hev HI.
    destruct (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ Wc Wc_ok ctab ctab_ok _ [] ctab_init b fd Hs Hff m [] t m' vr Hev (Forall2_nil _) HI)
      as (A & B & _). exact (conj A B).
  Qed.

  Lemma tw_undef : forall ts, Tw lp pool gB k0 nb0 Q Wc cfself [] ([], []) [] [] (create_undef_temps ts).
  Proof.
    intros ts. assert (U : forall x v, (create_undef_temps ts) ! x = Some v -> v = Vundef) by (intros x v Hg; exact (MtxfBody.create_undef_temps_get _ _ _ Hg)).
    constructor.
    - intros x v Hg. split; intros _ b0 o0 E; rewrite (U x v Hg) in E; discriminate E.
    - intros x v _ E. discriminate E.
    - intros x v _ E. discriminate E.
    - intros x v _ E. discriminate E.
    - intros x v n _ E. discriminate E.
  Qed.
  Lemma cei0 : EI XA4 G nb0 pool gB [] empty_env.
  Proof. split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]. Qed.

  (* where the respawn store lands: PB, no are the surface node pool *)
  Definition rtg (PB : block) (no : ptrofs) (b : block) (ch : memory_chunk) (o : Z) : Prop :=
    Genv.find_symbol G area._gPlayerSpawnInfos = Some b \/ Genv.find_symbol G wmotr_level_data._wmotr_seg7_macro_objs = Some b
    \/ b = PB /\ Ptrofs.unsigned no - OW.SI_SPAN <= o /\ o + size_chunk ch <= Ptrofs.unsigned no.
  Theorem coin_loop_w : forall PB no bnp m t m' vr, INV m ->
    Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) ->
    eval_funcall function_entry2 G m (Internal BO.f_bhv_coin_formation_loop) [] t m' vr ->
    exists m1, INV m1 /\ REL m m1 /\ (m' = m1 \/ exists ch b o i, Mem.store ch m1 b o (Vint i) = Some m' /\ rtg PB no b ch o).
  Proof.
    intros PB no bnp m t m' vr HI Snp Lnp Hev. apply ObjAlloc.fcall_inv0 in Hev as (le & le' & out & Hb0 & Hx & _); [ | reflexivity ].
    cbn [bind_parameter_temps fn_params BO.f_bhv_coin_formation_loop] in Hb0. injection Hb0 as <-.
    pose proof (tw_undef (fn_temps BO.f_bhv_coin_formation_loop)) as T0.
    pose proof (w_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q Wc L9 L4 HQ Wc_ok (tof ctab) lrft
      (tof_good lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 Wc Wc_ok ctab ctab_ok) empty_env) as W.
    rewrite cf_eq in Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)].
    2:{ destruct (W _ _ _ _ _ _ _ X1 CEB cfself [] ([], []) [] [] [] false (ceb_ext lp H12) chk_cfw T0 cei0 HI) as (I1 & R1 & _).
        exists m'. split; [ exact I1 | split; [ exact R1 | left; reflexivity ] ]. }
    destruct (W _ _ _ _ _ _ _ X1 CEB cfself [] ([], []) [] [] [] false (ceb_ext lp H12) chk_cfw T0 cei0 HI) as (I1 & R1 & T1).
    exists m1. split; [ exact I1 | split; [ exact R1 | ] ]. pose proof (j_l _ _ _ _ _ _ _ _ _ _ _ _ I1) as J1.
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | apply RA.set_inv in X3 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X3 as (v1 & E1 & -> & -> & _).
    assert (Ev1 : v1 = Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))
      by (eapply (gco_load XA4 G nb0 pool gB _ HgB); [ exact cei0 | reflexivity | | exact (i_co _ _ _ _ _ _ _ _ _ J1) | exact E1 ]; reflexivity).
    subst v1. apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)]; [ | apply RA.set_inv in X5 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X5 as (v2 & _ & -> & -> & _).
    apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Hne)]; [ | apply RA.set_inv in X7 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X7 as (v3 & _ & -> & -> & _).
    assert (HL : SpawnNv.LV [] (Mem.nextblock m1) empty_env).
    { split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ] ]. }
    destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL eq_refl X8) as (b1 & fd1 & va1 & vr1 & S1 & F1 & A1 & Q1 & _).
    assert (Efd : fd1 = Internal OLP.f_set_object_respawn_info_bits)
      by (refine (is_fn lp H12 16 _ _ _ _ _ S1 F1); vm_compute; reflexivity).
    rewrite Efd in Q1. inversion A1 as [| a1 al1 ty1 tyl1 w1 w1' vl1 P1 C1 A2]; subst. inversion A2 as [| a2 al2' ty2 tyl2 w2 w2' vl2 P2 C2 A3]; subst. inv A3.
    apply RA.ev_temp in P1. rewrite PTree.gso in P1 by RA.neq. rewrite PTree.gso in P1 by RA.neq. rewrite PTree.gss in P1. injection P1 as <-.
    pose proof (CensusV2.sem_cast_vptr_ptr _ _ _ _ _ _ _ C1) as ->.
    apply RA.ev_binop in P2 as (u1 & u2 & _ & U2 & U3). apply RA.ev_const in U2. subst u2.
    assert (Eb : exists bits, w2' = Vint bits).
    { destruct u1; cbn in U3; try discriminate U3. injection U3 as <-. cbn in C2. injection C2 as <-. eexists. reflexivity. }
    destruct Eb as (bits & ->).
    destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m1 k0 bits _ _ _ Hk0 Q1) as [-> | (tt & b & o & ch & ii & Lt & Hch & Li & St)].
    { left. reflexivity. }
    right. exists ch, b, (Ptrofs.unsigned o), ii. split; [ exact St | ].
    destruct (i_rs _ _ _ _ _ _ _ _ _ J1) as (t0 & Lt0 & B1 & B2). rewrite Lt in Lt0. injection Lt0 as <-.
    destruct Hch as [(E & ->) | (E & _)].
    - destruct (B1 E) as (b2 & o2 & Li2 & D). rewrite Li in Li2. injection Li2 as <- <-.
      destruct D as [(D & _) | (no1 & (bn & Sn & Ln) & D)]; [ left; exact D | right; right ].
      rewrite Snp in Sn. injection Sn as <-.
      rewrite (x_ld lp pool Hp k0 nb0 Hnb0 _ m m1 _ _ _ (w_nb _ _ _ _ _ _ _ _ _ _ _ _ HI) (proj1 R1) Snp eq_refl eq_refl), Lnp in Ln. injection Ln as <- <-.
      split; [ reflexivity | cbn [size_chunk]; unfold OW.SI_SPAN in *; lia ].
    - destruct (B2 E) as (b2 & o2 & Li2 & D & _). rewrite Li in Li2. injection Li2 as <- <-. right. left. exact D.
  Qed.
End COIN.
