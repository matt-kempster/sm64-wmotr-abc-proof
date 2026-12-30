(* BuddyTalk.v -- Pobjc (ClearKeep) across a talk's four changes to Mario's own block: talk_pc, from m to m2.                *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Memory Maps Globalenvs Errors.
From SM64.Generated Require level_update mario object_list_processor interaction.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 AGates MWFReal HeightInvariant WMotRWorld NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import Generic.ClosedMem.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import PermTab.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import BuddyPhi.
From SM64.Proofs.WMotRRequiresA Require BhvStep ClearKeep ObjWorld PlatformKeep LidHold AudioInv SpawnPc StHole ObjExit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Local Transparent Archi.ptr64.

Section TALK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Variables (pool : block) (m m2 : mem).
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis LO : forall ch b z, b <> bm -> Mem.load ch m2 b z = Mem.load ch m b z.
Hypothesis NB : Mem.nextblock m2 = Mem.nextblock m.
Hypothesis KPm : KP m m2.
Hypothesis CL : forall g, closed_by g m -> g pool <> None -> exists g', (forall b, g b <> None -> g' b <> None) /\ closed_by g' m2.
Hypothesis R7 : forall b ofs b' o', SafeB b -> Mem.loadv Mptr m2 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
Hypothesis Spool : SafeB pool.
Hypothesis Ow2 : ObjWorld.obj_w G bm m2.
(* what Mario's block became: nothing changed, or the talk *)
Definition talked : Prop :=
  (forall ch z, (forall i, z <= i < z + size_chunk ch -> ~ tkc i) -> Mem.load ch m2 bm z = Mem.load ch m bm z)
  /\ (Mem.load Mint32 m bm 12 = Some (Vint (Int.repr LidHold.A_WAIT)) \/ Mem.load Mint32 m bm 12 = Some (Vint RD))
  /\ Mem.load Mint32 m2 bm 12 = Some (Vint RD)
  /\ (exists s, Mem.load Mint16unsigned m2 bm 24 = Some (Vint s)) /\ (exists t, Mem.load Mint16unsigned m2 bm 26 = Some (Vint t))
  /\ (Mem.load Mint32 m2 bm 128 = Mem.load Mint32 m bm 128 \/ exists o, Mem.load Mint32 m2 bm 128 = Some (Vptr pool o)).
Hypothesis CS : (forall ch z, Mem.load ch m2 bm z = Mem.load ch m bm z) \/ talked.

(* the closed maps: one that knows the pool is enough, phiw's own is joined on *)
Lemma cl_all : ffw G bm m -> forall g, closed_by g m -> exists g', (forall b, g b <> None -> g' b <> None) /\ closed_by g' m2.
Proof.
  intros (_ & (d & F) & _) g Hg. pose proof (ff_HC _ _ _ _ F) as H0. pose proof (ff_HS _ _ _ _ F _ _ Hp) as Np.
  destruct (CL _ (StHole.closed_union _ _ _ Hg H0)) as (g' & I & C).
  - destruct (fw_gp d pool) as [(b1 & d1) |] eqn:E; [ | destruct (Np eq_refl) ]. intros X. pose proof (StHole.junion_r _ _ (proj1 Hg) (proj1 H0) _ _ _ E). congruence.
  - exists g'. split; [ | exact C ]. intros b Hb. apply I. destruct (g b) as [(b1 & d1) |] eqn:E; [ | destruct (Hb eq_refl) ].
    intros X. pose proof (StHole.junion_l g (fw_gp d) _ _ _ E). congruence.
Qed.
Lemma ld_off : forall ch z, (forall i, z <= i < z + size_chunk ch -> ~ tkc i) -> Mem.load ch m2 bm z = Mem.load ch m bm z.
Proof. destruct CS as [S | (S & _)]; [ intros ch z _; exact (S ch z) | exact S ]. Qed.
Ltac offs := unfold tkc; unfold Mptr in *; cbv [Archi.ptr64] in *; cbn [size_chunk] in *; intros; lia.

Lemma tk_phi : phiw lp bm m -> phiw lp bm m2.
Proof.
  intros P. pose proof P as (_ & _ & _ & Hf & _ & _ & Lv). pose proof (cl_all Hf) as Cl.
  destruct CS as [S | (S & A0 & A2 & S2 & T2 & _)]; [ | exact (talk_phiw lp bm Hbm m m2 LO S KPm Cl A0 A2 S2 T2 P) ].
  pose proof Hf as (_ & (d & F) & _). pose proof (ff_Lo _ _ _ _ F) as Lo. unfold FFW_OBJ in Lo.
  assert (LA : forall ch b z, Mem.load ch m2 b z = Mem.load ch m b z) by (intros ch b z; destruct (eq_block b bm) as [-> | N]; [ apply S | exact (LO ch b z N) ]).
  assert (Nb : bm <> fw_bo d) by (intros E; exact (ff_D1 _ _ _ _ F (eq_sym E))).
  refine (k_all_lvl_wq lp bm [] ltac:(intros ? []) m m2 (fw_bo d) _ (fun _ => True) Lo ltac:(rewrite NB; apply Ple_refl) (fun b o k p V H => proj1 (proj2 KPm b o k p V) H)
    (fun ch b z _ _ _ => LA ch b z) (fun ch z _ => S ch z) Hbm ltac:(intros (? & [] & _)) Nb ltac:(intros b (? & [] & _)) (fun gp H _ _ => Cl gp H) _ (fun _ _ _ _ => I) (fun _ _ => I)
    P (phiw_surf_apart lp bm [] m P) _).
  - intros bt ot k _ _ _ (f & Hf1 & Lf) _ _. exists f. split; [ exact Hf1 | rewrite LA; exact Lf ].
  - exact (t_lw lp bm Hbm m m2 LO Lv).
Qed.

Lemma tk_mwf : MWF m -> MWF m2.
Proof.
  intros M. destruct M as ((Vbm & Vbc & Vgms & Vsafe & Vgt & Vtb & Vkt & Hnb) & R1 & R2 & R3 & R4 & R5 & R6 & _ & R8 & R9 & R10 & R11 & R12 & R13 & R14 & (R15 & Raud)).
  assert (V : forall b, Mem.valid_block m b -> Mem.valid_block m2 b) by (intros b; unfold Mem.valid_block; rewrite NB; exact (fun H => H)).
  assert (Ns : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id level_update._gMarioStates = false -> b <> bm).
  { intros id b S E ->. rewrite (Genv.genv_vars_inj _ _ _ S Hbm), Pos.eqb_refl in E. discriminate E. }
  assert (Nc : bc <> bm) by exact (Ns _ _ Hbc eq_refl).
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ exact R7 | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ] ] ] ] ] ] ] ].
  - split; [ exact (V _ Vbm) | split; [ exact (V _ Vbc) | split; [ intros; apply V; eauto | split; [ intros; apply V; eauto | split; [ intros; apply V; eauto | split; [ intros; apply V; eauto | split; [ intros; apply V; eauto | rewrite NB; exact Hnb ] ] ] ] ] ] ].
  - intros v L. rewrite ld_off in L by offs. exact (R1 v L).
  - intros b o L. rewrite ld_off in L by offs. exact (R2 b o L).
  - intros v L. rewrite (LO _ _ _ Nc) in L. exact (R3 v L).
  - intros v L. destruct CS as [S | (_ & _ & A2 & _)]; [ rewrite S in L; exact (R4 v L) | rewrite A2 in L; injection L as <-; right; eexists; reflexivity ].
  - intros gb b o S L. cbn [Mem.loadv] in L. rewrite (LO _ _ _ (Ns _ _ S eq_refl)) in L. exact (R5 gb b o S L).
  - intros fld delta b' o' Hm Hf L.
    assert (K : Mem.loadv Mptr m2 (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta))) = Mem.loadv Mptr m (Vptr bm (Ptrofs.add Ptrofs.zero (Ptrofs.repr delta))) \/ b' = pool).
    { destruct (Z.eq_dec delta 128) as [-> | N].
      - cbn [Mem.loadv] in L |- *. change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 128))) with 128 in L |- *. change Mptr with Mint32 in L |- *.
        destruct CS as [S | (_ & _ & _ & _ & _ & [U | (o & U)])]; [ left; apply S | left; exact U | right; rewrite U in L; injection L as <- _; reflexivity ].
      - left. destruct (chase_root_offsets bm bc Nc _ _ Hm Hf) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; try (destruct (N eq_refl));
          cbn [Mem.loadv]; match goal with |- context [Ptrofs.unsigned ?e] => let v := eval vm_compute in (Ptrofs.unsigned e) in change (Ptrofs.unsigned e) with v end; apply ld_off; offs. }
    destruct K as [K | ->]; [ rewrite K in L; exact (R6 _ _ _ _ Hm Hf L) | exact Spool ].
  - intros gb v S L. rewrite (LO _ _ _ (Ns _ _ S eq_refl)) in L. exact (R8 gb v S L).
  - intros tb z v S L. rewrite (LO _ _ _ (Ns _ _ S eq_refl)) in L. exact (R9 tb z v S L).
  - intros gid kb z v Hg S L. rewrite (LO _ kb) in L; [ exact (R10 gid kb z v Hg S L) | ]. apply (Ns gid _ S). destruct (Pos.eqb_spec gid level_update._gMarioStates) as [-> | ]; [ vm_compute in Hg; discriminate Hg | reflexivity ].
  - intros ab b o S L. rewrite ld_off in L by offs. exact (R11 ab b o S L).
  - intros ab z b' o' S L. rewrite (LO _ _ _ (Ns _ _ S eq_refl)) in L. exact (R12 ab z b' o' S L).
  - intros ab bt ot mb mo S L1 L2. rewrite (LO _ _ _ (Ns _ _ S eq_refl)) in L1. rewrite ld_off in L2 by offs. exact (R13 ab bt ot mb mo S L1 L2).
  - intros ab S. destruct (R14 ab S) as (A & B & C & D). exact (conj A (conj B (conj C (V _ D)))).
  - split; [ exact R15 | ]. refine (maud_w_syms _ m m2 _ Raud). intros ch g b z I S. apply LO. apply (Ns g _ S).
    destruct (Pos.eqb_spec g level_update._gMarioStates) as [-> | ]; [ vm_compute in I; repeat (destruct I as [I | I]; [ discriminate I | ]); destruct I | reflexivity ].
Qed.

Lemma tk_ad : MWF m -> a_down_real bm m = false -> a_down_real bm m2 = false.
Proof.
  intros M. unfold a_down_real. rewrite ld_off by offs.
  destruct (Mem.load Mptr m bm 156) as [[ | i | l | f | s | xb xo ] |] eqn:L; try exact (fun H => H).
  destruct (proj1 (proj2 (proj2 M)) _ _ L) as (-> & _). rewrite LO; [ exact (fun H => H) | ].
  intros E. subst bc. pose proof (Genv.genv_vars_inj _ _ _ Hbm Hbc) as X. vm_compute in X. discriminate X.
Qed.

Theorem talk_pc : An m -> An m2.
Proof.
  intros ((V & Nt & M) & P & A & _ & _ & _). pose proof (tk_phi P) as P2.
  split; [ split; [ unfold Mem.valid_block; rewrite NB; exact V | split; [ | exact (tk_mwf M) ] ] | ].
  - intros v L. destruct CS as [S | (_ & _ & A2 & _)].
    + rewrite S in L. exact (Nt v L).
    + rewrite A2 in L. injection L as <-. vm_compute. reflexivity.
  - split; [ exact P2 | split; [ exact (tk_ad M A) | split; [ exact I | split; [ exact (phiw_surf_apart lp bm _ m2 P2) | exact Ow2 ] ] ] ].
Admitted.
End TALK.
