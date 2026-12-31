(* ======================================================================= *)
(* SurfSame.v -- a step that leaves the surface pools and the loader's       *)
(* globals alone keeps the surface half of H, in a time stop too: it asks    *)
(* obj_w at the entry, not SurfObj.lst.  Stores BELOW the node pool in the   *)
(* same block are allowed (a coin formation's respawn bits may go there), so *)
(* SurfObj.apart, which keeps off the whole block, is too strong for it.     *)
(*   LK       the step, transitive (lk_t)                                    *)
(*   lk_lst   the lists stay well formed, same counts                        *)
(*   lk_sd    OtherKeep.SDk: ds, off_box and SM                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require surface_load.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase.
From SM64.Proofs.WMotRRequiresA Require Import FloorList SurfLists SurfLeaves SurfAdd SurfXf SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require LidHold OtherKeep HoldSame SurfMore LidSurf SurfWhich SurfPut SurfRel.
Import ListNotations.
Local Open Scope Z_scope.
Module SL := surface_load.

Section LK.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (P : block) (no so : ptrofs) (bnp bsp bna bsa bdp : block).
Hypothesis LY : OW.pool_lay no so.
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.

Definition LK (m m' : mem) : Prop := Ple (Mem.nextblock m) (Mem.nextblock m')
  /\ (forall g b ch z, In g ldr -> Genv.find_symbol G g = Some b -> Mem.load ch m' b z = Mem.load ch m b z)
  /\ (forall ch z, Ptrofs.unsigned no <= z -> Mem.load ch m' P z = Mem.load ch m P z).
Lemma lk_r : forall m, LK m m.
Proof. intros m. split; [ apply Ple_refl | auto ]. Qed.
Lemma lk_t : forall a b c, LK a b -> LK b c -> LK a c.
Proof.
  intros a b c (A1 & A2 & A3) (B1 & B2 & B3). split; [ exact (Ple_trans _ _ _ A1 B1) | split ].
  - intros g bg ch z I S. rewrite (B2 g bg ch z I S). exact (A2 g bg ch z I S).
  - intros ch z H. rewrite (B3 ch z H). exact (A3 ch z H).
Qed.
Ltac inl := apply ObjPhase.existsb_in; vm_compute; reflexivity.

Theorem lk_lst : forall lo m m' n a, LK m m' -> lst G P no so bnp bsp bna bsa bdp lo m n a -> lst G P no so bnp bsp bna bsa bdp lo m' n a.
Proof.
  intros lo m m' n a (N & Kg & KP) [L1 L2 L3 L4 L5 L6 L7 L8]. pose proof (lay0 no so LY) as Y0.
  assert (KH : forall id bp z, phead G id bp -> Mem.load Mint32 m' bp z = Mem.load Mint32 m bp z) by (intros id bp z (I & S); exact (Kg id bp _ z (ldr_part id I) S)).
  assert (Up : forall hd ns ss, nl P no m hd ns ss -> nl P no m' hd ns ss).
  { intros hd ns ss K. apply (nl_ext P no m m' hd ns ss K). intros y I. destruct (proj1 (in_np_iff no Y0 y) (nl_np P no m hd ns ss K y I)) as (k & Hk & ->). split; apply KP; lia. }
  constructor.
  - rewrite (Kg SL._sSurfaceNodePool _ _ _ ltac:(inl) Snp). exact L1.
  - rewrite (Kg SL._sSurfacePool _ _ _ ltac:(inl) Ssp). exact L2.
  - rewrite (Kg SL._gSurfaceNodesAllocated _ _ _ ltac:(inl) Sna). exact L3.
  - rewrite (Kg SL._gSurfacesAllocated _ _ _ ltac:(inl) Ssa). exact L4.
  - intros id bp z hd Ph L. rewrite (KH id bp z Ph) in L. destruct (L5 id bp z hd Ph L) as (ns & ss & K & A). exists ns, ss. exact (conj (Up _ _ _ K) A).
  - assert (Ph : phead G SL._gDynamicSurfacePartition bdp) by (split; [ inl | exact Sdp ]).
    intros z hd ns ss L K. rewrite (KH _ bdp z Ph) in L. destruct (L5 _ bdp z hd Ph L) as (ns1 & ss1 & K1 & _).
    destruct (nl_det _ _ _ _ _ _ (Up _ _ _ K1) _ _ K) as (-> & ->). exact (L6 z hd ns1 ss1 L K1).
  - exact (Plt_Ple_trans _ _ _ L7 N).
  - intros id bp Ph. exact (Plt_Ple_trans _ _ _ (L8 id bp Ph) N).
Qed.

(* no node on two dynamic lists: kept by any step off the pools *)
Lemma lk_nl0 : forall so1 a b, OW.pool_lay no so1 -> LK a b -> forall hd ns ss, nl P no b hd ns ss -> nl P no a hd ns ss.
Proof.
  intros so1 a b LY1 (_ & _ & KP) hd ns ss K. apply (nl_ext P no b a hd ns ss K). intros y Iy.
  destruct (proj1 (in_np_iff no (lay0 no so1 LY1) y) (nl_np P no b hd ns ss K y Iy)) as (k & Hk & ->). split; symmetry; apply KP; lia.
Qed.
Lemma lk_sep : forall so1 a b, OW.pool_lay no so1 -> Mem.load Mint32 a bnp 0 = Some (Vptr P no) -> LK a b -> SurfRel.SEP G a -> SurfRel.SEP G b.
Proof.
  intros so1 a b LY1 La K S. pose proof (lk_nl0 so1 a b LY1 K) as Kn. destruct K as (_ & Kg & _).
  assert (Kh : forall id bp z hd, phead G id bp -> Mem.load Mint32 b bp z = Some hd -> Mem.load Mint32 a bp z = Some hd)
    by (intros id bp z hd (I & Sb) L; rewrite <- (Kg id bp Mint32 z (ldr_part id I) Sb); exact L).
  intros b1 b2 P1 no1 S1 S2 L1. rewrite Snp in S1. injection S1 as <-. rewrite (Kg SL._sSurfaceNodePool bnp _ _ ltac:(inl) Snp), La in L1. injection L1 as <- <-.
  intros id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp L N Hp' E L' N' I I'.
  exact (S bnp b2 P no Snp S2 La id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp (Kh _ _ _ _ Hp L) (Kn _ _ _ N) Hp' E (Kh _ _ _ _ Hp' L') (Kn _ _ _ N') I I').
Qed.

Variables (bm pool : block) (k0 : Z) (m0 : mem).
Hypothesis O : OW.obj_w G bm m0.
Hypothesis Lnp : Mem.load Mint32 m0 bnp 0 = Some (Vptr P no).
Lemma lk_sf : forall m, LK m0 m -> HoldSame.SF lp m0 m.
Proof.
  intros m (N & Kg & KP). apply (HoldSame.sf_mk lp bm m0 m O).
  - intros id b z I S. apply (Kg id b); [ | exact S ]. destruct I as [<- | [<- | [<- | []]]]; inl.
  - intros P1 no1 (b1 & S1 & L1). change (Genv.find_symbol G SL._sSurfaceNodePool = Some b1) in S1. rewrite Snp in S1. injection S1 as <-. rewrite Lnp in L1. injection L1 as <- <-. exact KP.
  - intros id b z hd I S L. left. rewrite <- L. symmetry. exact (Kg id b _ z (ldr_part id I) S).
Qed.
(* no list and no surface changes: SurfRel's two facts *)
Lemma lay_o : exists so1, OW.pool_lay no so1.
Proof.
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P1 & no1 & so1 & _ & _ & (b1 & S1 & L1) & LY1 & _).
  change (Genv.find_symbol G SL._sSurfaceNodePool = Some b1) in S1. rewrite Snp in S1. injection S1 as <-. rewrite Lnp in L1. injection L1 as <- <-. exists so1. exact LY1.
Qed.
Lemma lk_nl : forall m, LK m0 m -> forall hd ns ss, nl P no m hd ns ss -> nl P no m0 hd ns ss.
Proof. intros m K. destruct lay_o as (so1 & LY1). exact (lk_nl0 so1 m0 m LY1 K). Qed.
Lemma lk_rel : forall m, LK m0 m -> SurfRel.SEP G m0 -> SurfRel.SEP G m /\ SurfRel.WR G m0 m.
Proof.
  intros m K S. split; [ destruct lay_o as (so1 & LY1); exact (lk_sep so1 m0 m LY1 Lnp K S) | ]. pose proof (lk_nl m K) as Kn. destruct K as (_ & Kg & KP).
  assert (Kh : forall id bp z hd, phead G id bp -> Mem.load Mint32 m bp z = Some hd -> Mem.load Mint32 m0 bp z = Some hd)
    by (intros id bp z hd (I & Sb) L; rewrite <- (Kg id bp Mint32 z (ldr_part id I) Sb); exact L).
  assert (Kp : Mem.load Mint32 m bnp 0 = Some (Vptr P no)) by (rewrite (Kg SL._sSurfaceNodePool bnp _ _ ltac:(inl) Snp); exact Lnp).
  intros b1 b3 b2 P1 no1 so1 LY1 S1 S3 S2 L1 L3. rewrite Snp in S1. injection S1 as <-. rewrite Lnp in L1. injection L1 as <- <-.
    split; [ exact Kp | split; [ rewrite (Kg SL._sSurfacePool b3 _ _ ltac:(inl) S3); exact L3 | ] ].
    intros id bp z s Hp (hd & ns & ss & L & N & I). left. split; [ exists hd, ns, ss; exact (conj (Kh _ _ _ _ Hp L) (conj (Kn _ _ _ N) I)) | ].
    intros i Hi _ ch d D0 D1. pose proof (lay no so1 LY1) as Hl. pose proof (size_chunk_pos ch) as Hc. cbn [Mem.loadv]. apply KP. rewrite Ptrofs.add_unsigned.
    rewrite !(Ptrofs.unsigned_repr) by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia). lia.
Qed.
Theorem lk_sd : forall m, LK m0 m -> OtherKeep.SDk lp pool k0 m0 m.
Proof.
  intros m K. pose proof (lk_sf m K) as F. pose proof (lk_rel m K) as Rl. destruct K as (_ & Kg & _).
  split; [ exact (HoldSame.sf_dsall lp m0 m F) | split; [ intros k _ _; exact (HoldSame.sf_off lp pool m0 m k F) | constructor ] ].
  - intros Q _ H s x Os E. destruct (HoldSame.sf_sobj lp m0 m s F Os) as (O0 & So). rewrite So in E. exact (H s x O0 E).
  - exact (HoldSame.sf_stat lp m0 m F).
  - intros H b1 b2 n a S1 S2 R1 R2 L1 L2. rewrite (Kg SL._gSurfaceNodesAllocated _ _ _ ltac:(inl) S1) in L1. rewrite (Kg SL._gSurfacesAllocated _ _ _ ltac:(inl) S2) in L2. exact (H b1 b2 n a S1 S2 R1 R2 L1 L2).
  - exact Rl.
  - intros _. exact (HoldSame.sf_c lp m0 m F).
Qed.
End LK.
