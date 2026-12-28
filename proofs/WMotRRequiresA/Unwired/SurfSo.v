(* ======================================================================= *)
(* SurfSo.v -- HoldSame.SF and SurfSame.LK from the surface clause alone.    *)
(* HoldSame.sf_mkr asks obj_w, which is false in the middle of Mario's first *)
(* turn; of obj_w it reads only ObjWorld.surf_obj_ok, less the angles: SO.   *)
(*   so_ow   obj_w gives SO                                                 *)
(*   so_lk   a step that leaves the pools and the loader's globals alone     *)
(*           keeps SO                                                       *)
(*   so_sf   and is an SF step                                              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor area level_update mario camera save_file surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep PollKeep FfWorld UnloadSi.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUnl LidUpd LidView LidSurf SurfMore SavePin.
From SM64.Proofs.WMotRRequiresA Require SurfLists SurfLeaves SurfAdd.
From SM64.Proofs.WMotRRequiresA Require FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Module HF := HoldFrame.
Module LU := LidUpd.
Notation u := Ptrofs.unsigned.
Local Opaque CM.load.
Set Default Timeout 40.
From SM64.Proofs.WMotRRequiresA Require Import HoldSame.
From SM64.Proofs.WMotRRequiresA Require SurfSame.
Section SO.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Notation SF := (HoldSame.SF lp).
Notation same_pps := (HoldSame.same_pps lp).
Definition SO (m : mem) : Prop := exists P no so, Ple (Genv.genv_next G) P
  /\ OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m /\ OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m /\ OW.pool_lay no so
  /\ forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd ->
     exists l, OW.swalk P no m OW.SFUEL hd = Some l /\ Forall (fun s => exists o, s = Vptr P o /\ OW.in_sp so (Ptrofs.unsigned o) = true /\ True) l.
Lemma so_ow : forall bm m, OW.obj_w G bm m -> SO m.
Proof.
  intros bm m (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & Gs & Gn & LY & W). exists P, no, so. do 4 (split; [ assumption | ]).
  intros id bp z hd I S L. destruct (W id bp z hd I S L) as (l & Wl & Fl). exists l. split; [ exact Wl | ].
  refine (Forall_impl _ _ Fl). intros s (o & E & In' & _). exists o. auto.
Qed.
Lemma so_sns : forall m0 m, SO m0 -> same_pps m0 m ->
  (forall P no, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 ->
     (forall ch z, u no <= z -> z + size_chunk ch <= u no + OW.NP_SPAN -> Mem.load ch m P z = Mem.load ch m0 P z)
     \/ (forall b z hd s, Genv.find_symbol G HF.SC._gStaticSurfacePartition = Some b -> Mem.load Mint32 m b z = Some hd -> ~ on_list m hd s)) ->
  SurfMore.sns G m0 -> SurfMore.sns G m.
Proof.
  intros m0 m (P1 & no1 & so1 & Np & (b1 & S1 & L1) & Gn & LY & W) KN KP S.
  intros bst bnp bsp P no so z hd ns ss Sst Snp Ssp Lnp Lsp Lz K.
  rewrite (KN _ _ _ (or_introl eq_refl) Snp) in Lnp. rewrite (KN _ _ _ (or_intror (or_introl eq_refl)) Ssp) in Lsp.
  pose proof Gn as (b2 & S2 & L2). change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp) in Snp. rewrite S2 in Snp. injection Snp as <-.
  rewrite L2 in Lnp. injection Lnp as <- <-.
  destruct (KP P1 no1 Gn) as [KP1 | N]; [ | destruct (nl_none m P1 no1 so1 hd ns ss LY K (fun s => N bst z hd s Sst Lz)) as (-> & ->); split; intros ? [] ].
  rewrite (KN _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sst) in Lz.
  apply (S bst b2 bsp P1 no1 so z hd ns ss Sst S2 Ssp L2 Lsp Lz).
  apply (SurfLists.nl_ext P1 no1 m m0 hd ns ss K). intros y Iy.
  destruct (proj1 (SurfLists.in_np_iff no1 (SurfLeaves.lay0 no1 so1 LY) y) (SurfLists.nl_np P1 no1 m hd ns ss K y Iy)) as (k & Hk & ->).
  split; symmetry; apply KP1; change OW.NP_SPAN with 56000; cbn [size_chunk]; lia.
Qed.
Lemma so_mkr : forall m0 m, SO m0 -> same_pps m0 m ->
  (forall P no so, OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 -> OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m0 ->
     forall ch z, OW.pool_rng no so ch z -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  (forall id b z hd, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd ->
     Mem.load Mint32 m0 b z = Some hd \/ (forall s, ~ on_list m hd s)) -> SF m0 m.
Proof.
  intros m0 m O KN KP KH. pose proof O as O0. destruct O as (P & no & so & Np & Gs & Gn & Ly & W).
  assert (KP1 : forall ch z, u no <= z -> z + size_chunk ch <= u no + OW.NP_SPAN -> Mem.load ch m P z = Mem.load ch m0 P z)
    by (intros ch z A B; apply (KP P no so Gn Gs); left; exact (conj A B)).
  pose proof (so_sns m0 m O0 KN) as Sn.
  assert (Sn1 : SurfMore.sns G m0 -> SurfMore.sns G m).
  { apply Sn. intros P1 no1 (b1 & Sb1 & L1). left. destruct Gn as (b2 & Sb2 & L2). rewrite Sb1 in Sb2. injection Sb2 as <-.
    rewrite L1 in L2. injection L2 as -> ->. exact KP1. }
  clear Sn O0.
  assert (B : forall id b z hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd -> on_list m hd s ->
    Mem.load Mint32 m0 b z = Some hd /\ on_list m0 hd s /\ exists o', s = Vptr P o' /\ OW.in_sp so (u o') = true).
  { intros id b o hd s I Sb L O. destruct (KH id b o hd I Sb L) as [L0 | N]; [ | destruct (N s O) ].
    destruct (W id b o hd I Sb L0) as (l & Wl & Fl). pose proof (ol_backr m0 m P no KP1 hd s O _ l Wl) as O0.
    split; [ exact L0 | split; [ exact O0 | ] ]. pose proof (OW.swalk_on_list P no m0 hd s O0 _ l Wl) as Is.
    destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & In' & _). exists o'. exact (conj eq_refl In'). }
  split.
  - intros s (hd & (id & b & o & I & Sb & L) & O). destruct (B id b (u o) hd s I Sb L O) as (L0 & O0 & o' & -> & In').
    split; [ exists hd; split; [ exists id, b, o; auto | exact O0 ] | ]. exists P, o'. split; [ reflexivity | ].
    intros ch d D0 D1. cbn [Mem.loadv]. apply (KP P no so Gn Gs). right. destruct Ly as (Ly & _). pose proof (OW.in_sp_spec _ _ In') as (A1 & A2). pose proof (OW.in_sp_lim _ _ In') as A3.
    pose proof (size_chunk_pos ch). unfold OW.SURF_SZ, OW.SP_SPAN, OW.SP_CAP, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *.
    pose proof (Ptrofs.unsigned_range o'). rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia. rewrite Ptrofs.unsigned_repr by lia. lia.
  - intros id b o hd s I Sb L O. destruct (B id b o hd s I Sb L O) as (L0 & O0 & _). exact (conj L0 O0).
  - exact Sn1.
  - intros X Z0 f Ys z (bp & hd & Sb & L & T). exists bp, hd. split; [ exact Sb | split; [ rewrite (KN _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sb); exact L | ] ].
    destruct (W _ bp z hd (or_introl eq_refl) Sb L) as (l & Wl & Fl). refine (FloorTop.topl_keepr _ _ _ _ m0 m P no KP1 hd T _ l Wl _).
    refine (Forall_impl _ _ Fl). intros s (o' & -> & In' & _). exists o'. split; [ reflexivity | ].
    intros ch d D0 D1. cbn [Mem.loadv]. apply (KP P no so Gn Gs). right. destruct Ly as (Ly & _). pose proof (OW.in_sp_spec _ _ In') as (A1 & A2). pose proof (OW.in_sp_lim _ _ In') as A3.
    pose proof (size_chunk_pos ch). unfold OW.SURF_SZ, OW.SP_SPAN, OW.SP_CAP, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *.
    pose proof (Ptrofs.unsigned_range o'). rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by lia. rewrite Ptrofs.unsigned_repr by lia. lia.
Qed.
Variables (P : block) (no : ptrofs) (bnp : block).
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Lemma so_sf : forall m0 m, SO m0 -> Mem.load Mint32 m0 bnp 0 = Some (Vptr P no) -> SurfSame.LK lp P no m0 m -> SF m0 m.
Proof.
  intros m0 m O Lnp (N & Kg & KP). pose proof O as (P2 & no2 & so2 & _ & (b1 & S1 & L1) & (b2 & S2 & L2) & (Ly & _) & _).
  change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some b2) in S2. rewrite Snp in S2. injection S2 as <-. rewrite Lnp in L2. injection L2 as <- <-.
  apply (so_mkr m0 m O).
  - intros id b z I S. apply (Kg id b); [ | exact S ]. destruct I as [<- | [<- | [<- | []]]]; (apply ObjPhase.existsb_in; vm_compute; reflexivity).
  - intros P1 no1 so1 (b3 & S3 & L3) (b4 & S4 & L4) ch z R. change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some b3) in S3. rewrite Snp in S3. injection S3 as <-. rewrite Lnp in L3. injection L3 as <- <-.
    rewrite S1 in S4. injection S4 as <-. rewrite L1 in L4. injection L4 as <-. apply KP. unfold OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in Ly. destruct R as [(R & _) | (R & _)]; [ exact R | lia ].
  - intros id b z hd I S L. left. rewrite <- L. symmetry. exact (Kg id b _ z (SurfObj.ldr_part id I) S).
Qed.
Lemma so_lk : forall m0 m, SO m0 -> Mem.load Mint32 m0 bnp 0 = Some (Vptr P no) -> SurfSame.LK lp P no m0 m -> SO m.
Proof.
  intros m0 m (P2 & no2 & so2 & Np & (b1 & S1 & L1) & (b2 & S2 & L2) & LY & W) Lnp (N & Kg & KP).
  change (Genv.find_symbol G surface_load._sSurfaceNodePool = Some b2) in S2. rewrite Snp in S2. injection S2 as <-. rewrite Lnp in L2. injection L2 as <- <-.
  assert (KL : forall g, existsb (Pos.eqb g) SurfObj.ldr = true -> forall b ch z, Genv.find_symbol G g = Some b -> Mem.load ch m b z = Mem.load ch m0 b z)
    by (intros g E b ch z S; exact (Kg g b ch z (ObjPhase.existsb_in _ _ E) S)).
  exists P, no, so2. split; [ exact Np | split; [ | split; [ | split; [ exact LY | ] ] ] ].
  - exists b1. split; [ exact S1 | ]. rewrite (KL surface_load._sSurfacePool ltac:(vm_compute; reflexivity) b1 _ _ S1). exact L1.
  - exists bnp. split; [ exact Snp | ]. rewrite (KL surface_load._sSurfaceNodePool ltac:(vm_compute; reflexivity) bnp _ _ Snp). exact Lnp.
  - intros id bp z hd I S L. rewrite (Kg id bp _ z (SurfObj.ldr_part id I) S) in L. destruct (W id bp z hd I S L) as (l & Wl & Fl). exists l. split; [ | exact Fl ].
    rewrite <- Wl. apply OW.swalk_ext. intros. apply KP. lia.
Qed.
End SO.
(* SurfSame.lk_rel from SO alone *)
Module SL := surface_load.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfAdd SurfXf SurfRead SurfObj.
Section REL.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (P : block) (no : ptrofs) (bnp : block) (m0 : mem).
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis O : SO lp m0.
Hypothesis Lnp : Mem.load Mint32 m0 bnp 0 = Some (Vptr P no).
Lemma lay_o : exists so1, OW.pool_lay no so1.
Proof.
  destruct O as (P1 & no1 & so1 & _ & _ & (b1 & S1 & L1) & LY1 & _).
  change (Genv.find_symbol G SL._sSurfaceNodePool = Some b1) in S1. rewrite Snp in S1. injection S1 as <-. rewrite Lnp in L1. injection L1 as <- <-. exists so1. exact LY1.
Qed.
Lemma so_nl : forall m, (SurfSame.LK lp P no) m0 m -> forall hd ns ss, nl P no m hd ns ss -> nl P no m0 hd ns ss.
Proof.
  intros m (_ & _ & KP) hd ns ss K. destruct lay_o as (so1 & LY1). apply (nl_ext P no m m0 hd ns ss K). intros y Iy.
  destruct (proj1 (in_np_iff no (SurfLeaves.lay0 no so1 LY1) y) (nl_np P no m hd ns ss K y Iy)) as (k & Hk & ->). split; symmetry; apply KP; lia.
Qed.
Lemma so_rel : forall m, (SurfSame.LK lp P no) m0 m -> SurfRel.SEP G m0 -> SurfRel.SEP G m /\ SurfRel.WR G m0 m.
Proof.
  intros m K S. pose proof (so_nl m K) as Kn. destruct K as (_ & Kg & KP).
  assert (Kh : forall id bp z hd, phead G id bp -> Mem.load Mint32 m bp z = Some hd -> Mem.load Mint32 m0 bp z = Some hd)
    by (intros id bp z hd (I & Sb) L; rewrite <- (Kg id bp Mint32 z (SurfObj.ldr_part id I) Sb); exact L).
  assert (Kp : Mem.load Mint32 m bnp 0 = Some (Vptr P no)) by (rewrite (Kg SL._sSurfaceNodePool bnp _ _ ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) Snp); exact Lnp).
  split.
  - intros b1 b2 P1 no1 S1 S2 L1. rewrite Snp in S1. injection S1 as <-. rewrite Kp in L1. injection L1 as <- <-.
    intros id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp L N Hp' E L' N' I I'.
    exact (S bnp b2 P no Snp S2 Lnp id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp (Kh _ _ _ _ Hp L) (Kn _ _ _ N) Hp' E (Kh _ _ _ _ Hp' L') (Kn _ _ _ N') I I').
  - intros b1 b3 b2 P1 no1 so1 LY1 S1 S3 S2 L1 L3. rewrite Snp in S1. injection S1 as <-. rewrite Lnp in L1. injection L1 as <- <-.
    split; [ exact Kp | split; [ rewrite (Kg SL._sSurfacePool b3 _ _ ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) S3); exact L3 | ] ].
    intros id bp z s Hp (hd & ns & ss & L & N & I). left. split; [ exists hd, ns, ss; exact (conj (Kh _ _ _ _ Hp L) (conj (Kn _ _ _ N) I)) | ].
    intros i Hi _ ch d D0 D1. pose proof (SurfLeaves.lay no so1 LY1) as Hl. pose proof (size_chunk_pos ch) as Hc. cbn [Mem.loadv]. apply KP. rewrite Ptrofs.add_unsigned.
    rewrite !(Ptrofs.unsigned_repr) by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia). lia.
Qed.
End REL.
