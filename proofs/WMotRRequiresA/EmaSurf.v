(* ======================================================================= *)
(* EmaSurf.v -- the surfaces through execute_mario_action (m to m'), from   *)
(* MarioFoot.MFw: mf_node keeps every listed node, mf_surf every listed     *)
(* surface, mf_ids the partitions and the pool pointers.                    *)
(*   sf_mf     HoldSame.SF m m'      so_mf   SurfSo.SO m'                   *)
(*   so_lk     SO over a step that keeps the pool's block (SurfSame.LK)     *)
(*   surf_end  from the turn's start m0: eb_st, eb_o, eb_env of             *)
(*             MarioEnd.EMB, and SF m0 m' (for eb_s1)                       *)
(* Asked: Zb, a partition is read at an offset a pointer can hold.  MF      *)
(* speaks of heads a pointer reaches (FloorList.part_head), SF of any       *)
(* offset; true of the real memory (the partitions are 6144 bytes).         *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load mario memory behavior_data save_file.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SurfLists SurfObj SurfLeaves FloorTop MarioFoot.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require SurfSame SurfMore BuddyEnv EnvUnl EnvStage SavePin.
From SM64.Proofs.WMotRRequiresA Require SurfSo.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module MF := MarioFoot.
Module SL := surface_load.
Local Notation u := Ptrofs.unsigned.
Set Default Timeout 60.

Section ES.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Notation SO := (SurfSo.SO lp).
Variable bm : block.
Section STEP.
Variables m m' : mem.
Hypothesis F : MF.MFw G bm m m'.
Hypothesis Zb : forall id b z v, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some v -> 0 <= z <= Ptrofs.max_unsigned.

Lemma ids_part : forall id, In id part_ids -> In id MF.mf_ids.
Proof. intros id I. unfold MF.mf_ids. apply in_or_app. right. apply in_or_app. left. exact I. Qed.
Lemma ids_b : forall id, existsb (Pos.eqb id) MF.mf_ids = true -> In id MF.mf_ids.
Proof. intros id H. apply existsb_exists in H as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I. Qed.
Lemma gsm : forall id b ch z, In id MF.mf_ids -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros id b ch z I S. exact (MF.mf_gl _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F)) id b ch z I S). Qed.
Lemma ph : forall id b z hd, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd -> part_head G m hd.
Proof.
  intros id b z hd I S L. exists id, b, (Ptrofs.repr z). split; [ exact I | split; [ exact S | ] ]. cbn [Mem.loadv].
  rewrite Ptrofs.unsigned_repr by exact (Zb id b z hd I S L). exact L.
Qed.
Lemma nd_app : forall h b o nx b' o', MF.node m h b o -> Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx -> nx = Vptr b' o' -> MF.node m h b' o'.
Proof.
  intros h b o nx b' o' N. induction N as [ b o | b o n1 b1 o1 L N IH ]; intros L1 E.
  - subst nx. exact (MF.nd_next m b o _ b' o' L1 (MF.nd_here m b' o')).
  - exact (MF.nd_next m b o n1 b' o' L (IH L1 E)).
Qed.
Lemma ol_node : forall h b o s, MF.node m h b o -> Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_SURF))) = Some s -> on_list m h s.
Proof.
  intros h b o s N. induction N as [ b o | b o n1 b1 o1 L N IH ]; intros L1.
  - exact (ol_here m b o s L1).
  - exact (ol_next m b o n1 s L (IH L1)).
Qed.
Section HEAD.
Variable h : val.
Hypothesis P : part_head G m h.
Notation at_ v := (forall b o, v = Vptr b o -> MF.node m h b o).
Lemma nk : forall b o d, MF.node m h b o -> d = SN_NEXT \/ d = SN_SURF ->
  Mem.load Mint32 m' b (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr d))).
Proof. intros b o d N D. exact (MF.mf_node _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F)) h b o d P N D). Qed.
Lemma ol_bk : forall v s, on_list m' v s -> at_ v -> on_list m v s.
Proof.
  intros v s O. induction O as [ bn on s L | bn on nx s L O IH ]; intros A; pose proof (A _ _ eq_refl) as N; cbn [Mem.loadv] in L.
  - rewrite (nk bn on SN_SURF N (or_intror eq_refl)) in L. exact (ol_here m bn on s L).
  - rewrite (nk bn on SN_NEXT N (or_introl eq_refl)) in L. apply (ol_next m bn on nx s L). apply IH. intros b o E. exact (nd_app h bn on nx b o N L E).
Qed.
Lemma sw_fw : forall P0 no f v l, OW.swalk P0 no m f v = Some l -> at_ v -> OW.swalk P0 no m' f v = Some l.
Proof.
  intros P0 no f. induction f as [ | f IH ]; intros v l H A; [ discriminate H | ]. cbn [OW.swalk] in *. destruct v as [ | i | | | | b o ]; try exact H.
  pose proof (A _ _ eq_refl) as N. destruct (Pos.eqb b P0 && OW.in_np no (u o)); [ | exact H ]. rewrite !OW.CM.load_eq in *.
  rewrite (nk b o SN_SURF N (or_intror eq_refl)), (nk b o SN_NEXT N (or_introl eq_refl)).
  destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s|]; [ | exact H ].
  destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx|] eqn:L; [ | exact H ].
  destruct (OW.swalk P0 no m f nx) as [l1|] eqn:E; [ | discriminate H ].
  rewrite (IH nx l1 E (fun b1 o1 X => nd_app h b o nx b1 o1 N L X)). exact H.
Qed.
Lemma nl_bk : forall P0 no v ns ss, SurfLists.nl P0 no m' v ns ss -> at_ v -> SurfLists.nl P0 no m v ns ss.
Proof.
  intros P0 no v ns ss K. induction K as [ | o ns s ss nx I L1 L2 K IH ]; intros A; [ apply SurfLists.nl_nil | ].
  pose proof (A _ _ eq_refl) as N. pose proof (OW.in_np_lim _ _ I) as Lim. unfold OW.SNODE_SZ in Lim. pose proof (Ptrofs.unsigned_range o) as Ro.
  pose proof (nk P0 o SN_SURF N (or_intror eq_refl)) as K1. pose proof (nk P0 o SN_NEXT N (or_introl eq_refl)) as K2.
  unfold SN_SURF in K1. unfold SN_NEXT in K2. rewrite OW.uadd_small in K1 by lia. rewrite OW.uadd_small in K2 by lia. rewrite Z.add_0_r in K2.
  rewrite K1 in L1. rewrite K2 in L2. apply (SurfLists.nl_cons P0 no m o ns s ss nx I L1 L2). apply IH. intros b1 o1 E.
  refine (nd_app h P0 o nx b1 o1 N _ E). cbn [Mem.loadv]. unfold SN_NEXT. rewrite OW.uadd_small by lia. rewrite Z.add_0_r. exact L2.
Qed.
Lemma tl_fw : forall X Z0 f Ys P0, (forall s, on_list m h s -> exists o, s = Vptr P0 o) -> forall v, FloorTop.topl X Z0 f Ys m v -> at_ v -> FloorTop.topl X Z0 f Ys m' v.
Proof.
  intros X Z0 f Ys P0 V.
  assert (Sm : forall b o s, MF.node m h b o -> Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_SURF))) = Some s -> FloorTop.same_s P0 m m' s).
  { intros b o s N L. pose proof (ol_node h b o s N L) as O. destruct (V s O) as (os & ->). exists os. split; [ reflexivity | ].
    intros ch d D0 D1. exact (MF.mf_surf _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F)) h P0 os ch d P O D0 D1). }
  intros v T. induction T as [ bn on s L Q A | bn on s nx L Ln Q T IH ]; intros B; pose proof (B _ _ eq_refl) as N; pose proof (Sm bn on s N L) as SS.
  - apply (FloorTop.tl_here X Z0 f Ys m' bn on s); [ cbn [Mem.loadv] in *; rewrite (nk bn on SN_SURF N (or_intror eq_refl)); exact L | exact (FloorTop.only_keep P0 X Z0 f m m' s SS Q) | ].
    intros Y I. exact (FloorTop.pass_keep P0 X Y Z0 m m' s SS (A Y I)).
  - apply (FloorTop.tl_next X Z0 f Ys m' bn on s nx); [ cbn [Mem.loadv] in *; rewrite (nk bn on SN_SURF N (or_intror eq_refl)); exact L
      | cbn [Mem.loadv] in *; rewrite (nk bn on SN_NEXT N (or_introl eq_refl)); exact Ln | exact (FloorTop.only_keep P0 X Z0 f m m' s SS Q) | ].
    apply IH. intros b1 o1 E. exact (nd_app h bn on nx b1 o1 N Ln E).
Qed.
End HEAD.
Lemma at0 : forall h b o, h = Vptr b o -> MF.node m h b o.
Proof. intros h b o ->. apply MF.nd_here. Qed.

Hypothesis O : SO m.
Lemma kpps : same_pps lp m m'.
Proof.
  intros id b z I S. apply (gsm id b Mint32 z); [ | exact S ]. apply ids_b.
  destruct I as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
Qed.
Theorem so_mf : SO m'.
Proof.
  destruct O as (P & no & so & Np & (b1 & S1 & L1) & (b2 & S2 & L2) & LY & W). exists P, no, so. split; [ exact Np | ].
  split; [ exists b1; split; [ exact S1 | rewrite (kpps _ b1 0 (or_intror (or_introl eq_refl)) S1); exact L1 ] | ].
  split; [ exists b2; split; [ exact S2 | rewrite (kpps _ b2 0 (or_introl eq_refl) S2); exact L2 ] | split; [ exact LY | ] ].
  intros id bp z hd I S L. rewrite (gsm id bp Mint32 z (ids_part id I) S) in L. destruct (W id bp z hd I S L) as (l & Wl & Fl).
  exists l. split; [ exact (sw_fw hd (ph id bp z hd I S L) P no _ hd l Wl (at0 hd)) | exact Fl ].
Qed.
Theorem sf_mf : SF lp m m'.
Proof.
  destruct O as (P & no & so & Np & _ & _ & LY & W).
  assert (V : forall id b z hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some hd -> on_list m hd s -> exists o, s = Vptr P o).
  { intros id b z hd s I S L On. destruct (W id b z hd I S L) as (l & Wl & Fl). pose proof (OW.swalk_on_list P no m hd s On _ l Wl) as Is.
    destruct (proj1 (Forall_forall _ _) Fl s Is) as (o & E & _). exists o. exact E. }
  assert (B : forall id b z hd s, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m' b z = Some hd -> on_list m' hd s ->
    Mem.load Mint32 m b z = Some hd /\ on_list m hd s).
  { intros id b z hd s I S L On. rewrite (gsm id b Mint32 z (ids_part id I) S) in L. split; [ exact L | ].
    exact (ol_bk hd (ph id b z hd I S L) hd s On (at0 hd)). }
  split.
  - intros s (hd & (id & b & o & I & S & L) & On). destruct (B id b (u o) hd s I S L On) as (L0 & O0). destruct (V id b (u o) hd s I S L0 O0) as (os & ->).
    split; [ exists hd; split; [ exists id, b, o; exact (conj I (conj S L0)) | exact O0 ] | ]. exists P, os. split; [ reflexivity | ].
    intros ch d D0 D1. exact (MF.mf_surf _ _ _ _ (MF.mf_b _ _ _ _ (MF.mf_z _ _ _ _ F)) hd P os ch d (ph id b (u o) hd I S L0) O0 D0 D1).
  - exact B.
  - intros Sn bst bnp bsp P1 no1 so1 z hd ns ss Sst Snp Ssp Lnp Lsp Lz K.
    rewrite (kpps _ _ _ (or_introl eq_refl) Snp) in Lnp. rewrite (kpps _ _ _ (or_intror (or_introl eq_refl)) Ssp) in Lsp.
    rewrite (kpps _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sst) in Lz.
    apply (Sn bst bnp bsp P1 no1 so1 z hd ns ss Sst Snp Ssp Lnp Lsp Lz).
    exact (nl_bk hd (ph _ bst z hd (or_introl eq_refl) Sst Lz) P1 no1 hd ns ss K (at0 hd)).
  - intros X Z0 f Ys z (bp & hd & S & L & T). exists bp, hd. split; [ exact S | ].
    split; [ rewrite (kpps _ bp z (or_intror (or_intror (or_introl eq_refl))) S); exact L | ].
    exact (tl_fw hd (ph _ bp z hd (or_introl eq_refl) S L) X Z0 f Ys P (fun s On => V _ bp z hd s (or_introl eq_refl) S L On) hd T (at0 hd)).
Qed.
End STEP.

(* ---- from the turn's start ---- *)
Lemma sf_tr : forall a b c, SF lp a b -> SF lp b c -> SF lp a c.
Proof.
  intros a b c A B. split.
  - intros s Op. destruct (sf_s _ _ _ B s Op) as (O1 & P & o & E & K1). destruct (sf_s _ _ _ A s O1) as (O2 & P' & o' & E' & K2). split; [ exact O2 | ].
    rewrite E in E'. injection E' as <- <-. exists P, o. split; [ exact E | ]. intros ch d D0 D1. rewrite (K1 ch d D0 D1). exact (K2 ch d D0 D1).
  - intros id bb z hd s I S L On. destruct (sf_t _ _ _ B id bb z hd s I S L On) as (L1 & O1). exact (sf_t _ _ _ A id bb z hd s I S L1 O1).
  - intros H. exact (sf_n _ _ _ B (sf_n _ _ _ A H)).
  - intros X Z0 f Ys z H. exact (sf_c _ _ _ B X Z0 f Ys z (sf_c _ _ _ A X Z0 f Ys z H)).
Qed.
Lemma sw_ext : forall P no a b, (forall z, u no <= z -> Mem.load Mint32 b P z = Mem.load Mint32 a P z) -> forall f v l, OW.swalk P no a f v = Some l -> OW.swalk P no b f v = Some l.
Proof.
  intros P no a b K f. induction f as [ | f IH ]; intros v l H; [ discriminate H | ]. cbn [OW.swalk] in *. destruct v as [ | i | | | | bb o ]; try exact H.
  destruct (Pos.eqb bb P && OW.in_np no (u o)) eqn:E; [ | exact H ]. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. subst bb. rewrite !OW.CM.load_eq in *.
  pose proof (OW.in_np_spec _ _ E2) as (N1 & _). pose proof (OW.in_np_lim _ _ E2) as N2. unfold OW.SNODE_SZ in N2. pose proof (Ptrofs.unsigned_range o) as Ro.
  assert (KK : forall d, d = SN_SURF \/ d = SN_NEXT -> Mem.load Mint32 b P (u (Ptrofs.add o (Ptrofs.repr d))) = Mem.load Mint32 a P (u (Ptrofs.add o (Ptrofs.repr d)))).
  { intros d D. unfold SN_SURF, SN_NEXT in D. apply K. rewrite OW.uadd_small by lia. lia. }
  rewrite !KK by (first [ left; reflexivity | right; reflexivity ]).
  destruct (Mem.load Mint32 a P (u (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s|]; [ | exact H ].
  destruct (Mem.load Mint32 a P (u (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx|]; [ | exact H ].
  destruct (OW.swalk P no a f nx) as [l1|] eqn:E; [ | discriminate H ]. rewrite (IH nx l1 E). exact H.
Qed.
Lemma so_lk : forall PB no bnp m0 m, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no) ->
  SurfSame.LK lp PB no m0 m -> SO m0 -> SO m.
Proof.
  intros PB no bnp m0 m Snp Ln (_ & Kg & KP) (P & no1 & so & Np & (b1 & S1 & L1) & (b2 & S2 & L2) & LY & W).
  change (Genv.find_symbol G SL._sSurfaceNodePool = Some b2) in S2. rewrite Snp in S2. injection S2 as <-. rewrite Ln in L2. injection L2 as <- <-.
  exists PB, no, so. split; [ exact Np | ].
  split; [ exists b1; split; [ exact S1 | rewrite (Kg SL._sSurfacePool b1 Mint32 0 ltac:(inl) S1); exact L1 ] | ].
  split; [ exists bnp; split; [ exact Snp | rewrite (Kg SL._sSurfaceNodePool bnp Mint32 0 ltac:(inl) Snp); exact Ln ] | split; [ exact LY | ] ].
  intros id bp z hd I S L. rewrite (Kg id bp Mint32 z (SurfObj.ldr_part id I) S) in L. destruct (W id bp z hd I S L) as (l & Wl & Fl).
  exists l. split; [ exact (sw_ext PB no m0 m (KP Mint32) _ hd l Wl) | exact Fl ].
Qed.
Theorem surf_end : forall PB no bnp m0 m m', OW.obj_w G bm m0 -> Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no) ->
  SurfSame.LK lp PB no m0 m -> MF.MFw G bm m m' ->
  (forall id b z v, In id part_ids -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b z = Some v -> 0 <= z <= Ptrofs.max_unsigned) ->
  (forall id b ch z, In id (save_file._gCurrSaveFileNum :: EnvUnl.two) -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z) ->
  SF lp m0 m' /\ SO m' /\ (HoldFrame.stat0 lp m0 -> HoldFrame.stat0 lp m') /\ (BuddyEnv.buddy_env G m0 -> BuddyEnv.buddy_env G m').
Proof.
  intros PB no bnp m0 m m' Ow Snp Ln K F Zb Kg. pose proof (so_lk PB no bnp m0 m Snp Ln K (SurfSo.so_ow lp bm m0 Ow)) as O1.
  pose proof (sf_tr m0 m m' (SurfSame.lk_sf lp PB no bnp Snp bm m0 Ow Ln m K) (sf_mf m m' F Zb O1)) as Sf.
  split; [ exact Sf | split; [ exact (so_mf m m' F Zb O1) | split; [ exact (sf_stat lp m0 m' Sf) | ] ] ].
  intros E. apply (EnvStage.env_mk lp).
  - apply (EnvStage.ke_env lp m0 m'); [ | exact (EnvStage.env_of3 lp m0 E) ]. constructor; [ exact Sf | ]. intros id b I S. exact (Kg id b Mint32 0 (or_intror I) S).
  - refine (SavePin.sav_pin_ld G m0 m' _ (BuddyEnv.be_file _ _ E)). intros b S. exact (Kg _ b Mint16signed 0 (or_introl eq_refl) S).
Qed.
End ES.
