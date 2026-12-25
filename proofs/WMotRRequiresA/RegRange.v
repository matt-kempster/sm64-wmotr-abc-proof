(* ====================================================================== *)
(* RegRange: what a walk's regions touch, by byte range.                  *)
(*                                                                        *)
(* The walks carry their regions as a value list (the arguments of the    *)
(* world fact, FloorExec.wargs).  A pointer is a region.  A pointer       *)
(* followed by an integer n is a region of n BYTES: the animation buffer  *)
(* and the DMA table, which the game allocates in the one main-pool block *)
(* together with the surface pools, the camera and the SpawnInfos.  Any   *)
(* other region is a block of its own (a global, Mario's state, the       *)
(* object pool) and is avoided as a whole block.                          *)
(*   roff vs b z n : bytes [z, z+n) of block b are off every region.      *)
(*   wf_off        : a SurfaceNode list whose cells are off the regions.  *)
(* and their keeps: a list, a floor hit and the death plane survive a     *)
(* change confined to the regions.                                        *)
(* ====================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import AnimData FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require FfComplete.
Import ListNotations.
Local Open Scope Z_scope.

(* a region that lives inside the main pool's block, told by its size *)
Definition pooled (n : Z) : bool := Z.eqb n BUFSZ || Z.eqb n TABSZ.

Fixpoint rregs (vs : list (option val)) : list (block * ptrofs * option Z) :=
  match vs with
  | [] => []
  | Some (Vptr b o) :: r =>
      (b, o, match r with Some (Vint n) :: _ => Some (Int.unsigned n) | _ => None end) :: rregs r
  | _ :: r => rregs r
  end.

(* region blocks named by a value list *)
Definition rblk (vs : list (option val)) (b : block) : Prop :=
  exists o, In (Some (Vptr b o)) vs.

Definition roff (vs : list (option val)) (b : block) (z n : Z) : Prop :=
  forall b' o s, In (b', o, s) (rregs vs) ->
    b' <> b \/ match s with
               | None => False
               | Some k => Ptrofs.unsigned o + k <= z \/ z + n <= Ptrofs.unsigned o
               end.

Lemma regs_in : forall vs b o s, In (b, o, s) (rregs vs) -> In (Some (Vptr b o)) vs.
Proof.
  intros vs b o s. induction vs as [| v r IH]; intros H; [exact H |].
  destruct v as [[| | | | | b' o'] |]; cbn [rregs] in H; try (right; exact (IH H)).
  destruct H as [E | H]; [left; congruence | right; exact (IH H)].
Qed.

Lemma regs_of : forall vs b o, In (Some (Vptr b o)) vs -> exists s, In (b, o, s) (rregs vs).
Proof.
  intros vs b o. induction vs as [| v r IH]; intros H; [destruct H |].
  destruct H as [-> | H]; [cbn [rregs]; eexists; left; reflexivity |].
  destruct (IH H) as (s & Hs). exists s.
  destruct v as [[| | | | | b' o'] |]; cbn [rregs]; try exact Hs. right. exact Hs.
Qed.

(* "different block" is a special case: what symbol / object facts give *)
Lemma roff_nblk : forall vs b z n, ~ rblk vs b -> roff vs b z n.
Proof.
  intros vs b z n H b' o s Hin. left. intros ->. apply H. exists o. exact (regs_in _ _ _ _ Hin).
Qed.

(* a whole-block region *)
Lemma roff_whole : forall vs b z n b' o, roff vs b z n -> In (b', o, None) (rregs vs) -> b <> b'.
Proof. intros vs b z n b' o H Hin E. destruct (H _ _ _ Hin) as [N | []]. congruence. Qed.

(* a block that is a region of its own: no byte of it is off the regions *)
Definition wreg (vs : list (option val)) (b : block) : Prop := exists o, In (b, o, None) (rregs vs).

Lemma wreg_off : forall vs b z n, roff vs b z n -> ~ wreg vs b.
Proof. intros vs b z n H (o & Hin). exact (roff_whole _ _ _ _ _ _ H Hin eq_refl). Qed.

Lemma roff_sub : forall vs b z n z' n', roff vs b z n -> z <= z' -> z' + n' <= z + n -> roff vs b z' n'.
Proof.
  intros vs b z n z' n' H L1 L2 b' o s Hin.
  destruct (H b' o s Hin) as [N | N]; [left; exact N | right].
  destruct s as [k |]; [| exact N]. destruct N; [left | right]; lia.
Qed.

(* a list that may follow another without changing its last region's size *)
Definition hd_ptr (vs : list (option val)) : Prop :=
  match vs with Some (Vint _) :: _ => False | _ => True end.

Lemma rregs_app : forall vs vs', hd_ptr vs' -> rregs (vs ++ vs') = rregs vs ++ rregs vs'.
Proof.
  intros vs vs' H. induction vs as [| v r IH]; [reflexivity |].
  destruct v as [[| | | | | b o] |]; cbn [app rregs]; try exact IH.
  rewrite IH. cbn [app]. f_equal. f_equal.
  destruct r as [| w r']; [| reflexivity]. cbn [app].
  destruct vs' as [| [[| | | | |] |] ?]; try reflexivity. destruct H.
Qed.

Lemma roff_app : forall vs vs' b z n, hd_ptr vs' ->
  (roff (vs ++ vs') b z n <-> roff vs b z n /\ roff vs' b z n).
Proof.
  intros vs vs' b z n H. unfold roff. rewrite (rregs_app vs vs' H). split.
  - intros R. split; intros b' o s Hin; apply (R b' o s); apply in_or_app; auto.
  - intros [R1 R2] b' o s Hin. apply in_app_or in Hin as [Hin | Hin]; [exact (R1 _ _ _ Hin) | exact (R2 _ _ _ Hin)].
Qed.

Lemma wreg_app_l : forall vs vs' b, hd_ptr vs' -> wreg vs b -> wreg (vs ++ vs') b.
Proof. intros vs vs' b H (o & Hin). exists o. rewrite (rregs_app vs vs' H). apply in_or_app. left. exact Hin. Qed.

Lemma wreg_app_r : forall vs vs' b, hd_ptr vs' -> wreg vs' b -> wreg (vs ++ vs') b.
Proof. intros vs vs' b H (o & Hin). exists o. rewrite (rregs_app vs vs' H). apply in_or_app. right. exact Hin. Qed.

(* one ranged region *)
Lemma roff_rng1 : forall b o k b' z n, 0 <= k <= Int.max_unsigned ->
  (roff [Some (Vptr b o); Some (Vint (Int.repr k))] b' z n
   <-> b <> b' \/ Ptrofs.unsigned o + k <= z \/ z + n <= Ptrofs.unsigned o).
Proof.
  intros b o k b' z n Hk. unfold roff. cbn [rregs]. rewrite Int.unsigned_repr by exact Hk. split.
  - intros H. exact (H _ _ _ (or_introl eq_refl)).
  - intros H b1 o1 s [E | []]. injection E as <- <- <-. exact H.
Qed.

(* ---- lists whose cells are off the regions ---- *)
Inductive wf_off (m : mem) (vs : list (option val)) : val -> Prop :=
  | wo_nil : wf_off m vs (Vint Int.zero)
  | wo_cons : forall bn on nx,
      Mem.valid_block m bn ->
      (forall d, d = SN_NEXT \/ d = SN_SURF ->
         roff vs bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d))) 4) ->
      Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx ->
      wf_off m vs nx -> wf_off m vs (Vptr bn on).

(* a change confined to the regions, as every keeper gets it *)
Definition keepR (vs : list (option val)) (m m' : mem) : Prop :=
  forall ch b z, Plt b (Mem.nextblock m) -> roff vs b z (size_chunk ch) ->
    Mem.load ch m' b z = Mem.load ch m b z.

(* off whole blocks: the block form *)
Lemma wf_off_blk : forall m vs hd, wf_list m (rblk vs) hd -> wf_off m vs hd.
Proof.
  intros m vs hd W. induction W as [| bn on nx Hv Ha Hl W IH]; [constructor |].
  apply wo_cons with nx; [exact Hv | intros d _; exact (roff_nblk _ _ _ _ Ha) | exact Hl | exact IH].
Qed.

Lemma wf_off_mono : forall m vs vs' hd, (forall b z, roff vs b z 4 -> roff vs' b z 4) ->
  wf_off m vs hd -> wf_off m vs' hd.
Proof.
  intros m vs vs' hd H W. induction W as [| bn on nx Hv Ho Hl W IH]; [constructor |].
  apply wo_cons with nx; [exact Hv | intros d Hd; exact (H _ _ (Ho d Hd)) | exact Hl | exact IH].
Qed.

Lemma wf_off_and : forall m vs vs', hd_ptr vs' -> forall hd, wf_off m vs hd -> wf_off m vs' hd ->
  wf_off m (vs ++ vs') hd.
Proof.
  intros m vs vs' H hd W1. induction W1 as [| bn on nx Hv Ho Hl W IH]; intros W2; [constructor |].
  inversion W2 as [| bn' on' nx' Hv' Ho' Hl' W2']; subst.
  rewrite Hl in Hl'. injection Hl' as <-.
  apply wo_cons with nx; [exact Hv | | exact Hl | exact (IH W2')].
  intros d Hd. apply (roff_app _ _ _ _ _ H). split; [exact (Ho d Hd) | exact (Ho' d Hd)].
Qed.

Lemma wf_off_keep : forall vs m m' hd, keepR vs m m' ->
  Ple (Mem.nextblock m) (Mem.nextblock m') -> wf_off m vs hd -> wf_off m' vs hd.
Proof.
  intros vs m m' hd K NB W. induction W as [| bn on nx Hv Ho Hl W IH]; [constructor |].
  apply wo_cons with nx; [| exact Ho | | exact IH].
  - unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ Hv NB).
  - cbn [Mem.loadv] in *. rewrite (K Mint32 bn _ Hv (Ho SN_NEXT (or_introl eq_refl))). exact Hl.
Qed.

(* the block form of a list (FloorList.wf_list) moves too: its cells are
   off the regions *)
Lemma wf_off_list : forall vs m m' (A A' : block -> Prop) hd, keepR vs m m' ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, Plt b (Mem.nextblock m) -> ~ A b -> ~ A' b) ->
  wf_off m vs hd -> wf_list m A hd -> wf_list m' A' hd.
Proof.
  intros vs m m' A A' hd K NB HA W. induction W as [| bn on nx Hv Ho Hl W IH]; intros W2; [constructor |].
  inversion W2 as [| bn' on' nx' Hv' Ha' Hl' W2']; subst.
  rewrite Hl in Hl'. injection Hl' as <-.
  apply wf_cons with nx.
  - unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ Hv NB).
  - exact (HA _ Hv Ha').
  - cbn [Mem.loadv] in *. rewrite (K Mint32 bn _ Hv (Ho SN_NEXT (or_introl eq_refl))). exact Hl.
  - exact (IH W2').
Qed.

(* the later memory's list is the old one, both ways *)
Lemma wf_off_back : forall vs m m' hd s, keepR vs m m' -> wf_off m vs hd ->
  on_list m' hd s -> on_list m hd s.
Proof.
  intros vs m m' hd s K W. induction W as [| bn on nx Hv Ho Hl W IH]; intros OL; inv OL.
  - apply ol_here. cbn [Mem.loadv] in *.
    rewrite <- (K Mint32 bn _ Hv (Ho SN_SURF (or_intror eq_refl))). assumption.
  - cbn [Mem.loadv] in *.
    match goal with Hn : Mem.load _ m' _ _ = Some ?nx' |- _ =>
      rewrite (K Mint32 bn _ Hv (Ho SN_NEXT (or_introl eq_refl))) in Hn;
      rewrite Hl in Hn; injection Hn as <- end.
    eapply ol_next; [exact Hl | apply IH; assumption].
Qed.

Lemma wf_off_fwd : forall vs m m' hd s, keepR vs m m' -> wf_off m vs hd ->
  on_list m hd s -> on_list m' hd s.
Proof.
  intros vs m m' hd s K W. induction W as [| bn on nx Hv Ho Hl W IH]; intros OL; inv OL.
  - apply ol_here. cbn [Mem.loadv] in *.
    rewrite (K Mint32 bn _ Hv (Ho SN_SURF (or_intror eq_refl))). assumption.
  - cbn [Mem.loadv] in *.
    match goal with Hn : Mem.load _ m _ _ = Some ?nx' |- _ =>
      rewrite Hl in Hn; injection Hn as <- end.
    eapply ol_next; [| apply IH; assumption].
    cbn [Mem.loadv]. rewrite (K Mint32 bn _ Hv (Ho SN_NEXT (or_introl eq_refl))). exact Hl.
Qed.

(* ---- a surface's 48 bytes ---- *)
Definition SURFB : Z := 48.

(* the loads of surface (b, o) agree *)
Definition same_surf (m m' : mem) (b : block) (o : ptrofs) : Prop :=
  forall ch d, 0 <= d -> d + size_chunk ch <= SURFB ->
    Mem.load ch m' b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)))
    = Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))).

Lemma surf_cell : forall vs b o d n, Ptrofs.unsigned o + SURFB <= Ptrofs.modulus ->
  roff vs b (Ptrofs.unsigned o) SURFB -> 0 <= d -> 0 < n -> d + n <= SURFB ->
  roff vs b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) n.
Proof.
  intros vs b o d n Ro H D N S. unfold SURFB in *.
  pose proof (Ptrofs.unsigned_range o) as Uo.
  assert (EM : Ptrofs.modulus = 4294967296) by reflexivity.
  assert (MU : Ptrofs.max_unsigned = 4294967295) by reflexivity.
  assert (E : Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d).
  { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia. }
  rewrite E. apply (roff_sub _ _ _ _ _ _ H); lia.
Qed.

Lemma same_surf_keep : forall vs m m' b o, keepR vs m m' -> Plt b (Mem.nextblock m) ->
  Ptrofs.unsigned o + SURFB <= Ptrofs.modulus -> roff vs b (Ptrofs.unsigned o) SURFB ->
  same_surf m m' b o.
Proof.
  intros vs m m' b o K Hb Ro H ch d D S. apply K; [exact Hb |].
  apply surf_cell; auto. destruct ch; cbn; lia.
Qed.

Lemma hit16_same : forall M mb b o xv zv h, same_surf mb M b o ->
  ffl_hit16 M (Vptr b o) xv zv h -> ffl_hit16 mb (Vptr b o) xv zv h.
Proof.
  intros M mb b o xv zv h F (H & S). split; [| exact S].
  destruct H as (bs & os & X & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & Es & R).
  injection Es as <- <-. cbn [Mem.loadv] in R.
  repeat rewrite F in R by (unfold SURFB; cbn; lia).
  exists b, o, X, Z0, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. split; [reflexivity |]. exact R.
Qed.

Lemma dp_tri_same : forall m m' s x1 z1 x2 z2 x3 z3,
  (forall b o, s = Vptr b o -> same_surf m m' b o) ->
  FfComplete.dp_tri m s x1 z1 x2 z2 x3 z3 -> FfComplete.dp_tri m' s x1 z1 x2 z2 x3 z3.
Proof.
  intros m m' s x1 z1 x2 z2 x3 z3 Hs (bs & os & ty & fl & -> & R).
  pose proof (Hs bs os eq_refl) as F.
  exists bs, os, ty, fl. split; [reflexivity |]. cbn [Mem.loadv] in *.
  repeat rewrite F by (unfold SURFB; cbn; lia). exact R.
Qed.

(* the death plane (FfComplete.dp_lists_keep, by range) *)
Theorem dp_lists_keepR : forall (ge : genv) m m' vs, keepR vs m m' ->
  (forall bp, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp ->
     Plt bp (Mem.nextblock m) /\ ~ rblk vs bp) ->
  (forall hd, part_head ge m hd -> wf_off m vs hd) ->
  (forall hd s, part_head ge m hd -> on_list m hd s ->
     exists b o, s = Vptr b o /\ Plt b (Mem.nextblock m)
       /\ Ptrofs.unsigned o + SURFB <= Ptrofs.modulus /\ roff vs b (Ptrofs.unsigned o) SURFB) ->
  FfComplete.dp_lists ge m -> FfComplete.dp_lists ge m'.
Proof.
  intros ge m m' vs K Hp Hw Hs D cz cx Hz Hx.
  destruct (D cz cx Hz Hx) as (bp & hd & Hb & Lh & (sA & OA & PA) & (sB & OB & PB)).
  assert (PH : part_head ge m hd).
  { exists surface_collision._gStaticSurfacePartition, bp, (Ptrofs.repr (384 * cz + 24 * cx)).
    split; [left; reflexivity | split; [exact Hb | exact Lh]]. }
  assert (SS : forall s, on_list m hd s -> forall b o, s = Vptr b o -> same_surf m m' b o).
  { intros s OL b o E. destruct (Hs hd s PH OL) as (b' & o' & E' & Ob & Ro & NR).
    rewrite E in E'. injection E' as <- <-. exact (same_surf_keep _ _ _ _ _ K Ob Ro NR). }
  destruct (Hp bp Hb) as (Obp & Nbp).
  exists bp, hd. split; [exact Hb |].
  split; [cbn [Mem.loadv] in *; rewrite (K _ _ _ Obp (roff_nblk _ _ _ _ Nbp)); exact Lh |].
  split.
  - exists sA. split; [exact (wf_off_fwd _ _ _ _ _ K (Hw hd PH) OA) | exact (dp_tri_same _ _ _ _ _ _ _ _ _ (SS sA OA) PA)].
  - exists sB. split; [exact (wf_off_fwd _ _ _ _ _ K (Hw hd PH) OB) | exact (dp_tri_same _ _ _ _ _ _ _ _ _ (SS sB OB) PB)].
Qed.
