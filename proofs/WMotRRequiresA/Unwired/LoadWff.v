(* LoadWff.v -- the surface clause FloorExec.Wff across a load (SurfObj.grew), for any mesh.                                        *)
(*   cell_back, cell_fwd   a cell's list after the load: the old surfaces and new slots, each old one still there                   *)
(*   old_ld                an old surface's bytes are unchanged                                                                      *)
(*   pool_off              what the regions must satisfy: P is no whole-block region, and a sized one is off both whole pools        *)
(*   wff_load              Wff after the load; HT is the new surfaces' type                                                          *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight Memory Maps Globalenvs.
From SM64.Generated Require surface_load surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FfComplete WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfXf SurfObj LidSurf.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.
Module SL := surface_load.

Section S.
Variable ge : genv.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Notation sf i := (Vptr P (Ptrofs.repr (S0 + 48 * i))).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp : block.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Variables (X : reg) (m m1 : mem) (n n' a a' : Z) (obj : val) (c : Z -> Z).
Hypothesis NX : forall z, ~ X P z.
Hypothesis Hn : 0 <= n /\ n' <= 7000.
Hypothesis Ha : 0 <= a /\ a' <= 2300.
Hypothesis L : lst ge P no so bnp bsp bna bsa bdp lo m n a.
Hypothesis Gr : grew ge P no so bnp bsp bna bsa bdp lo X m m1 n n' a a' obj c.

Lemma Ga : a <= a' /\ n <= n'.
Proof using Gr. destruct Gr as [A B _ _ _ _ _]. lia. Qed.
Lemma old_ld : forall i ch d, 0 <= i < a -> 0 <= d -> d + size_chunk ch <= 48 ->
  Mem.loadv ch m1 (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d))) = Mem.loadv ch m (Vptr P (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d))).
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr.
  intros i ch d Hi D1 D2. pose proof (lay no so LY) as Hl. pose proof Ga as (G1 & G2). pose proof (size_chunk_pos ch) as Sz. destruct Gr as [_ _ Fr _ _ _ _]. cbn [Mem.loadv].
  assert (E : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (S0 + 48 * i)) (Ptrofs.repr d)) = S0 + 48 * i + d).
  { rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
      rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia. }
  rewrite E. apply (fr_load _ _ _ _ _ _ Fr (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ L)).
  intros y Hy [[(E1 & _) | [(E1 & _) | [(_ & Q1) | [(k & Hk & (_ & Q1)) | [(_ & Q1) | (E1 & _)]]]]] | I1].
  - exact (Gl _ _ Sna (eq_sym E1)).
  - exact (Gl _ _ Ssa (eq_sym E1)).
  - lia.
  - lia.
  - lia.
  - exact (Gl _ _ Sdp (eq_sym E1)).
  - exact (NX _ I1).
Qed.

Lemma cell_back : forall id bp z hd', phead ge id bp -> Mem.load Mint32 m1 bp z = Some hd' ->
  exists hd, Mem.load Mint32 m bp z = Some hd /\ (forall s, on_list m1 hd' s -> (on_list m hd s /\ exists i, 0 <= i < a /\ s = sf i) \/ exists i, a <= i < a' /\ s = sf i)
    /\ (forall s, on_list m hd s -> on_list m1 hd' s).
Proof using LY L Gr.
  intros id bp z hd' Hp Lh. pose proof Gr as [_ _ _ Pg _ _ _].
  destruct (Pg id bp _ hd' Hp Lh) as (hd & ns & ss & ns' & ss' & Lh0 & K & K' & _ & I2 & _ & I4).
  exists hd. split; [ exact Lh0 | split ].
  - intros s OL. destruct (I2 s (on_nl _ _ (lay0 no so LY) _ _ _ _ K' s OL)) as [I | I]; [ left | right; exact I ].
    split; [ exact (nl_on _ _ (lay0 no so LY) _ _ _ _ K _ I) | ].
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L id bp _ hd Hp Lh0) as (ns0 & ss0 & K0 & _ & J).
    destruct (nl_det _ _ _ _ _ _ K _ _ K0) as (-> & ->). exact (J s I).
  - intros s OL. exact (nl_on _ _ (lay0 no so LY) _ _ _ _ K' _ (I4 s (on_nl _ _ (lay0 no so LY) _ _ _ _ K s OL))).
Qed.
Lemma ph_back : forall hd', part_head ge m1 hd' -> exists hd, part_head ge m hd
  /\ (forall s, on_list m1 hd' s -> (on_list m hd s /\ exists i, 0 <= i < a /\ s = sf i) \/ exists i, a <= i < a' /\ s = sf i).
Proof using LY L Gr.
  intros hd' (id & bp & o & Hi & Hs & Lh). cbn [Mem.loadv] in Lh. destruct (cell_back id bp _ hd' (conj Hi Hs) Lh) as (hd & L0 & B & _).
  exists hd. split; [ exists id, bp, o; auto | exact B ].
Qed.

(* the regions the lists must be off *)
Definition pool_off (vs : list (option val)) : Prop := forall b o s, In (b, o, s) (rregs vs) ->
  b <> P \/ match s with None => False | Some k => (Ptrofs.unsigned o + k <= N0 \/ N0 + 56000 <= Ptrofs.unsigned o) /\ (Ptrofs.unsigned o + k <= S0 \/ S0 + 110400 <= Ptrofs.unsigned o) end.
Lemma node_roff : forall vs z q, pool_off vs -> N0 <= z -> z + q <= N0 + 56000 -> roff vs P z q.
Proof using. intros vs z q H A B b o s I. destruct (H b o s I) as [K | K]; [ left; exact K | right ]. destruct s; [ lia | exact K ]. Qed.
Lemma slot_roff : forall vs i, pool_off vs -> 0 <= i < 2300 -> roff vs P (Ptrofs.unsigned (Ptrofs.repr (S0 + 48 * i))) 48.
Proof using LY.
  intros vs i H A b o s I. pose proof (lay no so LY) as Hl. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
  destruct (H b o s I) as [K | K]; [ left; exact K | right ]. destruct s; [ lia | exact K ].
Qed.
Lemma nl_off : forall vs v ns ss mm, pool_off vs -> Mem.valid_block mm P -> nl P no mm v ns ss -> wf_off mm vs v.
Proof using LY.
  intros vs v ns ss mm H V K. induction K as [| o ns s ss nx N A B C IH]; [ constructor | ].
  destruct (uadd no (lay0 no so LY) o N) as (U1 & U2). pose proof (OW.in_np_spec _ _ N) as R. change OW.SNODE_SZ with 8 in R. change OW.NP_SPAN with 56000 in R.
  apply wo_cons with nx; [ exact V | | | exact IH ].
  - intros d [-> | ->]; rewrite ?U1, ?U2; apply node_roff; solve [ exact H | lia ].
  - cbn [Mem.loadv]. rewrite U2. exact B.
Qed.
Lemma nl_wf : forall (A : block -> Prop) v ns ss mm, ~ A P -> Mem.valid_block mm P -> nl P no mm v ns ss -> wf_list mm A v.
Proof using LY.
  intros A v ns ss mm H V K. induction K as [| o ns s ss nx N A1 B C IH]; [ constructor | ].
  destruct (uadd no (lay0 no so LY) o N) as (U1 & U2). apply wf_cons with nx; [ exact V | exact H | | exact IH ].
  cbn [Mem.loadv]. rewrite U2. exact B.
Qed.

Hypothesis PG : Ple (Genv.genv_next ge) P.
Hypothesis Hpm : forall b z k p, Mem.valid_block m b -> Mem.perm m b z k p -> Mem.perm m1 b z k p.
Hypothesis HT : forall i, a <= i < a' -> Mem.load Mint16signed m1 P (S0 + 48 * i) = Some (Vint Int.zero).
(* the static partition's cells are neither the loader's nor X's *)
Hypothesis XS : forall bp z, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp -> ~ X bp z.
Lemma sf_u : forall i, 0 <= i < 2300 -> Ptrofs.unsigned (Ptrofs.repr (S0 + 48 * i)) = S0 + 48 * i.
Proof using LY. intros i H. pose proof (lay no so LY) as Hl. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma static_ld : forall bp ch z, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp -> Mem.load ch m1 bp z = Mem.load ch m bp z.
Proof using Sna Ssa Sdp Gl L Gr XS.
  intros bp ch z Hs. pose proof Gr as [_ _ Fr _ _ _ _]. apply (fr_load _ _ _ _ _ _ Fr (l_vp _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp (conj (or_introl eq_refl) Hs))).
  pose proof (Gl _ _ Hs) as NP.
  assert (D : forall g b, Genv.find_symbol ge g = Some b -> g <> surface_collision._gStaticSurfacePartition -> bp <> b).
  { intros g b Sg N E. subst b. exact (N (Genv.genv_vars_inj ge _ _ Sg Hs)). }
  intros y _ [[(E & _) | [(E & _) | [(E & _) | [(k & _ & (E & _)) | [(E & _) | (E & _)]]]]] | I]; try congruence.
  - exact (D _ _ Sna ltac:(vm_compute; discriminate) E).
  - exact (D _ _ Ssa ltac:(vm_compute; discriminate) E).
  - exact (D _ _ Sdp ltac:(vm_compute; discriminate) E).
  - exact (XS _ _ Hs I).
Qed.
Lemma dp_load : FfComplete.dp_lists ge m -> FfComplete.dp_lists ge m1.
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr XS.
  intros D cz cx Hz Hx. destruct (D cz cx Hz Hx) as (bp & hd & Hb & Lh & (sA & OA & PA) & (sB & OB & PB)).
  exists bp, hd. cbn [Mem.loadv] in *. rewrite (static_ld bp _ _ Hb). split; [ exact Hb | split; [ exact Lh | ] ].
  assert (Hp : phead ge surface_collision._gStaticSurfacePartition bp) by exact (conj (or_introl eq_refl) Hb).
  assert (Lh1 := Lh). rewrite <- (static_ld bp _ _ Hb) in Lh1. destruct (cell_back _ bp _ hd Hp Lh1) as (hd0 & L0 & _ & Fw). rewrite Lh in L0. injection L0 as <-.
  assert (K : forall s x1 z1 x2 z2 x3 z3, on_list m hd s -> FfComplete.dp_tri m s x1 z1 x2 z2 x3 z3 -> FfComplete.dp_tri m1 s x1 z1 x2 z2 x3 z3).
  { intros s x1 z1 x2 z2 x3 z3 O (bs & os & ty & fl & -> & T).
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp _ hd Hp Lh) as (ns & ss & Kl & _ & J). destruct (J _ (on_nl _ _ (lay0 no so LY) _ _ _ _ Kl _ O)) as (i & Hi & E). injection E as -> ->.
    exists P, (Ptrofs.repr (S0 + 48 * i)), ty, fl. split; [ reflexivity | ]. rewrite !(old_ld i _ _ Hi) by (cbn [size_chunk]; lia). exact T. }
  split; [ exists sA | exists sB ]; (split; [ apply Fw; assumption | apply K; assumption ]).
Qed.
Lemma sf_inj : forall b o i, Vptr b o = sf i -> b = P /\ o = Ptrofs.repr (S0 + 48 * i).
Proof using. intros b o i E. split; congruence. Qed.
Theorem wff_load : forall gp gp' vs, pool_off vs -> (forall b, gp b <> None -> gp' b <> None) -> Wff ge m gp 48 vs -> Wff ge m1 gp' 48 vs.
Proof using LY Sna Ssa Sdp Gl NX Hn Ha L Gr PG Hpm HT XS.
  intros gp gp' vs PO Hg (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8). pose proof Gr as [_ _ Fr _ St _ _]. pose proof (lay no so LY) as Hl.
  assert (V1 : Mem.valid_block m1 P) by exact (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ St).
  assert (gP : gp P <> None).
  { destruct (W8 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & Hb & Lh & (s & O & _) & _).
    destruct (W4 hd s ltac:(exists surface_collision._gStaticSurfacePartition, bp, (Ptrofs.repr (384 * 0 + 24 * 0)); exact (conj (or_introl eq_refl) (conj Hb Lh))) O) as (b & o & -> & _ & _ & _ & G).
    destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ L _ bp _ hd (conj (or_introl eq_refl) Hb) Lh) as (ns & ss & Kl & _ & J).
    destruct (J _ (on_nl _ _ (lay0 no so LY) _ _ _ _ Kl _ O)) as (i & Hi & E). injection E as -> _. exact G. }
  assert (NL : forall hd, part_head ge m1 hd -> exists ns ss, nl P no m1 hd ns ss).
  { intros hd (id & bp & o & Hi & Hs & Lh). destruct (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ St id bp _ hd (conj Hi Hs) Lh) as (ns & ss & K & _). exists ns, ss. exact K. }
  assert (SL1 : forall hd s, part_head ge m1 hd -> on_list m1 hd s -> exists i, 0 <= i < 2300 /\ s = sf i /\ (a <= i < a' \/ (0 <= i < a /\ exists hd0, part_head ge m hd0 /\ on_list m hd0 s))).
  { intros hd s H O. pose proof Ga as Ga0. destruct (ph_back hd H) as (hd0 & H0 & B). destruct (B s O) as [(O0 & i & Hi & E) | (i & Hi & E)]; exists i; (split; [ lia | split; [ exact E | ] ]); [ right | left; exact Hi ].
    split; [ exact Hi | exists hd0; exact (conj H0 O0) ]. }
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ exact W7 | exact (dp_load W8) ] ] ] ] ] ] ].
  - intros id sz Hi. destruct (W1 id sz Hi) as (b & Hs & Hr). exists b. split; [ exact Hs | ]. intros z Hz. exact (Hpm _ _ _ _ (Mem.perm_valid_block _ _ _ _ _ (Hr z Hz)) (Hr z Hz)).
  - intros id bp Hi Hs. destruct (W2 id bp Hi Hs) as (A & B). split; [ exact (Plt_Ple_trans _ _ _ A (proj1 Fr)) | exact B ].
  - intros hd H. destruct (NL hd H) as (ns & ss & K). exact (nl_off vs hd ns ss m1 PO V1 K).
  - intros hd s H O. destruct (SL1 hd s H O) as (i & Hi & -> & _). exists P, (Ptrofs.repr (S0 + 48 * i)). split; [ reflexivity | split; [ exact V1 | split; [ | split; [ exact (slot_roff vs i PO Hi) | exact (Hg _ gP) ] ] ] ].
    rewrite (sf_u i Hi). change Ptrofs.modulus with 4294967296. lia.
  - intros hd b o H O. destruct (SL1 hd _ H O) as (i & Hi & E & C). destruct (sf_inj _ _ _ E) as (-> & ->). unfold styp. rewrite (sf_u i Hi). destruct C as [C | (C & hd0 & H0 & O0)].
    + exists Int.zero. split; [ exact (HT i C) | vm_compute; tauto ].
    + destruct (W5 hd0 _ _ H0 O0) as (t & Lt & It). exists t. split; [ | exact It ]. rewrite (sf_u i Hi) in Lt.
      pose proof (old_ld i Mint16signed 0 C ltac:(lia) ltac:(cbn; lia)) as Q. cbn [Mem.loadv] in Q. rewrite Ptrofs.add_zero, (sf_u i Hi) in Q. rewrite Q. exact Lt.
  - intros hd H. split.
    + destruct (NL hd H) as (ns & ss & K). refine (nl_wf _ hd ns ss m1 _ V1 K). intros Q. unfold Plt, Ple in *. lia.
    + intros b o O. destruct (SL1 hd _ H O) as (i & _ & E & _). injection E as -> _. exact PG.
Qed.
End S.
