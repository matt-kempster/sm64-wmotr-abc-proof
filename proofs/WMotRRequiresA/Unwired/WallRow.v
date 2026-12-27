(* ======================================================================= *)
(* WallRow.v -- what a terrain object's load does to the floors and walls   *)
(* HoldMore and BuddyEnv name, from SurfMore.SM.                            *)
(*   lst_sep    right after the clear no node is on two lists               *)
(*   on_cases   a surface on a list afterwards is an old one, unchanged, or *)
(*              a triangle of a box or a lid                                *)
(*   wall_new   on the strip's or the entry's wall list a new one is out of *)
(*              reach: a lid's is level, so no wall; of the boxes only the  *)
(*              wing cap box is in the entry's cell, and it ends below 2500 *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals Lra.
From compcert Require Import Coqlib Integers Floats Values AST Cop Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor surface_load surface_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight HeightFloatSteps FloorBound.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PoleFloat.
From SM64.Proofs.WMotRRequiresA Require Import SurfLists SurfLeaves SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidSurf SurfWhich SurfFull SurfPut SurfRel.
From SM64.Proofs.WMotRRequiresA.Unwired Require SurfMore WallOff SepWalk BoxCells HoldMore BuddyEnv EnvStage FloorTop.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module CM := SM64.Proofs.Interp.CMem.
Local Opaque CM.load.
Module HM := HoldMore.
Module SL := surface_load.
Module OW := ObjWorld.

Lemma lst_sep : forall ge m, SurfMore.LST ge m -> SEP ge m.
Proof.
  intros ge m (P & no & so & bnp & bsp & bna & bsa & bdp & LY & _ & Snp & _ & _ & _ & Sdp & Ls) b1 b2 P1 no1 S1 S2 L1.
  rewrite Snp in S1. injection S1 as <-. rewrite Sdp in S2. injection S2 as <-.
  pose proof (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Ls) as L0. rewrite L0 in L1. injection L1 as <- <-.
  apply (SepWalk.sep_empty ge P no so bdp m OW.NN OW.NS); [ | exact (l_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Ls) | exact (l_lo _ _ _ _ _ _ _ _ _ _ _ _ _ Ls) ].
  split; [ unfold FloorList.part_ids; cbn [In]; first [ left; reflexivity | right; left; reflexivity ] | exact Sdp ].
Qed.

Section W.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Variables m m' : mem.
Hypothesis O : OW.obj_w G bm m.
Hypothesis O' : OW.obj_w G bm m'.
Hypothesis Sp : SEP G m.
Hypothesis R : WR G m m'.

Lemma same_ld : forall P so i ch d, 0 <= Ptrofs.unsigned so -> Ptrofs.unsigned so + 110400 <= 4294967295 -> 0 <= i < 2300 -> same_slot P so m m' i ->
  0 <= d -> d + size_chunk ch <= 48 -> Mem.load ch m' P (Ptrofs.unsigned so + 48 * i + d) = Mem.load ch m P (Ptrofs.unsigned so + 48 * i + d).
Proof.
  intros P so i ch d H0 H1 Hi K D0 D1. pose proof (size_chunk_pos ch) as Hc. pose proof (K ch d D0 D1) as E. cbn [Mem.loadv] in E.
  rewrite Ptrofs.add_unsigned in E. rewrite !(Ptrofs.unsigned_repr) in E by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia).
  exact E.
Qed.
Lemma on_cases : forall id bp z hd s, In id FloorList.part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m' bp z = Some hd -> on_list m' hd s ->
  exists P so i, 0 <= Ptrofs.unsigned so /\ Ptrofs.unsigned so + 110400 <= 4294967295 /\ 0 <= i < 2300 /\ s = slot P so i
    /\ ((exists hd0, Mem.load Mint32 m bp z = Some hd0 /\ on_list m hd0 s /\ same_slot P so m m' i) \/ fresh P so m' z s).
Proof.
  intros id bp z hd s I Sb L Ol.
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & _ & (bsp & Ssp & Lsp) & (bnp & Snp & Lnp) & LY & _). clear C.
  destruct O' as (p2 & l2 & fl2 & gol2 & gmo2 & sdp2 & gdi2 & rs2 & fs2 & _ & _ & _ & _ & _ & _ & _ & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P2 & no2 & so2 & _ & (bsp2 & Ssp2 & Lsp2) & (bnp2 & Snp2 & Lnp2) & _ & Wk). clear C.
  destruct (linkorder_resolves_symbol lp SL.prog SL._gDynamicSurfacePartition _ (linked12_LO_surface_load lp H12) eq_refl) as (bdp & Sdp).
  pose proof (lay no so LY) as Hl.
  destruct (R bnp bsp bdp P no so LY Snp Ssp Sdp Lnp Lsp) as (Mn & Ms & Cs).
  rewrite Snp in Snp2. injection Snp2 as <-. rewrite Ssp in Ssp2. injection Ssp2 as <-. rewrite Mn in Lnp2. injection Lnp2 as <- <-. rewrite Ms in Lsp2. injection Lsp2 as <-.
  destruct (Wk id bp z hd I Sb L) as (l & Sw & Fa). destruct (swalk_nl P no ltac:(lia) m' _ _ _ Sw) as (ns & N).
  pose proof (on_nl P no ltac:(lia) m' hd ns l N s Ol) as Is.
  rewrite Forall_forall in Fa. destruct (Fa s Is) as (o & Es & Ip & _). unfold OW.in_sp, OW.in_slot in Ip. rewrite !andb_true_iff in Ip. destruct Ip as (((I1 & I2) & I3) & _).
  apply Z.leb_le in I1. apply Z.ltb_lt in I2. apply Z.eqb_eq in I3. change OW.SP_SPAN with 110400 in I2. change OW.SURF_SZ with 48 in I3.
  assert (Ei : exists i, 0 <= i < 2300 /\ Ptrofs.unsigned o = Ptrofs.unsigned so + 48 * i).
  { exists ((Ptrofs.unsigned o - Ptrofs.unsigned so) / 48). pose proof (Z.div_mod (Ptrofs.unsigned o - Ptrofs.unsigned so) 48 ltac:(lia)). lia. }
  destruct Ei as (i & Hi & Eo). assert (Eq : s = slot P so i) by (rewrite Es; unfold slot; rewrite <- Eo, Ptrofs.repr_unsigned; reflexivity).
  exists P, so, i. split; [ lia | split; [ lia | split; [ exact Hi | split; [ exact Eq | ] ] ] ].
  destruct (Cs id bp z s (conj I Sb) (ex_intro _ hd (ex_intro _ ns (ex_intro _ l (conj L (conj N Is)))))) as [((hd0 & ns0 & ss0 & L0 & N0 & I0) & K) | (_ & Fr)]; [ left | right; exact Fr ].
  exists hd0. split; [ exact L0 | split; [ exact (nl_on P no ltac:(lia) m hd0 ns0 ss0 N0 s I0) | exact (K i Hi Eq) ] ].
Qed.

(* ---- 1. the floors ---- *)
Theorem flr_row : (forall X Z f Ys z, FloorTop.ctop X Z f Ys z G m -> FloorTop.ctop X Z f Ys z G m') -> BuddyEnv.flr1 G m -> BuddyEnv.flr1 G m'.
Proof.
  intros Tc (B & Tp & Te). split; [ | exact (conj (Tc _ _ _ _ _ Tp) (Tc _ _ _ _ _ Te)) ]. intros hd s (id & bp & zz & xx & I & Sb & Rz & Rx & Ld) Ol So. cbn [Mem.loadv] in Ld.
  destruct (on_cases id bp _ hd s I Sb Ld Ol) as (P & so & i & H0 & H1 & Hi & Es & [(hd0 & L0 & O0 & K) | Fr]).
  - apply (EnvStage.ke_level m m' s); [ exists P, (Ptrofs.repr (Ptrofs.unsigned so + 48 * i)); split; [ exact Es | exact K ] | ].
    refine (B hd0 s _ O0 _); [ exists id, bp, zz, xx; exact (conj I (conj Sb (conj Rz (conj Rx L0)))) | ].
    rewrite Es in So |- *. unfold slot, sobj in *. rewrite <- (K Mint32 44 ltac:(lia) ltac:(cbn [size_chunk]; lia)). exact So.
  - exfalso. destruct Fr as (j & t & cx & cz & Hj & Ej & _ & _ & _ & _ & b & o & Lo). rewrite Ej in So. unfold slot, sobj in So. cbn [Mem.loadv] in So.
    rewrite Ptrofs.add_unsigned in So. rewrite !(Ptrofs.unsigned_repr) in So by (change Ptrofs.max_unsigned with 4294967295; rewrite ?Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia); lia).
    rewrite Lo in So. discriminate So.
Qed.

(* ---- 2. the walls ---- *)
Lemma tcls_3 : forall t, 0 <= tcls t <= 2.
Proof. intros t. unfold tcls, cls. repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia. Qed.
Lemma lvl_no : forall c t, nears c t -> c 3 = 1 -> big t -> ty1 t = ty2 t -> ty2 t = ty3 t -> tcls t <> 2.
Proof.
  intros c t ((X1 & Y1 & Z1) & (X2 & Y2 & Z2) & (X3 & Y3 & Z3)) C3 Bg E1 E2. unfold SurfRead.near in *. rewrite C3 in *.
  apply level_off; [ exact E1 | exact E2 | unfold ka | unfold kb | unfold kc | exact Bg ]; apply (cross_22 500); lia.
Qed.
Lemma fresh_miss : forall P so s c0 x y z r, 0 <= Ptrofs.unsigned so /\ Ptrofs.unsigned so + 110400 <= 4294967295 -> c0 = HM.C_STRIP \/ c0 = HM.C_ENTRY ->
  fresh P so m' c0 s -> F32 y = true -> (c0 = HM.C_ENTRY -> (2500 <= R2 y)%R) -> WallOff.smiss m' s x y z r.
Proof.
  intros P so s c0 x y z r Hs Hc (i & t & cx & cz & Hi & Es & T & Sn & Ez & (gx & gy & gz & c & Nr & C3 & C2 & Ge) & _) Fy Hy.
  pose proof (tcls_3 t) as T3. pose proof Sn as (Rx & Rz & _).
  assert (Q : tcls t = 2 /\ (c0 = HM.C_STRIP /\ cx = 11 /\ cz = 12 \/ c0 = HM.C_ENTRY /\ cx = 7 /\ cz = 7)).
  { change HM.C_STRIP with 4888 in *. change HM.C_ENTRY with 2872 in *. lia. }
  destruct Q as (T2 & Q). destruct Ge as [(I & C0 & C1) | (_ & _ & _ & E1 & E2)]; [ | destruct (lvl_no c t Nr C3 (t_big _ _ _ _ _ _ T) E1 E2 T2) ].
  destruct (BoxCells.box_cells gx gy gz c t cx cz I C0 C2 C3 Nr Sn) as (N1 & N2).
  destruct Q as [(_ & Q) | (E0 & Q)]; [ destruct (N1 Q) | ]. specialize (N2 Q). injection N2 as -> -> ->. rewrite Es.
  apply (SepWalk.high_miss P so m' i t _ c y x z r Hi Hs T Nr ltac:(lia) ltac:(lia) Fy).
  eapply Rlt_le_trans; [ | exact (Hy E0) ]. apply IZR_lt. lia.
Qed.
Lemma old_miss : forall P so i x y z r, 0 <= Ptrofs.unsigned so -> Ptrofs.unsigned so + 110400 <= 4294967295 -> 0 <= i < 2300 -> same_slot P so m m' i ->
  WallOff.smiss m (slot P so i) x y z r -> WallOff.smiss m' (slot P so i) x y z r.
Proof.
  intros P so i x y z r H0 H1 Hi K H b o Es. destruct (H b o Es) as (Rg & w & Rw & J). split; [ exact Rg | ]. exists w. split; [ | exact J ].
  assert (Eo : b = P /\ Ptrofs.unsigned o = Ptrofs.unsigned so + 48 * i).
  { unfold slot in Es. inversion Es. split; [ reflexivity | ]. apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia. }
  destruct Eo as (-> & EU). rewrite EU in Rw |- *. unfold WallOff.rd_wf in *. rewrite !CM.load_eq in Rw |- *.
  rewrite !(same_ld P so i _ _ H0 H1 Hi K) by (cbn [size_chunk]; lia). exact Rw.
Qed.
Lemma wall_new : forall c0 hd s x y z r, c0 = HM.C_STRIP \/ c0 = HM.C_ENTRY -> HM.wall_hd G m' c0 hd -> on_list m' hd s ->
  F32 y = true -> (c0 = HM.C_ENTRY -> (2500 <= R2 y)%R) ->
  (forall hd0, HM.wall_hd G m c0 hd0 -> on_list m hd0 s -> WallOff.smiss m s x y z r) -> WallOff.smiss m' s x y z r.
Proof.
  intros c0 hd s x y z r Hc (id & bp & I & Sb & L) Ol Fy Hy H.
  destruct (on_cases id bp c0 hd s I Sb L Ol) as (P & so & i & H0 & H1 & Hi & Es & [(hd0 & L0 & O0 & K) | Fr]).
  - pose proof (H hd0 (ex_intro _ id (ex_intro _ bp (conj I (conj Sb L0)))) O0) as S. rewrite Es in S |- *. exact (old_miss P so i x y z r H0 H1 Hi K S).
  - exact (fresh_miss P so s c0 x y z r (conj H0 H1) Hc Fr Fy Hy).
Qed.
Lemma ne_cells : HM.C_STRIP <> HM.C_ENTRY.
Proof. vm_compute. discriminate. Qed.
Theorem wall_row : (HM.off_at G m HM.C_STRIP HM.at_strip -> HM.off_at G m' HM.C_STRIP HM.at_strip)
  /\ (HM.off_at G m HM.C_ENTRY HM.at_gate -> HM.off_at G m' HM.C_ENTRY HM.at_gate) /\ (HM.his_walls G m -> HM.his_walls G m').
Proof.
  split; [ | split ]; intros H hd s x y z r Wh Ol A1 A2 A3 A4.
  - apply (wall_new _ hd s x y z r (or_introl eq_refl) Wh Ol A2 (fun E => False_ind _ (ne_cells E))). intros hd0 W0 O0. exact (H hd0 s x y z r W0 O0 A1 A2 A3 A4).
  - apply (wall_new _ hd s x y z r (or_intror eq_refl) Wh Ol A2); [ | intros hd0 W0 O0; exact (H hd0 s x y z r W0 O0 A1 A2 A3 A4) ].
    intros _. unfold HM.at_gate in A1. apply andb_prop in A1 as (_ & A1). destruct (WMotRWorld.PoleContact.f32_ofint 2500 ltac:(lia)) as (V & Fv).
    apply (PoleFloat.cmp_ge_true _ _ A2 Fv) in A1. unfold fi in A1. rewrite V in A1. exact A1.
  - apply (wall_new _ hd s x y z r (or_introl eq_refl) Wh Ol A2 (fun E => False_ind _ (ne_cells E))). intros hd0 W0 O0. exact (H hd0 s x y z r W0 O0 A1 A2 A3 A4).
Qed.
End W.
