(* ======================================================================= *)
(* SurfWhich.v -- WHICH list add_surface_to_cell puts a surface on, and that *)
(* it touches no other list (SurfLeaves.cell_run says neither).             *)
(*   cls ny     0 floors, 1 ceilings, 2 walls: the code's test of normal.y   *)
(*   sep1       a node of a dynamic list is on no other list (static lists   *)
(*              may share nodes with each other: nothing is asked).  The     *)
(*              new node goes behind an old one, so without this a second    *)
(*              list sharing that node would grow too                        *)
(*   put        one node more on list j of the dynamic partition, holding s;  *)
(*              every other list has the same nodes and surfaces             *)
(*   cell_which add_surface_to_cell is a put on list 48 cz + 3 cx + cls ny,   *)
(*              and leaves the X-projection flag as the wall test says       *)
(*   put_sep    a put keeps sep1                                             *)
(* sep1 is NOT yet a clause of EX (empty dynamic lists, so the clear, give it)*)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WallProj.
Import ListNotations.
Local Open Scope Z_scope.

Definition cls (ny : float32) : Z :=
  if Float.cmp Cgt (Float.of_single ny) k01 then 0 else if Float.cmp Clt (Float.of_single ny) (Float.neg k01) then 1 else 2.
Definition wfl (ny nx : float32) : bool := (cls ny =? 2) && xflag nx.
Lemma cls_rng : forall ny, 0 <= cls ny < 3.
Proof. intros. unfold cls. destruct (Float.cmp Cgt _ _); [ lia | ]. destruct (Float.cmp Clt _ _); lia. Qed.
Lemma cls_wall : forall ny, cls ny = 2 -> on_wall ny.
Proof.
  intros ny H. unfold cls in H. destruct (Float.cmp Cgt _ _) eqn:A; [ lia | ]. destruct (Float.cmp Clt _ _) eqn:B; [ lia | ]. exact (conj A B).
Qed.
(* the flags byte of an object's surface: DYNAMIC (1), and 8 for the X projection *)
Definition fl8 (b : bool) : val := Vint (Int.repr (if b then 9 else 1)).

Section W.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis Fnode : is_fn ge SL._alloc_surface_node SL.f_alloc_surface_node.
Notation nlP := (nl P no).
Notation ph := (phead ge).
Notation sf i := (Vptr P (Ptrofs.repr (S0 + 48 * i))).
Local Notation placeP := (place P no bdp).
Local Notation place_nextP := (place_next ge P no so bdp Sdp).
Local Notation m4_lowP := (m4_low P no so LY bna).
Local Notation m4_placeP := (m4_place ge P no so LY bna bsa Sna Ssa bdp Sdp Gl).
Local Notation ph_neP := (ph_ne ge P bna bsa Sna Ssa Gl).

Definition sep1 (m : mem) : Prop := forall id bp z hd ns ss id' bp' z' hd' ns' ss' y,
  ph id bp -> Mem.load Mint32 m bp z = Some hd -> nlP m hd ns ss ->
  ph id' bp' -> bp' = bdp -> Mem.load Mint32 m bp' z' = Some hd' -> nlP m hd' ns' ss' -> In y ns -> In y ns' -> bp = bp' /\ z = z'.
Definition put (m m' : mem) (n j : Z) (s : val) : Prop := forall id bp z hd', ph id bp -> Mem.load Mint32 m' bp z = Some hd' ->
  exists hd ns ss ns' ss', Mem.load Mint32 m bp z = Some hd /\ nlP m hd ns ss /\ nlP m' hd' ns' ss'
    /\ ((bp = bdp /\ z = 8 * j /\ (forall y, In y ns' -> In y ns \/ y = N0 + 8 * n) /\ (forall x, In x ss' -> In x ss \/ x = s))
        \/ (ns' = ns /\ ss' = ss)).

Lemma put_sep : forall m m' n a j s, part_ok ge P no so m n a -> sep1 m -> put m m' n j s -> sep1 m'.
Proof.
  intros m m' n a j s PO D U id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp L K Hp' Ed L' K' I I'.
  destruct (U _ _ _ _ Hp L) as (h1 & n1 & s1 & n2 & s2 & A1 & A2 & A3 & A4). destruct (nl_det _ _ _ _ _ _ K _ _ A3) as (<- & <-).
  destruct (U _ _ _ _ Hp' L') as (h1' & n1' & s1' & n2' & s2' & B1 & B2 & B3 & B4). destruct (nl_det _ _ _ _ _ _ K' _ _ B3) as (<- & <-).
  destruct (PO _ _ _ _ Hp A1) as (x1 & x2 & C1 & C2 & _). destruct (nl_det _ _ _ _ _ _ A2 _ _ C1) as (-> & ->).
  destruct (PO _ _ _ _ Hp' B1) as (x1' & x2' & C1' & C2' & _). destruct (nl_det _ _ _ _ _ _ B2 _ _ C1') as (-> & ->).
  assert (T : In y n1 -> In y n1' -> bp = bp' /\ z = z') by (intros J J'; exact (D _ _ _ _ _ _ _ _ _ _ _ _ y Hp A1 A2 Hp' Ed B1 B2 J J')).
  destruct A4 as [(-> & -> & A5 & _) | (-> & ->)], B4 as [(-> & -> & B5 & _) | (-> & ->)].
  - split; reflexivity.
  - destruct (A5 y I) as [J | ->]; [ exact (T J I') | ]. specialize (C2' _ I'). lia.
  - destruct (B5 y I') as [J | ->]; [ exact (T I J) | ]. specialize (C2 _ I). lia.
  - exact (T I I').
Qed.

Lemma cell_put : forall m m1 m2 mf m4 m5 m6 n i j B o q, 0 <= n < 7000 -> lo <= n -> 0 <= i < 2300 -> 0 <= j < 768 ->
  part_ok ge P no so m n 2300 -> dyn_lo P no bdp m lo -> sep1 m ->
  Mem.store Mint32 m bna 0 (Vint (Int.add (Int.repr n) (Int.repr 1))) = Some m1 ->
  Mem.store Mint32 m1 P (N0 + 8 * n) (Vint Int.zero) = Some m2 ->
  (mf = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mf) ->
  Mem.store Mint32 mf P (N0 + 8 * n + 4) (sf i) = Some m4 ->
  Mem.load Mint32 m4 B (Ptrofs.unsigned o) = Some q ->
  Mem.store Mint32 m4 P (N0 + 8 * n) q = Some m5 ->
  Mem.store Mint32 m5 B (Ptrofs.unsigned o) (Vptr P (Ptrofs.repr (N0 + 8 * n))) = Some m6 ->
  placeP m (8 * j) B o ->
  put m m6 n j (sf i).
Proof.
  intros m m1 m2 mf m4 m5 m6 n i j B o q Hn Hln Hi Hj PO DL D S1 S2 SF S4 Lq S5 S6 PL.
  pose proof (lay no so LY) as Hl. pose proof (lay0 no so LY) as Hl0. pose proof (dyn_ph ge bdp Sdp) as Dph.
  destruct (cell_mem ge P no so LY bna bsa Sna Ssa bdp Sdp Gl lo Hlo m m1 m2 mf m4 m5 m6 n i j B o q Hn Hln Hi Hj PO DL S1 S2 SF S4 Lq S5 S6 PL) as (_ & _ & Pg).
  pose proof (m4_lowP m m1 m2 mf m4 n i (sf i) Hn Hi S1 S2 SF S4) as K4. pose proof (Gl _ _ Sna) as NaP.
  destruct (ph_neP _ _ Dph) as (D1 & _ & _).
  intros id bp z hd' Hp L6. destruct (Pg _ _ _ _ Hp L6) as (hd & ns & ss & ns' & ss' & L & K & K' & I1 & I2 & _ & _).
  destruct (ph_neP _ _ Hp) as (E1 & E2 & _).
  destruct (PO _ _ _ _ Hp L) as (x1 & x2 & C1 & C2 & _). destruct (nl_det _ _ _ _ _ _ K _ _ C1) as (-> & ->). clear C1.
  assert (Q : (bp = bdp /\ z = 8 * j) \/ ~ (bp = bdp /\ z = 8 * j)) by (destruct (eq_block bp bdp); [ destruct (Z.eq_dec z (8 * j)); [ left; split; assumption | ] | ]; right; intros (? & ?); contradiction).
  destruct Q as [(-> & ->) | Nz].
  { exists hd, ns, ss, ns', ss'. split; [ exact L | split; [ exact K | split; [ exact K' | left ] ] ].
    split; [ reflexivity | split; [ reflexivity | split ] ].
    - intros y J. destruct (I1 y J) as [J' | R]; [ left; exact J' | ].
      destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K' _ J)) as (k & Kk & ->). right. lia.
    - intros x J. destruct (I2 x J) as [J' | <-]; [ left; exact J' | right; reflexivity ]. }
  (* another head: the same word, and the place is not one of its nodes *)
  assert (Eh : hd' = hd).
  { assert (Al : (4 | z)) by (exact (proj2 (Mem.load_valid_access _ _ _ _ _ L6))).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S6) in L6.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S5) in L6 by (left; exact E1). rewrite K4 in L6 by (first [ exact E2 | left; exact E1 ]). congruence.
    - destruct PL as [(-> & Eo) | (-> & _)]; [ | left; exact E1 ]. destruct (eq_block bp bdp) as [-> | Nb]; [ right | left; exact Nb ].
      rewrite Eo. destruct Al as (q0 & ->). cbn [size_chunk]. assert (q0 * 4 <> 8 * j) by (intro E; apply Nz; split; [ reflexivity | exact E ]). lia. }
  subst hd'.
  assert (K6 : nlP m6 hd ns ss).
  { apply (nl_ext P no m); [ exact K | ]. intros y I. specialize (C2 _ I).
    destruct (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K _ I)) as (k & Kk & Ek).
    assert (Nd : B <> P \/ y <> Ptrofs.unsigned o).
    { destruct PL as [(-> & _) | (-> & h0 & n0 & s0 & Lh & K0 & I0)]; [ left; exact D1 | right ]. intros ->.
      destruct (D _ _ _ _ _ _ _ _ _ _ _ _ _ Hp L K Dph eq_refl Lh K0 I I0) as (-> & ->). apply Nz. split; reflexivity. }
    assert (Do : B <> P \/ exists k0, 0 <= k0 < 7000 /\ Ptrofs.unsigned o = N0 + 8 * k0).
    { destruct PL as [(-> & _) | (-> & h0 & n0 & s0 & Lh & K0 & I0)]; [ left; exact D1 | right ].
      exact (proj1 (in_np_iff no Hl0 _) (nl_np _ _ _ _ _ _ K0 _ I0)). }
    assert (Ko : forall d, 0 <= d <= 4 -> Mem.load Mint32 m6 P (y + d) = Mem.load Mint32 m P (y + d)).
    { intros d Hd. rewrite (Mem.load_store_other _ _ _ _ _ _ S6).
      - rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; left; cbn [size_chunk]; lia).
        apply K4; [ congruence | right; cbn [size_chunk]; lia ].
      - destruct Nd as [Nb | Ny]; [ left; congruence | ]. destruct Do as [Nb | (k0 & Kk0 & Eo)]; [ left; congruence | ].
        right. cbn [size_chunk]. lia. }
    split; [ pose proof (Ko 0 ltac:(lia)) as Q0; rewrite Z.add_0_r in Q0; exact Q0 | exact (Ko 4 ltac:(lia)) ]. }
  exists hd, ns, ss, ns, ss. split; [ exact L | split; [ exact K | split; [ exact K6 | right; split; reflexivity ] ] ].
Qed.

Theorem cell_which : forall m t m' vr n i cx cz ny nx b0, 0 <= n < OW.NP_CAP -> lo <= n -> 0 <= i < OW.SP_CAP -> 0 <= cx < 16 -> 0 <= cz < 16 ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n)) ->
  part_ok ge P no so m n OW.SP_CAP -> dyn_lo P no bdp m lo -> sep1 m ->
  Mem.load Mfloat32 m P (S0 + 48 * i + 28) = Some (Vsingle nx) -> Mem.load Mfloat32 m P (S0 + 48 * i + 32) = Some (Vsingle ny) ->
  Mem.load Mint8signed m P (S0 + 48 * i + 4) = Some (fl8 b0) ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface_to_cell)
    [Vint (Int.repr 1); Vint (Int.repr cx); Vint (Int.repr cz); sf i] t m' vr ->
  put m m' n (48 * cz + 3 * cx + cls ny) (sf i) /\ Mem.load Mint8signed m' P (S0 + 48 * i + 4) = Some (fl8 (wfl ny nx || b0)).
Proof.
  intros m t m' vr n i cx cz ny nx b0 Hn Hln Hi Hx Hz L1 L2 PO DL D Lnx Lny Lfl H. pose proof (lay no so LY) as Hl. unfold OW.NP_CAP in Hn. unfold OW.SP_CAP in *.
  destruct (ph_neP _ _ (dyn_ph ge bdp Sdp)) as (D1 & D2 & D3). pose proof (Gl _ _ Sna) as NaP. pose proof (cls_rng ny) as Hli.
  fstart SL.f_add_surface_to_cell.
  stp. stp. stp. intros vres m2 (b & fd & t1 & F1 & F2 & EV). rewrite (Fnode _ _ F1 F2) in EV. clear F1 F2 b fd.
  apply (alloc_node_run ge Hcenv P no so LY bnp bna Snp Sna _ _ _ _ n Hn L1 L2) in EV as (-> & m1 & S1 & S2).
  assert (T2 : forall ch d, 0 <= d -> Mem.load ch m2 P (S0 + 48 * i + d) = Mem.load ch m P (S0 + 48 * i + d)).
  { intros ch d Hd. rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; right; cbn [size_chunk]; lia).
    apply (Mem.load_store_other _ _ _ _ _ _ S1). left. congruence. }
  rewrite <- T2 in Lnx, Lny, Lfl by lia. clear T2.
  stp.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ exists sd, lsub (KL P no so n i cx cz sd (cls ny)) L
    /\ (mm = m2 \/ exists w, Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mm)
    /\ Mem.load Mint8signed mm P (S0 + 48 * i + 4) = Some (fl8 (wfl ny nx || b0))).
  { Ltac fcm f := let v := fresh "v" in let E := fresh "E" in intros v E; change (Some (Val.of_bool f) = Some v) in E; injection E as <-.
    Ltac bch := change (Val.of_bool true) with (Vint Int.one); change (Val.of_bool false) with (Vint Int.zero); evs.
    unfold wfl, cls, xflag.
    stp. stp. ldk. evs. stp. fcm (Float.cmp Cgt (Float.of_single ny) k01).
    destruct (Float.cmp Cgt (Float.of_single ny) k01) eqn:C1; bch.
    - repeat stp. rewrite !sext_small by lia. unfold KL. split; [ reflexivity | ]. exists (Int.repr 1). split; [ known | split; [ left; reflexivity | exact Lfl ] ].
    - stp. stp. ldk. evs. stp. intros r0 E0. change (Some (Vfloat (Float.neg k01)) = Some r0) in E0. injection E0 as <-.
      fcm (Float.cmp Clt (Float.of_single ny) (Float.neg k01)).
      destruct (Float.cmp Clt (Float.of_single ny) (Float.neg k01)) eqn:C2; bch.
      + repeat stp. rewrite !sext_small by lia. intros v1 E1.
        change (Some (Vint (Int.neg (Int.repr 1))) = Some v1) in E1. injection E1 as <-. evs.
        unfold KL. split; [ reflexivity | ]. eexists _. split; [ known | split; [ left; reflexivity | exact Lfl ] ].
      + stp. stp. stp. stp. rewrite !sext_small by lia.
        apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m2 /\ lsub (KL P no so n i cx cz (Int.repr 0) 2 ++ [ (SL._t'2, Val.of_bool (xflag nx)) ]) L).
        { stp. stp. ldk. evs. stp. intros r2 E2. change (Some (Vfloat (Float.neg k707)) = Some r2) in E2. injection E2 as <-.
          fcm (Float.cmp Clt (Float.of_single nx) (Float.neg k707)). unfold xflag.
          destruct (Float.cmp Clt (Float.of_single nx) (Float.neg k707)) eqn:C3; bch.
          - stp. unfold KL. cbn [app orb]. split; [ reflexivity | split; [ reflexivity | known ] ].
          - stp. stp. ldk. evs. stp. fcm (Float.cmp Cgt (Float.of_single nx) k707). cbn [orb].
            destruct (Float.cmp Cgt (Float.of_single nx) k707) eqn:C4; bch; intros r5 E5; vm_compute in E5; injection E5 as <-;
              unfold KL; cbn [app]; (split; [ reflexivity | split; [ reflexivity | known ] ]). }
        intros o L mm (-> & -> & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). unfold KL; cbn [app].
        change (2 =? 2) with true. fold (xflag nx). destruct (xflag nx); cbn [andb orb];
          [ change (Val.of_bool true) with (Vint Int.one) | change (Val.of_bool false) with (Vint Int.zero) ]; evs; stp; evs.
        * stp. stp. ldk. evs. stp. split; [ reflexivity | ]. evs.
          assert (Ew : forall w mm, w = Vint (Int.repr 9) -> Mem.store Mint8signed m2 P (S0 + 48 * i + 4) w = Some mm ->
             Mem.load Mint8signed mm P (S0 + 48 * i + 4) = Some (fl8 true)).
          { intros w mm -> S. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity. }
          intros rs Es. vm_compute in Es. injection Es as <-. intros w S3. ofs S3.
          match type of S3 with Mem.store _ _ _ _ ?x = _ => replace x with (Vint (Int.repr 9)) in S3 by (destruct b0; vm_compute; reflexivity) end.
          unfold KL. split; [ reflexivity | ].
          exists (Int.repr 0). split; [ known | split; [ right; eexists; exact S3 | exact (Ew _ _ eq_refl S3) ] ].
        * stp. unfold KL. split; [ reflexivity | ]. exists (Int.repr 0). split; [ known | split; [ left; reflexivity | exact Lfl ] ]. }
  intros o L mf (-> & sd & Sb & SF & Lfm). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KL.
  set (flv := fl8 (wfl ny nx || b0)) in *. set (li := cls ny) in *. clearbody flv li. clear Lnx Lny Lfl.
  (* the priority, and the node's surface *)
  stp. stp. stp. intros v Lv. apply load_s16 in Lv. stp.
  destruct Lv as [-> | (iv & -> & _)]; [ evs; intros v Ev; discriminate Ev | ]. evs.
  stp. stp. split; [ reflexivity | ]. evs. intros m4 S4. ofs S4.
  (* the head cell *)
  stp. stp. stp. intros b Eb. rewrite Sdp in Eb. injection Eb as <-.
  set (j := 48 * cz + 3 * cx + li).
  evs. match goal with |- context [Vptr bdp ?x] => assert (Ec : x = Ptrofs.repr (8 * j)) by (unfold padd; f_equal; ofsg; unfold j; lia); rewrite Ec; clear Ec end.
  (* the walk *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m4 /\ exists B o, placeP m (8 * j) B o /\
    lsub (KW P no so n i sd (Int.sign_ext 16 (Int.mul iv sd)) B o) L).
  { apply wp_loop with (I := fun L mm => mm = m4 /\ exists B o, placeP m (8 * j) B o /\
      lsub (KW P no so n i sd (Int.sign_ext 16 (Int.mul iv sd)) B o) L).
    { split; [ reflexivity | ]. exists bdp, (Ptrofs.repr (8 * j)). split; [ | unfold KW; known ].
      left. split; [ reflexivity | apply Ptrofs.unsigned_repr; unfold j; num ]. }
    intros L mm (-> & B & o & PL & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KW.
    stp. stp. stp. intros v Lv. stp.
    pose proof (Ptrofs.unsigned_range o) as Ro. change Ptrofs.modulus with 4294967296 in Ro.
    ofs Lv. rewrite Z.add_0_r in Lv. pose proof Lv as Lv0.
    rewrite (m4_placeP m m1 m2 mf m4 n i _ (8 * j) B o Hn Hi PO S1 S2 SF S4 PL) in Lv0.
    destruct (place_nextP _ _ _ _ _ _ _ PO PL Lv0) as [-> | (o1 & -> & PL1 & Ho1 & _)]; evs.
    - stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists B, o. split; [ exact PL | known ].
    - stp. stp. stp. stp. intros v1 Lv1. ofs Lv1. rewrite Z.add_0_r, Lv in Lv1. injection Lv1 as <-.
      stp. stp. intros v2 _. stp. stp. destruct v2 as [ | | | | | b2 o2 ]; evs; try exact I.
      intros v3 Lv3. apply load_s16 in Lv3. stp. destruct Lv3 as [-> | (iw & -> & _)]; [ evs; intros w Ew; discriminate Ew | ]. evs.
      stp. stp. match goal with |- context [if negb ?c then _ else _] => destruct c end; cbn [negb]; stp.
      + split; [ reflexivity | split; [ reflexivity | ] ]. exists B, o. split; [ exact PL | known ].
      + stp. intros v4 Lv4. ofs Lv4. rewrite Z.add_0_r, Lv in Lv4. injection Lv4 as <-.
        stp. split; [ reflexivity | ]. exists P, o1. split; [ exact PL1 | known ]. }
  intros o0 L mm (-> & -> & B & o & PL & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KW.
  pose proof (Ptrofs.unsigned_range o) as Ro. change Ptrofs.modulus with 4294967296 in Ro.
  stp. stp. stp. intros q Lq. ofs Lq. rewrite Z.add_0_r in Lq. stp.
  pose proof Lq as Lq0. rewrite (m4_placeP m m1 m2 mf m4 n i _ (8 * j) B o Hn Hi PO S1 S2 SF S4 PL) in Lq0.
  split; [ reflexivity | ].
  assert (Cq : forall K : val -> Prop, K q -> cst m4 q (tptr (Tstruct SL._SurfaceNode noattr)) (tptr (Tstruct SL._SurfaceNode noattr)) K).
  { intros K HK. destruct (place_nextP _ _ _ _ _ _ _ PO PL Lq0) as [-> | (o1 & -> & _)]; exact HK. }
  evs. apply Cq. intros m5 S5. ofs S5. rewrite Z.add_0_r in S5.
  stp. split; [ reflexivity | ]. evs. intros m6 S6. ofs S6. rewrite Z.add_0_r in S6. unfold Post; evs.
  split; [ exact (cell_put m m1 m2 mf m4 m5 m6 n i j B o q Hn Hln Hi ltac:(unfold j; lia) PO DL D S1 S2 SF S4 Lq S5 S6 PL) | ].
  rewrite (Mem.load_store_other _ _ _ _ _ _ S6).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S5) by (right; right; cbn [size_chunk]; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S4) by (right; right; cbn [size_chunk]; lia). exact Lfm.
  - destruct PL as [(-> & _) | (-> & h0 & n0 & s0 & Lh & K0 & I0)]; [ left; congruence | right; right ].
    destruct (proj1 (in_np_iff no (lay0 no so LY) _) (nl_np _ _ _ _ _ _ K0 _ I0)) as (k & Kk & ->). cbn [size_chunk]. lia.
Qed.
End W.
