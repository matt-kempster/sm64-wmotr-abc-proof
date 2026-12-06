(* ======================================================================= *)
(* SquishData (GOAL 2, 2026-12-06): the world clause the INPUT_SQUISHED    *)
(* repair needs, `sq_data`, and what it buys at the squish test.           *)
(*                                                                          *)
(* The real update_mario_geometry_inputs (generated/mario.v) ORs           *)
(* INPUT_SQUISHED (0x40) into m->input when m->floor != NULL and           *)
(*   (m->floor->flags & 1  ||  (m->ceil && m->ceil->flags & 1))            *)
(*   && 0.0f <= d && d <= 150.0f,   d = m->ceilHeight - m->floorHeight     *)
(* (binary32; `squish_test` below is exactly the two comparisons).  Its    *)
(* floor is what find_floor reported at the s16 (x, z) of Mario's pos and  *)
(* its ceiling what find_ceil reported at the same s16 (x, z) (or NULL     *)
(* with height 20000).                                                      *)
(*                                                                          *)
(* sq_data, of a memory: every hit of a surface on a FLOOR list (slot 0 of *)
(* a cell of either partition) at an s16 (x, z) -- FloorHeight.ffl_hit16,  *)
(* find_floor_from_list's own test -- is                                   *)
(*   - a surface whose flags have bit 0 (SURFACE_FLAG_DYNAMIC) clear, and  *)
(*     the point (x, z, h) lies in a static floor slab (SquishGap.st_floors: *)
(*     one of WMotR's static floor triangles' x/z box, y-range +-1), or     *)
(*   - the point lies in an object floor slab (SquishGap.dyn_floors: a box *)
(*     / lid floor at its macro home, any yaw);                            *)
(* and the same for every hit on a CEILING list (slot 1; fcl_hit16 below,  *)
(* find_ceil_from_list's edge tests) with st_ceils / dyn_ceils.            *)
(* It reads only the partitions, the lists and the listed surfaces -- the *)
(* read set of AirMatch.floor_data -- and is x/z-POINTWISE: SquishGap's    *)
(* level fact is NOT x/z-independent (an object slab only clears the       *)
(* ceilings over its own x/z box), so a y-only clause would be false.      *)
(*                                                                          *)
(* PROVED here:                                                             *)
(*   - squish_test_false: a real gap outside [-1, 151] fails the binary32  *)
(*     test (monotone rounding; no error bound needed);                     *)
(*   - sq_guard_false: under sq_data, any (floor hit, ceiling hit or        *)
(*     NULL/20000) pair at one s16 (x, z) with a dynamic flag on either    *)
(*     side fails the test (SquishGap.wmotr_squish_gap);                    *)
(*   - sq_data_back: sq_data survives any step whose lists are old lists   *)
(*     (or emptied) over unchanged surfaces; instances sq_data_keep2 (the  *)
(*     footprint keepers' shape, FfWorld.floor_data_keep2's hypotheses) and *)
(*     sq_data_clear (clear_dynamic_surfaces' NULL heads, ClearKeep's K3). *)
(* NOT on the invariant yet (see SKILL.md 2026-12-06 SQ_DATA): adding it   *)
(* to ffw makes every open row that keeps Phi / fworld keep it too.         *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool Reals Lra Lia.
From compcert Require Import Coqlib Integers Floats Values AST Memory Ctypes Clight Globalenvs Maps.
From Flocq Require Import Binary Bits Defs Raux Zaux Generic_fmt FLT.
From SM64.Generated Require mario surface_collision.
From SM64.Proofs Require Import HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import HeightFloatSteps FloorList FloorHeight FloorBound
  FloorExec SquishGap.
From SM64.Proofs.WMotRRequiresA Require CeilHeight FfWorld.
Import ListNotations.

Local Transparent Float32.sub Float32.cmp Float32.compare.

(* ---------------------------------------------------------------------- *)
(* 1. The surface cells the squish test reads.                             *)
(* ---------------------------------------------------------------------- *)

(* struct Surface's s8 flags field, at offset 4 in the reader's (mario.c)
   composite env: `m->floor->flags`, `m->ceil->flags` *)
Definition SF_FLAGS : Z := 4.
Lemma fo_flags : fo_chk (prog_comp_env mario.prog) mario._Surface mario._flags SF_FLAGS = true.
Proof. vm_compute. reflexivity. Qed.

Definition sflag (m : mem) (s : val) (i : int) : Prop :=
  exists bs os, s = Vptr bs os
    /\ Mem.loadv Mint8signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr SF_FLAGS))) = Some (Vint i).

(* bit 0 = SURFACE_FLAG_DYNAMIC (the test is `flags & (1 << 0)`) *)
Definition dyn_bit (i : int) : bool := negb (Int.eq (Int.and i Int.one) Int.zero).

(* a surface whose flags, when read, have bit 0 clear *)
Definition stat_flag (m : mem) (s : val) : Prop := forall i, sflag m s i -> dyn_bit i = false.

(* a ceiling list head: slot 1 (SPATIAL_PARTITION_CEILS) of a partition
   cell -- generated find_ceil indexes [cellZ][cellX][1] (offset 8 of the
   24-byte cell, SurfaceNode = 8 bytes, .next at 0) *)
Definition ceil_head (ge : genv) (m : mem) (hd : val) : Prop :=
  exists id bp z x, In id part_ids /\ Genv.find_symbol ge id = Some bp
    /\ (0 <= z < 16)%Z /\ (0 <= x < 16)%Z
    /\ Mem.loadv Mint32 m (Vptr bp (Ptrofs.repr (384 * z + 24 * x + 8))) = Some hd.

Lemma ceil_head_part : forall ge m hd, ceil_head ge m hd -> part_head ge m hd.
Proof.
  intros ge m hd (id & bp & z & x & Hin & Hs & _ & _ & Hl).
  exists id, bp, (Ptrofs.repr (384 * z + 24 * x + 8)). auto.
Qed.

(* find_ceil_from_list's edge tests: `edge > 0` continues, so a hit has
   every edge value <= 0 (the floor's are >= 0: FloorList.edge_ok) *)
Definition cedge_ok (x z xi zi xj zj : int) : bool :=
  negb (Int.lt Int.zero (Int.sub (Int.mul (Int.sub zi z) (Int.sub xj xi))
                                 (Int.mul (Int.sub xi x) (Int.sub zj zi)))).

(* a ceiling hit: FloorList.ffl_hit with the ceiling's edge tests (same
   vertex and normal offsets, same plane height, ny <> 0) *)
Definition fcl_hit (m : mem) (s xv zv : val) (h : float32) : Prop :=
  exists bs os X Z x1 z1 x2 z2 x3 z3 nx ny nz oo,
    s = Vptr bs os /\ xv = Vint X /\ zv = Vint Z
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 10))) = Some (Vint x1)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 14))) = Some (Vint z1)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 16))) = Some (Vint x2)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 20))) = Some (Vint z2)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 22))) = Some (Vint x3)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 26))) = Some (Vint z3)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo)
    /\ cedge_ok X Z x1 z1 x2 z2 = true /\ cedge_ok X Z x2 z2 x3 z3 = true
    /\ cedge_ok X Z x3 z3 x1 z1 = true
    /\ Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0)) = false
    /\ h = plane_h X Z nx ny nz oo.

Definition fcl_hit16 (m : mem) (s xv zv : val) (h : float32) : Prop :=
  fcl_hit m s xv zv h /\ s16v xv /\ s16v zv.

(* ---------------------------------------------------------------------- *)
(* 2. THE CLAUSE.                                                          *)
(* ---------------------------------------------------------------------- *)

Definition hit_in (sl : list slab) (X Z : int) (h : float32) : Prop :=
  F32 h = true /\ exists S, In S sl /\ in_slab S (Int.signed X) (Int.signed Z) (R2 h).

Definition sq_data (ge : genv) (m : mem) : Prop :=
  (forall hd s X Z h, floor_head ge m hd -> on_list m hd s -> ffl_hit16 m s (Vint X) (Vint Z) h ->
     (stat_flag m s /\ hit_in st_floors X Z h) \/ hit_in dyn_floors X Z h)
  /\ (forall hd s X Z h, ceil_head ge m hd -> on_list m hd s -> fcl_hit16 m s (Vint X) (Vint Z) h ->
     (stat_flag m s /\ hit_in st_ceils X Z h) \/ hit_in dyn_ceils X Z h).

(* ---------------------------------------------------------------------- *)
(* 3. The binary32 test.                                                   *)
(* ---------------------------------------------------------------------- *)

Local Open Scope R_scope.

Definition f0 : float32 := Float32.of_bits (Int.repr 0).            (* 0.0f *)
Definition c150 : float32 := Float32.of_bits (Int.repr 1125515264).  (* 150.0f *)

(* `0.0f <= d && d <= 150.0f`, d = ceilHeight - floorHeight *)
Definition squish_test (hc hf : float32) : bool :=
  Float32.cmp Cle f0 (Float32.sub hc hf) && Float32.cmp Cle (Float32.sub hc hf) c150.

Lemma B2R_f0 : R2 f0 = 0.
Proof. unfold f0. vm_compute (Float32.of_bits _). cbn. reflexivity. Qed.
Lemma F32_f0 : F32 f0 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma B2R_c150 : R2 c150 = 150.
Proof. unfold c150. vm_compute (Float32.of_bits _). unfold Binary.B2R, F2R. simpl. lra. Qed.
Lemma F32_c150 : F32 c150 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma B2R_c20000 : R2 CeilHeight.c20000 = 20000.
Proof.
  unfold CeilHeight.c20000.
  assert (E : Int.signed (Int.repr 20000) = 20000%Z) by reflexivity.
  destruct (of_int_val (Int.repr 20000)) as (A & _); [ rewrite E; apply Rabs_le; lra | ].
  rewrite A, E. reflexivity.
Qed.
Lemma F32_c20000 : F32 CeilHeight.c20000 = true.  Proof. vm_compute. reflexivity. Qed.

Lemma cmp_le_false : forall a b, F32 a = true -> F32 b = true -> R2 b < R2 a ->
  Float32.cmp Cle a b = false.
Proof.
  intros a b Fa Fb H. unfold Float32.cmp, Float32.compare.
  rewrite Binary.Bcompare_correct by assumption.
  rewrite Rcompare_Gt by lra. reflexivity.
Qed.

Lemma rnd_int : forall z, (Rabs (IZR z) <= 16777216) -> rnd (IZR z) = IZR z.
Proof.
  intros z Hz.
  assert (Hr : (-2147483648 <= z <= 2147483647)%Z).
  { apply Rabs_le_inv in Hz. destruct Hz as (H1 & H2).
    split; [ apply le_IZR; lra | apply le_IZR; lra ]. }
  assert (E : Int.signed (Int.repr z) = z).
  { apply Int.signed_repr. change Int.min_signed with (-2147483648)%Z.
    change Int.max_signed with 2147483647%Z. lia. }
  destruct (of_int_val (Int.repr z)) as (A & _); [ rewrite E; exact Hz | ].
  rewrite E in A.
  rewrite <- A. apply rnd_B2R.
Qed.

(* a real gap outside [-1, 151] fails the test *)
Theorem squish_test_false : forall hc hf, F32 hc = true -> F32 hf = true ->
  Rabs (R2 hc) <= 65536 -> Rabs (R2 hf) <= 65536 ->
  (R2 hc - R2 hf < -1 \/ 151 < R2 hc - R2 hf) -> squish_test hc hf = false.
Proof.
  intros hc hf Fc Ff Bc Bf Hg.
  destruct (f32_sub_val hc hf Fc Ff) as (V & Fd).
  { eapply Rle_trans; [| apply (bpow_le radix2 17 100); lia]. simpl.
    apply Rabs_le. apply Rabs_le_inv in Bc, Bf. lra. }
  unfold squish_test. apply andb_false_iff.
  destruct Hg as [L | U].
  - left. apply cmp_le_false; [ exact F32_f0 | exact Fd | ].
    rewrite B2R_f0, V.
    assert (M : rnd (R2 hc - R2 hf) <= rnd (IZR (-1))) by (apply rnd_mono; lra).
    assert (R1 : rnd (IZR (-1)) = IZR (-1)) by (apply rnd_int; apply Rabs_le; lra).
    rewrite R1 in M. lra.
  - right. apply cmp_le_false; [ exact Fd | exact F32_c150 | ].
    rewrite B2R_c150, V.
    assert (M : rnd (IZR 151) <= rnd (R2 hc - R2 hf)) by (apply rnd_mono; lra).
    assert (R1 : rnd (IZR 151) = IZR 151) by (apply rnd_int; apply Rabs_le; lra).
    rewrite R1 in M. lra.
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. The level's slab heights are moderate; object floors are low.       *)
(* ---------------------------------------------------------------------- *)

Definition ybnd (S : slab) : bool := (-60000 <=? s_y0 S)%Z && (s_y1 S <=? 60000)%Z.

Lemma ybnd_all : forallb ybnd (st_floors ++ st_ceils ++ dyn_floors ++ dyn_ceils) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dyn_floors_low : forallb (fun S => (s_y1 S <=? 19000)%Z) dyn_floors = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ybnd_in : forall S, In S (st_floors ++ st_ceils ++ dyn_floors ++ dyn_ceils) -> ybnd S = true.
Proof. intros S H. exact (proj1 (forallb_forall _ _) ybnd_all S H). Qed.

Lemma hit_in_bound : forall sl X Z h, (forall S, In S sl -> ybnd S = true) ->
  hit_in sl X Z h -> F32 h = true /\ Rabs (R2 h) <= 65536.
Proof.
  intros sl X Z h Hb (F & S & Hin & (_ & _ & L & U)). split; [ exact F | ].
  pose proof (Hb S Hin) as B. unfold ybnd in B. apply andb_true_iff in B as (B0 & B1).
  apply Z.leb_le in B0, B1. apply IZR_le in B0, B1.
  apply Rabs_le. lra.
Qed.

Lemma sf_b : forall S, In S st_floors -> ybnd S = true.
Proof. intros S H. apply ybnd_in. apply in_or_app. left. exact H. Qed.
Lemma sc_b : forall S, In S st_ceils -> ybnd S = true.
Proof. intros S H. apply ybnd_in. apply in_or_app. right. apply in_or_app. left. exact H. Qed.
Lemma df_b : forall S, In S dyn_floors -> ybnd S = true.
Proof.
  intros S H. apply ybnd_in. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. left. exact H.
Qed.
Lemma dc_b : forall S, In S dyn_ceils -> ybnd S = true.
Proof.
  intros S H. apply ybnd_in. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. right. exact H.
Qed.

(* ---------------------------------------------------------------------- *)
(* 5. THE PAYOFF: under sq_data no reportable pair passes the test.       *)
(* ---------------------------------------------------------------------- *)

Section GUARD.
  Variables (ge : genv) (m : mem).
  Hypothesis SQ : sq_data ge m.

  Lemma nstat : forall s i, sflag m s i -> dyn_bit i = true -> ~ stat_flag m s.
  Proof. intros s i Hf Hd Hs. rewrite (Hs i Hf) in Hd. discriminate Hd. Qed.

  (* the floor is dynamic: any ceiling at the same (x, z), or none (20000) *)
  Theorem sq_floor_dyn : forall hdF sF X Z hf hc i,
    floor_head ge m hdF -> on_list m hdF sF -> ffl_hit16 m sF (Vint X) (Vint Z) hf ->
    sflag m sF i -> dyn_bit i = true ->
    ((exists hdC sC, ceil_head ge m hdC /\ on_list m hdC sC /\ fcl_hit16 m sC (Vint X) (Vint Z) hc)
     \/ hc = CeilHeight.c20000) ->
    squish_test hc hf = false.
  Proof.
    intros hdF sF X Z hf hc i Hh Hol Hhit Hf Hd Hc.
    destruct (proj1 SQ hdF sF X Z hf Hh Hol Hhit) as [(Hs & _) | DF];
      [ exfalso; exact (nstat _ _ Hf Hd Hs) | ].
    destruct (hit_in_bound _ _ _ _ df_b DF) as (Ff & Bf).
    destruct DF as (_ & F & HinF & SF).
    destruct Hc as [(hdC & sC & Hch & Holc & Hchit) | ->].
    - destruct (proj2 SQ hdC sC X Z hc Hch Holc Hchit) as [(_ & HC) | HC].
      + destruct (hit_in_bound _ _ _ _ sc_b HC) as (Fc & Bc).
        destruct HC as (_ & C & HinC & SC).
        apply squish_test_false; try assumption.
        apply (wmotr_squish_gap F C (Int.signed X) (Int.signed Z)); [ | exact SF | exact SC ].
        left. split; [ exact HinF | apply in_or_app; left; exact HinC ].
      + destruct (hit_in_bound _ _ _ _ dc_b HC) as (Fc & Bc).
        destruct HC as (_ & C & HinC & SC).
        apply squish_test_false; try assumption.
        apply (wmotr_squish_gap F C (Int.signed X) (Int.signed Z)); [ | exact SF | exact SC ].
        left. split; [ exact HinF | apply in_or_app; right; exact HinC ].
    - apply squish_test_false; [ exact F32_c20000 | exact Ff | | exact Bf | ].
      + rewrite B2R_c20000. apply Rabs_le. lra.
      + right. rewrite B2R_c20000.
        pose proof (proj1 (forallb_forall _ _) dyn_floors_low F HinF) as L. apply Z.leb_le in L.
        apply IZR_le in L. destruct SF as (_ & _ & _ & U). lra.
  Qed.

  (* the ceiling is dynamic: any floor at the same (x, z) *)
  Theorem sq_ceil_dyn : forall hdF sF hdC sC X Z hf hc i,
    floor_head ge m hdF -> on_list m hdF sF -> ffl_hit16 m sF (Vint X) (Vint Z) hf ->
    ceil_head ge m hdC -> on_list m hdC sC -> fcl_hit16 m sC (Vint X) (Vint Z) hc ->
    sflag m sC i -> dyn_bit i = true ->
    squish_test hc hf = false.
  Proof.
    intros hdF sF hdC sC X Z hf hc i Hh Hol Hhit Hch Holc Hchit Hf Hd.
    destruct (proj2 SQ hdC sC X Z hc Hch Holc Hchit) as [(Hs & _) | DC];
      [ exfalso; exact (nstat _ _ Hf Hd Hs) | ].
    destruct (hit_in_bound _ _ _ _ dc_b DC) as (Fc & Bc).
    destruct DC as (_ & C & HinC & SC).
    destruct (proj1 SQ hdF sF X Z hf Hh Hol Hhit) as [(_ & HF) | HF].
    - destruct (hit_in_bound _ _ _ _ sf_b HF) as (Ff & Bf).
      destruct HF as (_ & F & HinF & SF).
      apply squish_test_false; try assumption.
      apply (wmotr_squish_gap F C (Int.signed X) (Int.signed Z)); [ | exact SF | exact SC ].
      right. split; [ exact HinC | apply in_or_app; left; exact HinF ].
    - destruct (hit_in_bound _ _ _ _ df_b HF) as (Ff & Bf).
      destruct HF as (_ & F & HinF & SF).
      apply squish_test_false; try assumption.
      apply (wmotr_squish_gap F C (Int.signed X) (Int.signed Z)); [ | exact SF | exact SC ].
      right. split; [ exact HinC | apply in_or_app; right; exact HinF ].
  Qed.

  (* THE GUARD, as the code evaluates it: m->floor a floor hit at the s16
     (x, z), m->ceil a ceiling hit at the same (x, z) or NULL with height
     20000, and (floor->flags & 1 || (ceil && ceil->flags & 1)): the test on
     ceilHeight - floorHeight is false, so INPUT_SQUISHED is not set *)
  Theorem sq_guard_false : forall hdF sF sC X Z hf hc,
    floor_head ge m hdF -> on_list m hdF sF -> ffl_hit16 m sF (Vint X) (Vint Z) hf ->
    ((exists hdC, ceil_head ge m hdC /\ on_list m hdC sC /\ fcl_hit16 m sC (Vint X) (Vint Z) hc)
     \/ (sC = Vint Int.zero /\ hc = CeilHeight.c20000)) ->
    (exists i, (sflag m sF i \/ sflag m sC i) /\ dyn_bit i = true) ->
    squish_test hc hf = false.
  Proof.
    intros hdF sF sC X Z hf hc Hh Hol Hhit Hc (i & [HfF | HfC] & Hd).
    - apply (sq_floor_dyn hdF sF X Z hf hc i Hh Hol Hhit HfF Hd).
      destruct Hc as [(hdC & A & B & C) | (_ & ->)]; [ left; exists hdC, sC; auto | right; reflexivity ].
    - destruct Hc as [(hdC & A & B & C) | (-> & _)].
      + exact (sq_ceil_dyn hdF sF hdC sC X Z hf hc i Hh Hol Hhit A B C HfC Hd).
      + destruct HfC as (bs & os & E & _). discriminate E.
  Qed.
End GUARD.

(* ---------------------------------------------------------------------- *)
(* 6. Keeping it: lists that are old lists (or emptied) over unchanged     *)
(*    surfaces.                                                            *)
(* ---------------------------------------------------------------------- *)

Lemma fcl_hit_transfer : forall M mb b o xv zv h,
    (forall ch z, Mem.load ch M b z = Mem.load ch mb b z) ->
    fcl_hit16 M (Vptr b o) xv zv h -> fcl_hit16 mb (Vptr b o) xv zv h.
Proof.
  intros M mb b o xv zv h F ((bs & os & X & Z & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & Es & R) & S).
  injection Es as <- <-. cbn [Mem.loadv] in R. rewrite !F in R. split; [| exact S].
  exists b, o, X, Z, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. split; [reflexivity |]. exact R.
Qed.

Lemma stat_flag_transfer : forall M mb b o,
    (forall ch z, Mem.load ch M b z = Mem.load ch mb b z) ->
    stat_flag mb (Vptr b o) -> stat_flag M (Vptr b o).
Proof.
  intros M mb b o F Hs i (bs & os & E & L). injection E as <- <-.
  apply Hs. exists b, o. split; [reflexivity |]. cbn [Mem.loadv] in *. rewrite <- F. exact L.
Qed.

Lemma ffl_hit16_ptr : forall m s xv zv h, ffl_hit16 m s xv zv h -> exists b o, s = Vptr b o.
Proof. intros m s xv zv h ((bs & os & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _) & _). eauto. Qed.
Lemma fcl_hit16_ptr : forall m s xv zv h, fcl_hit16 m s xv zv h -> exists b o, s = Vptr b o.
Proof. intros m s xv zv h ((bs & os & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _) & _). eauto. Qed.

(* THE GENERIC KEEPER: every head of m2 is an old head or NULL, every
   m2-list from an old head is an m-list, and listed surfaces are unchanged *)
Theorem sq_data_back : forall ge m m2,
  (forall hd, floor_head ge m2 hd -> floor_head ge m hd \/ hd = Vint Int.zero) ->
  (forall hd, ceil_head ge m2 hd -> ceil_head ge m hd \/ hd = Vint Int.zero) ->
  (forall hd s, part_head ge m hd -> on_list m2 hd s -> on_list m hd s) ->
  (forall hd b o, part_head ge m hd -> on_list m hd (Vptr b o) ->
     forall ch z, Mem.load ch m2 b z = Mem.load ch m b z) ->
  sq_data ge m -> sq_data ge m2.
Proof.
  intros ge m m2 HF HC HL HS (SF & SC). split.
  - intros hd s X Z h Hh Hol Hhit.
    destruct (HF hd Hh) as [Hh0 | ->]; [| inversion Hol].
    pose proof (floor_head_part _ _ _ Hh0) as Hp.
    pose proof (HL hd s Hp Hol) as Hol0.
    destruct (ffl_hit16_ptr _ _ _ _ _ Hhit) as (b & o & ->).
    pose proof (HS hd b o Hp Hol0) as U.
    assert (Hhit0 : ffl_hit16 m (Vptr b o) (Vint X) (Vint Z) h)
      by (apply (hit16_transfer m2 m b o); [exact U | exact Hhit]).
    destruct (SF hd _ X Z h Hh0 Hol0 Hhit0) as [(Hs & Hi) | Hi]; [left | right; exact Hi].
    split; [| exact Hi]. apply (stat_flag_transfer m2 m b o U Hs).
  - intros hd s X Z h Hh Hol Hhit.
    destruct (HC hd Hh) as [Hh0 | ->]; [| inversion Hol].
    pose proof (ceil_head_part _ _ _ Hh0) as Hp.
    pose proof (HL hd s Hp Hol) as Hol0.
    destruct (fcl_hit16_ptr _ _ _ _ _ Hhit) as (b & o & ->).
    pose proof (HS hd b o Hp Hol0) as U.
    assert (Hhit0 : fcl_hit16 m (Vptr b o) (Vint X) (Vint Z) h)
      by (apply (fcl_hit_transfer m2 m b o); [exact U | exact Hhit]).
    destruct (SC hd _ X Z h Hh0 Hol0 Hhit0) as [(Hs & Hi) | Hi]; [left | right; exact Hi].
    split; [| exact Hi]. apply (stat_flag_transfer m2 m b o U Hs).
Qed.

Lemma ol_back_v : forall mb (W : block -> Prop) hd, wf_list mb W hd ->
    forall M s, (forall b z, ~ W b -> Mem.valid_block mb b -> Mem.load Mint32 M b z = Mem.load Mint32 mb b z) ->
    on_list M hd s -> on_list mb hd s.
Proof.
  intros mb W hd Hw. induction Hw as [| bn on nx Hv Hav Hld Hw IH]; intros M s F OL; inversion OL; subst.
  - apply ol_here. cbn [Mem.loadv] in *. rewrite <- (F _ _ Hav Hv). assumption.
  - cbn [Mem.loadv] in *.
    match goal with Hn : Mem.load _ M _ _ = Some ?nx' |- _ =>
      rewrite (F _ _ Hav Hv) in Hn; rewrite Hld in Hn; injection Hn as <- end.
    eapply ol_next; [exact Hld | eapply IH; eauto].
Qed.

(* (a) the footprint keepers' shape (FfWorld.floor_data_keep2: memory
   agrees off the regions rl on old blocks; the partition is Wff) *)
Section KEEP2.
  Variables (G : genv) (m m' : mem) (rl : list (option val)) (gp : meminj).
  Hypothesis Hld : forall ch b z, Plt b (Mem.nextblock m) -> ~ rblk rl b -> Mem.load ch m' b z = Mem.load ch m b z.
  Hypothesis W : Wff G m gp FfWorld.SZ_SURFACE rl.

  Lemma Wp : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
    Plt bp (Mem.nextblock m) /\ ~ rblk rl bp.
  Proof.
    intros id bp Hi Hs. destruct W as (_ & W2 & _). destruct (W2 id bp Hi Hs) as (A & B & _). exact (conj A B).
  Qed.

  Theorem sq_data_keep2 : sq_data G m -> sq_data G m'.
  Proof.
    pose proof W as (_ & _ & W3 & W4 & _).
    apply (sq_data_back G m m').
    - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). left. exists id, bp, z, x.
      do 4 (split; [assumption |]). cbn [Mem.loadv] in *.
      destruct (Wp id bp Hin Hs) as (P & R). rewrite Hld in Hl by assumption. exact Hl.
    - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). left. exists id, bp, z, x.
      do 4 (split; [assumption |]). cbn [Mem.loadv] in *.
      destruct (Wp id bp Hin Hs) as (P & R). rewrite Hld in Hl by assumption. exact Hl.
    - intros hd s Hp Ho. apply (ol_back_v m _ hd (W3 hd Hp) m' s); [| exact Ho].
      intros b z Hb Hv. apply Hld; [exact Hv |]. intros Hr. apply Hb. right. exact Hr.
    - intros hd b o Hp Ho ch z. destruct (W4 hd _ Hp Ho) as (b' & o' & E & Hpl & _ & Hr & _).
      injection E as <- <-. apply Hld; assumption.
  Qed.
End KEEP2.

(* (b) clear_dynamic_surfaces: only gDynamicSurfacePartition's cells
   change, each to its old value or NULL (ClearKeep's K3 hypotheses) *)
Section CLEAR.
  Variables (G : genv) (m m2 : mem) (bx : block) (gp : meminj) (rl : list (option val)).
  Hypothesis Sbx : Genv.find_symbol G surface_collision._gDynamicSurfacePartition = Some bx.
  Hypothesis Hld : forall ch b z, b <> bx -> Mem.load ch m2 b z = Mem.load ch m b z.
  Hypothesis Hbx : forall z v, Mem.load Mint32 m2 bx z = Some v ->
    Mem.load Mint32 m bx z = Some v \/ v = Vint Int.zero.
  Hypothesis W : Wff G m gp FfWorld.SZ_SURFACE rl.

  Lemma dyn_ne : forall b, ~ Plt b (Genv.genv_next G) -> b <> bx.
  Proof. intros b H ->. exact (H (Genv.genv_symb_range _ _ Sbx)). Qed.

  Lemma W6 : forall hd, part_head G m hd -> dyn_list G m hd.
  Proof. destruct W as (_ & _ & _ & _ & _ & X & _). exact X. Qed.

  Theorem sq_data_clear : sq_data G m -> sq_data G m2.
  Proof.
    apply (sq_data_back G m m2).
    - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). cbn [Mem.loadv] in Hl.
      destruct (peq bp bx) as [-> | Ne].
      + destruct (Hbx _ _ Hl) as [H | H]; [left | right; exact H]. exists id, bx, z, x. auto.
      + left. exists id, bp, z, x. do 4 (split; [assumption |]).
        cbn [Mem.loadv]. rewrite <- (Hld _ _ _ Ne). exact Hl.
    - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). cbn [Mem.loadv] in Hl.
      destruct (peq bp bx) as [-> | Ne].
      + destruct (Hbx _ _ Hl) as [H | H]; [left | right; exact H]. exists id, bx, z, x. auto.
      + left. exists id, bp, z, x. do 4 (split; [assumption |]).
        cbn [Mem.loadv]. rewrite <- (Hld _ _ _ Ne). exact Hl.
    - intros hd s Hp Ho. apply (ol_back_v m _ hd (proj1 (W6 hd Hp)) m2 s); [| exact Ho].
      intros b z Hb _. exact (Hld _ _ _ (dyn_ne b Hb)).
    - intros hd b o Hp Ho ch z. apply Hld. apply dyn_ne.
      pose proof (proj2 (W6 hd Hp) b o Ho) as P. unfold Plt, Ple in *. lia.
  Qed.
End CLEAR.
