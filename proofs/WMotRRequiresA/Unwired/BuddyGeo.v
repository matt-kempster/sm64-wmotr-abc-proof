(* ======================================================================= *)
(* BuddyGeo.v -- the surfaces at the cannon buddy's place, a clause beside   *)
(* HoldMore.walls_off (which has his_walls, his radius 100) and              *)
(* FfWorld's sq_data (which gives a floor's height, not its normal).         *)
(*   his_walls   no wall on the two wall lists of his cell pushes the point  *)
(*               (3684, 4660), at any height, for a radius up to 100         *)
(*   his_floors  a floor on any partition list that is hit at (3684, 4660)   *)
(*               is level: normal (+-0, 1, +-0), height in -8200 .. -2738.    *)
(*   top         on the static list of his cell the first floor that passes  *)
(*               there (from -2738, and from 200 above his level place) is   *)
(*               at -2738: it is the one find_floor reports, not the death   *)
(*               plane under it (FloorTop)                                   *)
(*   gfx_ok      gGfxPoolEnd points into gGfxPools (obj_orient_graph takes   *)
(*               the throw matrix from there), a block H reads nothing of    *)
(*   geo_b       the boolean check, for the real start (BuddyGeoStart)       *)
(* object_step's other needs: gEnvironmentRegions is NULL in FfWorld.ffw     *)
(* already (then GeoVals.wat_val gives the water level -11000).              *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require memory buffers.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SquishStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold WallOff HoldMore.
From SM64.Proofs.WMotRRequiresA Require FloorComplete.
From SM64.Proofs.WMotRRequiresA.Unwired Require FloorTop BuddyRange.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation u := Ptrofs.unsigned.

(* ---- 1. the clause ---- *)
Definition BX : int := Int.repr 3684.
Definition BZ : int := Int.repr 4660.
Notation f100 := HoldMore.f100.
Notation at_bud := HoldMore.at_bud.
Notation his_walls := HoldMore.his_walls.
Definition f1 : float32 := fi 1.
Definition level (m : mem) (s : val) : Prop := forall h, ffl_hit m s (Vint BX) (Vint BZ) h ->
  exists b o nx nz, s = Vptr b o /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 28))) = Some (Vsingle nx)
    /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 32))) = Some (Vsingle f1)
    /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vsingle nz)
    /\ Float32.cmp Ceq nx f0 = true /\ Float32.cmp Ceq nz f0 = true /\ btw (-8200) (-2738) h = true.
Definition his_floors (ge : genv) (m : mem) : Prop := forall hd s, floor_head ge m hd -> on_list m hd s -> level m s.
Definition YS : list int := [Int.repr (-2738); Int.repr (-2512)].
Definition top (ge : genv) (m : mem) : Prop := FloorTop.ctop BX BZ BuddyRange.f_flr0 YS (384 * 12 + 24 * 11) ge m.
Definition geo (ge : genv) (m : mem) : Prop := his_walls ge m /\ his_floors ge m /\ top ge m.
Definition gfx_ok (ge : genv) (m : mem) : Prop := exists bpe bg o, Genv.find_symbol ge memory._gGfxPoolEnd = Some bpe
  /\ Genv.find_symbol ge buffers._gGfxPools = Some bg /\ Mem.load Mint32 m bpe 0 = Some (Vptr bg o).

(* ---- 2. the check ---- *)
Local Open Scope opt_scope.
Definition flr_b (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o =>
      let i d := vi (CM.load Mint16signed m b (u (Ptrofs.add o (Ptrofs.repr d)))) in
      let f d := fs (CM.load Mfloat32 m b (u (Ptrofs.add o (Ptrofs.repr d)))) in
      match (do x1 <- i 10; do z1 <- i 14; do x2 <- i 16; do z2 <- i 20; do x3 <- i 22; do z3 <- i 26;
             do nx <- f 28; do ny <- f 32; do nz <- f 36; do oo <- f 40;
             Some (implb (edge_ok BX BZ x1 z1 x2 z2 && edge_ok BX BZ x2 z2 x3 z3 && edge_ok BX BZ x3 z3 x1 z1
                          && negb (Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0))))
                         (Float32.cmp Ceq nx f0 && Float32.cmp Ceq nz f0 && (if Float32.eq_dec ny f1 then true else false)
                          && btw (-8200) (-2738) (plane_h BX BZ nx ny nz oo)))) with
      | Some c => c | None => false end
  | _ => true end.
Lemma flr_b_ok : forall m s, flr_b m s = true -> level m s.
Proof.
  intros m s H h (b & o & X & Z & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & -> & EX & EZ & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & A1 & A2 & A3 & A4 & ->).
  injection EX as <-. injection EZ as <-. unfold flr_b in H. cbv zeta in H. rewrite !CM.load_eq in H. unfold Mem.loadv in L1, L2, L3, L4, L5, L6, L7, L8, L9, L10.
  rewrite L1, L2, L3, L4, L5, L6, L7, L8, L9, L10 in H. cbn [vi fs] in H. rewrite A1, A2, A3, A4 in H. cbn [andb negb implb] in H.
  apply andb_prop in H as (H & B). apply andb_prop in H as (H & N). apply andb_prop in H as (Nx & Nz).
  destruct (Float32.eq_dec ny f1) as [-> |]; [ | discriminate N ].
  exists b, o, nx, nz. repeat (split; [ first [ reflexivity | assumption ] | ]). exact B.
Qed.
Definition floors_b (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with Some bp => SQ.slot_ok (flr_b m) OW.SFUEL m bp 0 | None => true end) part_ids.
Lemma floors_b_ok : forall ge m, floors_b ge m = true -> his_floors ge m.
Proof.
  intros ge m H hd s (id & bp & z & x & I & Hs & Rz & Rx & L) O. unfold floors_b in H. rewrite forallb_forall in H. specialize (H id I). rewrite Hs in H.
  apply flr_b_ok. refine (SQ.slot_ok_sound _ _ _ _ _ _ _ _ _ H Rz Rx _ O). rewrite Z.add_0_r. exact L.
Qed.

(* the first floor that passes, at any point *)
Section TOP.
Variables (X0 Z0 : int) (F0 : float32) (Ys : list int) (cell : Z).
Definition ys_b (h : float32) : bool := forallb (fun Y => negb (Float32.cmp Clt (Float32.sub (Float32.of_int Y) (Float32.add h (Float32.neg c78))) Float32.zero)) Ys.
Definition top_s (m : mem) (s : val) : option bool :=
  match s with
  | Vptr b o =>
      let i d := vi (CM.load Mint16signed m b (u (Ptrofs.add o (Ptrofs.repr d)))) in
      let f d := fs (CM.load Mfloat32 m b (u (Ptrofs.add o (Ptrofs.repr d)))) in
      do ty <- i 0; do fl <- vi (CM.load Mint8signed m b (u (Ptrofs.add o (Ptrofs.repr 4))));
      do x1 <- i 10; do z1 <- i 14; do x2 <- i 16; do z2 <- i 20; do x3 <- i 22; do z3 <- i 26;
      do nx <- f 28; do ny <- f 32; do nz <- f 36; do oo <- f 40;
      if Int.eq ty (Int.repr 18) then None else
      if edge_ok X0 Z0 x1 z1 x2 z2 && edge_ok X0 Z0 x2 z2 x3 z3 && edge_ok X0 Z0 x3 z3 x1 z1 && negb (Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0))) then
        if Float32.eq_dec (plane_h X0 Z0 nx ny nz oo) F0 then
          Some (negb (Int.eq ty (Int.repr 114)) && Int.eq (Int.and fl (Int.repr 2)) Int.zero
                && ys_b (plane_h X0 Z0 nx ny nz oo))
        else None
      else Some false
  | _ => None end.
Lemma top_s_ok : forall m s c, top_s m s = Some c -> FloorTop.only X0 Z0 F0 m s /\ (c = true -> forall Y, In Y Ys -> FloorComplete.pass m s X0 Y Z0).
Proof.
  intros m s c H. unfold top_s in H. destruct s as [| | | | | b o]; try discriminate H. cbv zeta in H. rewrite !CM.load_eq in H.
  repeat match type of H with
  | match vi ?a with Some _ => _ | None => _ end = _ => let E := fresh "L" in destruct a as [[]|] eqn:E; cbn [vi] in H; try discriminate H
  | match fs ?a with Some _ => _ | None => _ end = _ => let E := fresh "L" in destruct a as [[]|] eqn:E; cbn [fs] in H; try discriminate H
  end.
  match type of H with (if Int.eq ?t _ then _ else _) = _ => pose proof (Int.eq_spec t (Int.repr 18)) as T18; destruct (Int.eq t (Int.repr 18)) eqn:E18; [ discriminate H | ] end.
  pose proof L as L00. rewrite Ptrofs.add_zero in L.
  assert (Ty : exists ty, Mem.loadv Mint16signed m (Vptr b o) = Some (Vint ty) /\ Int.signed ty <> 18).
  { eexists. split; [ exact L | ]. intros E. apply T18. rewrite <- (Int.repr_signed i), E. reflexivity. }
  match type of H with (if ?a then _ else _) = _ => destruct a eqn:Hit end.
  - match type of H with (if ?a then _ else _) = _ => destruct a as [Hq |]; [ | discriminate H ] end. injection H as <-.
    apply andb_prop in Hit as (Hit & N0). apply andb_prop in Hit as (Hit & E3). apply andb_prop in Hit as (E1 & E2). apply negb_true_iff in N0. split.
    + split; [ | exact Ty ]. intros h Hh. unfold ffl_hit in Hh. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
      destruct Hh as (Es & Ex & Ez & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _ & _ & _ & _ & ->). injection Es as <- <-. injection Ex as <-. injection Ez as <-. cbn [Mem.loadv] in *. congruence.
    + intros C Y I. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C1.
      unfold ys_b in C3. rewrite forallb_forall in C3. specialize (C3 Y I). apply negb_true_iff in C3. unfold FloorComplete.pass. cbn [Mem.loadv].
      do 14 eexists. split; [ reflexivity | ]. repeat (split; [ eassumption | ]). exact C3.
  - injection H as <-. split; [ | discriminate ]. split; [ | exact Ty ]. intros h Hh. exfalso. unfold ffl_hit in Hh. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
    destruct Hh as (Es & Ex & Ez & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & B1 & B2 & B3 & B4 & _). injection Es as <- <-. injection Ex as <-. injection Ez as <-. cbn [Mem.loadv] in *.
    rewrite L1 in A1. rewrite L2 in A2. rewrite L3 in A3. rewrite L4 in A4. rewrite L5 in A5. rewrite L6 in A6. rewrite L8 in A8. injection A1 as <-. injection A2 as <-. injection A3 as <-. injection A4 as <-. injection A5 as <-. injection A6 as <-. injection A8 as <-.
    rewrite B1, B2, B3, B4 in Hit. discriminate Hit.
Qed.
Fixpoint top_l (n : nat) (m : mem) (hd : val) : bool :=
  match n, hd with
  | S n, Vptr b o =>
      match CM.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_SURF))), CM.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_NEXT))) with
      | Some s, Some nx => match top_s m s with Some true => true | Some false => top_l n m nx | None => false end
      | _, _ => false end
  | _, _ => false end.
Lemma top_l_ok : forall n m hd, top_l n m hd = true -> FloorTop.topl X0 Z0 F0 Ys m hd.
Proof.
  induction n as [| n IH]; intros m hd H; [ discriminate H | ]. destruct hd as [| | | | | b o]; try discriminate H. cbn [top_l] in H. rewrite !CM.load_eq in H.
  destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s|] eqn:L1; [ | discriminate H ].
  destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx|] eqn:L2; [ | discriminate H ].
  destruct (top_s m s) as [[]|] eqn:T; [ | | discriminate H ]; destruct (top_s_ok _ _ _ T) as (O & P).
  - exact (FloorTop.tl_here _ _ _ _ _ _ _ _ L1 O (P eq_refl)).
  - exact (FloorTop.tl_next _ _ _ _ _ _ _ _ _ L1 L2 O (IH _ _ H)).
Qed.
Definition top_g (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge FloorTop.SCP with
  | Some bp => match CM.load Mint32 m bp (cell) with Some hd => top_l OW.SFUEL m hd | None => false end
  | None => false end.
Lemma top_g_ok : forall ge m, top_g ge m = true -> FloorTop.ctop X0 Z0 F0 Ys cell ge m.
Proof.
  intros ge m H. unfold top_g in H. destruct (Genv.find_symbol ge FloorTop.SCP) as [bp|] eqn:S; [ | discriminate H ]. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m bp (cell)) as [hd|] eqn:L; [ | discriminate H ]. exists bp, hd. exact (conj S (conj L (top_l_ok _ _ _ H))).
Qed.
End TOP.
Definition top_b : genv -> mem -> bool := top_g BX BZ BuddyRange.f_flr0 YS (384 * 12 + 24 * 11).
Lemma top_b_ok : forall ge m, top_b ge m = true -> top ge m.
Proof. exact (top_g_ok BX BZ BuddyRange.f_flr0 YS (384 * 12 + 24 * 11)). Qed.
(* Mario's entry point (-67, -16): the first floor that passes at y = 1640 is at 1669 (SavePin.entry_floors) *)
Definition etop : genv -> mem -> Prop := FloorTop.ctop (Int.repr (-67)) (Int.repr (-16)) (fi 1669) [Int.repr 1640] (384 * 7 + 24 * 7).
Definition etop_b : genv -> mem -> bool := top_g (Int.repr (-67)) (Int.repr (-16)) (fi 1669) [Int.repr 1640] (384 * 7 + 24 * 7).
Lemma etop_b_ok : forall ge m, etop_b ge m = true -> etop ge m.
Proof. exact (top_g_ok _ _ _ _ _). Qed.

(* a floor of his cell is hit, so the check is not empty *)
Definition some_flr (ge : genv) (m : mem) : bool :=
  existsb (fun id => match gl ge m Mint32 id (wcell 12 11 - 16) with Some (Vptr _ _) => true | _ => false end) part_ids.
Definition geo_b (ge : genv) (m : mem) : bool := some_wall ge m && some_flr ge m && walls_b ge m && floors_b ge m && top_b ge m.
Theorem geo_ok : forall ge m, geo_b ge m = true -> geo ge m.
Proof. intros ge m H. unfold geo_b in H. apply andb_prop in H as (H & T). apply andb_prop in H as (H & F). apply andb_prop in H as (_ & W). exact (conj (walls_b_ok _ _ W) (conj (floors_b_ok _ _ F) (top_b_ok _ _ T))). Qed.
Definition gfx_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge memory._gGfxPoolEnd, Genv.find_symbol ge buffers._gGfxPools with
  | Some bpe, Some bg => match CM.load Mint32 m bpe 0 with Some (Vptr b _) => Pos.eqb b bg | _ => false end
  | _, _ => false end.
Lemma gfx_b_ok : forall ge m, gfx_b ge m = true -> gfx_ok ge m.
Proof.
  intros ge m H. unfold gfx_b in H. destruct (Genv.find_symbol ge memory._gGfxPoolEnd) as [bpe|] eqn:S1; [ | discriminate H ].
  destruct (Genv.find_symbol ge buffers._gGfxPools) as [bg|] eqn:S2; [ | discriminate H ]. rewrite CM.load_eq in H.
  destruct (Mem.load Mint32 m bpe 0) as [[]|] eqn:L; try discriminate H. apply Pos.eqb_eq in H as ->. exists bpe, bg. eauto.
Qed.
