(* ======================================================================= *)
(* BuddyGeo.v -- the surfaces at the cannon buddy's place, a clause beside   *)
(* HoldMore.walls_off (which covers a radius of 50; his own is 100) and      *)
(* FfWorld's sq_data (which gives a floor's height, not its normal).         *)
(*   his_walls   no wall on the two wall lists of his cell pushes the point  *)
(*               (3684, 4660), at any height, for a radius up to 100         *)
(*   his_floors  a floor on any partition list that is hit at (3684, 4660)   *)
(*               is level: normal (+-0, 1, +-0), height in -8200 .. -2700.    *)
(*               So object_step need not know which floor find_floor reports  *)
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
Import ListNotations.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation u := Ptrofs.unsigned.

(* ---- 1. the clause ---- *)
Definition BX : int := Int.repr 3684.
Definition BZ : int := Int.repr 4660.
Definition f100 : float32 := fi 100.
Definition f1 : float32 := fi 1.
Definition at_bud (x z : float32) : bool := btw 3684 3684 x && btw 4660 4660 z.
Definition his_walls (ge : genv) (m : mem) : Prop :=
  forall hd s x y z r, wall_hd ge m C_STRIP hd -> on_list m hd s -> at_bud x z = true -> F32 y = true ->
    F32 r = true -> Float32.cmp Cle r f100 = true -> smiss m s x y z r.
Definition level (m : mem) (s : val) : Prop := forall h, ffl_hit m s (Vint BX) (Vint BZ) h ->
  exists b o nx nz, s = Vptr b o /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 28))) = Some (Vsingle nx)
    /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 32))) = Some (Vsingle f1)
    /\ Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.repr 36))) = Some (Vsingle nz)
    /\ Float32.cmp Ceq nx f0 = true /\ Float32.cmp Ceq nz f0 = true /\ btw (-8200) (-2700) h = true.
Definition his_floors (ge : genv) (m : mem) : Prop := forall hd s, floor_head ge m hd -> on_list m hd s -> level m s.
Definition geo (ge : genv) (m : mem) : Prop := his_walls ge m /\ his_floors ge m.
Definition gfx_ok (ge : genv) (m : mem) : Prop := exists bpe bg o, Genv.find_symbol ge memory._gGfxPoolEnd = Some bpe
  /\ Genv.find_symbol ge buffers._gGfxPools = Some bg /\ Mem.load Mint32 m bpe 0 = Some (Vptr bg o).

(* ---- 2. the check ---- *)
Definition wall_b (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o => (u o + 48 <=? Ptrofs.max_unsigned)
      && match rd_wf m b (u o) with Some w => off_b_at 100 3684 3684 4660 4660 w | None => false end
  | _ => true end.
Definition walls_b (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
    | Some bp => match CM.load Mint32 m bp C_STRIP with Some hd => SQ.lwalk (wall_b m) OW.SFUEL m hd | None => true end
    | None => true end) part_ids.
Lemma walls_b_ok : forall ge m, walls_b ge m = true -> his_walls ge m.
Proof.
  intros ge m H hd s x y z r (id & bp & I & Hs & L) O P Fy Fr Hr.
  unfold walls_b in H. rewrite forallb_forall in H. specialize (H id I). rewrite Hs, CM.load_eq, L in H.
  pose proof (SQ.lwalk_sound _ _ _ _ _ H O) as K. intros b o ->. cbn [wall_b] in K. apply andb_prop in K as (K1 & K).
  split; [ exact (proj1 (Z.leb_le _ _) K1) | ].
  destruct (rd_wf m b (u o)) as [w|]; [ | discriminate K ]. exists w. split; [ reflexivity | ].
  unfold at_bud in P. apply andb_prop in P as (Bx & Bz).
  exact (off_ok_at 100 3684 3684 4660 4660 w x y z r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K Bx Bz Fy Fr Hr).
Qed.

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
                          && btw (-8200) (-2700) (plane_h BX BZ nx ny nz oo)))) with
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

(* a floor of his cell is hit, so the check is not empty *)
Definition some_flr (ge : genv) (m : mem) : bool :=
  existsb (fun id => match gl ge m Mint32 id (wcell 12 11 - 16) with Some (Vptr _ _) => true | _ => false end) part_ids.
Definition geo_b (ge : genv) (m : mem) : bool := some_wall ge m && some_flr ge m && walls_b ge m && floors_b ge m.
Theorem geo_ok : forall ge m, geo_b ge m = true -> geo ge m.
Proof. intros ge m H. unfold geo_b in H. apply andb_prop in H as (H & F). apply andb_prop in H as (_ & W). exact (conj (walls_b_ok _ _ W) (floors_b_ok _ _ F)). Qed.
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
