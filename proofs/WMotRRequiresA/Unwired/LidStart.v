(* ======================================================================= *)
(* LidStart.v -- clause H (LidPlace.holdp_b) at the real start.             *)
(*   hold_start  H holds at the real start state (StartTerrain.wit_chain's   *)
(*               m11, cannon locked) and after the one real frame run from   *)
(*               it; and the same with the cannon already unlocked in the    *)
(*               save file, where that frame frees both lids; and the static *)
(*               surface lists are well formed there (SurfMore.st0, sns);    *)
(*               every box is live (LidPlace.blv); the save file number is   *)
(*               1..4 (SavePin); and gCamera points into the surface pools'  *)
(*               own block, its cutscene byte off what a walk writes there   *)
(*               (cam_at, cam_at_ok: LidView.cam_ok is met).                 *)
(* The unlocked start is the locked one with the save file's cannon bit      *)
(* set: nothing between boot and the first frame reads it (by reading).      *)
(* Not vacuous: the check also counts the lids (2, or 0 once freed), the     *)
(* boxes (7) and the buddy (1).  Checked by running the code (vm).           *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Memdata Globalenvs
  Ctypes Clight ClightBigstep Events.
From SM64.Proofs Require Import Interp.ClightInterp Interp.LinkGenv Interp.MemBuild
  Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorExec WMotREntry EntryWarp TerrainRun StartTerrain AudioBoot.
From SM64.Proofs.NoAImpliesNoFly Require BootRun.
From SM64.Generated Require save_file object_list_processor surface_load surface_collision camera.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SquishStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require TabsStart LidHold LidPlace SurfMore SavePin LidView.
From SM64.Proofs.WMotRRequiresA Require SurfLists SurfLeaves LsContract.
Import ListNotations.
Module CM := SM64.Proofs.Interp.CMem.
Module LH := LidHold.
Module SQ := SquishStart.
Module TS := TabsStart.
Local Open Scope Z_scope.

(* ---- 1. the checker ---- *)
Definition s16c (m : mem) (b : block) (o : ptrofs) (d : Z) : option Z :=
  LH.zs (CM.load Mint16signed m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)))).
Lemma s16c_ok : forall m b o d, s16c m b o d = LH.s16 m b o d.
Proof. intros. unfold s16c, LH.s16. rewrite CM.load_eq. reflexivity. Qed.

Definition dsb (m : mem) (P : Z -> Z -> Z -> Z -> Z -> Z -> bool) (s : val) : bool :=
  match s with
  | Vptr b o =>
      match CM.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 44))) with
      | Some (Vint i) => Int.eq i Int.zero | _ => false end
      || match s16c m b o 10, s16c m b o 14, s16c m b o 16, s16c m b o 20, s16c m b o 22, s16c m b o 26 with
         | Some x1, Some z1, Some x2, Some z2, Some x3, Some z3 => P x1 z1 x2 z2 x3 z3
         | _, _, _, _, _, _ => false end
  | _ => true
  end.
Lemma dsb_ok : forall m P s, dsb m P s = true -> LH.ds_at m P s.
Proof.
  intros m P s H b o -> N. unfold dsb in H. rewrite !s16c_ok, CM.load_eq in H.
  apply orb_prop in H as [H | H].
  - exfalso. apply N. cbn [LH.sobj Mem.loadv].
    destruct (Mem.load _ m b _) as [[]|]; try discriminate H. apply Int.same_if_eq in H. rewrite H. reflexivity.
  - destruct (LH.s16 m b o 10) as [x1|]; [ | discriminate H ]. destruct (LH.s16 m b o 14) as [z1|]; [ | discriminate H ].
    destruct (LH.s16 m b o 16) as [x2|]; [ | discriminate H ]. destruct (LH.s16 m b o 20) as [z2|]; [ | discriminate H ].
    destruct (LH.s16 m b o 22) as [x3|]; [ | discriminate H ]. destruct (LH.s16 m b o 26) as [z3|]; [ | discriminate H ].
    exists x1, z1, x2, z2, x3, z3. repeat (split; [ reflexivity | ]). exact H.
Qed.

Definition SF : nat := ObjWorld.SFUEL.
(* every surface on a partition list passes the check *)
Definition part_g (chk : mem -> val -> bool) (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
    | Some bp => forallb (fun j => match CM.load Mint32 m bp (4 * Z.of_nat j) with
                          | Some hd => SQ.lwalk (chk m) SF m hd | None => true end) (seq 0 ObjWorld.PCELLS)
    | None => true end) part_ids.
Lemma part_g_sound : forall chk (Pr : mem -> val -> Prop), (forall m s, chk m s = true -> Pr m s) ->
  forall ge m, ObjWorld.part_cells ge m -> part_g chk ge m = true -> forall s, LH.on_part ge m s -> Pr m s.
Proof.
  intros chk Pr CK ge m PC H s (hd & (id & bp & o & Hin & Hs & L) & OL). unfold part_g in H. rewrite forallb_forall in H.
  cbn [Mem.loadv] in L. specialize (H id Hin). rewrite Hs in H.
  pose proof (PC id bp _ hd Hin Hs L) as Bz.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (_ & (q & Eq)). cbn [align_chunk] in Eq.
  change (Z.of_nat ObjWorld.PCELLS) with 1536 in Bz.
  assert (Ej : Ptrofs.unsigned o = 4 * Z.of_nat (Z.to_nat q)) by (rewrite Z2Nat.id by lia; lia).
  assert (Hj : (Z.to_nat q < ObjWorld.PCELLS)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; change (Z.of_nat ObjWorld.PCELLS) with 1536; lia).
  rewrite Ej in L. rewrite forallb_forall in H.
  specialize (H _ (proj2 (in_seq ObjWorld.PCELLS 0 (Z.to_nat q)) (conj (Nat.le_0_l _) Hj))). cbv beta in H.
  rewrite CM.load_eq, L in H. exact (CK _ _ (SQ.lwalk_sound _ _ _ _ _ H OL)).
Qed.
Definition part_b (P : Z -> Z -> Z -> Z -> Z -> Z -> bool) : genv -> mem -> bool := part_g (fun m => dsb m P).
Lemma part_b_sound : forall P ge m, ObjWorld.part_cells ge m -> part_b P ge m = true ->
  forall s, LH.on_part ge m s -> LH.ds_at m P s.
Proof. intros P. exact (part_g_sound _ (fun m => LH.ds_at m P) (fun m => dsb_ok m P)). Qed.
(* not a line seen from above, or a normal y of +-0 *)
Definition fatb (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o =>
      match CM.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 44))) with
      | Some (Vint i) => Int.eq i Int.zero | _ => false end
      || match s16c m b o 10, s16c m b o 14, s16c m b o 16, s16c m b o 20, s16c m b o 22, s16c m b o 26,
               CM.load Mfloat32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 32))) with
         | Some x1, Some z1, Some x2, Some z2, Some x3, Some z3, Some (Vsingle ny) =>
             LH.fat x1 z1 x2 z2 x3 z3 || Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0))
         | _, _, _, _, _, _, _ => false end
  | _ => true
  end.
Lemma fatb_ok : forall m s, fatb m s = true -> LH.fat_at m s.
Proof.
  intros m s H b o -> N. unfold fatb in H. rewrite !s16c_ok, !CM.load_eq in H.
  apply orb_prop in H as [H | H].
  - exfalso. apply N. cbn [LH.sobj Mem.loadv].
    destruct (Mem.load Mint32 m b _) as [[]|]; try discriminate H. apply Int.same_if_eq in H. rewrite H. reflexivity.
  - destruct (LH.s16 m b o 10) as [x1|]; [ | discriminate H ]. destruct (LH.s16 m b o 14) as [z1|]; [ | discriminate H ].
    destruct (LH.s16 m b o 16) as [x2|]; [ | discriminate H ]. destruct (LH.s16 m b o 20) as [z2|]; [ | discriminate H ].
    destruct (LH.s16 m b o 22) as [x3|]; [ | discriminate H ]. destruct (LH.s16 m b o 26) as [z3|]; [ | discriminate H ].
    cbn [Mem.loadv]. destruct (Mem.load Mfloat32 m b _) as [[| | | | ny |]|]; try discriminate H.
    exists x1, z1, x2, z2, x3, z3, ny. repeat (split; [ reflexivity | ]). apply orb_prop in H. exact H.
Qed.
Definition ds_b (ge : genv) (m : mem) : bool := part_b LH.aside ge m && part_g fatb ge m.
Lemma ds_b_sound : forall ge m, ObjWorld.part_cells ge m -> ds_b ge m = true -> LH.ds ge m.
Proof.
  intros ge m PC H. unfold ds_b in H. apply andb_prop in H as [H1 H2].
  split; [ exact (part_b_sound _ _ _ PC H1) | exact (part_g_sound _ _ fatb_ok _ _ PC H2) ].
Qed.

(* ---- 1b. the static lists (SurfMore.st0, sns): static nodes and surfaces
   are the first 2908 and 1352, name no object; no other dynamic word starts a list ---- *)
Definition srfb (P : block) (S0 : Z) (s : val) : bool :=
  match s with
  | Vptr b o => let d := Ptrofs.unsigned o - S0 in Pos.eqb b P && (d mod 48 =? 0) && (0 <=? d) && (d <? 48 * 1352)
  | _ => false end.
Fixpoint stw (P : block) (N0 S0 : Z) (f : nat) (m : mem) (v : val) : bool :=
  match v with
  | Vptr b o =>
      match f with
      | O => false
      | S f => (Ptrofs.unsigned o <? N0 + 8 * 2908)
          && match CM.load Mint32 m b (Ptrofs.unsigned o + 4) with Some s => srfb P S0 s | None => false end
          && match CM.load Mint32 m b (Ptrofs.unsigned o) with Some nx => stw P N0 S0 f m nx | None => false end
      end
  | _ => true end.
Lemma srfb_ok : forall P so s, srfb P (Ptrofs.unsigned so) s = true -> SurfLeaves.srf P so 1352 s.
Proof.
  intros P so s H. destruct s as [| | | | | b o]; try discriminate H. unfold srfb in H. cbv zeta in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Pos.eqb_eq in H1. subst b. apply Z.eqb_eq in H2. apply Z.leb_le in H3. apply Z.ltb_lt in H4.
  set (d := Ptrofs.unsigned o - Ptrofs.unsigned so) in *. pose proof (Z.div_mod d 48 ltac:(lia)) as E.
  exists (d / 48). split; [ lia | ]. replace (Ptrofs.unsigned so + 48 * (d / 48)) with (Ptrofs.unsigned o) by lia.
  rewrite Ptrofs.repr_unsigned. reflexivity.
Qed.
Lemma stw_ok : forall P no so m v ns ss, SurfLists.nl P no m v ns ss -> forall f, stw P (Ptrofs.unsigned no) (Ptrofs.unsigned so) f m v = true ->
  (forall y, In y ns -> y < Ptrofs.unsigned no + 8 * 2908) /\ (forall s, In s ss -> SurfLeaves.srf P so 1352 s).
Proof.
  intros P no so m v ns ss H. induction H as [| o ns s ss nx N L1 L2 K IH]; intros f W; [ split; intros ? [] | ].
  destruct f as [| f]; [ discriminate W | ]. cbn [stw] in W. rewrite !CM.load_eq, L1, L2 in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2]. apply Z.ltb_lt in W1. destruct (IH f W3) as (A & B).
  split; [ intros y [<- | I]; [ exact W1 | exact (A y I) ] | intros x [<- | I]; [ exact (srfb_ok _ _ _ W2) | exact (B x I) ] ].
Qed.
Definition nulb (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o => match CM.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 44))) with Some (Vint i) => Int.eq i Int.zero | _ => false end
  | _ => false end.
Lemma nulb_ok : forall m s, nulb m s = true -> LH.sobj m s = Some (Vint Int.zero).
Proof.
  intros m s H. destruct s as [| | | | | b o]; try discriminate H. unfold nulb in H. rewrite CM.load_eq in H. cbn [LH.sobj Mem.loadv].
  destruct (Mem.load _ m b _) as [[]|]; try discriminate H. apply Int.same_if_eq in H. rewrite H. reflexivity.
Qed.
(* the 1536 words of a partition *)
Definition cells (m : mem) (bp : block) (p : nat -> val -> bool) : bool :=
  forallb (fun j => match CM.load Mint32 m bp (4 * Z.of_nat j) with Some hd => p j hd | None => true end) (seq 0 ObjWorld.PCELLS).
Lemma cells_ok : forall ge m id bp p, ObjWorld.part_cells ge m -> In id part_ids -> Genv.find_symbol ge id = Some bp -> cells m bp p = true ->
  forall z hd, Mem.load Mint32 m bp z = Some hd -> exists j, z = 4 * Z.of_nat j /\ (j < 1536)%nat /\ p j hd = true.
Proof.
  intros ge m id bp p PC Hin Hs H z hd L. pose proof (PC id bp _ hd Hin Hs L) as Bz.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (_ & (q & Eq)). cbn [align_chunk] in Eq. change (Z.of_nat ObjWorld.PCELLS) with 1536 in Bz.
  assert (Ej : z = 4 * Z.of_nat (Z.to_nat q)) by (rewrite Z2Nat.id by lia; lia).
  assert (Hj : (Z.to_nat q < 1536)%nat) by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; change (Z.of_nat 1536) with 1536; lia).
  exists (Z.to_nat q). split; [ exact Ej | split; [ exact Hj | ] ]. unfold cells in H. rewrite forallb_forall in H.
  specialize (H _ (proj2 (in_seq ObjWorld.PCELLS 0 (Z.to_nat q)) (conj (Nat.le_0_l _) Hj))). cbv beta in H.
  rewrite CM.load_eq, <- Ej, L in H. exact H.
Qed.
Definition stat_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge SurfMore.SC._gStaticSurfacePartition, Genv.find_symbol ge SurfMore.SC._gDynamicSurfacePartition,
        Genv.find_symbol ge surface_load._sSurfaceNodePool, Genv.find_symbol ge surface_load._sSurfacePool with
  | Some bst, Some bdp, Some bnp, Some bsp =>
      match CM.load Mint32 m bnp 0, CM.load Mint32 m bsp 0 with
      | Some (Vptr P no), Some (Vptr _ so) =>
          cells m bst (fun _ hd => stw P (Ptrofs.unsigned no) (Ptrofs.unsigned so) SF m hd && SQ.lwalk (nulb m) SF m hd)
          && cells m bdp (fun j hd => Nat.even j || match hd with Vptr _ _ => false | _ => true end)
      | _, _ => false end
  | _, _, _, _ => false end.
Lemma stat_b_ok : forall ge m, ObjWorld.part_cells ge m -> stat_b ge m = true -> SurfMore.st0 ge m /\ SurfMore.sns ge m.
Proof.
  intros ge m PC H. unfold stat_b in H.
  destruct (Genv.find_symbol ge SurfMore.SC._gStaticSurfacePartition) as [bst|] eqn:S1; [ | discriminate H ].
  destruct (Genv.find_symbol ge SurfMore.SC._gDynamicSurfacePartition) as [bdp|] eqn:S2; [ | discriminate H ].
  destruct (Genv.find_symbol ge surface_load._sSurfaceNodePool) as [bnp|] eqn:S3; [ | discriminate H ].
  destruct (Genv.find_symbol ge surface_load._sSurfacePool) as [bsp|] eqn:S4; [ | discriminate H ].
  rewrite !CM.load_eq in H. destruct (Mem.load Mint32 m bnp 0) as [[| | | | | P no]|] eqn:L3; try discriminate H.
  destruct (Mem.load Mint32 m bsp 0) as [[| | | | | P2 so]|] eqn:L4; try discriminate H. apply andb_prop in H as [A B].
  pose proof (cells_ok ge m surface_collision._gStaticSurfacePartition bst _ PC ltac:(cbn; auto) S1 A) as CA. pose proof (cells_ok ge m surface_collision._gDynamicSurfacePartition bdp _ PC ltac:(cbn; auto) S2 B) as CB.
  split; [ split | ].
  - intros b o hd s Sb L O. rewrite S1 in Sb. injection Sb as <-. destruct (CA _ _ L) as (j & _ & _ & Q). cbv beta in Q.
    apply andb_prop in Q as [_ Q]. exact (nulb_ok _ _ (SQ.lwalk_sound _ _ _ _ _ Q O)).
  - intros b o hd s Sb L O. rewrite S2 in Sb. injection Sb as <-. destruct (CB _ _ L) as (j & Ej & Hj & Q). cbv beta in Q.
    apply orb_prop in Q as [Q | Q]; [ | exfalso; inversion O; subst; discriminate Q ].
    apply Nat.even_spec in Q as (i & ->). unfold SurfMore.hd_cell. rewrite Ej. split; [ | change (Z.of_nat ObjWorld.PCELLS) with 1536 in *; lia ].
    replace (4 * Z.of_nat (2 * i)) with (Z.of_nat i * 8) by lia. apply Z.mod_mul. lia.
  - intros bst' bnp' bsp' P' no' so' z hd ns ss E1 E3 E4 K3 K4 L K. rewrite S1 in E1. injection E1 as <-. rewrite S3 in E3. injection E3 as <-.
    rewrite S4 in E4. injection E4 as <-. rewrite L3 in K3. injection K3 as <- <-. rewrite L4 in K4. injection K4 as -> <-.
    destruct (CA _ _ L) as (j & _ & _ & Q). cbv beta in Q. apply andb_prop in Q as [Q _]. exact (stw_ok _ _ _ _ _ _ _ K _ Q).
Qed.

(* gCamera is in the pools' block, and LidView.cam_ok holds *)
Definition cam_at (ge : genv) (m : mem) : Prop := exists P no so o,
  ObjWorld.gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m /\ ObjWorld.gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m
  /\ LH.gl ge m Mint32 camera._gCamera 0 = Some (Vptr P o)
  /\ ~ LsContract.gblk ge LidView.NBL P /\ ~ LidView.PBW P no so P (Ptrofs.unsigned o + LH.C_CUT).
Definition cam_b (ge : genv) (m : mem) : bool :=
  match LH.gl ge m Mint32 surface_load._sSurfaceNodePool 0, LH.gl ge m Mint32 surface_load._sSurfacePool 0, LH.gl ge m Mint32 camera._gCamera 0 with
  | Some (Vptr P no), Some (Vptr P1 so), Some (Vptr P2 o) =>
      let z := Ptrofs.unsigned o + LH.C_CUT in
      Pos.eqb P1 P && Pos.eqb P2 P
      && forallb (fun id => match Genv.find_symbol ge id with Some b => negb (Pos.eqb b P) | None => true end) LidView.NBL
      && negb ((Ptrofs.unsigned no - ObjWorld.SI_SPAN <=? z) && (z <? Ptrofs.unsigned no + 56000))
      && negb ((Ptrofs.unsigned so <=? z) && (z <? Ptrofs.unsigned so + 110400))
  | _, _, _ => false end.
Lemma gl_gcell : forall ge m id v, LH.gl ge m Mint32 id 0 = Some v -> ObjWorld.gcell ge id Mint32 v m.
Proof.
  intros ge m id v H. unfold LH.gl in H. destruct (Genv.find_symbol ge id) as [b|] eqn:S; [ | discriminate H ].
  exists b. split; [ exact S | rewrite CM.load_eq in H; exact H ].
Qed.
Lemma cam_b_ok : forall ge m, cam_b ge m = true -> cam_at ge m.
Proof.
  intros ge m H. unfold cam_b in H.
  destruct (LH.gl ge m Mint32 surface_load._sSurfaceNodePool 0) as [[| | | | |P no]|] eqn:L1; try discriminate H.
  destruct (LH.gl ge m Mint32 surface_load._sSurfacePool 0) as [[| | | | |P1 so]|] eqn:L2; try discriminate H.
  destruct (LH.gl ge m Mint32 camera._gCamera 0) as [[| | | | |P2 o]|] eqn:L3; try discriminate H.
  cbv zeta in H. apply andb_prop in H as [H R2]. apply andb_prop in H as [H R1]. apply andb_prop in H as [H N]. apply andb_prop in H as [E1 E2].
  apply Pos.eqb_eq in E1, E2. subst P1 P2. exists P, no, so, o.
  split; [ exact (gl_gcell _ _ _ _ L1) | split; [ exact (gl_gcell _ _ _ _ L2) | split; [ exact L3 | split ] ] ].
  - intros (id & I & S). pose proof (proj1 (forallb_forall _ _) N id I) as Q. cbv beta in Q. rewrite S, Pos.eqb_refl in Q. discriminate Q.
  - apply negb_true_iff in R1, R2. apply andb_false_iff in R1, R2. rewrite Z.leb_gt, Z.ltb_ge in R1, R2. intros (_ & [R | R]); lia.
Qed.
Lemma cam_at_ok : forall lp m, cam_at (lp_ge lp) m -> exists P no so o,
  LidView.cam_ok lp P no so m /\ LH.gl (lp_ge lp) m Mint32 camera._gCamera 0 = Some (Vptr P o)
  /\ ObjWorld.gcell (lp_ge lp) surface_load._sSurfaceNodePool Mint32 (Vptr P no) m /\ ObjWorld.gcell (lp_ge lp) surface_load._sSurfacePool Mint32 (Vptr P so) m.
Proof.
  intros lp m (P & no & so & o & C1 & C2 & L & N1 & N2). exists P, no, so, o. split; [ | auto ].
  intros b o' L'. rewrite L in L'. injection L' as <- <-. exact (conj N1 N2).
Qed.

(* nl lids, unl: the cannon is unlocked *)
Definition vchk (nl : nat) (unl : bool) (ge : genv) (m : mem) : bool :=
  match LH.rd_view ge m with
  | Some v => LH.holdv_b v (LH.gplat ge m)
      && (negb (LH.v_unl v) || Nat.eqb nl 0 || part_b LH.outb ge m)
      && Nat.eqb (List.length (LH.v_lids v)) nl && Nat.eqb (List.length (LH.v_buds v)) 1 && Bool.eqb (LH.v_unl v) unl
  | None => false end.
Definition hchk (nl : nat) (unl : bool) (ge : genv) (m : mem) : bool := vchk nl unl ge m && ds_b ge m && LidPlace.places_b nl 7 ge m && stat_b ge m && SavePin.sav_pin_b ge m && cam_b ge m.

Definition facts (nl : nat) (unl : bool) (ge : genv) (m : mem) : Prop :=
  (LidPlace.holdp_b ge m /\ (SurfMore.st0 ge m /\ SurfMore.sns ge m) /\ SavePin.sav_pin ge m) /\ exists v, LH.rd_view ge m = Some v /\ List.length (LH.v_lids v) = nl
    /\ List.length (LH.v_buds v) = 1%nat /\ LH.v_unl v = unl /\ cam_at ge m.

Lemma hchk_sound : forall nl unl ge m, ObjWorld.part_cells ge m -> hchk nl unl ge m = true -> facts nl unl ge m.
Proof.
  intros nl unl ge m PC H. unfold hchk in H. apply andb_prop in H as [H Cm]. apply cam_b_ok in Cm. apply andb_prop in H as [H Sf]. apply SavePin.sav_pin_b_ok in Sf. apply andb_prop in H as [H Sb]. apply (stat_b_ok ge m PC) in Sb. pose proof (conj Sb Sf) as Sb'. clear Sb Sf. rename Sb' into Sb. apply andb_prop in H as [H Pl]. apply LidPlace.places_b_ok in Pl. apply andb_prop in H as [H D]. unfold vchk in H.
  destruct (LH.rd_view ge m) as [v|] eqn:R; [ | discriminate H ].
  apply andb_prop in H as [H Eu]. apply andb_prop in H as [H Eb]. apply andb_prop in H as [H El].
  apply andb_prop in H as [Hv Hg]. apply Nat.eqb_eq in El, Eb. apply Bool.eqb_prop in Eu.
  assert (P : exists pool, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool).
  { unfold LH.rd_view in R. destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|]; [ | discriminate R ].
    exists pool. reflexivity. }
  destruct P as (pool & P). split; [ split; [ split; [ split | exact Pl ] | exact Sb ] | ].
  - split; [ exact (ds_b_sound _ _ PC D) | ]. exists v, pool. split; [ exact R | split; [ exact P | ] ].
    split; [ unfold LH.holdv_b in Hv; do 5 (apply andb_prop in Hv as [Hv _]); exact Hv | ].
    intros l Hin U Hh. rewrite U in Hg. apply orb_prop in Hg as [Hg | Hg].
    + apply Nat.eqb_eq in Hg. subst nl. destruct (LH.v_lids v); [ destruct Hin | discriminate El ].
    + intros s Hs _. exact (part_b_sound _ _ _ PC Hg s Hs).
  - exists v. split; [ exact R | exact Hv ].
  - exists v. auto.
Qed.

(* ---- 2. the save file's cannon bit ---- *)
Definition unlock (ge : genv) (m : mem) : option mem :=
  match Genv.find_symbol ge save_file._gSaveBuffer, LH.zs (LH.gl ge m Mint16signed save_file._gCurrSaveFileNum 0),
        LH.zs (LH.gl ge m Mint16signed save_file._gCurrCourseNum 0) with
  | Some b, Some f, Some c => CM.store Mint8unsigned m b (LH.S_FILE * (f - 1) + LH.S_STARS + c) (Vint (Int.repr 128))
  | _, _, _ => None end.
Lemma unlock_keep : forall ge m mu, unlock ge m = Some mu -> acc_keep m mu.
Proof.
  intros ge m mu H. unfold unlock in H. destruct (Genv.find_symbol _ _); [ | discriminate H ].
  destruct (LH.zs _); [ | discriminate H ]. destruct (LH.zs _); [ | discriminate H ]. exact (cm_store_keep _ _ _ _ _ _ H).
Qed.

(* ---- 3. the run ---- *)
Definition frame (ge : genv) (m : mem) : option mem :=
  TS.frame_end (ex_call ge BootRun.world FUEL) (ex_stmt ge BootRun.world FUEL) m.
(* the linked objects are arguments: a definition that matches on ge12 itself
   takes 22 minutes to elaborate *)
Definition withm {A} (oge : option genv) (oast : option (AST.program (Ctypes.fundef function) type))
    (d : A) (f : genv -> mem -> A) : A :=
  match oge, oast with
  | Some ge, Some ast =>
      match alloc_globals_c (Genv.globalenv ast) Mem.empty (AST.prog_defs ast) with
      | Some m0 => match aud_wit ge m0 with Some m => f ge m | None => d end
      | None => d end
  | _, _ => d end.

Definition start_b (ge : genv) (m : mem) : bool :=
  hchk 2 false ge m
  && match frame ge m with Some m4 => hchk 2 false ge m4 | None => false end
  && match unlock ge m with
     | Some mu => hchk 2 true ge mu && match frame ge mu with Some m4 => hchk 0 true ge m4 | None => false end
     | None => false end.

Lemma pcells : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  forall m, acc_keep m0 m -> ObjWorld.part_cells (lp_ge lp) m.
Proof.
  intros lp H12 m0 Hinit m (_ & K) id bp z hd Hin Hs L.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (RP & _).
  assert (Pz : Mem.perm m bp z Cur Readable) by (apply RP; cbn [size_chunk]; lia).
  change (lp_ge lp) with (globalenv lp) in Hs.
  assert (V : Plt bp (Mem.nextblock m0)) by exact (Genv.find_symbol_not_fresh _ _ Hinit Hs).
  apply (perm_same m m0 bp z Cur Readable (K bp V)) in Pz.
  pose proof (part_bound lp H12 m0 Hinit id bp Hin Hs z Cur Readable Pz) as B.
  change (Z.of_nat ObjWorld.PCELLS) with 1536. lia.
Qed.

Local Opaque FUEL.
Lemma hold_start_of : withm ge12 ast12 false start_b = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ facts 2 false (lp_ge lp) m
    /\ (BootRun.world_ok (lp_ge lp) -> TS.frame_to (lp_ge lp) m m4) /\ facts 2 false (lp_ge lp) m4
    /\ unlock (lp_ge lp) m = Some mu /\ facts 2 true (lp_ge lp) mu
    /\ (BootRun.world_ok (lp_ge lp) -> TS.frame_to (lp_ge lp) mu mu4) /\ facts 0 true (lp_ge lp) mu4.
Proof.
  intros W lp H12 m0 Hinit. pose proof (pcells lp H12 m0 Hinit) as PC.
  change (lp_ge lp) with (globalenv lp) in *. unfold withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W.
  destruct (aud_wit (globalenv lp) m0) as [m|] eqn:Ew; [ | discriminate W ].
  pose proof (TS.wit_keep _ _ _ Ew) as K1. unfold start_b, frame in W.
  apply andb_prop in W as [W W3]. apply andb_prop in W as [W1 W2].
  destruct (TS.frame_end _ _ m) as [m4|] eqn:Ef; [ | discriminate W2 ].
  destruct (TS.frame_end_real (globalenv lp) m m4 Ef) as (K2 & E2).
  destruct (unlock (globalenv lp) m) as [mu|] eqn:Eu; [ | discriminate W3 ].
  apply andb_prop in W3 as [W3 W4]. pose proof (unlock_keep _ _ _ Eu) as K3.
  destruct (TS.frame_end _ _ mu) as [mu4|] eqn:Ef4; [ | discriminate W4 ].
  destruct (TS.frame_end_real (globalenv lp) mu mu4 Ef4) as (K4 & E4).
  pose proof (acc_keep_trans _ _ _ K1 K3) as K13.
  exists m, m4, mu, mu4. split; [ reflexivity | ].
  split; [ exact (hchk_sound _ _ _ _ (PC _ K1) W1) | split; [ exact E2 | ] ].
  split; [ exact (hchk_sound _ _ _ _ (PC _ (acc_keep_trans _ _ _ K1 K2)) W2) | split; [ exact Eu | ] ].
  split; [ exact (hchk_sound _ _ _ _ (PC _ K13) W3) | split; [ exact E4 | ] ].
  exact (hchk_sound _ _ _ _ (PC _ (acc_keep_trans _ _ _ K13 K4)) W4).
Qed.

Local Transparent FUEL.
Lemma start_b_true : withm ge12 ast12 false start_b = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Theorem hold_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  exists m m4 mu mu4, aud_wit (lp_ge lp) m0 = Some m /\ facts 2 false (lp_ge lp) m
    /\ (BootRun.world_ok (lp_ge lp) -> TS.frame_to (lp_ge lp) m m4) /\ facts 2 false (lp_ge lp) m4
    /\ unlock (lp_ge lp) m = Some mu /\ facts 2 true (lp_ge lp) mu
    /\ (BootRun.world_ok (lp_ge lp) -> TS.frame_to (lp_ge lp) mu mu4) /\ facts 0 true (lp_ge lp) mu4.
Proof. exact (hold_start_of start_b_true). Qed.
