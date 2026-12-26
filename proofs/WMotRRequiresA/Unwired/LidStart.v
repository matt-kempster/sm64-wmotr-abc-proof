(* ======================================================================= *)
(* LidStart.v -- clause H (LidPlace.holdp_b) at the real start.             *)
(*   hold_start  H holds at the real start state (StartTerrain.wit_chain's   *)
(*               m11, cannon locked) and after the one real frame run from   *)
(*               it; and the same with the cannon already unlocked in the    *)
(*               save file, where that frame frees both lids.                *)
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
From SM64.Generated Require save_file object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SquishStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require TabsStart LidHold LidPlace.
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

(* nl lids, unl: the cannon is unlocked *)
Definition vchk (nl : nat) (unl : bool) (ge : genv) (m : mem) : bool :=
  match LH.rd_view ge m with
  | Some v => LH.holdv_b v (LH.gplat ge m)
      && (negb (LH.v_unl v) || Nat.eqb nl 0 || part_b LH.outb ge m)
      && Nat.eqb (List.length (LH.v_lids v)) nl && Nat.eqb (List.length (LH.v_buds v)) 1 && Bool.eqb (LH.v_unl v) unl
  | None => false end.
Definition hchk (nl : nat) (unl : bool) (ge : genv) (m : mem) : bool := vchk nl unl ge m && ds_b ge m && LidPlace.places_b nl 7 ge m.

Definition facts (nl : nat) (unl : bool) (ge : genv) (m : mem) : Prop :=
  LidPlace.holdp_b ge m /\ exists v, LH.rd_view ge m = Some v /\ List.length (LH.v_lids v) = nl
    /\ List.length (LH.v_buds v) = 1%nat /\ LH.v_unl v = unl.

Lemma hchk_sound : forall nl unl ge m, ObjWorld.part_cells ge m -> hchk nl unl ge m = true -> facts nl unl ge m.
Proof.
  intros nl unl ge m PC H. unfold hchk in H. apply andb_prop in H as [H Pl]. apply LidPlace.places_b_ok in Pl. apply andb_prop in H as [H D]. unfold vchk in H.
  destruct (LH.rd_view ge m) as [v|] eqn:R; [ | discriminate H ].
  apply andb_prop in H as [H Eu]. apply andb_prop in H as [H Eb]. apply andb_prop in H as [H El].
  apply andb_prop in H as [Hv Hg]. apply Nat.eqb_eq in El, Eb. apply Bool.eqb_prop in Eu.
  assert (P : exists pool, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool).
  { unfold LH.rd_view in R. destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|]; [ | discriminate R ].
    exists pool. reflexivity. }
  destruct P as (pool & P). split; [ split; [ split | exact Pl ] | ].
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
