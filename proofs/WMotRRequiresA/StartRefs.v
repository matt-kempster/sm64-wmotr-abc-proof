(* spine-root: GOAL-2 coverage -- at the real start nothing the invariant follows leads to an object slot that no list holds (FreeResidue.obj_refs). *)
(* refs_b is run in Coq (vm) on StartSat's memory (aud_wit).  no surface names an object; the parents of listed red coins and coin
   formations and Mario's counted entries are listed; gMarioPlatform is NULL; the static partition names the surface pool's block. *)
From Coq Require Import ZArith Bool List Lia.
From compcert Require Import Coqlib Globalenvs Memory AST Values Integers Ctypes Clight.
From SM64.Generated Require surface_load surface_collision platform_displacement object_list_processor.
From SM64.Proofs Require Import Interp.LinkGenv Interp.InitMemC Interp.InterpFrame.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import TerrainRun AudioBoot.
From SM64.Proofs.WMotRRequiresA Require FloorList LidHold LidStart ObjWorld FreeResidue FreeResidueStart.
Import ListNotations.
Local Open Scope Z_scope.
Module LS := LidStart.
Module OW := ObjWorld.
Module FR := FreeResidue.
Module CM := FR.CM.

Definition noobj (m : mem) (s : val) : bool :=
  match s with Vptr b o => match CM.load Mint32 m b (Ptrofs.unsigned o + OW.S_OBJ) with Some (Vptr _ _) => false | _ => true end | _ => true end.
(* the value is no slot pointer, or a slot of l *)
Definition slot_in (l : list Z) (v : option val) : bool :=
  match v with Some (Vptr b o) => match OW.slot_of (Ptrofs.unsigned o) with Some j => existsb (Z.eqb j) l | None => true end | _ => true end.
Definition mlist_b (pool : block) (m : mem) (l : list Z) (k : Z) : bool :=
  match CM.load Mint16signed m pool (k * OW.OSZ + OW.O_NCOLL) with
  | Some (Vint n) => forallb (fun i => (Int.signed n <=? i) || slot_in l (CM.load Mint32 m pool (k * OW.OSZ + OW.O_COLLS + 4 * i))) [0; 1; 2; 3]
  | _ => false end.
Definition refs_b (ge : genv) (m : mem) : bool :=
  LS.part_g noobj ge m &&
  match Genv.find_symbol ge object_list_processor._gObjectPool, Genv.find_symbol ge object_list_processor._gObjectListArray,
        Genv.find_symbol ge object_list_processor._gMarioObject, Genv.find_symbol ge platform_displacement._gMarioPlatform with
  | Some pool, Some la, Some gmo, Some pl =>
      match OW.rings m pool la with
      | Some rs => let l := concat rs in
          forallb (fun k => negb (OW.runs ge pool m k OW.COINFS || OW.runs ge pool m k OW.REDS) || slot_in l (CM.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT))) l
          && match CM.load Mint32 m gmo 0 with
             | Some (Vptr b o) => match OW.slot_of (Ptrofs.unsigned o) with Some k => mlist_b pool m l k | None => false end
             | _ => false end
      | None => false end
      && match CM.load Mint32 m pl 0 with Some (Vint z) => Int.eq z Int.zero | _ => false end
  | _, _, _, _ => false end
  && match Genv.find_symbol ge surface_load._sSurfacePool, Genv.find_symbol ge surface_collision._gStaticSurfacePartition with
     | Some bs, Some bp => match CM.load Mint32 m bs 0 with
         | Some (Vptr P _) => existsb (fun j => match CM.load Mint32 m bp (4 * Z.of_nat j) with Some (Vptr P' _) => Pos.eqb P' P | _ => false end) (seq 0 OW.PCELLS)
         | _ => false end
     | _, _ => false end.

(* the main pool's block, as the surface pool names it, is one a named global points into *)
Definition pool_named (ge : genv) (m : mem) : Prop :=
  exists bs bp P so z o, Genv.find_symbol ge surface_load._sSurfacePool = Some bs /\ Mem.load Mint32 m bs 0 = Some (Vptr P so)
    /\ Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp /\ 0 <= z < 6144 /\ Mem.load Mint32 m bp z = Some (Vptr P o).

Lemma slot_u : forall k, 0 <= k < OW.NSLOT -> OW.slot_of (Ptrofs.unsigned (Ptrofs.repr (k * OW.OSZ))) = Some k.
Proof.
  intros k Hk. unfold OW.NSLOT, OW.OSZ in *. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia).
  unfold OW.slot_of, OW.NSLOT, OW.OSZ. rewrite Z.mod_mul, Z.div_mul by lia.
  replace (0 <=? k * 608) with true by (symmetry; apply Z.leb_le; lia). replace (k * 608 <? 240 * 608) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma slot_in_ok : forall l m pool z j, 0 <= j < OW.NSLOT -> slot_in l (CM.load Mint32 m pool z) = true -> Mem.load Mint32 m pool z = Some (OW.slot_v pool j) -> In j l.
Proof.
  intros l m pool z j Hj H L. rewrite CM.load_eq, L in H. unfold slot_in, OW.slot_v in H. rewrite (slot_u j Hj) in H.
  apply existsb_exists in H as (x & Hx & E). apply Z.eqb_eq in E. subst x. exact Hx.
Qed.

Lemma swalk_in : forall P no m f hd l s, OW.swalk P no m f hd = Some l -> In s l -> FloorList.on_list m hd s.
Proof.
  intros P no m f. induction f as [| f IH]; intros hd l s H I; [ discriminate H | ]. cbn [OW.swalk] in H.
  destruct hd as [| i | | | | b o]; try discriminate H; [ destruct (Int.eq i Int.zero); [ injection H as <-; destruct I | discriminate H ] | ].
  destruct (_ && _); [ | discriminate H ]. rewrite !CM.load_eq in H.
  destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))) as [s0|] eqn:Ls; [ | discriminate H ].
  destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)))) as [nx|] eqn:Ln; [ | discriminate H ].
  destruct (OW.swalk P no m f nx) as [l'|] eqn:W; [ | discriminate H ]. cbn [option_map] in H. injection H as <-.
  destruct I as [<- | I]; [ apply FloorList.ol_here; exact Ls | eapply FloorList.ol_next; [ exact Ln | exact (IH nx l' s W I) ] ].
Qed.
Lemma refs_of : forall ge m, OW.part_cells ge m -> refs_b ge m = true -> FR.obj_refs ge m /\ FreeResidueStart.plat_null ge m /\ pool_named ge m.
Proof.
  intros ge m PC B. unfold refs_b in B. apply andb_prop in B as [B N]. apply andb_prop in B as [Su B].
  destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|] eqn:Sp; [ | discriminate B ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|] eqn:Sl; [ | discriminate B ].
  destruct (Genv.find_symbol ge object_list_processor._gMarioObject) as [gmo|] eqn:Sg; [ | discriminate B ].
  destruct (Genv.find_symbol ge platform_displacement._gMarioPlatform) as [pl|] eqn:Spl; [ | discriminate B ].
  apply andb_prop in B as [B Pn]. destruct (OW.rings m pool la) as [rs|] eqn:R; [ | discriminate B ]. cbv zeta in B. apply andb_prop in B as [Fa Ma].
  split; [ | split ].
  - intros p' l' g' rs' S1 S2 S3 R'. rewrite Sp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-. rewrite Sg in S3. injection S3 as <-.
    rewrite R in R'. injection R' as <-. rewrite forallb_forall in Fa.
    assert (Par : forall k j id, id = OW.COINFS \/ id = OW.REDS -> In k (concat rs) -> OW.runs ge pool m k id = true -> 0 <= j < OW.NSLOT ->
      Mem.load Mint32 m pool (k * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) -> In j (concat rs)).
    { intros k j id Hid Hk Hr Hj L. pose proof (Fa k Hk) as Q. cbv beta in Q.
      assert (E : OW.runs ge pool m k OW.COINFS || OW.runs ge pool m k OW.REDS = true) by (destruct Hid as [-> | ->]; rewrite Hr; [ reflexivity | apply orb_true_r ]).
      rewrite E in Q. exact (slot_in_ok _ _ _ _ _ Hj Q L). }
    constructor.
    + intros P no so id bp z hd l o k _ _ _ Hin Sb Lz W Io _ _ Ls. exfalso.
      assert (Bz : 0 <= z < 6144) by exact (PC id bp z hd Hin Sb Lz).
      assert (Pt : LidHold.on_part ge m (Vptr P o)).
      { exists hd. split; [ | exact (swalk_in _ _ _ _ _ _ _ W Io) ]. exists id, bp, (Ptrofs.repr z). split; [ exact Hin | split; [ exact Sb | ] ].
        cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). exact Lz. }
      pose proof (LS.part_g_sound noobj (fun m s => noobj m s = true) (fun _ _ H => H) ge m PC Su _ Pt) as Q. cbv beta in Q.
      unfold noobj in Q. rewrite CM.load_eq, Ls in Q. discriminate Q.
    + intros k j Hk Hr Hj L. exact (Par k j _ (or_introl eq_refl) Hk Hr Hj L).
    + intros k j Hk Hr Hj L. exact (Par k j _ (or_intror eq_refl) Hk Hr Hj L).
    + intros k i j Hk Lg Hi (n & Ln & Hn) Hj L. rewrite CM.load_eq, Lg in Ma. unfold OW.slot_v in Ma. rewrite (slot_u k Hk) in Ma.
      unfold mlist_b in Ma. rewrite CM.load_eq, Ln in Ma. rewrite forallb_forall in Ma.
      specialize (Ma i ltac:(cbn [In]; lia)). apply orb_prop in Ma as [Q | Q]; [ apply Z.leb_le in Q; lia | ].
      exact (slot_in_ok _ _ _ _ _ Hj Q L).
  - intros bp Sb. rewrite Spl in Sb. injection Sb as <-. rewrite CM.load_eq in Pn. destruct (Mem.load Mint32 m pl 0) as [[| z | | | | ]|]; try discriminate Pn.
    apply Int.same_if_eq in Pn. rewrite Pn. reflexivity.
  - destruct (Genv.find_symbol ge surface_load._sSurfacePool) as [bs|] eqn:Ss; [ | discriminate N ].
    destruct (Genv.find_symbol ge surface_collision._gStaticSurfacePartition) as [bp|] eqn:Sb; [ | discriminate N ]. rewrite CM.load_eq in N.
    destruct (Mem.load Mint32 m bs 0) as [[| | | | | P so]|] eqn:Ls; try discriminate N. apply existsb_exists in N as (j & Hj & Q).
    rewrite CM.load_eq in Q. destruct (Mem.load Mint32 m bp (4 * Z.of_nat j)) as [[| | | | | P' o]|] eqn:Lp; try discriminate Q.
    apply Pos.eqb_eq in Q. subst P'. apply in_seq in Hj. exists bs, bp, P, so, (4 * Z.of_nat j), o. refine (conj Ss (conj Ls (conj Sb (conj _ Lp)))).
    destruct Hj as (_ & Hj). apply Nat2Z.inj_lt in Hj. change (Z.of_nat (0 + OW.PCELLS)) with 1536 in Hj. lia.
Qed.

Local Opaque FUEL.
Lemma refs_start_of : LS.withm ge12 ast12 false refs_b = true -> forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 ->
  forall m, aud_wit (lp_ge lp) m0 = Some m -> FR.obj_refs (lp_ge lp) m /\ FreeResidueStart.plat_null (lp_ge lp) m /\ pool_named (lp_ge lp) m.
Proof.
  intros W lp H12 m0 Hinit m Ew. pose proof (LS.pcells lp H12 m0 Hinit) as PC.
  change (lp_ge lp) with (globalenv lp) in *. unfold LS.withm in W.
  rewrite (ge12_ok lp H12), (ast12_ok lp H12) in W. rewrite (init_mem_c _ _ Hinit) in W. rewrite Ew in W.
  exact (refs_of _ m (PC _ (LS.TS.wit_keep _ _ _ Ew)) W).
Qed.
Local Transparent FUEL.
Lemma refs_true : LS.withm ge12 ast12 false refs_b = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem refs_start : forall lp, linked12 lp -> forall m0, Genv.init_mem lp = Some m0 -> forall m, aud_wit (lp_ge lp) m0 = Some m ->
  FR.obj_refs (lp_ge lp) m /\ FreeResidueStart.plat_null (lp_ge lp) m /\ pool_named (lp_ge lp) m.
Proof. exact (refs_start_of refs_true). Qed.
