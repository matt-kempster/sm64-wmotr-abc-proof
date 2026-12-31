(* CanSwap.v -- the invariant across the relabelling of one listed slot from a stand-in script to a new bhvCannon: LidHole's        *)
(* method, the hole being the command cell and oBehavior.  Both cells change in ONE step: tie_ok forbids bhvCannon in            *)
(* oBehavior alone, fix_at in the command cell alone.                                                                            *)
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load surface_collision object_list_processor level_update mario
  area platform_displacement behavior_script interaction debug behavior_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal
  SpawnInit ActionValueFrame NoAImpliesNoFlyLinked AGates.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import NoAActions FloorList FloorExec FfWorld AnimData AnimWorld RenderKeep BhvVM WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require AnimKeep.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing PollKeep PlatformKeep ClearKeep BhvStep.
From SM64.Proofs.WMotRRequiresA Require ObjExit FieldWin ObjVmSwap ObjInv.
From SM64.Proofs.WMotRRequiresA Require BlindKeep ObjPhase SurfXf RedRoom ObjAlloc ObjCreate ObjFrame SpawnOw NvTab ObjRows SpawnPc UnloadRows StepFree GsfrKeep PreKeep.
From SM64.Proofs.WMotRRequiresA Require LidCan.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module OW := ObjWorld.
Module PK := PollKeep.

Ltac iow := apply ObjVmSwap.in_ow; vm_compute; reflexivity.

Module OLP := object_list_processor.
Module RR := RedRoom.
Module BS := SM64.Generated.behavior_script.

Definition SPW (a b : Z) : Prop := b <= 460 \/ (468 <= a /\ b <= 524) \/ 528 <= a.
(* the scripts obj_w names, bhvCannon aside *)
Definition nmd : list ident := [OW.BOXS; OW.LIDS; OW.HSTARS; OW.MARIOS; OW.COINFS; OW.REDS; OW.POLES; OW.TEXTS; OW.COINF] ++ OW.sink_ids ++ OW.pbc_ids.
Definition nmb : list ident := [OW.BOXS; OW.LIDS; OW.HSTARS].

Lemma fresh_ext : forall pool m m' k bc, (forall ch z, Mem.load ch m' pool z = Mem.load ch m pool z) -> LidCan.fresh_can pool m k bc -> LidCan.fresh_can pool m' k bc.
Proof.
  intros pool m m' k bc E [A1 A2 A3 A4 A5 (f & A6 & A6') (A7 & A8 & A9) (x & y & z & I & P1 & P2 & P3)]. constructor; try (rewrite E; assumption).
  - exists f. rewrite E. exact (conj A6 A6').
  - split; [ | split ]; rewrite E; assumption.
  - exists x, y, z. split; [ exact I | split; [ | split ]; rewrite E; assumption ].
Qed.

Section OWH.
  Variables (m m' : mem) (ge : genv) (pool : block) (k0 : Z) (bc : block).

  Hypothesis Kd : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ ->
    (k <> k0 \/ SPW off (off + size_chunk ch)) ->
    Mem.load ch m' pool (k * OW.OSZ + off) = Mem.load ch m pool (k * OW.OSZ + off).
  Hypothesis Scn : Genv.find_symbol ge OW.CANS = Some bc.
  Hypothesis Fc : LidCan.fresh_can pool m' k0 bc.
  Hypothesis NR : forall id, In id (OW.CANS :: nmd) -> OW.runs ge pool m k0 id = false.
  Hypothesis NB : forall id, In id nmb -> OW.is_bhv_b ge pool m id k0 = false.

  Ltac sd := unfold SPW, OW.O_BHV, OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.O_ACTION, OW.O_HSCOUNT, OW.O_BP2,
    OW.O_FLAGS, OW.O_NEXT, OW.O_PREV, OW.OSZ, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF,
    HITBOX_H_OFF, OW.O_RTYPE, OW.O_RINFO, OW.G_PREV, OW.G_NEXT, OW.G_PAR, OW.O_PARENT,
    OW.O_COLL, OW.O_TIMER, OW.O_PREVACT, OW.O_HOMEX, OW.O_HOMEY, OW.O_HOMEZ, OW.O_INTSTAT,
    OW.O_NCOLL, OW.O_COLLS, OW.O_BPARAMS, RAW_OFF in *; cbn [size_chunk]; lia.

  Ltac nm := unfold nmd, nmb; cbn [In app]; auto 14.

  Lemma act_f : forall k c, (exists f, Mem.load Mint16signed m pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c) ->
    exists f, Mem.load Mint16signed m' pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint f) /\ Int.and f Int.one = c.
  Proof. intros k c (f & Lf & E). exists f. rewrite Kd by sd. exact (conj Lf E). Qed.

  Lemma ld32_d : forall k off, 0 <= off -> off + 4 <= OW.OSZ ->
    (k <> k0 \/ SPW off (off + 4)) ->
    OW.ld32 m' pool (k * OW.OSZ + off) = OW.ld32 m pool (k * OW.OSZ + off).
  Proof. intros k off A B C. unfold OW.ld32. rewrite !CM.load_eq. apply Kd; assumption. Qed.

  Lemma runs_ne : forall k id, k <> k0 -> OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof. intros k id N. unfold OW.runs. rewrite ld32_d by sd. reflexivity. Qed.
  Lemma runs_n : forall k id, In id nmd -> OW.runs ge pool m' k id = OW.runs ge pool m k id.
  Proof.
    intros k id I. destruct (Z.eq_dec k k0) as [-> | N]; [ | exact (runs_ne k id N) ].
    rewrite (NR id (or_intror I)). exact (LidCan.fc_no ge pool m' k0 bc Scn Fc id I).
  Qed.
  Lemma ne_of_runs : forall k id, In id (OW.CANS :: nmd) -> OW.runs ge pool m k id = true -> k <> k0.
  Proof. intros k id I R ->. rewrite (NR id I) in R. discriminate R. Qed.

  Lemma ring_from_d : forall hb, (forall z, OW.ld32 m' hb z = OW.ld32 m hb z) ->
    forall n ho prev cur, OW.ring_from m' pool hb ho prev cur n = OW.ring_from m pool hb ho prev cur n.
  Proof.
    intros hb Kh n. induction n as [| n IH]; intros ho prev cur; cbn [OW.ring_from]; [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho); [ rewrite Kh; reflexivity | ].
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite !ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_PREV)); [ | reflexivity ].
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    destruct (OW.veqb v prev); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.
  Lemma rings_d : forall la, (forall z, OW.ld32 m' la z = OW.ld32 m la z) ->
    OW.rings m' pool la = OW.rings m pool la.
  Proof.
    intros la Kl. unfold OW.rings.
    assert (E : map (OW.ring_i m' pool la) (seq 0 OW.NLIST) = map (OW.ring_i m pool la) (seq 0 OW.NLIST)).
    { apply map_ext. intros i. unfold OW.ring_i. rewrite Kl.
      destruct (OW.ld32 m la (Z.of_nat i * OW.NODESZ + OW.O_NEXT)); [ | reflexivity ].
      apply ring_from_d; assumption. }
    rewrite E. reflexivity.
  Qed.
  Lemma free_from_d : forall n cur, OW.free_from m' pool cur n = OW.free_from m pool cur n.
  Proof.
    intros n. induction n as [| n IH]; intros cur; cbn [OW.free_from]; [ reflexivity | ].
    destruct (OW.veqb cur Vnullptr); [ reflexivity | ].
    destruct cur; try reflexivity.
    destruct (eq_block b pool); [ | reflexivity ].
    destruct (OW.slot_of (Ptrofs.unsigned i)) eqn:E; [ | reflexivity ].
    destruct (PK.slot_of_eq _ _ E) as (Eo & _). rewrite Eo.
    rewrite ld32_d by sd.
    destruct (OW.ld32 m pool (z * OW.OSZ + OW.O_NEXT)); [ | reflexivity ].
    rewrite IH. reflexivity.
  Qed.

  Lemma is_bhv_d : forall k id, k <> k0 -> OW.is_bhv ge pool m k id -> OW.is_bhv ge pool m' k id.
  Proof. intros k id N (b & Hs & L). exists b. rewrite Kd by sd. exact (conj Hs L). Qed.
  Lemma is_bhv_d' : forall k id, k <> k0 -> OW.is_bhv ge pool m' k id -> OW.is_bhv ge pool m k id.
  Proof. intros k id N (b & Hs & L). exists b. rewrite Kd in L by sd. exact (conj Hs L). Qed.
  Lemma is_bhv_c : forall id, OW.is_bhv ge pool m' k0 id -> id = OW.CANS.
  Proof. intros id (b & S & L). rewrite (LidCan.fc_bhv _ _ _ _ Fc) in L. injection L as <-. exact (Genv.genv_vars_inj _ _ _ S Scn). Qed.
  Lemma nmb_can : forall id, In id nmb -> id <> OW.CANS.
  Proof. intros id I. apply LidCan.cn_ne. apply in_or_app. left. unfold nmb in I. cbn [In] in I |- *. destruct I as [<- | [<- | [<- | []]]]; auto. Qed.
  Lemma is_bhv_b_d : forall id k, In id nmb -> OW.is_bhv_b ge pool m' id k = OW.is_bhv_b ge pool m id k.
  Proof.
    intros id k I. destruct (Z.eq_dec k k0) as [-> | N]; [ | unfold OW.is_bhv_b; rewrite ld32_d by sd; reflexivity ].
    rewrite (NB id I). unfold OW.is_bhv_b, OW.ld32. rewrite CM.load_eq, (LidCan.fc_bhv _ _ _ _ Fc).
    destruct (Genv.find_symbol ge id) as [b |] eqn:Hs; [ | reflexivity ]. destruct (OW.veqb (Vptr bc Ptrofs.zero) (Vptr b Ptrofs.zero)) eqn:E; [ | reflexivity ].
    exfalso. apply (nmb_can id I). apply OW.veqb_eq in E. injection E as <-. exact (Genv.genv_vars_inj _ _ _ Hs Scn).
  Qed.
  Lemma script_d : forall k, k <> k0 -> OW.script_ok ge pool m k -> OW.script_ok ge pool m' k.
  Proof. intros k N (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)). Qed.
  Lemma script12_d : forall k, k <> k0 -> OW.script12_ok ge pool m k -> OW.script12_ok ge pool m' k.
  Proof. intros k N (id & b & o & Hin & Hs & L). exists id, b, o. rewrite Kd by sd. exact (conj Hin (conj Hs L)). Qed.

  Lemma vm_at_d : forall k st, k <> k0 -> In st BhvVM.vm_tab -> OW.vm_at ge pool m k st -> OW.vm_at ge pool m' k st.
  Proof.
    intros k st Nk Hin ((b & Hs & L1) & L2 & F).
    pose proof (PK.vm_depth st Hin) as Dp.
    split; [ exists b; rewrite Kd by sd; exact (conj Hs L1) | split ].
    - rewrite Kd by sd. exact L2.
    - intros n f Hn. pose proof (F n f Hn) as Fn.
      assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      unfold OW.stk_cell in *. rewrite <- Z.add_assoc in *.
      rewrite Kd by sd. exact Fn.
  Qed.
  Lemma vm_d : forall k, k <> k0 -> OW.vm_ok ge pool m k -> OW.vm_ok ge pool m' k.
  Proof. intros k N (st & I & V). exists st. exact (conj I (vm_at_d k st N I V)). Qed.
  Lemma sp_vm_d : forall k, OW.sp_vm ge pool m k -> OW.sp_vm ge pool m' k.
  Proof.
    intros k (st & Hin & Hsp & V). destruct (Z.eq_dec k k0) as [-> | N]; [ exact (LidCan.fc_sp ge pool m' k0 bc Scn Fc) | ].
    exists st. exact (conj Hin (conj Hsp (vm_at_d k st N Hin V))).
  Qed.
  Lemma act_d : forall k, k <> k0 -> OW.act_ok ge pool m k -> OW.act_ok ge pool m' k.
  Proof. intros k N H bh t Hin Hb. destruct (H bh t Hin (is_bhv_d' k bh N Hb)) as (a & La & R). exists a. rewrite Kd by sd. exact (conj La R). Qed.
  Lemma kind_d : forall k, k <> k0 -> OW.kind_ok pool m k -> OW.kind_ok pool m' k.
  Proof.
    intros k Nk (t & Lt & Hin & Hp & Hc & Hpx & Hcx). exists t.
    split; [ rewrite Kd by sd; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
    - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3). exists base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite Kd by sd. exact (conj Hy L).
    - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
      exists x, z, base, top. rewrite !Kd by sd. exact (conj Hb (conj L1 (conj L2 L3))).
    - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
      exists x, z, y, dj. rewrite !Kd by sd. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
  Qed.
  Lemma red_d : forall k, k <> k0 -> OW.red_ok ge pool m k -> OW.red_ok ge pool m' k.
  Proof.
    intros k Nk (N & R). split; [ intros Hb; exact (N (is_bhv_d' k _ Nk Hb)) | ].
    intros Hb. destruct (R (is_bhv_d' k _ Nk Hb)) as (c & Lc & Rc). exists c. rewrite Kd by sd. exact (conj Lc Rc).
  Qed.
  Lemma sdyn_d : forall k, OW.sdyn ge pool m' k = OW.sdyn ge pool m k.
  Proof. intros k. unfold OW.sdyn. rewrite !runs_n by nm. reflexivity. Qed.
  Lemma coll_set_d : forall k, OW.coll_set ge pool m k -> OW.coll_set ge pool m' k.
  Proof.
    intros k H. destruct (Z.eq_dec k k0) as [-> | N]; [ | apply (OW.coll_set_ext ge pool m m' k); [ apply Kd; sd | apply Kd; sd | exact H ] ].
    split; intros b o S L; exfalso; rewrite (LidCan.fc_cmd _ _ _ _ Fc) in L; injection L as <- _;
      pose proof (Genv.genv_vars_inj _ _ _ S Scn) as E; vm_compute in E; discriminate E.
  Qed.
  Lemma can_traj_d : forall k, k <> k0 -> OW.can_traj ge pool m k -> OW.can_traj ge pool m' k.
  Proof.
    intros k Nk H. refine (OW.can_traj_eq ge pool m m' k _ _ H); [ | apply ld32_d; sd ].
    intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
    unfold OW.traj_offs in Hoff. cbn [In] in Hoff.
    apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; sd.
  Qed.

  Lemma tab_key : forall r, In r OW.slot_tab ->
    forall c, In c (OW.tr_cells r) -> 0 <= snd c /\ snd c + size_chunk (fst c) <= OW.OSZ.
  Proof.
    assert (A : forallb (fun r => forallb (fun c => (0 <=? snd c) && (snd c + size_chunk (fst c) <=? OW.OSZ)) (OW.tr_cells r)) OW.slot_tab = true)
      by (vm_compute; reflexivity).
    intros r Hr c Hc. pose proof (proj1 (forallb_forall _ _) A r Hr) as E. cbv beta in E.
    pose proof (proj1 (forallb_forall _ _) E c Hc) as E'. cbv beta in E'. apply andb_prop in E' as [E3 E4].
    apply Z.leb_le in E3. apply Z.leb_le in E4. exact (conj E3 E4).
  Qed.
  Lemma tab_d : forall k, k <> k0 -> OW.tab_at ge pool m k -> OW.tab_at ge pool m' k.
  Proof.
    intros k Nk H. unfold OW.tab_at in *. rewrite forallb_forall in *. intros r Hr. specialize (H r Hr). pose proof (tab_key r Hr) as Hcl.
    unfold OW.row_b in *. rewrite ld32_d by sd.
    assert (Ec : OW.rd_cells m' pool (k * OW.OSZ) (OW.tr_cells r) = OW.rd_cells m pool (k * OW.OSZ) (OW.tr_cells r)).
    { unfold OW.rd_cells. apply map_ext_in. intros c Hc. rewrite !CM.load_eq. destruct (Hcl c Hc) as (? & ?). apply Kd; [ assumption .. | left; exact Nk ]. }
    rewrite Ec. exact H.
  Qed.
  Lemma pin_d : forall k, k <> k0 -> OW.pin_at ge pool m k -> OW.pin_at ge pool m' k.
  Proof.
    intros k Nk H.
    apply (OW.pin_at_eq ge pool m m' k (fun id _ => runs_ne k id Nk));
        [ | | exact (can_traj_d k Nk) | exact (tab_d k Nk) | exact H ].
    - intros ch off Hoff Hch.
      assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
      unfold OW.pin_offs0 in Hoff. cbn [In] in Hoff.
      apply Kd; rewrite ?Hs; destruct Hoff as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; sd.
    - apply OW.can_pin_eq; [ apply ld32_d; sd | apply Kd; sd ].
  Qed.
  Lemma coin2_at_d : forall k, OW.coin2_at ge pool m k -> OW.coin2_at ge pool m' k.
  Proof.
    intros k (R & (b & Hb & B) & (Px & Py & Pz) & F & S). pose proof (ne_of_runs k OW.REDS ltac:(nm) R) as Nk.
    split; [ rewrite runs_ne by exact Nk; exact R | split; [ exists b; rewrite Kd by sd; exact (conj Hb B) | ] ].
    split; [ unfold OW.can_pos; rewrite !Kd by sd; exact (conj Px (conj Py Pz)) | ].
    split; [ exact (act_f k _ F) | rewrite Kd by sd; exact S ].
  Qed.

  Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.

  Theorem obj_w_can : forall bm,
    (forall id b, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false -> Genv.find_symbol ge id = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (OW.surf_obj_ok ge pool m -> OW.cls_surf_at ge pool m m -> OW.surf_obj_ok ge pool m') ->
    (forall mv, OW.cls_surf_at ge pool m mv -> OW.cls_surf_at ge pool m' mv) ->
    (OW.ctr_s_ok ge m -> OW.ctr_s_ok ge m') ->
    (forall z, z = MARIOOBJ_OFF \/ In z [120; 124; 128; 132; 96; 100; 104; 12] ->
       Mem.load Mint32 m' bm z = Mem.load Mint32 m bm z) ->
    (forall s b, In s (map BhvVM.v_s BhvVM.vm_tab ++ ObjWorld.BH3) -> Genv.find_symbol ge s = Some b ->
       forall ch z, Mem.load ch m' b z = Mem.load ch m b z) ->
    (forall la rs, Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
       OW.rings m pool la = Some rs -> In k0 (nth 6 rs [])) ->
    OW.obj_w ge bm m -> OW.obj_w ge bm m'.
  Proof.
    intros bm K KS KS2 KC Kbm KSc Hin0
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    assert (Kl := K object_list_processor._gObjectListArray la ltac:(iow) ltac:(vm_compute; reflexivity) S2).
    assert (Kf := K object_list_processor._gFreeObjectList fl ltac:(iow) ltac:(vm_compute; reflexivity) S3).
    assert (Kg := K object_list_processor._gObjectLists gol ltac:(iow) ltac:(vm_compute; reflexivity) S4).
    assert (Km := K object_list_processor._gMarioObject gmo ltac:(iow) ltac:(vm_compute; reflexivity) S5).
    assert (Ks := K debug._sDebugPage sdp ltac:(iow) ltac:(vm_compute; reflexivity) S6).
    assert (Kdg := K debug._gDebugInfo gdi ltac:(iow) ltac:(vm_compute; reflexivity) S7).
    exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
    refine (conj Hpool (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 _))))))).
    destruct C as [Cg Cr Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                   Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
    assert (KG : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
               forall b, Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
      by (intros id Hin Hn b Hs; exact (K id b Hin Hn Hs)).
    pose proof (Hin0 la rs S2 Cr) as Hk6. pose proof (SpawnOw.in_nth_concat rs 6%nat k0 Hk6) as Hk0.
    pose proof (LidCan.fc_ow ge pool m' k0 bc Scn Fc) as (Fkd & Fac & Fpn & Fsc & Fvm & Fbh & Ffl & Ffx & Frd).
    assert (N6 : forall i, i <> 6%nat -> ~ In k0 (nth i rs [])).
    { intros i Ni H. exact (ObjRing.nodup_concat_disj rs i 6%nat k0 (NoDup_app_remove_r _ _ (proj1 Cp)) Ni H Hk6). }
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk Lg. destruct (Cmvm k Hk Lg) as (st & _ & Es & ((b & Sb & Lc) & _)).
      apply (ne_of_runs k OW.MARIOS ltac:(nm)).
      unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite <- Es, Sb. apply Pos.eqb_refl. }
    constructor.
    - rewrite Kg. exact Cg.
    - rewrite (rings_d la (PK.ld32_eq m m' la Kl)). exact Cr.
    - unfold OW.free_list in *. rewrite (PK.ld32_eq m m' fl Kf).
      destruct (OW.ld32 m fl OW.O_NEXT); [ | discriminate Cf ].
      rewrite free_from_d. exact Cf.
    - exact Cp.
    - intros k Hk. assert (Nk : k <> k0).
      { intros ->. destruct Cp as (ND & _). apply NoDup_app_remove_l in ND as ND2. clear ND2.
        apply in_split in Hk0 as (l1 & l2 & E). rewrite E, <- app_assoc in ND. cbn [app] in ND.
        apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_or_app. right. exact Hk. }
      rewrite Kd by sd. exact (Cfo k Hk).
    - destruct Cm as (k & Hk & Lg & Lb & Kd').
      exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split ] ].
      + rewrite (Kbm _ (or_introl eq_refl)). exact Lb.
      + intros j Hj Ne. destruct (Z.eq_dec j k0) as [-> | Nj]; [ exact Fkd | exact (kind_d j Nj (Kd' j Hj Ne)) ].
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Fsc | exact (script_d k Nk (Cs k Hk)) ].
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Fac | exact (act_d k Nk (Ca k Hk)) ].
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Frd | exact (red_d k Nk (Crd k Hk)) ].
    - destruct Cdb as (Cd1 & Cd2). split; [ rewrite Ks; exact Cd1 | ].
      apply (OW.dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb.
      exact (K debug._gDebugInfoFlags b PK.dflags_in_ow ltac:(vm_compute; reflexivity) Sb _ _).
    - intros z Hz. assert (Hz' := ObjVmSwap.in4_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')). exact (Cst z Hz).
    - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j Hj. rewrite (K object_list_processor._sObjectListUpdateOrder b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j Hj).
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ destruct (N6 12%nat ltac:(discriminate) Hk) | exact (script12_d k Nk (Cd12 k Hk)) ].
    - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ].
      intros j id Hj. rewrite (K behavior_script._BehaviorCmdTable b ltac:(iow) ltac:(vm_compute; reflexivity) Sb). exact (L j id Hj).
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Fvm | exact (vm_d k Nk (Cvm k Hk)) ].
    - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
      assert (Kc : forall id, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 forall ch v, OW.gcell ge id ch v m -> OW.gcell ge id ch v m')
        by (intros id Hin Hn ch v; apply (PK.gcell_K m m'); exact (KG id Hin Hn)).
      split; [ | split; [ | split; [ | split ] ] ];
        (apply Kc; [ iow | vm_compute; reflexivity | assumption ]).
    - exact (KS Cso (proj2 Ccls)).
    - destruct Cco as (C1 & C2).
      assert (Ef : forall id, In id nmb -> filter (OW.is_bhv_b ge pool m' id) (concat rs) = filter (OW.is_bhv_b ge pool m id) (concat rs))
        by (intros id I; apply filter_ext; intros k; exact (is_bhv_b_d id k I)).
      split; [ rewrite Ef by (left; reflexivity); exact C1 | rewrite Ef by (right; left; reflexivity); exact C2 ].
    - exact (KC Cctr).
    - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
      assert (Kme : forall id l, In id PK.ow_ids -> existsb (Pos.eqb id) PK.ow_xc = false ->
                 OW.mesh_ok ge id l m -> OW.mesh_ok ge id l m').
      { intros id l Hin Hn (b & Hs & L). exists b. split; [ exact Hs | ].
        intros j x Hj. rewrite (KG id Hin Hn b Hs). exact (L j x Hj). }
      split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
      + intros i k Hk. rewrite sdyn_d. exact (T1 i k Hk).
      + intros i k Hi Hk. rewrite !runs_n by nm. exact (T2 i k Hi Hk).
      + rewrite (map_ext _ _ sdyn_d). exact T3.
      + intros k Hk. exact (coll_set_d k (T4 k Hk)).
      + apply Kme; [ iow | vm_compute; reflexivity | exact T5 ].
      + apply Kme; [ iow | vm_compute; reflexivity | exact T6 ].
    - exact (OW.scr_ok_ext ge m m' (fun s b H => KSc s b (in_or_app _ _ _ (or_introl H))) Cscr).
    - (* Mario's flags, command and stack: Mario's slot runs bhvMario, so it is not k0 *)
      intros k Hk Lg. rewrite Km in Lg.
      destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
      assert (Nk : k <> k0).
      { apply (ne_of_runs k OW.MARIOS ltac:(nm)).
        unfold OW.runs, OW.ld32. rewrite CM.load_eq, Lc. unfold OW.sym_is, OW.MARIOS. rewrite Sb. apply Pos.eqb_refl. }
      split; [ exact (act_f k _ (ex_intro _ f (conj Lf Ef))) | exists b; split; [ exact Sb | split ] ].
      + exists o. rewrite Kd by sd. exact Lc.
      + intros d n Ld Hn. rewrite Kd in Ld by sd.
        pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *.
        rewrite !Kd by sd. exact Hs.
    - intros j Hj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t.
      split; [ rewrite Kd by sd; exact Lt | split ].
      + intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o.
        split; [ rewrite Kd by sd; exact Lr | ].
        destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ | exact Hin ] ].
        apply (PK.gcell_K m m'); [ | exact Hg ].
        apply (KG surface_load._sSurfaceNodePool); [ iow | vm_compute; reflexivity ].
      + intros Et. destruct (R2 Et) as (b & o & Lr & Hor). exists b, o.
        rewrite Kd by sd. exact (conj Lr Hor).
    - intros bpg Hbpg. destruct (Cgfx bpg Hbpg) as (G1 & G2).
      assert (Kb := KG area._gObjParentGraphNode ltac:(iow) ltac:(vm_compute; reflexivity) bpg Hbpg).
      split.
      + intros k Hk. destruct (G1 k Hk) as (P1 & P2 & P3).
        unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT in *. rewrite !Kd by sd. exact (conj P1 (conj P2 P3)).
      + rewrite !Kb. exact G2.
    - intros z v Hz L. assert (Hz' := ObjVmSwap.msurf_in8 z Hz).
      rewrite (Kbm z (or_intror Hz')) in L.
      destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
      exists b, o. split; [ exact E | ]. intros P so (s & Ss & Ls). apply (Hs P so). exists s. split; [ exact Ss | ].
      rewrite <- Ls. symmetry.
      apply (KG surface_load._sSurfacePool); [ iow | vm_compute; reflexivity | exact Ss ].
    - destruct Cpar as (P1 & P2). split.
      + intros k Hk. unfold OW.O_PARENT in *. rewrite Kd by sd. exact (P1 k Hk).
      + intros k id Hk Hid Hr. rewrite runs_n in Hr by (unfold nmd; apply in_or_app; right; apply in_or_app; right; exact Hid).
        unfold OW.O_PARENT in *. rewrite Kd by sd.
        exact (P2 k id Hk Hid Hr).
    - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
      exists st. exact (conj Hin (conj Hs (vm_at_d k st (Mne k Hk Lg) Hin V))).
    - apply (OW.anim_ok_ext ge m m'); [ | exact Canim ].
      intros t b Ht Hs. destruct (PK.anim_in_ow t Ht) as (H1 & H2). exact (KG t H1 H2 b Hs).
    - destruct Ccls as (T1 & T2). split.
      + intros k t Hk L Ht. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (LidCan.fc_sp ge pool m' k0 bc Scn Fc) | ]. rewrite Kd in L by sd. exact (sp_vm_d k (T1 k t Hk L Ht)).
      + apply (ObjVmSwap.cls_surf_mv ge pool m' m m' sp_vm_d). exact (KS2 m T2).
    - apply (OW.dp_ok_ext ge m m'); [ | exact Cdp ].
      intros p b Hp Hs.
      assert (A : forallb (fun t => existsb (Pos.eqb t) PK.ow_ids && negb (existsb (Pos.eqb t) PK.ow_xc)) OW.dparams = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) A p Hp) as E. apply andb_prop in E as [E1 E2].
      apply existsb_exists in E1 as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x.
      exact (KG p Hx (proj1 (negb_true_iff _) E2) b Hs).
    - (* numCollidedObjs (118): off the hole *)
      intros k Hk. destruct (Cnco k Hk) as (n0 & Ln & Rn). exists n0.
      rewrite Kd by sd. exact (conj Ln Rn).
    - (* Mario's collidedObjs (120..136): off the hole *)
      intros k Hk Lg i Hi. rewrite Km in Lg. pose proof (Mne k Hk Lg) as Nk. destruct (Cmco k Hk Lg i Hi) as (v1 & Lv & Sv).
      exists v1. rewrite <- !Z.add_assoc in Lv |- *. rewrite Kd by sd. exact (conj Lv Sv).
    - destruct Ctie as (T1 & T3). split.
      + intros k bh Hk Hb Hi. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (LidCan.fc_sp ge pool m' k0 bc Scn Fc) | exact (sp_vm_d k (T1 k bh Hk Hb (is_bhv_d' k bh Nk Hi))) ].
      + intros a La Ha. rewrite (Kbm 12 ltac:(right; cbn [In]; repeat (first [ left; reflexivity | right ]))) in La.
        destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. split; [ exact Rk | split; [ | split; [ | split; [ exact Ik | ] ] ] ].
        * erewrite Kbm; [ exact Lu | right; cbn [In]; repeat (first [ left; reflexivity | right ]) ].
        * exact (sp_vm_d k Sk).
        * assert (Nk : k <> k0) by (destruct Pk as [R | R]; [ exact (ne_of_runs k OW.POLES ltac:(nm) R) | exact (ne_of_runs k OW.CANS ltac:(nm) R) ]).
          exact (OW.pc_run_ext ge pool m m' k (fun id _ => runs_ne k id Nk) Pk).
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Fpn | exact (pin_d k Nk (Cpin k Hk)) ].
    - (* coin #2 (ACTIVE, runs bhvRedCoin: not k0), the count (drops), the
         tie, the hidden star (ACTIVE, runs bhvHiddenRedCoinStar: not k0) *)
      apply (OW.coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
      4: { apply (OW.hsl_ok_ext ge pool m m' rs rs).
           - intros j Hj Cj. split; [ exact Hj | ]. pose proof (ne_of_runs j OW.HSTARS ltac:(nm) (proj1 Cj)) as Nj.
             apply (OW.hsl_at_ext ge pool m m' j); [ apply runs_ne; exact Nj | apply Kd; sd .. | exact Cj ].
           - intros T j Hj B. destruct (Z.eq_dec j k0) as [-> | Nj]; [ destruct (nmb_can OW.HSTARS ltac:(nm) (is_bhv_c _ B)) | ].
             rewrite runs_ne by exact Nj. exact (T j Hj (is_bhv_d' j _ Nj B)). }
      3: { intros T j Hj R. rewrite runs_n in R by nm. pose proof (ne_of_runs j OW.REDS ltac:(nm) R) as Nj.
           destruct (T j Hj R) as (B & I). exact (conj (is_bhv_d j _ Nj B) I). }
      2: { apply (OW.rcount_same ge pool m m' rs); intros; first [ apply runs_n; nm | apply Kd; sd ]. }
      intros c Hc Cc. split; [ exact Hc | ]. exact (coin2_at_d c Cc).
    - destruct Cbh as (B1 & B2). split.
      + intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Fbh | apply (OW.bhv_at_eq ge pool m m' k); [ apply Kd; sd | exact (B1 k Hk) ] ].
      + refine (proj2 (OW.bhv_w_ext ge pool m m' [] [] _ _ (conj _ B2))); [ intros k [] | | intros k [] ].
        intros s b Hin Hs. exact (KSc s b (in_or_app _ _ _ (or_intror Hin)) Hs Mint32 0).
    - apply (OW.mc2_keep ge pool gmo m m' (Km Mint32 0)); [ | | | exact Cmc ].
      + apply OW.lst_same; [ intros k i _ Hi; rewrite <- !Z.add_assoc | intros k _; unfold OW.O_NCOLL ]; (apply Kd; sd).
      + intros j s0 _ Es R. rewrite runs_n in R by (destruct Es as [-> | ->]; nm). split; [ exact R | apply Kd; sd ].
      + apply OW.pty_same; intros j; apply Kd; sd.
    - intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Ffl | ].
      apply (OW.flg_at_ext ge pool m m' k); [ | apply Kd; unfold OW.O_OFLAGS; sd | intros sv Hsv Rv; split; apply Kd; sd | exact (Cfl k Hk) ].
      intros s _ R. rewrite (runs_ne k s Nk) in R. exact R.
    - apply (OW.node24_ext pool m m'); [ | exact Cn24 ]. intros k _. apply Kd; sd.
    - intros k Hk P. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact (LidCan.fc_act _ _ _ _ Fc) | ]. apply (act_f k _). apply (Cpca k Hk).
      exact (OW.pc_run_ext ge pool m' m k (fun id _ => eq_sym (runs_ne k id Nk)) P).
    - destruct Cfix as (Cfix & U20 & P20). split.
      2: { split.
           - intros i j Hi Hj Ri Rj. rewrite runs_n in Ri, Rj by nm. exact (U20 i j Hi Hj Ri Rj).
           - intros k j Hk R Hj L. rewrite runs_n in R by nm. rewrite !runs_n by nm. rewrite Kd in L by sd. exact (P20 k j Hk R Hj L). }
      intros k Hk. destruct (Z.eq_dec k k0) as [-> | Nk]; [ exact Ffx | ].
      apply (OW.fix_at_ext ge pool m m' k); [ | | | | | | | | exact (Cfix k Hk) ].
      + intros id _. exact (runs_ne k id Nk).
      + intros j. rewrite runs_n by nm. exact (fun H => H).
      + intros j. rewrite runs_n by nm. exact (fun H => H).
      + intros _ a Ha. rewrite <- !Z.add_assoc. apply Kd; unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; sd.
      + apply Kd; sd.
      + apply Kd; sd.
      + intros _. unfold OW.O_SCALEY. apply Kd; sd.
      + apply (OW.sink_at_ext ge pool m m' k); [ intros s _; exact (runs_ne k s Nk) | ].
        intros s _ _. split; [ | split ]; apply Kd; sd.
  Qed.
End OWH.

Lemma existsb_In0 : forall x l, existsb (Z.eqb x) l = true -> In x l.
Proof. intros x l H. apply existsb_exists in H as (y & I & E). apply Z.eqb_eq in E. subst y. exact I. Qed.

Section SLOT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Definition Hole (i : Z) : Prop := 460 <= i < 468 \/ 524 <= i < 528.
  Lemma HB : forall i, Hole i -> 0 <= i < OW.OSZ. Proof. unfold Hole, OW.OSZ. lia. Qed.
  Lemma HK : forall a b i, SPW a b -> a <= i < b -> ~ Hole i. Proof. unfold Hole, SPW. lia. Qed.
  Variables g g1 : mem.
  Hypothesis U : Mem.unchanged_on (RR.KH lp pool k0 Hole g) g g1.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Variable bcc : block.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis HP : Pobjc g.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (nth 6 rs []).
  Variable bcn : block.
  Hypothesis Scn : Genv.find_symbol G OW.CANS = Some bcn.
  Hypothesis Fc : LidCan.fresh_can pool g1 k0 bcn.
  Hypothesis NR : forall id, In id (OW.CANS :: nmd) -> OW.runs G pool g k0 id = false.
  Hypothesis NBh : forall id, In id nmb -> OW.is_bhv_b G pool g id k0 = false.

  Notation gh := (RR.gh pool k0 g g1 bcc).

  Theorem swap_can : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof.
    pose proof (RR.gh_ch lp pool k0 Hpool Hole HB g g1 U NB bcc Hbcc) as C1.
    pose proof (RR.gh_gl lp pool k0 Hpool Hole HB g g1 U PB NB bcc Hbcc) as C2.
    pose proof (PreKeep.h_ld pool k0 Hole _ g gh C1) as Lh.
    assert (LP : forall ch z, Mem.load ch g1 pool z = Mem.load ch gh pool z) by exact (C2 pool (RR.rg_ne lp _ _ Hpool ltac:(vm_compute; reflexivity))).
    assert (Kh : forall ch k off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> (k <> k0 \/ SPW off (off + size_chunk ch)) ->
       Mem.load ch gh pool (k * OW.OSZ + off) = Mem.load ch g pool (k * OW.OSZ + off)).
    { intros ch k off A B C. apply Lh. intros _ i Hi Hh. destruct (Z.eq_dec k k0) as [-> | Nk].
      - destruct C as [C | C]; [ exact (C eq_refl) | ]. exact (HK _ _ (i - k0 * OW.OSZ) C ltac:(lia) Hh).
      - pose proof (HB _ Hh). unfold OW.OSZ in *. nia. }
    pose proof HP as (_ & Hphi & _ & _ & _ & How).
    pose proof How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (SpawnOw.in_nth_concat rs 6%nat k0 (Hring la rs S2 Hr)) as Hin.
    pose proof (PreKeep.h_sym lp pool k0 Hpool Hole _ g gh C1) as Ls.
    pose proof (PreKeep.h_dyn lp pool k0 Hpool Hole _ g gh C1) as Ld.
    assert (Owh : OW.obj_w G bm gh).
    { refine (obj_w_can g gh G pool k0 bcn Kh Scn (fresh_ext pool g1 gh k0 bcn (fun ch z => eq_sym (LP ch z)) Fc) NR NBh Hpool bm _ _ _ _ _ _ Hring How).
      - intros id b _ Hn Hs. apply (Ls id b Hs). intros ->. vm_compute in Hn. discriminate Hn.
      - intros Cso Cls. apply (GsfrKeep.surf_obj_own G pool g gh); [ | exact Ld | | exact Cls | exact Cso ].
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros k j _ _ Hj.
          assert (Hj' : 35 <= j <= 37)
            by (unfold OW.ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; lia).
          rewrite <- Z.add_assoc. apply Kh; unfold SPW, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia.
      - intros mv. apply (OW.cls_surf_ext G pool g gh mv).
        + intros id b Hid Hs. apply (Ls id b Hs).
          intros ->. unfold OW.surf_gids, FloorList.part_ids in Hid; cbn [In] in Hid.
          destruct Hid as [E | [E | [E | [E | []]]]]; vm_compute in E; discriminate E.
        + intros P ? ? HPd _ _ ch z _. exact (Ld P HPd ch z).
      - intros (a & Hgc & Ha). exists a. split; [ | exact Ha ].
        apply (PK.gcell_K g gh); [ | exact Hgc ].
        intros b Hs ch z. apply (Ls _ b Hs). intros E. vm_compute in E. discriminate E.
      - intros z _. apply (Ls _ bm Hbm_sym). intros E. vm_compute in E. discriminate E.
      - intros s b Hid Hs. destruct (ObjExit.scr_ids_ne3 s Hid) as (_ & N2). exact (Ls s b Hs N2). }
    pose proof (RR.gl_ow lp bm Hbm_sym gh g1 C2 Owh) as How1.
    split; [ | split; [ | split ] ].
    - assert (sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
      { intros k Hk E. assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
        pose proof (PreKeep.Uj k Hk) as U1. rewrite Eo, (PreKeep.Uj k0 Hk0) in U1. unfold OW.OSZ in U1. lia. }
      assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k0)).
      { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
        pose proof (NR OW.MARIOS ltac:(unfold nmd; cbn [In app]; auto 14)) as R.
        unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
        rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
      pose proof HP as ((_ & _ & HM) & _).
      destruct UnloadRows.dm_bpg as (gd & Hdm).
      destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
      destruct GsfrKeep.aw_ok as (W1 & W2 & W3).
      assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                     /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1).
      { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & Hkp & Nr) _. unfold RR.KH. destruct (peq b pool) as [-> | Np]; [ left | right; exact (conj Np Nr) ].
        split; [ reflexivity | ]. intros Hh. pose proof (HB _ Hh) as B. unfold ObjCreate.KP in Hkp. unfold Hole, OW.OSZ in *.
        destruct Hkp as [H | [H | [H | [H | [H | H]]]]]; [ exact (H eq_refl) | lia .. ]. }
      assert (LCS : NvTab.LC lp g SafeB).
      { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
        - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
        - intros b ofs b' o' Hb0 L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb0 L). }
      assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
      { apply (BhvStep.closed_nvB SafeB SafeB g g1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB LCS) NV) (fun b H => H)).
        - exact (proj1 (proj2 (proj2 LCS))).
        - exact (proj2 (proj2 (proj2 LCS))). }
      assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
                (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
                exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
      { intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ].
        pose (S := fun b : block => gp b <> None).
        assert (HS : NvTab.LC lp g S).
        { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
          - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ].
            exact (closed_valid_mapped _ _ _ _ _ Hcl E).
          - intros b ofs b' o' Hb' L. exact (closed_load gp g Mptr b _ _ Hcl Hb' L). }
        exact (ObjExit.nvB_closed S gp g g1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) NV) NB (fun b H => H)). }
      assert (Av : forall a, In a OW.ANGV ->
                Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a))).
      { intros a Ha.
        assert (Ha' : 35 <= a <= 37)
          by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        rewrite LP. apply Kh; unfold SPW, OW.OSZ; cbn [size_chunk]; lia. }
      assert (Hty : exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t) /\ In (Int.unsigned t) wmotr_interact_types
                /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE).
      { exists Int.zero. split; [ exact (LidCan.fc_typ _ _ _ _ Fc) | ]. rewrite Int.unsigned_zero.
        split; [ apply (existsb_In0 0); vm_compute; reflexivity | split; intros E; vm_compute in E; discriminate E ]. }
      refine (SpawnPc.pobjc_core lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hpool S2 S3 Hb ObjFrame.allow_n W1
                g g1 k0 HP NB PB U' CL R7' Hk0 Hty (fun _ => or_intror (or_intror Av)) _ _ How1 _).
      + intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. exact Mne.
      + intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & _ & _ & PR).
        rewrite L in Lu. pose proof (sv_inj k Rk ltac:(congruence)) as ->.
        destruct PR as [R | R]; [ rewrite (NR OW.POLES ltac:(unfold nmd; cbn [In app]; auto 14)) in R | rewrite (NR OW.CANS (or_introl eq_refl)) in R ]; discriminate R.
      + eapply SpawnPc.lvl1; try eassumption. eapply SpawnPc.aud1; eassumption.
    - intros la' Sl. rewrite (RR.gl_rings lp pool Hpool gh g1 C2 la' Sl). apply (rings_d g gh pool k0 Kh).
      apply PK.ld32_eq. apply (Ls _ la' Sl). intros E. vm_compute in E. discriminate E.
    - rewrite (RR.gl_tsa lp gh g1 C2). exact (PreKeep.h_tsa lp pool k0 Hpool Hole _ g gh C1).
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
      assert (Np : b <> pool) by exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
      assert (Nr : ~ rg b).
      { intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
        assert (A : forallb (fun x => negb (existsb (Pos.eqb x) StepFree.sfr_ids)) ObjFrame.allow_n = true) by (vm_compute; reflexivity).
        exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)). }
      rewrite (C2 b Nr). exact (PreKeep.h_off pool k0 Hole _ g gh C1 Mint32 b z Np).
  Qed.
End SLOT.
