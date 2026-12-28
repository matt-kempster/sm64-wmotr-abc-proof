(* ======================================================================= *)
(* NativeRun.v -- the natives that spawn, cleared in bulk (GOAL 2 objects).  *)
(* A checker walks a native's generated body, and its callees' bodies, and   *)
(* accepts only runs whose steps all keep the ghost (NativeSpawn.JS):        *)
(*   - a store at a constant offset into the running slot or a slot this     *)
(*     native spawned, off obj_w's cells (okd), no pointer (put);            *)
(*   - a store into the random seed;                                         *)
(*   - spawn_object with the running or a spawned slot as parent and a       *)
(*     script of a harmless child (NativeSpawn.kidc) (spawn_step);           *)
(*   - calls of bodies already checked.                                      *)
(*   put        one such store keeps JS and the spawned slots (CH)           *)
(*   chk_ok     the checker is sound, for one body                           *)
(*   tab_all    for the table of bodies, callees first                       *)
(*   run_keep   native_res_on at NativeSweep.spawn_sites                     *)
(* Temps are sorted once per body: object pointers (KO), non-pointers (KI),  *)
(* script parameters (KS); every definition of a temp must fit its sort.     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjMake PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab GsfrKeep
  BhvKeep ObjInv ObjRows ObjCensus ObjDroplet SpawnRow StepFree PostKeep NativeSweep NativeSpawn NativeBulk.
From SM64.Proofs Require SpawnBodies CameraModeBody.
From SM64.Proofs.WMotRRequiresA Require Import LidReal.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Module OB := SM64.Generated.obj_behaviors.
Module SCO := SM64.Generated.surface_collision.
Module SR := SpawnRow.
Module NS := NativeSpawn.

Definition SEED : ident := BS._gRandomSeed16.
Notation mem_i := ObjSelf.mem_i.

(* ---- 1. the offsets a store may take ---- *)
Definition okd (d n : Z) : bool :=
  (0 <=? d) && (d + n <=? 608) && forallb (fun r => (d + n <=? fst r) || (snd r <=? d)) ObjFrame.XBn
  && ((d + n <=? 460) || (504 <=? d)).
Lemma okd_ok : forall d n, okd d n = true -> 0 <= d /\ d + n <= 608
  /\ (forall r, In r ObjFrame.XBn -> d + n <= fst r \/ snd r <= d) /\ (d + n <= 460 \/ 504 <= d).
Proof.
  intros d n H. unfold okd in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H2. split; [ exact H1 | split; [ exact H2 | split ] ].
  - intros r Hr. pose proof (proj1 (forallb_forall _ _) H3 r Hr) as K. cbv beta in K.
    apply orb_prop in K as [K | K]; apply Z.leb_le in K; [ left | right ]; exact K.
  - apply orb_prop in H4 as [K | K]; apply Z.leb_le in K; [ left | right ]; exact K.
Qed.

(* ---- 2. one store ---- *)
Section PUT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In kc (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.
  (* the running script is none that runs in the terrain stage *)
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation CH := (NS.CH lp pool kc).

  Lemma Hst0 : In st0 vm_tab.
  Proof using Hst0'. destruct Hst0' as (s & <- & H). exact H. Qed.
  Lemma Hstt : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Lemma NE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.
  Definition mono (m m1 : mem) : Prop := forall j, CH j m -> CH j m1.
  Lemma mono_refl : forall m, mono m m. Proof using Type. intros m j H. exact H. Qed.
  Lemma mono_tr : forall a b c, mono a b -> mono b c -> mono a c.
  Proof using Type. intros a b c H1 H2 j H. exact (H2 j (H1 j H)). Qed.

  (* the slots a store may go to: the running one, a spawned one *)
  Definition OBJ (m : mem) (k : Z) : Prop := k = kc \/ CH k m.
  Lemma obj_rng : forall m k, OBJ m k -> 0 <= k < OW.NSLOT.
  Proof using Hkc. intros m k [-> | (H & _)]; [ exact Hkc | exact H ]. Qed.

  (* no terrain stage here *)
  Lemma no_ter : forall g, Pobjc g -> BhvStep.Vo lp pool oc g st0 -> X g -> ClearKeep.pflag = false.
  Proof using HXr Hp Hnt.
    intros g HP HV HX. destruct ClearKeep.pflag eqn:Pf; [ exfalso | reflexivity ].
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct (proj2 (HXr g la rs HX S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) Pf) as (i & Hi & Hin).
    assert (R : forall x, OW.runs G pool g kc x = true -> v_s st0 = x).
    { intros x E. exact (proj1 (ObjInv.runs_Vo lp pool kc g st0 x HV) E). }
    apply Hnt. destruct (proj1 (proj2 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C)) i kc Hi Hin) as [E | [E | E]]; rewrite (R _ E);
      [ left | right; left | right; right; left ]; reflexivity.
  Qed.

  (* what gsfr_pc asks of slot j, at the ghost *)
  Definition GS (g : mem) (j : Z) : Prop := exists s0 s, BhvStep.Vo lp pool (j * OW.OSZ) g s0 /\ ObjFamily.Qfam (v_s s0) s
    /\ existsb (Pos.eqb (v_s s)) BhvStep.sp_scripts = false /\ v_s s <> OW.COINF
    /\ forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs).

  Definition where_ok (m : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
    (exists j d, OBJ m j /\ b = pool /\ z = j * OW.OSZ + d /\ okd d (size_chunk ch) = true)
    \/ Genv.find_symbol G SEED = Some b.

  Theorem put : forall m ch b z v m1, JS m -> where_ok m ch b z -> NativeBulk.nptr ch v ->
    Mem.store ch m b z v = Some m1 -> JS m1 /\ mono m m1.
  Proof.
    intros m ch b z v m1 HJ HW Nv S. pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof (no_ter g HP HVg HX) as Pf.
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & _ & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (Rm : forall la' , Genv.find_symbol G OLP._gObjectListArray = Some la' -> OW.rings m pool la' = OW.rings g pool la')
      by (intros la' Sl; exact (SR.t_rings lp pool bcc la' kc Hp Hbcc Sl g m Ug VS)).
    assert (Npg : pool <> go) by exact (NE _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)).
    assert (Nsp : forall bs, Genv.find_symbol G SEED = Some bs -> bs <> pool /\ bs <> go /\ bs <> bcc).
    { intros bs Hs. repeat split; [ exact (NE _ _ _ _ Hs Hp ltac:(vm_compute; reflexivity)) | exact (NE _ _ _ _ Hs Hgo ltac:(vm_compute; reflexivity))
        | exact (NE _ _ _ _ Hs Hbcc ltac:(vm_compute; reflexivity)) ]. }
    (* every slot of OBJ is one gsfr_pc speaks about *)
    assert (GO : forall j, OBJ m j -> GS g j).
    { intros j [-> | (Hj & Nj & (c & bs & Kid & Hbs & L1 & L2) & Rj)].
      - exists st0, st. split; [ exact HVg | split; [ exact HQ | split; [ exact Hgen | split; [ exact Hncf | ] ] ] ].
        intros la' rs' Sl R. exact (proj1 (HXr g la' rs' HX Sl R)).
      - destruct (NS.kidc_ok c Kid) as (w & _ & _ & _ & _ & _ & Hch & Hs1 & Hs2).
        destruct (SR.child_ok_cls c _ Hch) as (Hlive & _ & (s & Is & Es & Ei & Ek) & _).
        exists s, s. rewrite Es. split; [ | split; [ exact (ObjFamily.Qfam_start c s Es Hlive) | split; [ exact Hs1 | split; [ exact Hs2 | ] ] ] ].
        + assert (Lg : forall d, d = OW.O_CMD \/ d = OW.O_SIDX -> Mem.load Mint32 g pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
          { intros d Hd. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug (VS _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
            split; [ exact (NE _ _ _ _ Hp Hbcc ltac:(vm_compute; reflexivity)) | ]. intros (_ & Hz).
            unfold OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.OSZ in *. lia. }
          split; [ exists bs | split ].
          * rewrite Es, Ei. split; [ exact Hbs | ]. rewrite Lg by (left; reflexivity). exact L1.
          * rewrite Ek, Lg by (right; reflexivity). exact L2.
          * rewrite Ek. intros n f Hf. destruct n; discriminate Hf.
        + intros la' rs' Sl R. apply (Rj la' rs' Sl). rewrite (Rm la' Sl). exact R. }
    assert (Hv : Mem.valid_block g b).
    { destruct HW as [(j & d & _ & -> & _) | Hs]; [ exact (VS _ _ Hp) | exact (VS _ _ Hs) ]. }
    destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 Ug NV Hv S) as (g1 & Sg & U1 & NV1).
    (* the slot the frame is taken at *)
    assert (HS : exists j, GS g j /\ 0 <= j < OW.NSLOT /\ forall i, z <= i < z + size_chunk ch -> ~ BhvStep.SFPn lp go pool (j * OW.OSZ) g b i).
    { destruct HW as [(j & d & Hj & -> & -> & Hd) | Hs].
      - pose proof (obj_rng m j Hj) as Rj. exists j. split; [ exact (GO j Hj) | split; [ exact Rj | ] ].
        destruct (okd_ok _ _ Hd) as (D1 & D2 & D3 & _).
        intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
        rewrite (PreKeep.Uj j Rj) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
        + apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
        + destruct (D3 r Hr); lia.
        + exact (Npg E).
        + exact (E eq_refl).
      - exists kc. split; [ exact (GO kc (or_introl eq_refl)) | split; [ exact Hkc | ] ].
        intros i _ H. destruct (Nsp b Hs) as (N1 & N2 & _). unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB in H.
        destruct H as [(E & _) | [E | (_ & _ & E)]]; [ exact (N1 E) | exact (N2 E) | ].
        apply E. exists SEED. split; [ | exact Hs ]. unfold ObjFrame.allow_n. right. right. left. reflexivity. }
    destruct HS as (j & (s0 & s & V0 & Q0 & G0 & C0 & R0) & Rj & Off).
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool (j * OW.OSZ) g) g g1) by exact (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg Off).
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg (Nv _)).
    assert (Hav : v_s s = OW.COINF -> Mem.unchanged_on (BhvStep.AVP pool (j * OW.OSZ)) g g1) by (intros E; destruct (C0 E)).
    assert (HP1 : Pobjc g1).
    { refine (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
        go pool j s0 s Hp Rj g g1 HP V0 _ Q0 G0 U NVg Hav NB).
      intros la' rs' Sl R. split; [ exact (R0 la' rs' Sl R) | ]. intros E. rewrite Pf in E. discriminate E. }
    pose proof (GsfrKeep.rings1 lp go pool j s Hp Rj g g1 U Hav NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool j s Rj g g1 U Hav NB) as Cmd.
    (* the VM cells of every slot *)
    assert (LP : forall j' d', 0 <= j' < OW.NSLOT -> 460 <= d' -> d' + 4 <= 504 ->
              Mem.load Mint32 m1 pool (j' * OW.OSZ + d') = Mem.load Mint32 m pool (j' * OW.OSZ + d')).
    { intros j' d' Hj' D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ S).
      destruct HW as [(j1 & d & Hj1 & -> & -> & Hd) | Hs]; [ right | left; exact (fun E => proj1 (Nsp b Hs) (eq_sym E)) ].
      destruct (okd_ok _ _ Hd) as (E1 & E2 & _ & E4). pose proof (obj_rng m j1 Hj1). cbn [size_chunk]. unfold OW.OSZ in *. lia. }
    assert (Nbo : forall x, x <> pool -> (forall bs, Genv.find_symbol G SEED = Some bs -> bs <> x) -> x <> b).
    { intros x N1 N2 E. destruct HW as [(_ & _ & _ & Eb & _) | Hs]; [ exact (N1 (eq_trans E Eb)) | exact (N2 b Hs (eq_sym E)) ]. }
    split.
    - split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
      + unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hcu | left ].
        exact (Nbo go (fun E => Npg (eq_sym E)) (fun bs Hs => proj1 (proj2 (Nsp bs Hs)))).
      + destruct HV as ((bb & Hbb & L) & L2 & K). split; [ | split ].
        * exists bb. split; [ exact Hbb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left ].
          exact (Nbo bcc (NE _ _ _ _ Hbcc Hp ltac:(vm_compute; reflexivity)) (fun bs Hs => proj2 (proj2 (Nsp bs Hs)))).
        * rewrite LP; [ exact L2 | exact Hkc | unfold OW.O_SIDX; lia .. ].
        * intros n f Hf. pose proof (PK.vm_depth st Hstt) as D.
          pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
          rewrite <- !Z.add_assoc. rewrite LP; [ | exact Hkc | unfold OW.O_STK; lia .. ]. rewrite !Z.add_assoc. exact (K n f Hf).
      + exists g1. split; [ | split; [ rewrite NB; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split ].
        * apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HVg ].
          apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H).
          destruct HW as [(j1 & d & Hj1 & _ & -> & Hd) | Hs]; [ | exact (proj1 (Nsp b Hs) E) ].
          destruct (okd_ok _ _ Hd) as (E1 & E2 & _ & E4). pose proof (obj_rng m j1 Hj1).
          unfold OW.O_CMD, OW.OSZ in *. lia.
        * exact (HXt g g1 HP HP1 Rng Cmd (GsfrKeep.tsa1 lp go pool j Hp g g1 U NB)
                   (GsfrKeep.sfr1 lp go pool j Hp g g1 U NB bm (proj1 (proj2 HP))) HX).
    - intros i (Hi & Ni & (c & bs & Kid & Hbs & L1 & L2) & Ri).
      split; [ exact Hi | split; [ exact Ni | split ] ].
      + exists c, bs. split; [ exact Kid | split; [ exact Hbs | ] ].
        rewrite !LP by first [ exact Hi | unfold OW.O_CMD, OW.O_SIDX; lia ]. exact (conj L1 L2).
      + intros la' rs' Sl R. apply (Ri la' rs' Sl). rewrite (Rm la' Sl), <- (Rng la' Sl). rewrite <- R. symmetry.
        refine (SR.t_rings lp pool bcc la' kc Hp Hbcc Sl g1 m1 U1 _).
        intros id x Hs. exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g1 id x HP1 Hs).
  Qed.
End PUT.
