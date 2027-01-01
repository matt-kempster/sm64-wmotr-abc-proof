(* ===================================================================== *)
(* CtrLoop (GOAL 2, toward ObjStep.ter_ctr_row): one real                   *)
(* cur_obj_update of a box, lid or coin formation moves the counter by at   *)
(* most dyn (cou_ctr).                                                      *)
(*   F          what a load needs, true until the update's one load:        *)
(*              LinkWalk.LInv, CtrObj.Kc at the start's counter a0, the     *)
(*              meshes, scr_ok, cmdtab_ok                                   *)
(*   I / Ix     the script loop's invariant: F while the load is ahead      *)
(*              (the counter is the start's); at END_LOOP and after the     *)
(*              loop only "the counter is within dyn" (Cd) and the slot's  *)
(*              collisionData = its own mesh (CO)                           *)
(*   edges      the script words' edges the proof reads (vm, ter_states)    *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script behavior_actions surface_load object_list_processor area wmotr_level_data mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor ActionValueFrame Taint.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus PreKeep ClearKeep FfComplete FloorExec FloorList ObjKit BhvStep BhvVM TerCtrCensus ObjLoop ObjAlloc TabDef FfWorld SpawnNv EnvSwap PostWalk WMotRLevel RenderAnim PollKeep.
From SM64.Proofs.WMotRRequiresA Require SurfXf LinkWalk LinkBox CtrObj CtrLocm CtrCell CtrBox CtrLid
  CtrCou CtrClosed.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Module OW := ObjWorld.
Module BO := behavior_actions.
Module BS := behavior_script.
Module OLP := object_list_processor.
Module SL := surface_load.
Module LW := LinkWalk.
Module LB := LinkBox.
Module CB := CtrBox.
Module CL := CtrLid.
Module BV := BhvStep.
Module RA := RenderAnim.
Import BhvVM.
Notation TS := TerCtrCensus.ter_states.
Notation op_of := TerCtrCensus.op_of.

(* ---------------------------------------------------------------------- *)
(* 1. The script words' edges.                                              *)
(* ---------------------------------------------------------------------- *)
Definition LOCM : ident := BO._load_object_collision_model.
Definition quiet : list ident := BO._bhv_coin_formation_init :: CL.lid_nat.
Definition sc3 : list ident := [OW.BOXS; OW.LIDS; OW.COINF].
(* a CALL_NATIVE's native: a quiet one, or a last one before END_LOOP *)
Definition nat_b (st : vst) (f : ident) (nx9 : bool) : bool :=
  (mem_i f quiet && negb nx9)
  || (Pos.eqb f BO._bhv_coin_formation_loop && Pos.eqb (v_s st) OW.COINF && nx9)
  || (Pos.eqb f BO._bhv_exclamation_box_loop && Pos.eqb (v_s st) OW.BOXS && Nat.leb 4 (v_i st) && nx9)
  || (Pos.eqb f LOCM && Pos.eqb (v_s st) OW.LIDS && Nat.leb 4 (v_i st) && nx9).
Definition edge_b (st st' : vst) : bool :=
  Pos.eqb (v_s st') (v_s st)
  && ((op_of st =? 9)
      || (negb (Nat.eqb (v_i st') 0)
          && (negb (Nat.leb 4 (v_i st')) || Nat.leb 4 (v_i st) || (op_of st =? 42) || Pos.eqb (v_s st) OW.COINF)
          && ((op_of st =? 12) || negb (op_of st' =? 9))
          && (negb (op_of st =? 12)
              || match nth_error (words (v_s st)) (v_i st + 1) with Some (Init_addrof f _) => nat_b st f (op_of st' =? 9) | _ => false end))).
Definition st_b (st : vst) : bool :=
  existsb (Z.eqb (op_of st)) [0; 8; 9; 12; 14; 17; 42; 45]
  && Nat.leb (v_i st) 100
  && match word_at (v_s st) (v_i st) with
     | Some w => (negb (op_of st =? 14) || (byte2 w =? 67)) && (negb (op_of st =? 17) || (byte2 w =? 1))
     | None => false end
  && (negb (op_of st =? 42)
      || match nth_error (words (v_s st)) (v_i st + 1) with
         | Some (Init_addrof f o) => Ptrofs.eq o Ptrofs.zero
             && ((Pos.eqb (v_s st) OW.BOXS && Pos.eqb f OW.BOXM) || (Pos.eqb (v_s st) OW.LIDS && Pos.eqb f OW.LIDM))
         | _ => false end)
  && match succs st with Some l => forallb (edge_b st) l && (negb (op_of st =? 12) || Nat.eqb (List.length l) 1) | None => false end.
Lemma edges : forallb st_b TS = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ts_sc : forallb (fun s => existsb (Pos.eqb s) TerCtrCensus.CC.terrain_bhvs) sc3 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sc_ne : OW.BOXS <> OW.LIDS /\ OW.COINF <> OW.BOXS /\ OW.COINF <> OW.LIDS.
Proof. repeat split; vm_compute; discriminate. Qed.
Lemma in_ts : forall st, In st vm_tab -> In (v_s st) sc3 -> In st TS.
Proof.
  intros st H1 H2. pose proof (proj1 (forallb_forall _ _) ts_sc _ H2) as E. cbv beta in E. unfold TerCtrCensus.ter_states.
  revert H1. generalize vm_tab. intros l H1. apply filter_In. exact (conj H1 E).
Qed.
Lemma op_w : forall st w op, word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op -> op_of st = op.
Proof. intros st w op H E. unfold op_of. rewrite H. exact E. Qed.

(* conversion must not unfold the state table *)
Local Opaque vm_tab TerCtrCensus.ter_states.

Lemma ld_vp : forall m b v, Mem.load Mint32 m b 0 = Some v -> Mem.valid_pointer m b 0 = true.
Proof.
  intros m b v L. apply Mem.valid_pointer_nonempty_perm. apply (Mem.perm_implies m b 0 Cur Readable); [ | constructor ].
  apply (proj1 (Mem.load_valid_access _ _ _ _ _ L)). cbn [size_chunk]. lia.
Qed.

(* the globals the loop's writers may touch *)
Definition EX : list ident := area._gPlayerSpawnInfos :: wmotr_level_data._wmotr_seg7_macro_objs :: BS._gCurBhvCommand :: LW.skipl ++ LW.vmg.
Lemma ex_scr : forallb (fun s => negb (mem_i s EX)) (map v_s vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ex_misc : forallb (fun s => negb (mem_i s EX))
  (BS._BehaviorCmdTable :: BS._gCurrentObject :: SL._gTimeStopState :: OW.BOXM :: OW.LIDM :: OW.BH3
   ++ [SL._sSurfacePool; SL._sSurfaceNodePool; SL._sSurfacePoolSize; SL._gNumStaticSurfaces; SL._gNumStaticSurfaceNodes]) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma nm : forall x l1 l2, mem_i x (l1 ++ l2) = false -> mem_i x l1 = false /\ mem_i x l2 = false.
Proof. intros x l1 l2 H. rewrite LW.mem_i_app in H. exact (orb_false_elim _ _ H). Qed.

Section ROW.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables (P : block) (no so : ptrofs).
  Variables bnp bsp bna bsa bdp go bcc sb : block.
  Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
  Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
  Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
  Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
  Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
  Hypothesis Sgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Sbc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Ssb : Genv.find_symbol G BS._gRandomSeed16 = Some sb.
  Variables (Ob la fl bpg gol : block) (k : Z).
  Hypothesis Sob : Genv.find_symbol G OLP._gObjectPool = Some Ob.
  Hypothesis Sla : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Sfl : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Sbp : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Sgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variable tb : block.
  Hypothesis Stb : Genv.find_symbol G BO._sExclamationBoxContents = Some tb.
  Hypothesis HP : Ple (Genv.genv_next G) P.
  Variable nb0 : block.
  Hypothesis HPn : Plt P nb0.
  Variables (A : ptrofs -> Prop) (a0 : Z) (ts0 : bool) (s0 : ident).
  Hypothesis Hs0 : In s0 sc3.
  Notation oc := (k * OW.OSZ).
  Notation LINV := (LW.LInv lp Ob go la fl gol k nb0).
  Notation LREL := (LW.LRel lp Ob k nb0).
  Notation K := (CtrObj.Kc P no so bnp bsp bsa bdp go Ob oc A).
  Notation V := (BV.vmc G bcc Ob oc).

  Lemma sne : forall x y b1 b2, Genv.find_symbol G x = Some b1 -> Genv.find_symbol G y = Some b2 -> Pos.eqb x y = false -> b1 <> b2.
  Proof. intros x y b1 b2 H1 H2 N ->. apply Pos.eqb_neq in N. apply N. eapply Genv.genv_vars_inj; eassumption. Qed.
  Lemma hoc : 0 <= oc <= 145312.
  Proof. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
  Lemma hoo : 0 <= oc /\ oc + 608 <= 4294967295.
  Proof. pose proof hoc. lia. Qed.
  Lemma nbg : Ple (Genv.genv_next G) nb0.
  Proof. exact (Ple_trans _ _ _ HP (Plt_Ple _ _ HPn)). Qed.
  Lemma gl_P : forall x b, Genv.find_symbol G x = Some b -> b <> P.
  Proof. intros x b S ->. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) HP)). Qed.
  Lemma Hpg : Ob <> go. Proof. exact (sne _ _ _ _ Sob Sgo eq_refl). Qed.
  Lemma Hbp : bcc <> Ob. Proof. exact (sne _ _ _ _ Sbc Sob eq_refl). Qed.
  Lemma Hbg : bcc <> go. Proof. exact (sne _ _ _ _ Sbc Sgo eq_refl). Qed.
  Lemma Hsp : Ob <> sb. Proof. exact (sne _ _ _ _ Sob Ssb eq_refl). Qed.

  (* ---- the update's own small steps: bytes no part of F reads ---- *)
  Definition W (i : Z) : Prop := 140 <= i < 144 \/ 336 <= i < 408 \/ 460 <= i < 502.
  Definition Q (b : block) (z : Z) : Prop := b <> bcc /\ ~ (b = Ob /\ W (z - oc)).
  Notation QU := (Mem.unchanged_on Q).

  (* loads of a global outside EX are unchanged *)
  Definition GS (m m' : mem) : Prop := forall g b ch z, Genv.find_symbol G g = Some b -> mem_i g EX = false ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Definition gvs (m : mem) : Prop := forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b.
  Lemma ex_in : forall g, mem_i g EX = false -> mem_i g LW.skipl = false /\ Pos.eqb g BS._gCurBhvCommand = false
    /\ mem_i g (area._gPlayerSpawnInfos :: wmotr_level_data._wmotr_seg7_macro_objs :: LW.skipl) = false /\ mem_i g LW.vmg = false.
  Proof.
    intros g E. unfold EX in E. cbn [mem_i existsb] in E. apply orb_false_iff in E as [E1 E]. apply orb_false_iff in E as [E2 E].
    apply orb_false_iff in E as [E3 E]. change (mem_i g (LW.skipl ++ LW.vmg) = false) in E. apply nm in E as [E4 E5].
    split; [ exact E4 | split; [ exact E3 | split; [ | exact E5 ] ] ]. cbn [mem_i existsb]. rewrite E1, E2. exact E4.
  Qed.
  Lemma sk_pool : forall g, mem_i g LW.skipl = false -> Pos.eqb g OLP._gObjectPool = false.
  Proof. intros g E. apply Pos.eqb_neq. intros ->. discriminate E. Qed.
  Lemma q_ld : forall m m' g b ch z, gvs m -> QU m m' -> Genv.find_symbol G g = Some b -> Pos.eqb g BS._gCurBhvCommand = false ->
    Pos.eqb g OLP._gObjectPool = false -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros m m' g b ch z GV U S E1 E2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (GV _ _ S)). intros i _.
    split; [ exact (sne _ _ _ _ S Sbc E1) | intros (E & _); exact (sne _ _ _ _ S Sob E2 E) ].
  Qed.
  Lemma q_gs : forall m m', gvs m -> QU m m' -> GS m m'.
  Proof. intros m m' GV U g b ch z S E. destruct (ex_in g E) as (E1 & E2 & _). exact (q_ld m m' g b ch z GV U S E2 (sk_pool g E1)). Qed.
  Lemma rel_gs : forall m m', Ple nb0 (Mem.nextblock m) -> LREL m m' -> GS m m'.
  Proof. intros m m' N R g b ch z S E. exact (LW.r_ld lp Ob k nb0 nbg ch m m' g b z N R S (proj1 (ex_in g E))). Qed.
  Lemma nr_gs : forall m m', gvs m -> CB.NR lp P bna bsa bdp Ob oc k nb0 m m' -> GS m m'.
  Proof.
    intros m m' GV R g b ch z S E. destruct (ex_in g E) as (E1 & _ & _ & E4). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (GV _ _ S)). intros i _.
    left. split; [ exact (LW.gk_glob lp nb0 nbg g b i S E1) | split; [ exact (gl_P _ _ S) | ] ].
    unfold LW.vmg in E4. cbn [mem_i existsb] in E4. repeat (apply orb_false_iff in E4 as [? E4]).
    repeat split; intros ->; [ eapply (sne g _ _ _ S Sdp) | eapply (sne g _ _ _ S Sna) | eapply (sne g _ _ _ S Ssa) ]; first [ assumption | reflexivity ].
  Qed.
  Lemma gs_in : forall m m' g b ch z, GS m m' -> In g (BS._BehaviorCmdTable :: BS._gCurrentObject :: SL._gTimeStopState :: OW.BOXM :: OW.LIDM :: OW.BH3
      ++ [SL._sSurfacePool; SL._sSurfaceNodePool; SL._sSurfacePoolSize; SL._gNumStaticSurfaces; SL._gNumStaticSurfaceNodes]) ->
    Genv.find_symbol G g = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros m m' g b ch z H I S. apply (H g b ch z S). apply negb_true_iff. exact (proj1 (forallb_forall _ _) ex_misc g I).
  Qed.
  Lemma gs_scr : forall m m', GS m m' -> OW.scr_ok G m -> OW.scr_ok G m'.
  Proof.
    intros m m' H. apply OW.scr_ok_ext. intros s b Hs Sb ch z. apply (H s b ch z Sb).
    apply negb_true_iff. exact (proj1 (forallb_forall _ _) ex_scr s Hs).
  Qed.
  Lemma gs_tab : forall m m', GS m m' -> OW.cmdtab_ok G m -> OW.cmdtab_ok G m'.
  Proof.
    intros m m' H (b & Sb & T). exists b. split; [ exact Sb | ]. intros j id E. destruct (T j id E) as (hb & S & L). exists hb.
    split; [ exact S | ]. rewrite (gs_in m m' _ b _ _ H (or_introl eq_refl) Sb). exact L.
  Qed.
  Lemma gs_mesh : forall m m' x l, x = OW.BOXM \/ x = OW.LIDM -> GS m m' -> OW.mesh_ok G x l m -> OW.mesh_ok G x l m'.
  Proof.
    intros m m' x l Hx H (b & Sb & T). exists b. split; [ exact Sb | ]. intros j y E. rewrite (gs_in m m' x b _ _ H); [ exact (T j y E) | | exact Sb ].
    cbn [In app]. destruct Hx as [-> | ->]; tauto.
  Qed.
  Lemma gs_sp : forall m m', GS m m' -> OW.spool_ok G m -> OW.spool_ok G m'.
  Proof.
    intros m m' H (P1 & n1 & s1 & C0 & C1 & C2 & C3 & C4 & C5). exists P1, n1, s1.
    assert (C : forall x ch v, In x [SL._sSurfacePool; SL._sSurfaceNodePool; SL._sSurfacePoolSize; SL._gNumStaticSurfaces; SL._gNumStaticSurfaceNodes] ->
      OW.gcell G x ch v m -> OW.gcell G x ch v m').
    { intros x ch v Ix (b & Sb & L). exists b. split; [ exact Sb | ]. rewrite (gs_in m m' x b _ _ H); [ exact L | | exact Sb ].
      do 5 right. apply in_or_app. right. exact Ix. }
    split; [ exact C0 | ]. repeat split; apply C; cbn [In]; tauto.
  Qed.
  Lemma gs_tsa : forall m m', GS m m' -> OW.tsa G m' = OW.tsa G m.
  Proof.
    intros m m' H. unfold OW.tsa. destruct (Genv.find_symbol G SL._gTimeStopState) as [b|] eqn:S; [ | reflexivity ].
    rewrite (gs_in m m' _ b _ _ H (or_intror (or_intror (or_introl eq_refl))) S). reflexivity.
  Qed.

  Record F (m : mem) : Prop := {
    f_inv : LINV m; f_gv : gvs m; f_ts : OW.tsa G m = ts0; f_k : K m a0;
    f_half : exists i, Mem.load Mint16signed m Ob oc = Some (Vint i);
    f_box : OW.mesh_ok G OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) m;
    f_lid : OW.mesh_ok G OW.LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m;
    f_sp : OW.spool_ok G m; f_scr : OW.scr_ok G m; f_tab : OW.cmdtab_ok G m }.
  Definition BG (m : mem) : Prop := OW.bhv_at G Ob m k /\ OW.bh3_ok G m.
  Definition CO1 (s x y : ident) (m : mem) : Prop := s = x -> exists B, Genv.find_symbol G y = Some B /\ Mem.load Mint32 m Ob (oc + 536) = Some (Vptr B Ptrofs.zero).
  Definition CO (s : ident) (m : mem) : Prop := CO1 s OW.BOXS OW.BOXM m /\ CO1 s OW.LIDS OW.LIDM m.
  Definition bud : Z := if ts0 then 0 else if Pos.eqb s0 OW.BOXS then OW.D_BOX else if Pos.eqb s0 OW.LIDS then OW.D_LID else 0.
  Definition Cd (m : mem) : Prop := exists a, a0 <= a <= a0 + bud /\ Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)).
  Notation cur := (BV.cur go Ob oc).
  Definition I (st : vst) (m : mem) : Prop :=
    if op_of st =? 9 then cur m /\ OW.scr_ok G m /\ OW.cmdtab_ok G m /\ (Cd m /\ CO s0 m) /\ gvs m
    else F m /\ (v_i st = 0%nat -> BG m) /\ ((4 <= v_i st)%nat -> CO (v_s st) m).
  Definition Ix (st : vst) (m : mem) : Prop := cur m /\ (Cd m /\ CO s0 m) /\ gvs m.
  Definition Qs (st : vst) : Prop := v_s st = s0.

  Lemma bud_pos : 0 <= bud.
  Proof. unfold bud. destruct ts0, (Pos.eqb s0 OW.BOXS), (Pos.eqb s0 OW.LIDS); unfold OW.D_BOX, OW.D_LID; lia. Qed.
  Lemma f_cur : forall m, F m -> cur m.
  Proof. intros m H. exact (LW.i_co _ _ _ _ _ _ _ _ _ (f_inv m H)). Qed.
  Lemma f_cd : forall m, F m -> Cd m.
  Proof. intros m H. exists a0. pose proof bud_pos. split; [ lia | ]. exact (CtrObj.k_sa _ _ _ _ _ _ _ _ _ _ _ _ _ (f_k m H)). Qed.
  Lemma gvs_nb : forall m m', gvs m -> Ple (Mem.nextblock m) (Mem.nextblock m') -> gvs m'.
  Proof. intros m m' H N g b S. exact (Plt_Ple_trans _ _ _ (H g b S) N). Qed.
  Lemma q_slot : forall m m' ch d, gvs m -> QU m m' -> 0 <= d -> d + size_chunk ch <= 608 ->
    (forall i, d <= i < d + size_chunk ch -> ~ W i) -> Mem.load ch m' Ob (oc + d) = Mem.load ch m Ob (oc + d).
  Proof.
    intros m m' ch d GV U D1 D2 N. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (GV _ _ Sob)). intros i Hi.
    split; [ exact (fun E => Hbp (eq_sym E)) | ]. intros (_ & HW). apply (N (i - oc)); [ lia | exact HW ].
  Qed.

  (* F, BG, CO and Cd survive a Q step *)
  Lemma F_q : forall m m', F m -> QU m m' -> F m'.
  Proof.
    intros m m' H U. pose proof H as [HI GV HT HK (i & HH) HB HL HS HR HC]. pose proof (q_gs m m' GV U) as GSm.
    pose proof (Mem.unchanged_on_nextblock _ _ _ U) as N.
    assert (L16 : Mem.load Mint16signed m' Ob oc = Some (Vint i)).
    { pose proof (q_slot m m' Mint16signed 0 GV U ltac:(lia) ltac:(cbn; lia) ltac:(cbn [size_chunk]; unfold W; intros; lia)) as E.
      rewrite Z.add_0_r in E. rewrite E. exact HH. }
    constructor; [ | exact (gvs_nb m m' GV N) | rewrite (gs_tsa m m' GSm); exact HT | | exists i; exact L16 | exact (gs_mesh m m' _ _ (or_introl eq_refl) GSm HB)
      | exact (gs_mesh m m' _ _ (or_intror eq_refl) GSm HL) | exact (gs_sp m m' GSm HS) | exact (gs_scr m m' GSm HR) | exact (gs_tab m m' GSm HC) ].
    - refine (LW.dvm_inv lp Ob go la fl bpg gol Sob Sgo Sla Sfl Sbp Sgl k Hk nb0 nbg m m' HI _).
      refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (D & NV) _. split.
      + intros ->. apply NV. left. exists BS._gCurBhvCommand. split; [ reflexivity | exact Sbc ].
      + intros (-> & HW). destruct D as [(D & _) | (_ & (j & r & Hj & Hr & Hz))]; [ exact (LW.pool_PB lp Ob go Sob Sgo nb0 D) | ].
        assert (NV' : ~ (oc + 460 <= z < oc + 500)) by (intros Hq; apply NV; right; right; split; [ reflexivity | left; exact Hq ]).
        unfold W in HW. change OW.OSZ with 608 in *. cbn [LW.XL In] in Hr.
        repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd] in Hz; lia | ]). destruct Hr.
    - destruct HK as [[H8 Hh Hn Hsl] N1 S1 G1 O1 VP Vd VO].
      assert (Kp : forall x b v, Genv.find_symbol G x = Some b -> Pos.eqb x BS._gCurBhvCommand = false -> Pos.eqb x OLP._gObjectPool = false ->
        Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v)
        by (intros x b v S E1 E2 L; rewrite (q_ld m m' x b _ _ GV U S E1 E2); exact L).
      constructor; [ | exact (Kp _ _ _ Snp eq_refl eq_refl N1) | exact (Kp _ _ _ Ssp eq_refl eq_refl S1) | exact (Kp _ _ _ Ssa eq_refl eq_refl G1)
        | exact (Kp _ _ _ Sgo eq_refl eq_refl O1) | exact (Plt_Ple_trans _ _ _ VP N) | exact (Plt_Ple_trans _ _ _ Vd N) | exact (Plt_Ple_trans _ _ _ VO N) ].
      constructor; [ exact H8 | | | ].
      + intros z v L. rewrite (q_ld m m' _ _ _ _ GV U Sdp eq_refl eq_refl) in L. exact (Hh z v L).
      + intros o v Ao L. rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U VP) in L; [ exact (Hn o v Ao L) | ].
        intros j _. split; [ exact (fun E => gl_P _ _ Sbc (eq_sym E)) | intros (E & _); exact (gl_P _ _ Sob (eq_sym E)) ].
      + intros v L. rewrite Ptrofs.unsigned_repr in L by (change Ptrofs.max_unsigned with 4294967295; pose proof hoo; lia).
        pose proof (CB.half_np _ _ _ _ _ L16 L) as Nv. destruct v; try exact Logic.I. exfalso. exact (Nv _ _ eq_refl).
  Qed.
  Lemma BG_q : forall m m', F m -> QU m m' -> BG m -> BG m'.
  Proof.
    intros m m' H U (B1 & B2). pose proof (f_gv m H) as GV. pose proof (q_gs m m' GV U) as GSm. split.
    - refine (OW.bhv_at_eq G Ob m m' k _ B1). apply (q_slot m m' Mint32 OW.O_BHV GV U); unfold OW.O_BHV, W; cbn [size_chunk]; intros; lia.
    - refine (OW.bh3_ok_ext G m m' _ B2). intros s b Hs Sb. apply (gs_in m m' s b _ _ GSm); [ | exact Sb ].
      do 5 right. apply in_or_app. left. exact Hs.
  Qed.
  Lemma CO_eq : forall s m m', Mem.load Mint32 m' Ob (oc + 536) = Mem.load Mint32 m Ob (oc + 536) -> CO s m -> CO s m'.
  Proof. intros s m m' E (C1 & C2). unfold CO, CO1. rewrite E. exact (conj C1 C2). Qed.
  Lemma CO_qg : forall s m m', gvs m -> QU m m' -> CO s m -> CO s m'.
  Proof. intros s m m' H U. apply CO_eq. apply (q_slot m m' Mint32 536 H U); unfold W; cbn [size_chunk]; intros; lia. Qed.
  Lemma CO_q : forall s m m', F m -> QU m m' -> CO s m -> CO s m'.
  Proof. intros s m m' H. exact (CO_qg s m m' (f_gv m H)). Qed.
  Lemma Cd_eq : forall m m', Mem.load Mint32 m' bsa 0 = Mem.load Mint32 m bsa 0 -> Cd m -> Cd m'.
  Proof. intros m m' E (a & R & L). exists a. rewrite E. exact (conj R L). Qed.
  Lemma Cd_q : forall m m', gvs m -> QU m m' -> Cd m -> Cd m'.
  Proof. intros m m' GV U. apply Cd_eq. exact (q_ld m m' _ _ _ _ GV U Ssa eq_refl eq_refl). Qed.
  Lemma cur_gs : forall m m', GS m m' -> cur m -> cur m'.
  Proof. intros m m' H C. unfold BV.cur in *. rewrite (gs_in m m' _ go _ _ H (or_intror (or_introl eq_refl)) Sgo). exact C. Qed.
  Lemma I_q : forall st m m', I st m -> QU m m' -> I st m'.
  Proof.
    intros st m m' H U. unfold I in *. destruct (op_of st =? 9).
    - destruct H as (C & S & T & (D & CC) & GV). pose proof (q_gs m m' GV U) as GSm.
      exact (conj (cur_gs m m' GSm C) (conj (gs_scr m m' GSm S) (conj (gs_tab m m' GSm T)
        (conj (conj (Cd_q m m' GV U D) (CO_qg _ m m' GV U CC)) (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ U)))))).
    - destruct H as (HF & B & C). exact (conj (F_q m m' HF U) (conj (fun E => BG_q m m' HF U (B E)) (fun E => CO_q _ m m' HF U (C E)))).
  Qed.
  Lemma Ix_q : forall st m m', Ix st m -> QU m m' -> Ix st m'.
  Proof.
    intros st m m' (C & (D & CC) & GV) U. exact (conj (cur_gs m m' (q_gs m m' GV U) C) (conj (conj (Cd_q m m' GV U D) (CO_qg _ m m' GV U CC)) (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ U)))).
  Qed.
  Lemma pfr_q : forall m m', BV.PfrN lp Ob oc bcc m m' -> QU m m'.
  Proof.
    intros m m' (U & _). refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (N1 & N2) _. split; [ exact N1 | ].
    intros (E & Hz). apply N2. split; [ exact E | right; right ]. unfold OW.O_CMD, OW.O_STK in Hz. lia.
  Qed.
  Lemma st_q : forall ch m d v m', Mem.store ch m Ob (oc + d) v = Some m' -> (forall i, d <= i < d + size_chunk ch -> W i) -> QU m m'.
  Proof.
    intros ch m d v m' S H. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros i Hi (_ & N). apply N. split; [ reflexivity | apply H; lia ].
  Qed.

  (* F and CO survive a quiet native *)
  Lemma F_rel : forall m m', F m -> LINV m' -> LREL m m' -> F m'.
  Proof.
    intros m m' H I' R. pose proof H as [HI GV HT HK HH HB HL HS HR HC].
    pose proof (LW.i_nb _ _ _ _ _ _ _ _ _ HI) as N. pose proof (rel_gs m m' N R) as GSm.
    constructor; [ exact I' | exact (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ R)) | rewrite (gs_tsa m m' GSm); exact HT
      | exact (CL.kc_rel lp P no so bnp bsp bsa bdp go Snp Ssp Ssa Sdp Sgo Ob la fl gol k Sob Hk HP nb0 HPn A m m' a0 HK HI R HH) |
      | exact (gs_mesh m m' _ _ (or_introl eq_refl) GSm HB)
      | exact (gs_mesh m m' _ _ (or_intror eq_refl) GSm HL) | exact (gs_sp m m' GSm HS) | exact (gs_scr m m' GSm HR) | exact (gs_tab m m' GSm HC) ].
    destruct HH as (i & L). exists i. pose proof (LW.r_ld_s lp Ob Sob k nb0 nbg Mint16signed m m' 0 N R (or_introl eq_refl)) as E.
    rewrite Z.add_0_r in E. rewrite E. exact L.
  Qed.
  Lemma CO_rel : forall s m m', F m -> LREL m m' -> CO s m -> CO s m'.
  Proof.
    intros s m m' H R. apply CO_eq.
    exact (LW.r_ld_s lp Ob Sob k nb0 nbg Mint32 m m' 536 (LW.i_nb _ _ _ _ _ _ _ _ _ (f_inv m H)) R (or_intror (or_intror (or_introl eq_refl)))).
  Qed.
  (* the VM state survives what keeps gCurBhvCommand and the slot's [460, 500) *)
  Lemma V_keep : forall m m' st, In st vm_tab -> gvs m -> Mem.load Mint32 m' bcc 0 = Mem.load Mint32 m bcc 0 ->
    (forall z, oc + 460 <= z -> z + 4 <= oc + 500 -> Mem.load Mint32 m' Ob z = Mem.load Mint32 m Ob z) -> V m st -> V m' st.
  Proof.
    intros m m' st Hst GV E1 E2 ((b & Sb & L) & Hsi & Hf). pose proof (PollKeep.vm_depth st Hst) as D.
    split; [ exists b; split; [ exact Sb | rewrite E1; exact L ] | split ].
    - rewrite E2 by (unfold OW.O_SIDX; lia). exact Hsi.
    - intros n f Hn. assert (Lt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
      rewrite E2 by (unfold OW.O_STK; lia). exact (Hf n f Hn).
  Qed.

  (* ---- the rows ---- *)
  Lemma st_facts : forall st, In st vm_tab -> Qs st -> st_b st = true.
  Proof. intros st H1 H2. refine (proj1 (forallb_forall _ _) edges st (in_ts st H1 _)). rewrite H2. exact Hs0. Qed.
  Lemma st_edge : forall st l st', In st vm_tab -> Qs st -> succs st = Some l -> In st' l -> edge_b st st' = true.
  Proof.
    intros st l st' H1 H2 E Hin. pose proof (st_facts st H1 H2) as H. unfold st_b in H. rewrite E in H.
    apply andb_prop in H as [_ H]. apply andb_prop in H as [H _]. exact (proj1 (forallb_forall _ _) H st' Hin).
  Qed.
  Lemma qs_cl : forall st l st', In st vm_tab -> Qs st -> succs st = Some l -> In st' l -> Qs st'.
  Proof.
    intros st l st' H1 H2 E Hin. pose proof (st_edge st l st' H1 H2 E Hin) as H. unfold edge_b in H.
    apply andb_prop in H as [H _]. apply Pos.eqb_eq in H. unfold Qs. rewrite H. exact H2.
  Qed.
  (* what an edge from any command but END_LOOP gives *)
  Lemma edge_f : forall st l st', In st vm_tab -> Qs st -> succs st = Some l -> In st' l -> op_of st <> 9 ->
    v_i st' <> 0%nat /\ ((4 <= v_i st')%nat -> (4 <= v_i st)%nat \/ op_of st = 42 \/ v_s st = OW.COINF)
    /\ (op_of st <> 12 -> op_of st' <> 9)
    /\ (op_of st = 12 -> exists f o, nth_error (words (v_s st)) (v_i st + 1) = Some (Init_addrof f o) /\ nat_b st f (op_of st' =? 9) = true).
  Proof.
    intros st l st' H1 H2 E Hin N9. pose proof (st_edge st l st' H1 H2 E Hin) as H. unfold edge_b in H.
    apply andb_prop in H as [_ H]. rewrite (proj2 (Z.eqb_neq _ _) N9) in H. cbn [orb] in H.
    apply andb_prop in H as [H X4]. apply andb_prop in H as [H X3]. apply andb_prop in H as [X1 X2].
    split; [ intros Q0; rewrite Q0 in X1; discriminate X1 | split; [ | split ] ].
    - intros L4. rewrite (proj2 (Nat.leb_le _ _) L4) in X2. cbn [negb orb] in X2.
      apply orb_prop in X2 as [X2 | X2]; [ apply orb_prop in X2 as [X2 | X2] | ].
      + left. exact (proj1 (Nat.leb_le _ _) X2).
      + right. left. exact (proj1 (Z.eqb_eq _ _) X2).
      + right. right. exact (proj1 (Pos.eqb_eq _ _) X2).
    - intros N. rewrite (proj2 (Z.eqb_neq _ _) N) in X3. cbn [orb] in X3. apply negb_true_iff in X3. exact (proj1 (Z.eqb_neq _ _) X3).
    - intros Q0. rewrite Q0 in X4. cbn [Z.eqb negb orb Pos.eqb] in X4.
      destruct (nth_error (words (v_s st)) (v_i st + 1)) as [d|]; [ | discriminate X4 ].
      destruct d; try discriminate X4. eexists _, _. split; [ reflexivity | exact X4 ].
  Qed.
  Lemma CO_coin : forall s m, s = OW.COINF -> CO s m.
  Proof. intros s m ->. destruct sc_ne as (_ & N1 & N2). split; intros E; [ exact (False_ind _ (N1 E)) | exact (False_ind _ (N2 E)) ]. Qed.
  Lemma I_F : forall st m, op_of st <> 9 -> I st m -> F m /\ (v_i st = 0%nat -> BG m) /\ ((4 <= v_i st)%nat -> CO (v_s st) m).
  Proof. intros st m N H. unfold I in H. rewrite (proj2 (Z.eqb_neq _ _) N) in H. exact H. Qed.
  Lemma I_mk : forall st m, op_of st <> 9 -> F m -> v_i st <> 0%nat -> ((4 <= v_i st)%nat -> CO (v_s st) m) -> I st m.
  Proof. intros st m N H N0 C. unfold I. rewrite (proj2 (Z.eqb_neq _ _) N). split; [ exact H | split; [ intros E; exact (False_ind _ (N0 E)) | exact C ] ]. Qed.
  Lemma I_inv : forall s m, I s m -> OW.scr_ok G m /\ OW.cmdtab_ok G m.
  Proof.
    intros s m H. unfold I in H. destruct (op_of s =? 9); [ destruct H as (_ & S & T & _); exact (conj S T) | exact (conj (f_scr m (proj1 H)) (f_tab m (proj1 H))) ].
  Qed.
  Lemma I_next : forall st l st' m m', In st vm_tab -> Qs st -> succs st = Some l -> In st' l ->
    op_of st <> 9 -> op_of st <> 12 -> op_of st <> 42 -> I st m -> QU m m' -> I st' m'.
  Proof.
    intros st l st' m m' H1 H2 E Hin N9 N12 N42 HI U. destruct (edge_f st l st' H1 H2 E Hin N9) as (N0 & C4 & O9 & _).
    destruct (I_F st m N9 HI) as (HF & _ & C). apply (I_mk st' m' (O9 N12) (F_q m m' HF U) N0). intros L4.
    rewrite (eq_trans (qs_cl st l st' H1 H2 E Hin) (eq_sym H2)). destruct (C4 L4) as [Q0 | [Q0 | Q0]].
    - exact (CO_q _ m m' HF U (C Q0)).
    - exact (False_ind _ (N42 Q0)).
    - exact (CO_coin _ _ Q0).
  Qed.
  Notation ROW := (BV.cmd_row_op lp Ob oc bcc I Ix Qs).
  Lemma hdl : forall op id0 f, nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id0 -> (prog_defmap BS.prog) ! id0 = Some (Gfun (Internal f)) ->
    forall id hb fd, nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id -> Genv.find_symbol G id = Some hb ->
    Genv.find_funct G (Vptr hb Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof. intros op id0 f E D id hb fd E1 S Hff. rewrite E in E1. injection E1 as <-. exact (BV.fun_bs lp H12 _ _ D _ _ S Hff). Qed.
  Ltac hd id0 f := match goal with Hid : nth_error ObjCensus.cmd_handlers (Z.to_nat ?op) = Some _, Hs : Genv.find_symbol _ _ = Some ?hb, Hff : Genv.find_funct _ (Vptr ?hb _) = Some ?fd, Hev : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
    rewrite (hdl op id0 f ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ _ _ Hid Hs Hff) in Hev end.
  Ltac nop Ho := rewrite (op_w _ _ _ ltac:(eassumption) Ho); discriminate.
  Lemma fin : forall st l st' m m' w op, In st vm_tab -> Qs st -> succs st = Some l -> In st' l -> word_at (v_s st) (v_i st) = Some w -> Z.shiftr w 24 = op ->
    op <> 9 -> op <> 12 -> op <> 42 -> I st m -> V m' st' -> QU m m' ->
    exists l0 st0, succs st = Some l0 /\ In st0 l0 /\ V m' st0 /\ BV.INVv I Ix (Vint (Int.repr 0)) st0 m'
      /\ (Vint (Int.repr 0) = Vint (Int.repr 0) \/ (Vint (Int.repr 0) = Vint (Int.repr 1) /\ In op BV.brk_ops)).
  Proof.
    intros st l st' m m' w op H1 H2 E Hin Hw Ho N1 N2 N3 HI HV U. rewrite <- (op_w st w op Hw Ho) in N1, N2, N3.
    exists l, st'. split; [ exact E | split; [ exact Hin | split; [ exact HV | split; [ exact (I_next st l st' m m' H1 H2 E Hin N1 N2 N3 HI U) | left; reflexivity ] ] ] ].
  Qed.
  Notation HX f := (f lp H12 go Ob oc Sgo hoc Hpg bcc Sbc Hbp Hbg sb Hsp).

  Lemma row0 : ROW 0.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_begin BS.f_bhv_cmd_begin.
    pose proof (op_w st w 0 Hw Ho) as Eo. assert (N9 : op_of st <> 9) by (rewrite Eo; discriminate).
    destruct (I_F st m N9 HI) as (HF & B & _).
    assert (E0 : v_i st = 0%nat).
    { assert (C : forallb (fun st => implb (op_of st =? 0) (Nat.eqb (v_i st) 0)) TS = true) by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) C st (in_ts st Hst ltac:(rewrite HQ; exact Hs0))) as C0. cbv beta in C0. rewrite Eo in C0.
      exact (proj1 (Nat.eqb_eq _ _) C0). }
    destruct (B E0) as ((id0 & Hid0 & b & Hb & L) & B3).
    destruct (OW.bhv_ids_ok id0 Hid0) as (Hs & n & Hn).
    destruct (f_scr m HF id0 b 0%nat _ Hb Hs Hn) as (v & Lv & _).
    destruct (HX BV.hd_begin m st w t m' vr b Ptrofs.zero Hst HV (f_cur m HF) Hw Ho L (ld_vp m b v Lv)) as (l & st' & Hl & Hin & HV' & _ & -> & U); [ | exact Hev | ].
    - intros id3 H3. apply OW.bh3_three in H3. destruct (B3 id3 H3) as (b3 & v3 & Hb3 & L3 & _). exists b3. split; [ exact Hb3 | split; [ | exact (ld_vp m b3 v3 L3) ] ].
      intros ->. apply (OW.bhv_ids_n3 id0 id3 Hid0 H3). eapply Genv.genv_vars_inj; eassumption.
    - refine (fin st l st' m m' w 0 Hst HQ Hl Hin Hw Ho _ _ _ HI HV' (pfr_q m m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ]))); discriminate.
  Qed.
  Lemma row8 : ROW 8.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_begin_loop BS.f_bhv_cmd_begin_loop.
    assert (N9 : op_of st <> 9) by nop Ho. destruct (I_F st m N9 HI) as (HF & _ & _).
    destruct (HX BV.hd_begin_loop m st w t m' vr Hst HV (f_cur m HF) Hw Ho Hev) as (l & st' & Hl & Hin & HV' & _ & -> & U).
    refine (fin st l st' m m' w 8 Hst HQ Hl Hin Hw Ho _ _ _ HI HV' (pfr_q m m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ]))); discriminate.
  Qed.
  Lemma row9 : ROW 9.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_end_loop BS.f_bhv_cmd_end_loop.
    unfold I in HI. rewrite (op_w st w 9 Hw Ho) in HI. cbn [Z.eqb Pos.eqb] in HI. destruct HI as (C & _ & _ & D & GV).
    destruct (HX BV.hd_end_loop m st w t m' vr Hst HV C Hw Ho Hev) as (l & st' & Hl & Hin & HV' & _ & -> & U).
    exists l, st'. split; [ exact Hl | split; [ exact Hin | split; [ exact HV' | split ] ] ].
    - exact (Ix_q st' m m' (conj C (conj D GV)) (pfr_q m m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ]))).
    - right. split; [ reflexivity | apply BV.brk_in; vm_compute; reflexivity ].
  Qed.
  Lemma st_w : forall st w, In st vm_tab -> Qs st -> word_at (v_s st) (v_i st) = Some w ->
    (Z.shiftr w 24 = 14 -> byte2 w = 67) /\ (Z.shiftr w 24 = 17 -> byte2 w = 1).
  Proof.
    intros st w H1 H2 Hw. pose proof (st_facts st H1 H2) as H. unfold st_b in H. rewrite Hw in H.
    apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. apply andb_prop in H as [A1 A2].
    split; intros Ho; rewrite (op_w st w _ Hw Ho) in A1, A2; cbn [Z.eqb Pos.eqb negb orb] in A1, A2; [ exact (proj1 (Z.eqb_eq _ _) A1) | exact (proj1 (Z.eqb_eq _ _) A2) ].
  Qed.
  Lemma row14 : ROW 14.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_set_float BS.f_bhv_cmd_set_float.
    assert (N9 : op_of st <> 9) by nop Ho. destruct (I_F st m N9 HI) as (HF & _ & _).
    destruct (HX BV.hd_set_float m st w t m' vr Hst (f_scr m HF) HV (f_cur m HF) Hw Ho Hev) as (l & st' & Hl & Hin & HV' & _ & -> & m1 & S & U).
    rewrite (proj1 (st_w st w Hst HQ Hw) Ho) in S. replace (oc + 136 + 4 * 67) with (oc + 404) in S by lia.
    assert (U1 : QU m m1) by (apply (st_q _ m 404 _ m1 S); unfold W; cbn [size_chunk]; intros; lia).
    refine (fin st l st' m m' w 14 Hst HQ Hl Hin Hw Ho _ _ _ HI HV' (Mem.unchanged_on_trans _ _ _ _ U1 (pfr_q m1 m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ])))); discriminate.
  Qed.
  Lemma row17 : ROW 17.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_or_int BS.f_bhv_cmd_or_int.
    assert (N9 : op_of st <> 9) by nop Ho. destruct (I_F st m N9 HI) as (HF & _ & _).
    destruct (HX BV.hd_or_int m st w t m' vr Hst (f_scr m HF) HV (f_cur m HF) Hw Ho Hev) as (l & st' & Hl & Hin & HV' & _ & -> & old & m1 & _ & S & U).
    rewrite (proj2 (st_w st w Hst HQ Hw) Ho) in S. replace (oc + 136 + 4 * 1) with (oc + 140) in S by lia.
    assert (U1 : QU m m1) by (apply (st_q _ m 140 _ m1 S); unfold W; cbn [size_chunk]; intros; lia).
    refine (fin st l st' m m' w 17 Hst HQ Hl Hin Hw Ho _ _ _ HI HV' (Mem.unchanged_on_trans _ _ _ _ U1 (pfr_q m1 m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ])))); discriminate.
  Qed.
  Lemma row45 : ROW 45.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_set_home BS.f_bhv_cmd_set_home.
    assert (N9 : op_of st <> 9) by nop Ho. destruct (I_F st m N9 HI) as (HF & _ & _).
    destruct (HX BV.hd_set_home m st w t m' vr Hst HV (f_cur m HF) Hw Ho Hev)
      as (l & st' & Hl & Hin & HV' & _ & -> & f1 & f2 & f3 & m1 & m2 & m3 & _ & S1 & _ & S2 & _ & S3 & U).
    replace (oc + 136 + 4 * 55) with (oc + 356) in S1 by lia. replace (oc + 136 + 4 * 56) with (oc + 360) in S2 by lia.
    replace (oc + 136 + 4 * 57) with (oc + 364) in S3 by lia.
    assert (U1 : QU m m1) by (apply (st_q _ m 356 _ m1 S1); unfold W; cbn [size_chunk]; intros; lia).
    assert (U2 : QU m1 m2) by (apply (st_q _ m1 360 _ m2 S2); unfold W; cbn [size_chunk]; intros; lia).
    assert (U3 : QU m2 m3) by (apply (st_q _ m2 364 _ m3 S3); unfold W; cbn [size_chunk]; intros; lia).
    refine (fin st l st' m m' w 45 Hst HQ Hl Hin Hw Ho _ _ _ HI HV' (Mem.unchanged_on_trans _ _ _ _ U1 (Mem.unchanged_on_trans _ _ _ _ U2
      (Mem.unchanged_on_trans _ _ _ _ U3 (pfr_q m3 m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ])))))); discriminate.
  Qed.

  (* LOAD_COLLISION_DATA stores the script's own mesh *)
  Lemma coll_inv : forall m m' v, LINV m -> Mem.store Mint32 m Ob (oc + 536) v = Some m' -> LINV m'.
  Proof.
    intros m m' v H S. pose proof H as [N C O (rs & fs & L1 & L2 & L3) RS GF AU SC TB].
    set (R := fun (b : block) (z : Z) => ~ (b = Ob /\ oc + 536 <= z < oc + 540)).
    assert (U : Mem.unchanged_on R m m')
      by (apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S); intros z Hz Hn; apply Hn; split; [ reflexivity | cbn [size_chunk] in Hz; lia ]).
    assert (Lo : forall ch b z, b <> Ob -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z Nb; apply (Mem.load_store_other _ _ _ _ _ _ S); left; exact Nb).
    assert (Ls : forall ch d, d + size_chunk ch <= 536 \/ 540 <= d -> Mem.load ch m' Ob (oc + d) = Mem.load ch m Ob (oc + d))
      by (intros ch d Hd; apply (Mem.load_store_other _ _ _ _ _ _ S); right; cbn [size_chunk]; lia).
    assert (Nl : Ob <> la) by exact (sne _ _ _ _ Sob Sla eq_refl).
    assert (Nb : Ob <> bpg) by exact (sne _ _ _ _ Sob Sbp eq_refl).
    assert (QR : forall j i, 0 <= j < OW.NSLOT -> j * OW.OSZ + OW.O_NEXT <= i < j * OW.OSZ + OW.O_PREV + 4 -> R Ob i).
    { intros j i Hj Hi (_ & Q0). unfold OW.O_NEXT, OW.O_PREV in Hi. change OW.OSZ with 608 in *. lia. }
    assert (QC : forall b z, ObjAlloc.GCELL Ob bpg b z -> R b z).
    { intros b z [(-> & j & Hj & Hz) | (-> & Hz)] (E & Q0); [ | exact (Nb (eq_sym E)) ].
      unfold OW.G_PREV, OW.G_CHILD in Hz. change OW.OSZ with 608 in *. lia. }
    assert (TBn : forall t, In t TabDef.tab_l \/ In t LW.bset \/ In t FfWorld.aud_ls_ids -> Pos.eqb t OLP._gObjectPool = false).
    { assert (E : forallb (fun t => negb (Pos.eqb t OLP._gObjectPool)) (TabDef.tab_l ++ LW.bset ++ FfWorld.aud_ls_ids) = true) by (vm_compute; reflexivity).
      intros t Ht. apply negb_true_iff. apply (proj1 (forallb_forall _ _) E t). rewrite !in_app_iff. exact Ht. }
    constructor.
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ S). exact N.
    - rewrite (Lo _ _ _ (fun E => Hpg (eq_sym E))). exact C.
    - rewrite (Lo _ _ _ (sne _ _ _ _ Sgl Sob eq_refl)). exact O.
    - exists rs, fs. split; [ refine (ObjAlloc.rings_keep Ob la R QR _ _ m' _ Nl U L1) | split; [ refine (ObjAlloc.free_keep Ob fl R QR _ _ m' _ U L2) | exact L3 ] ].
      + intros i (E & _). exact (Nl (eq_sym E)).
      + intros i (E & _). exact (sne _ _ _ _ Sfl Sob eq_refl E).
    - destruct RS as (t & L & T1 & T2). exists t. unfold OW.O_RTYPE, OW.O_RINFO in *.
      rewrite !Ls by (cbn [size_chunk]; lia). split; [ exact L | split; [ | exact T2 ] ].
      intros E. destruct (T1 E) as (b & o & Li & D). exists b, o. split; [ exact Li | ].
      destruct D as [D | (n1 & (bn & Sn & Ln) & D)]; [ left; exact D | right ]. exists n1. split; [ | exact D ].
      exists bn. split; [ exact Sn | ]. rewrite (Lo _ _ _ (sne _ _ _ _ Sn Sob eq_refl)). exact Ln.
    - exact (proj2 (ObjAlloc.gfx_at_iff Ob bpg Nb G m' Sbp) (ObjAlloc.gfx_keep Ob bpg R _ m' U QC (proj1 (ObjAlloc.gfx_at_iff Ob bpg Nb G m Sbp) GF))).
    - refine (FfWorld.aud_w_unch G m m' _ AU). intros b ch z (g & Hg & Sg). apply Lo. exact (sne _ _ _ _ Sg Sob (TBn g (or_intror (or_intror Hg)))).
    - intros s b Hs Sb. destruct (SC s b Hs Sb) as (w & L & W0). exists w. split; [ | exact W0 ].
      rewrite (Lo _ _ _ (sne _ _ _ _ Sb Sob (TBn s (or_intror (or_introl Hs))))). exact L.
    - refine (TabDef.tabs_keep G m m' _ TB). intros b ch z (x & Hx & Sx). apply TabDef.tab_l_eq in Hx.
      apply Lo. exact (sne _ _ _ _ Sx Sob (TBn x (or_introl Hx))).
  Qed.
  Lemma F_coll : forall m m' v, F m -> Mem.store Mint32 m Ob (oc + 536) v = Some m' -> F m'.
  Proof.
    intros m m' v H S. pose proof H as [HI GV HT HK (i & HH) HB HL HS HR HC].
    assert (Lo : forall ch b z, b <> Ob -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z N; apply (Mem.load_store_other _ _ _ _ _ _ S); left; exact N).
    assert (GSm : GS m m') by (intros g b ch z Sg E; apply Lo; exact (sne _ _ _ _ Sg Sob (sk_pool g (proj1 (ex_in g E))))).
    assert (N : Ple (Mem.nextblock m) (Mem.nextblock m')) by (rewrite (Mem.nextblock_store _ _ _ _ _ _ S); apply Ple_refl).
    assert (L16 : Mem.load Mint16signed m' Ob oc = Some (Vint i))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact HH | right; left; cbn [size_chunk]; lia ]).
    assert (Uo : forall (R : block -> Z -> Prop), (forall z, oc + 536 <= z < oc + 540 -> ~ R Ob z) -> Mem.unchanged_on R m m')
      by (intros R HRz; apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S); intros z Hz; apply HRz; cbn [size_chunk] in Hz; lia).
    constructor; [ | exact (gvs_nb m m' GV N) | rewrite (gs_tsa m m' GSm); exact HT | | exists i; exact L16 | exact (gs_mesh m m' _ _ (or_introl eq_refl) GSm HB)
      | exact (gs_mesh m m' _ _ (or_intror eq_refl) GSm HL) | exact (gs_sp m m' GSm HS) | exact (gs_scr m m' GSm HR) | exact (gs_tab m m' GSm HC) ].
    - exact (coll_inv m m' v HI S).
    - destruct HK as [[H8 Hh Hn Hsl] N1 S1 G1 O1 VP Vd VO].
      assert (Kp : forall x b v0, Genv.find_symbol G x = Some b -> Pos.eqb x OLP._gObjectPool = false ->
        Mem.load Mint32 m b 0 = Some v0 -> Mem.load Mint32 m' b 0 = Some v0)
        by (intros x b v0 Sx E2 L; rewrite (Lo _ _ _ (sne _ _ _ _ Sx Sob E2)); exact L).
      constructor; [ | exact (Kp _ _ _ Snp eq_refl N1) | exact (Kp _ _ _ Ssp eq_refl S1) | exact (Kp _ _ _ Ssa eq_refl G1)
        | exact (Kp _ _ _ Sgo eq_refl O1) | exact (Plt_Ple_trans _ _ _ VP N) | exact (Plt_Ple_trans _ _ _ Vd N) | exact (Plt_Ple_trans _ _ _ VO N) ].
      constructor; [ exact H8 | | | ].
      + intros z v0 L. rewrite (Lo _ _ _ (sne _ _ _ _ Sdp Sob eq_refl)) in L. exact (Hh z v0 L).
      + intros o v0 Ao L. rewrite (Lo _ _ _ (fun E => gl_P _ _ Sob (eq_sym E))) in L. exact (Hn o v0 Ao L).
      + intros v0 L. rewrite Ptrofs.unsigned_repr in L by (change Ptrofs.max_unsigned with 4294967295; pose proof hoo; lia).
        pose proof (CB.half_np _ _ _ _ _ L16 L) as Nv. destruct v0; try exact Logic.I. exfalso. exact (Nv _ _ eq_refl).
  Qed.

  Lemma row42 : ROW 42.
  Proof.
    intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev. hd BS._bhv_cmd_load_collision_data BS.f_bhv_cmd_load_collision_data.
    pose proof (op_w st w 42 Hw Ho) as Eo. assert (N9 : op_of st <> 9) by (rewrite Eo; discriminate). destruct (I_F st m N9 HI) as (HF & _ & _).
    destruct (HX BV.hd_load_collision_data m st w t m' vr Hst (f_scr m HF) HV (f_cur m HF) Hw Ho Hev)
      as (l & st' & Hl & Hin & HV' & _ & -> & ta & oa & bt & m1 & Ha & Sbt & S & U).
    pose proof (F_coll m m1 _ HF S) as F1. pose proof (pfr_q m1 m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ])) as U1.
    destruct (edge_f st l st' Hst HQ Hl Hin N9) as (N0 & _ & O9 & _).
    assert (N12 : op_of st <> 12) by (rewrite Eo; discriminate).
    assert (C1 : CO (v_s st) m1).
    { pose proof (st_facts st Hst HQ) as H. unfold st_b in H. rewrite Eo, Ha in H.
      apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. cbn [Z.eqb Pos.eqb negb orb] in H. apply andb_prop in H as [Z0 H].
      apply Ptrofs.same_if_eq in Z0. subst oa.
      pose proof (Mem.load_store_same _ _ _ _ _ _ S) as L. cbn [Val.load_result] in L.
      destruct sc_ne as (NB & _). apply orb_prop in H as [H | H]; apply andb_prop in H as [E1 E2]; apply Pos.eqb_eq in E1, E2; subst ta; rewrite E1.
      - split; intros E; [ exists bt; exact (conj Sbt L) | exact (False_ind _ (NB E)) ].
      - split; intros E; [ exact (False_ind _ (NB (eq_sym E))) | exists bt; exact (conj Sbt L) ]. }
    exists l, st'. split; [ exact Hl | split; [ exact Hin | split; [ exact HV' | split; [ | left; reflexivity ] ] ] ].
    refine (I_mk st' m' (O9 N12) (F_q m1 m' F1 U1) N0 (fun _ => _)).
    rewrite (eq_trans (qs_cl st l st' Hst HQ Hl Hin) (eq_sym HQ)). exact (CO_q _ m1 m' F1 U1 C1).
  Qed.

  (* ---- CALL_NATIVE ---- *)
  Lemma bcc_nr : forall m m', gvs m -> CB.NR lp P bna bsa bdp Ob oc k nb0 m m' -> Mem.load Mint32 m' bcc 0 = Mem.load Mint32 m bcc 0.
  Proof.
    intros m m' GV R. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (GV _ _ Sbc)). intros i _. left.
    split; [ exact (LW.gk_glob lp nb0 nbg _ bcc i Sbc eq_refl) | split; [ exact (gl_P _ _ Sbc) | ] ].
    split; [ exact (sne _ _ _ _ Sbc Sdp eq_refl) | split; [ exact (sne _ _ _ _ Sbc Sna eq_refl) | exact (sne _ _ _ _ Sbc Ssa eq_refl) ] ].
  Qed.
  Lemma vm_nr : forall m m', gvs m -> CB.NR lp P bna bsa bdp Ob oc k nb0 m m' ->
    forall z, oc + 460 <= z -> z + 4 <= oc + 500 -> Mem.load Mint32 m' Ob z = Mem.load Mint32 m Ob z.
  Proof.
    intros m m' GV R z Z1 Z2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (GV _ _ Sob)). intros i Hi. cbn [size_chunk] in Hi. right.
    split; [ split; [ reflexivity | exists (460, 500); split; [ do 4 right; left; reflexivity | cbn [fst snd]; lia ] ] | lia ].
  Qed.
  Lemma co_nr : forall s m m', gvs m -> CB.NR lp P bna bsa bdp Ob oc k nb0 m m' -> CO s m -> CO s m'.
  Proof.
    intros s m m' GV R. apply CO_eq. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (GV _ _ Sob)). intros i Hi. cbn [size_chunk] in Hi. right.
    split; [ split; [ reflexivity | exists (536, 540); split; [ do 2 right; left; reflexivity | cbn [fst snd]; lia ] ] | lia ].
  Qed.
  (* a last native: the counter within dyn, everything else END_LOOP reads as before *)
  Lemma last_ok : forall m m' st, F m -> In st vm_tab -> V m st -> CB.NR lp P bna bsa bdp Ob oc k nb0 m m' -> CO s0 m -> Cd m' ->
    (cur m' /\ OW.scr_ok G m' /\ OW.cmdtab_ok G m' /\ (Cd m' /\ CO s0 m') /\ gvs m') /\ V m' st.
  Proof.
    intros m m' st H Hst HV R C0 D. pose proof (f_gv m H) as GV. pose proof (nr_gs m m' GV R) as GSm. split.
    - exact (conj (cur_gs m m' GSm (f_cur m H)) (conj (gs_scr m m' GSm (f_scr m H)) (conj (gs_tab m m' GSm (f_tab m H))
        (conj (conj D (co_nr s0 m m' GV R C0)) (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ R)))))).
    - exact (V_keep m m' st Hst GV (bcc_nr m m' GV R) (vm_nr m m' GV R) HV).
  Qed.
  Lemma quiet_in : forall f, mem_i f quiet = true -> In f LB.ter_nat.
  Proof.
    assert (E : forallb (fun f => mem_i f LB.ter_nat) quiet = true) by (vm_compute; reflexivity).
    intros f H. apply mem_i_true in H. exact (mem_i_true _ _ (proj1 (forallb_forall _ _) E f H)).
  Qed.
  Notation OI f := (f lp H12 Hsq Ob go la fl bpg gol Sob Sgo Sla Sfl Sbp Sgl k Hk nb0 nbg).

  Lemma native : BV.native_keep lp Ob oc bcc I Qs.
  Proof.
    intros m st w fid bfn fd t m1 vres HI HV Hst HQ Hw Ho Ha Hs Hff Hev.
    pose proof (op_w st w 12 Hw Ho) as Eo. assert (N9 : op_of st <> 9) by (rewrite Eo; discriminate). destruct (I_F st m N9 HI) as (HF & _ & C).
    pose proof (f_gv m HF) as GV. pose proof (f_inv m HF) as LI. pose proof (LW.i_nb _ _ _ _ _ _ _ _ _ LI) as N.
    assert (S1 : exists st1, succs st = Some [st1]).
    { pose proof (st_facts st Hst HQ) as H. unfold st_b in H. rewrite Eo in H. apply andb_prop in H as [_ H].
      destruct (succs st) as [l|]; [ | discriminate H ]. apply andb_prop in H as [_ H]. cbn [Z.eqb Pos.eqb negb orb] in H.
      destruct l as [| x [| y l]]; try discriminate H. exists x. reflexivity. }
    destruct S1 as (st1 & El). destruct (edge_f st _ st1 Hst HQ El (or_introl eq_refl) N9) as (N0 & C4 & _ & Nt).
    destruct (Nt Eo) as (f & o & Ef & B). rewrite Ha in Ef. injection Ef as <- _. clear Nt.
    assert (G1 : I st1 m1 /\ V m1 st).
    2: { split; [ | exact (proj2 G1) ]. intros l st' E Hin. rewrite El in E. injection E as <-. destruct Hin as [<- | []]. exact (proj1 G1). }
    unfold nat_b in B. apply orb_prop in B as [B | B]; [ apply orb_prop in B as [B | B]; [ apply orb_prop in B as [B | B] | ] | ].
    - (* a quiet native *)
      apply andb_prop in B as [B1 B2]. apply negb_true_iff in B2. apply Z.eqb_neq in B2.
      destruct (OI LB.ter_nat_ok fid (quiet_in fid B1) bfn fd Hs Hff m t m1 vres Hev LI) as (I1 & R). split.
      + apply (I_mk st1 m1 B2 (F_rel m m1 HF I1 R) N0). intros L4.
        rewrite (eq_trans (qs_cl st _ st1 Hst HQ El (or_introl eq_refl)) (eq_sym HQ)). destruct (C4 L4) as [Q0 | [Q0 | Q0]].
        * exact (CO_rel _ m m1 HF R (C Q0)).
        * rewrite Eo in Q0. discriminate Q0.
        * exact (CO_coin _ _ Q0).
      + pose proof (CB.nr_rel lp P bna bsa bdp Ob oc k nb0) as X.
        refine (V_keep m m1 st Hst GV (LW.r_ld lp Ob k nb0 nbg Mint32 m m1 _ bcc 0 N R Sbc eq_refl) _ HV).
        intros z Z1 Z2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R (GV _ _ Sob)). intros i Hi. cbn [size_chunk] in Hi. right.
        split; [ reflexivity | exists (460, 500); split; [ do 4 right; left; reflexivity | cbn [fst snd]; lia ] ].
    - (* the coin formation's loop *)
      apply andb_prop in B as [B B2]. apply andb_prop in B as [B1 Bc]. apply Pos.eqb_eq in B1, Bc. subst fid.
      assert (Efd : fd = Internal BO.f_bhv_coin_formation_loop) by (refine (LW.is_fn lp H12 9 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
      rewrite Efd in Hev. unfold I. rewrite B2.
      pose proof (OI LB.coinf_loop_ld m t m1 vres LI (f_sp m HF) Hev) as Ld.
      destruct (OI LB.coinf_loop_ok m t m1 vres LI (f_sp m HF) Hev) as (m2 & I2 & R2 & D).
      assert (GSm : GS m m1) by (intros g b ch z Sg E; exact (Ld g b ch z Sg (proj1 (proj2 (proj2 (ex_in g E)))))).
      assert (Nx : Ple (Mem.nextblock m) (Mem.nextblock m1)).
      { apply (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ R2)). destruct D as [-> | (ch & b & z & i & S & _)]; [ apply Ple_refl | ].
        rewrite (Mem.nextblock_store _ _ _ _ _ _ S). apply Ple_refl. }
      split.
      + exact (conj (cur_gs m m1 GSm (f_cur m HF)) (conj (gs_scr m m1 GSm (f_scr m HF)) (conj (gs_tab m m1 GSm (f_tab m HF))
          (conj (conj (Cd_eq m m1 (Ld _ _ Mint32 0 Ssa eq_refl) (f_cd m HF)) (CO_coin s0 m1 (eq_trans (eq_sym HQ) Bc))) (gvs_nb m m1 GV Nx))))).
      + refine (V_keep m m1 st Hst GV (Ld _ _ Mint32 0 Sbc eq_refl) _ HV). intros z Z1 Z2.
        transitivity (Mem.load Mint32 m2 Ob z).
        * destruct D as [-> | (ch & b & z0 & i & S & Tg)]; [ reflexivity | ]. apply (Mem.load_store_other _ _ _ _ _ _ S). left. intros <-.
          destruct Tg as [Q0 | [Q0 | Q0]]; [ exact (sne _ _ _ _ Sob Q0 eq_refl eq_refl) | exact (sne _ _ _ _ Sob Q0 eq_refl eq_refl) | ].
          exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sob) Q0)).
        * apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ R2 (GV _ _ Sob)). intros i Hi. cbn [size_chunk] in Hi. right.
          split; [ reflexivity | exists (460, 500); split; [ do 4 right; left; reflexivity | cbn [fst snd]; lia ] ].
    - (* the box's loop *)
      apply andb_prop in B as [B B2]. apply andb_prop in B as [B B4]. apply andb_prop in B as [B1 B3].
      apply Pos.eqb_eq in B1, B3. apply Nat.leb_le in B4. subst fid.
      assert (Efd : fd = Internal BO.f_bhv_exclamation_box_loop) by (refine (LW.is_fn lp H12 9 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
      rewrite Efd in Hev. unfold I. rewrite B2.
      destruct (CB.box_loop_ctr lp H12 Hsq P no so bnp bsp bna bsa bdp go Snp Ssp Sna Ssa Sdp Sgo gl_P Ob oc Sob hoo la fl bpg gol k Sla Sfl Sbp Sgl eq_refl Hk nb0 nbg tb Stb
        A m t m1 vres a0 (f_k m HF) (conj GV (conj (f_half m HF) (conj (f_box m HF) (proj1 (C B4) B3)))) LI Hev) as ((_ & R) & a' & Ra & La).
      apply (last_ok m m1 st HF Hst HV R); [ rewrite <- HQ; exact (C B4) | ]. exists a'. split; [ | exact La ]. rewrite (f_ts m HF) in Ra. unfold bud. rewrite <- HQ, B3, Pos.eqb_refl. exact Ra.
    - (* the lid's load *)
      apply andb_prop in B as [B B2]. apply andb_prop in B as [B B4]. apply andb_prop in B as [B1 B3].
      apply Pos.eqb_eq in B1, B3. apply Nat.leb_le in B4. subst fid.
      assert (Efd : fd = Internal SL.f_load_object_collision_model) by (refine (LW.is_fn lp H12 31 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
      rewrite Efd in Hev. unfold I. rewrite B2. destruct (proj2 (C B4) B3) as (B0 & SB & LC).
      destruct (CL.lid_load_ctr lp H12 Hsq P no so bnp bsp bna bsa bdp go Snp Ssp Sna Ssa Sdp Sgo Ob la fl gol k Sob Hk HP nb0 B0 SB A m a0 t m1 vres
        (CL.Build_LSt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f_k m HF) GV (f_half m HF) (f_lid m HF) LC LI) Hev) as (R0 & a' & Ra & La).
      assert (R : CB.NR lp P bna bsa bdp Ob oc k nb0 m m1).
      { refine (CB.X3_nr lp P bnp bsp bna bsa bdp go Snp Ssp Sna Ssa Sdp Sgo gl_P Ob oc Sob hoo k eq_refl Hk nb0 m m1 _).
        split; [ exact (proj1 R0) | ]. refine (Mem.unchanged_on_implies _ _ _ _ (proj2 R0) _). intros b z (Vb & Nf) _.
        split; [ exact Vb | intros Q0; exact (Nf (or_intror Q0)) ]. }
      apply (last_ok m m1 st HF Hst HV R); [ rewrite <- HQ; exact (C B4) | ]. exists a'. split; [ | exact La ]. rewrite (f_ts m HF) in Ra. unfold bud. rewrite <- HQ, B3.
      rewrite (proj2 (Pos.eqb_neq _ _) (fun E => proj1 sc_ne (eq_sym E))), Pos.eqb_refl. exact Ra.
  Qed.

  Lemma rows : forall op, ROW op.
  Proof.
    intros op. destruct (existsb (Z.eqb op) [0; 8; 9; 12; 14; 17; 42; 45]) eqn:E.
    - apply existsb_exists in E as (x & Hx & E). apply Z.eqb_eq in E. subst x. cbn [In] in Hx.
      destruct Hx as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]];
        [ exact row0 | exact row8 | exact row9 | | exact row14 | exact row17 | exact row42 | exact row45 ].
      exact (BV.row_call_native lp H12 go Ob oc hoc Hpg bcc Sbc Hbp Hbg sb Hsp I Ix Qs I_inv (fun s m m' H U => I_q s m m' H (pfr_q m m' ltac:(first [ exact U | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U) ]))) native).
    - intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso.
      pose proof (st_facts st Hst HQ) as H. unfold st_b in H. rewrite (op_w st w op Hw Ho), E in H. discriminate H.
  Qed.

  (* ---- the whole cur_obj_update ---- *)
  Lemma I_x : forall st m, I st m -> cur m /\ gvs m.
  Proof.
    intros st m H. unfold I in H. destruct (op_of st =? 9); [ destruct H as (C & _ & _ & _ & GV); exact (conj C GV) | exact (conj (f_cur m (proj1 H)) (f_gv m (proj1 H))) ].
  Qed.
  Theorem cou_ctr : forall m t m' vr st, In st vm_tab -> Qs st -> BV.Vo lp Ob oc m st -> I st m ->
    eval_funcall function_entry2 G m (Internal BS.f_cur_obj_update) [] t m' vr -> Cd m' /\ CO s0 m'.
  Proof.
    intros m t m' vr st Hst HQ HV HI H. destruct BV.cou_nofv as (N1 & N2 & N3).
    inv H.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
      cbn [BS.f_cur_obj_update fn_vars] in Ha; inv Ha end.
    match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
    match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ =>
      rename b1 into bF, A1 into HA, M1 into mA end.
    assert (HnF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
    pose proof (Mem.alloc_unchanged_on (fun _ _ => True) _ _ _ _ _ HA) as UA.
    pose proof (I_q st m mA HI (Mem.unchanged_on_implies _ _ _ _ UA (fun _ _ _ _ => Logic.I))) as IA.
    pose proof (BV.Vo_unch lp Ob oc _ _ _ st UA (fun _ => Logic.I) HV) as VA.
    match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into X end.
    rewrite BV.cou_split in X.
    apply ObjLoop.app_seq_inv in X as [(q1 & qe1 & qm1 & q2 & XP & XR) | ((q1 & XP) & Xn)];
      [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ XP BV.cou_plain)) ].
    pose proof (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ XP (BV.cou_ag bF) PreKeep.pre_nofv) as XP1.
    destruct (I_x st mA IA) as (CA & GVA).
    destruct (PreKeep.pre_walk lp H12 Hsq go Ob k bcc (Mem.nextblock mA) Sgo Hk Hpg Hbp mA _ _ _ _ _ _
      (conj (conj (Ple_refl _) (conj (Mem.unchanged_on_refl _ _) (BV.nvB_refl _ _))) (conj (GVA _ _ Sob) CA)) XP1) as (g1 & (_ & _ & _ & _ & CHm) & _).
    assert (UP : QU mA qm1).
    { refine (Mem.unchanged_on_implies _ _ _ _ (proj1 CHm) _). intros b z (_ & Nw) _ (E & Hz). apply Nw. split; [ exact E | ].
      unfold PreKeep.PreHole in Hz. unfold W. change PreKeep.OW.OSZ with OW.OSZ in Hz. lia. }
    pose proof (I_q st mA qm1 IA UP) as I1.
    pose proof (PreKeep.h_vo lp Ob k PreKeep.PreHole _ PreKeep.ph_B PreKeep.ph_S mA qm1 CHm st (PollKeep.vm_depth st Hst) VA) as V1.
    destruct (I_x st qm1 I1) as (C1 & _).
    apply RA.seq_inv in XR as [(r1 & re1 & rm1 & r2 & Y1 & Y2) | (Y1 & Xn)];
      [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y1 eq_refl)) ].
    apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ Y1 (BV.cou_ag bF)) in N1.
    destruct (HX BV.copyin _ _ _ _ _ _ st N1 C1 V1 Hst) as (_ & V2 & U2).
    pose proof (I_q st qm1 rm1 I1 (pfr_q _ _ ltac:(first [ exact U2 | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U2) ]))) as I2.
    pose proof (BV.dloop lp go Ob oc Hpg bcc Sbc Hbp Hbg sb Hsp I Ix Qs qs_cl I_inv rows) as DL.
    apply RA.seq_inv in Y2 as [(r3 & re3 & rm3 & r4 & Y3 & Y4) | (Y3 & Xn)].
    2: { exfalso. apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ Y3 (BV.cou_ag bF)) in N2.
         destruct (DL _ _ _ _ _ _ N2 st Hst HQ V2 I2) as (Eo & _). exact (Xn Eo). }
    apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ Y3 (BV.cou_ag bF)) in N2.
    destruct (DL _ _ _ _ _ _ N2 st Hst HQ V2 I2) as (_ & st3 & Hst3 & _ & V3 & I3 & _).
    apply RA.seq_inv in Y4 as [(r5 & re5 & rm5 & r6 & Y5 & Y6) | (Y5 & Xn)];
      [ | exfalso; exact (Xn (ObjLoop.plain_out _ _ _ _ _ _ _ _ _ Y5 eq_refl)) ].
    apply (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ Y5 (BV.cou_ag bF)) in N3.
    destruct (HX BV.copyout _ _ _ _ _ _ st3 N3 (proj1 I3) V3 Hst3) as (_ & _ & U4).
    destruct (Ix_q st3 _ _ I3 (pfr_q _ _ ltac:(first [ exact U4 | exact (BV.pfk_n lp go Ob oc Hpg bcc Hbp Hbg _ _ U4) ]))) as (C4 & (D4 & CO4) & GV4).
    pose proof (EnvSwap.exec_swap _ _ _ _ _ _ _ _ _ _ _ Y6 (BV.cou_ag bF) PostWalk.post_nofv) as Y7.
    destruct (CtrCou.post_quiet lp H12 Hsq Ob go Sob Sgo k Hk bcc Sbc _ _ _ _ _ _ C4 (GV4 _ _ Sob) Y7) as (L5 & L6).
    specialize (L5 Mint32 _ bsa 0 Ssa (GV4 _ _ Ssa) eq_refl).
    match goal with Hf : Mem.free_list ?M _ = Some ?R |- _ =>
      change (Mem.free_list M [(bF, 0, 4)] = Some R) in Hf; cbn [Mem.free_list] in Hf;
      destruct (Mem.free M bF 0 4) as [M5 |] eqn:F1; [ injection Hf as <- | discriminate Hf ] end.
    split.
    - refine (Cd_eq _ _ (eq_trans (Mem.load_free _ _ _ _ _ F1 _ _ _ _) L5) D4). left. intros <-. exact (HnF (proj2 (I_x st m HI) _ _ Ssa)).
    - refine (CO_eq _ _ _ (eq_trans (Mem.load_free _ _ _ _ _ F1 _ _ _ _) L6) CO4). left. intros <-. exact (HnF (proj2 (I_x st m HI) _ _ Sob)).
  Qed.
End ROW.
