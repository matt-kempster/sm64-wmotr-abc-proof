(* ===================================================================== *)
(* CtrRow (GOAL 2, Unwired): ObjStep.ter_ctr_row, for both loop bodies.     *)
(*   F          what a load needs, true until the update's one load:        *)
(*              LinkWalk.LInv, CtrObj.Kc at the start's counter a0, the     *)
(*              meshes, scr_ok, cmdtab_ok                                   *)
(*   I / Ix     the script loop's invariant: F while the load is ahead      *)
(*              (the counter is the start's); at END_LOOP and after the     *)
(*              loop only "the counter is within dyn" (Cd)                  *)
(*   edges      the script words' edges the proof reads (vm, ter_states)    *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_script behavior_actions surface_load object_list_processor area wmotr_level_data mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjStep PreKeep BhvStep BhvVM TerCtrCensus ObjLoop EnvSwap PostWalk WMotRLevel RenderAnim PollKeep.
From SM64.Proofs.WMotRRequiresA Require Unwired.SurfXf Unwired.LinkWalk Unwired.LinkBox Unwired.CtrObj Unwired.CtrLocm Unwired.CtrCell Unwired.CtrBox Unwired.CtrLid
  Unwired.CtrCou Unwired.CtrClosed Unwired.NodeTy Unwired.CollPin.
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
  || (Pos.eqb f BO._bhv_coin_formation_loop && nx9)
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
    if op_of st =? 9 then cur m /\ OW.scr_ok G m /\ OW.cmdtab_ok G m /\ Cd m /\ gvs m
    else F m /\ (v_i st = 0%nat -> BG m) /\ ((4 <= v_i st)%nat -> CO (v_s st) m).
  Definition Ix (st : vst) (m : mem) : Prop := cur m /\ Cd m /\ gvs m.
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
      + intros (-> & HW). destruct D as [D | (_ & (j & r & Hj & Hr & Hz))]; [ exact (LW.pool_PB lp Ob go Sob Sgo nb0 D) | ].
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
  Lemma CO_q : forall s m m', F m -> QU m m' -> CO s m -> CO s m'.
  Proof. intros s m m' H U. apply CO_eq. apply (q_slot m m' Mint32 536 (f_gv m H) U); unfold W; cbn [size_chunk]; intros; lia. Qed.
  Lemma Cd_eq : forall m m', Mem.load Mint32 m' bsa 0 = Mem.load Mint32 m bsa 0 -> Cd m -> Cd m'.
  Proof. intros m m' E (a & R & L). exists a. rewrite E. exact (conj R L). Qed.
  Lemma Cd_q : forall m m', gvs m -> QU m m' -> Cd m -> Cd m'.
  Proof. intros m m' GV U. apply Cd_eq. exact (q_ld m m' _ _ _ _ GV U Ssa eq_refl eq_refl). Qed.
  Lemma cur_gs : forall m m', GS m m' -> cur m -> cur m'.
  Proof. intros m m' H C. unfold BV.cur in *. rewrite (gs_in m m' _ go _ _ H (or_intror (or_introl eq_refl)) Sgo). exact C. Qed.
  Lemma I_q : forall st m m', I st m -> QU m m' -> I st m'.
  Proof.
    intros st m m' H U. unfold I in *. destruct (op_of st =? 9).
    - destruct H as (C & S & T & D & GV). pose proof (q_gs m m' GV U) as GSm.
      exact (conj (cur_gs m m' GSm C) (conj (gs_scr m m' GSm S) (conj (gs_tab m m' GSm T)
        (conj (Cd_q m m' GV U D) (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ U)))))).
    - destruct H as (HF & B & C). exact (conj (F_q m m' HF U) (conj (fun E => BG_q m m' HF U (B E)) (fun E => CO_q _ m m' HF U (C E)))).
  Qed.
  Lemma Ix_q : forall st m m', Ix st m -> QU m m' -> Ix st m'.
  Proof.
    intros st m m' (C & D & GV) U. exact (conj (cur_gs m m' (q_gs m m' GV U) C) (conj (Cd_q m m' GV U D) (gvs_nb m m' GV (Mem.unchanged_on_nextblock _ _ _ U)))).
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
End ROW.
