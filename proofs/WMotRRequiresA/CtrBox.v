(* ===================================================================== *)
(* CtrBox (GOAL 2, toward ObjStep.ter_ctr_row): one call of the    *)
(* box's native moves gSurfacesAllocated by at most 12 (0 in a time stop).  *)
(*   act2_ctr   exclamation_box_act_2: the code before its one              *)
(*              load_object_collision_model writes only the running slot     *)
(*              (not bytes 0-1, not collisionData) and allow_n (pre2_fr);    *)
(*              then CtrLocm.box_ctr                                         *)
(*   box_loop_ctr  bhv_exclamation_box_loop: TABS makes the indirect call    *)
(*              one of the six real actions; 0, 3, 5 write their own slot    *)
(*              only (three_fr); 1 and 4 spawn: spawn_quiet, by LinkBox from  *)
(*              Links (LinkWalk.LInv: LinkBox.linv_of)                        *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions surface_load object_helpers object_list_processor area.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint RealFrameLinked AGates CensusV2 SpawnInit
  LinkedTwelve SpawnBodies.
From SM64.Proofs Require FpuFloor SaveDoSaveBody MtxfBody.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjFrame ObjTable SpawnNv ObjKit ObjWorld WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import NvTab ObjSelf.
From SM64.Proofs.WMotRRequiresA Require Tabs FfWorld ObjAlloc ObjCreate.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
From SM64.Proofs.WMotRRequiresA Require LinkWalk LinkBox.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfObj SurfLocm
  CtrCell CtrObj CtrLocm CtrFoot CtrWalk CtrSound.
Import ListNotations.
Local Open Scope Z_scope.
Module OF := ObjFrame.
Module OW := ObjWorld.
Module BO := behavior_actions.

(* ---------------------------------------------------------------------- *)
(* 1. The own-slot table: what runs before the load.                        *)
(* ---------------------------------------------------------------------- *)
(* bytes 0-1, the graph links, the ring links, respawnInfoType,
   collisionData, respawnInfo, script cursor and stack, behavior, parentObj *)
Definition XB2 : list (Z * Z) := [(0, 2); (4, 20); (96, 104); (502, 504); (536, 540); (604, 608); (460, 500); (524, 528); (104, 108)].
Lemma XB2_XL : XB2 = LinkWalk.XL. Proof. reflexivity. Qed.
Definition al2 : option (list ident) := Some OF.allow_n.
Definition nm2 : list ident := [BO._obj_set_hitbox; BO._cur_obj_unhide; BO._cur_obj_become_tangible;
  BO._cur_obj_was_attacked_or_ground_pounded; BO._cur_obj_become_intangible; BO._cur_obj_scale;
  object_helpers._cur_obj_is_mario_ground_pounding_platform; object_helpers._obj_scale_xyz; object_helpers._obj_scale;
  object_helpers._cur_obj_move_using_fvel_and_gravity; object_helpers._cur_obj_compute_vel_xz; object_helpers._cur_obj_move_using_vel_and_gravity;
  object_helpers._cur_obj_within_12k_bounds; BO._cur_obj_hide].
Definition T2 : list OF.s_cand := OF.s_rounds al2 XB2 8
  (flat_map (fun f => match OF.s_body f 21%nat with Some (_, fn) => [(f, 21%nat, any_kinds fn)] | None => [] end) nm2).
(* the box's actions that spawn nothing *)
Definition T3 : list OF.s_cand := OF.s_rounds al2 XB2 9
  (T2 ++ match OF.s_body BO._save_file_get_flags 19%nat with Some (_, fn) => [(BO._save_file_get_flags, 19%nat, any_kinds fn)] | None => [] end
   ++ flat_map (fun f => match OF.s_body f 9%nat with Some (_, fn) => [(f, 9%nat, any_kinds fn)] | None => [] end)
     [BO._exclamation_box_act_0; BO._exclamation_box_act_3; BO._exclamation_box_act_5]).
Lemma T3_acts : forallb (fun f => existsb (fun en => Pos.eqb (fst (fst en)) f) T3) [BO._exclamation_box_act_0; BO._exclamation_box_act_3; BO._exclamation_box_act_5] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T3_ok : forallb (OF.s_ent_ok al2 XB2 (OF.s_tab_of T3)) T3 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T2_ok : forallb (OF.s_ent_ok al2 XB2 (OF.s_tab_of T2)) T2 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma T2_scale : exists k, In (BO._cur_obj_scale, 21%nat, [k]) T2 /\ (k = KAny \/ k = KNp).
Proof. eexists. split; [ vm_compute; tauto | tauto ]. Qed.

(* act_2 = pre2, then the load *)
Definition cut3 (s : statement) : statement * statement :=
  match s with Ssequence a (Ssequence b (Ssequence c d)) => (Ssequence a (Ssequence b c), d) | _ => (Sskip, s) end.
Definition pre2 : Clight.function :=
  {| fn_return := tvoid; fn_callconv := cc_default; fn_params := []; fn_vars := [];
     fn_temps := fn_temps BO.f_exclamation_box_act_2; fn_body := fst (cut3 (fn_body BO.f_exclamation_box_act_2)) |}.
Definition LOADC : statement := Scall None (Evar BO._load_object_collision_model (Tfunction nil tvoid cc_default)) [].
Lemma act2_shape : exists a b c, fn_body BO.f_exclamation_box_act_2 = Ssequence a (Ssequence b (Ssequence c LOADC))
  /\ fn_body pre2 = Ssequence a (Ssequence b c).
Proof. do 3 eexists. split; reflexivity. Qed.
Lemma pre2_ok : s_fun al2 XB2 (prog_comp_env BO.prog) OF.OSZ (OF.s_tab_of T2) [] pre2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cut_exec : forall ge e le m a b c d t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b (Ssequence c d))) t le' m' out ->
  (exists t1 le1 m1 t2, exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b c)) t1 le1 m1 Out_normal
     /\ exec_stmt function_entry2 ge e le1 m1 d t2 le' m' out)
  \/ exec_stmt function_entry2 ge e le m (Ssequence a (Ssequence b c)) t le' m' out.
Proof.
  intros ge e le m a b c d t le' m' out H. inv H; [ | right; apply exec_Sseq_2; assumption ].
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence b _) _ _ _ _ |- _ => inv Hx end;
    [ | right; eapply exec_Sseq_1; [ eassumption | apply exec_Sseq_2; assumption ] ].
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence c _) _ _ _ _ |- _ => inv Hx end;
    [ | right; eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_1; eassumption ] ].
  left. do 4 eexists. split; [ | eassumption ]. eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_1; eassumption ].
Qed.

(* a word whose first half is a number is no pointer *)
Lemma half_np : forall m b z i v, Mem.load Mint16signed m b z = Some (Vint i) -> Mem.load Mint32 m b z = Some v ->
  forall b1 o1, v <> Vptr b1 o1.
Proof.
  intros m b z i v L1 L2 b1 o1 ->. apply Mem.load_result in L1. apply Mem.load_result in L2.
  change (size_chunk_nat Mint16signed) with 2%nat in L1. change (size_chunk_nat Mint32) with 4%nat in L2.
  cbn [Mem.getN] in L1, L2. destruct (ZMap.get z (Mem.mem_contents m) !! b) as [ | w | v q n ].
  - discriminate L1.
  - unfold decode_val in L2. destruct (proj_bytes _) in L2; discriminate L2.
  - discriminate L1.
Qed.

Section BOX.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables (P : block) (no so : ptrofs).
  Variables bnp bsp bna bsa bdp bco : block.
  Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
  Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
  Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
  Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
  Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
  Hypothesis Sco : Genv.find_symbol G SL._gCurrentObject = Some bco.
  Hypothesis Gl : forall x b, Genv.find_symbol G x = Some b -> b <> P.
  Variables (Ob : block) (oo : Z).
  Hypothesis Sob : Genv.find_symbol G object_list_processor._gObjectPool = Some Ob.
  Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
  Notation K := (Kc P no so bnp bsp bsa bdp bco Ob oo).
  Notation oc := (Ptrofs.repr oo).

  Definition globs_valid (m : mem) : Prop := forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b.

  Lemma is_fn_lp : forall i g f, option_map snd (OF.s_body g i) = Some f -> is_fn G g f.
  Proof.
    intros i g f Hb b fd Hs Hff. unfold OF.s_body in Hb.
    destruct (nth_error ObjTable.lprogs i) as [q|] eqn:Hn; [ | discriminate Hb ].
    destruct ((prog_defmap q) ! g) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hb. injection Hb as <-.
    exact (SpawnNv.pin lp _ _ _ _ _ (ObjKit.oLO lp H12 i q Hn) Edm Hs Hff).
  Qed.

  (* ---- the frame of the code before the load ---- *)
  Definition X2 : reg := fun b z => (b = Ob /\ oo <= z < oo + OF.OSZ /\ forall r, In r XB2 -> ~ (oo + fst r <= z < oo + snd r))
    \/ exists x, In x OF.allow_n /\ Genv.find_symbol G x = Some b.
  Lemma ocu2 : Ptrofs.unsigned oc = oo.
  Proof. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
  Lemma sfr_X2 : forall m m', globs_valid m -> SFR al2 XB2 G (Mem.nextblock m) Ob bco oc OF.OSZ m m' -> fr X2 m m'.
  Proof.
    intros m m' GV H. split; [ exact (Mem.unchanged_on_nextblock _ _ _ H) | ].
    eapply Mem.unchanged_on_implies; [ exact H | ]. intros b z (V & N) _.
    destruct (peq b Ob) as [-> | Nb].
    - left. split; [ reflexivity | ].
      destruct (zle oo z), (zlt z (oo + OF.OSZ)).
      2, 3, 4: left; unfold own; rewrite ocu2; lia.
      destruct (existsb (fun r => (oo + fst r <=? z) && (z <? oo + snd r)) XB2) eqn:E.
      + right. unfold obad. rewrite ocu2. apply existsb_exists in E as (r & Hr & E). apply andb_prop in E as [E1 E2].
        apply Z.leb_le in E1. apply Z.ltb_lt in E2. exists r. split; [ exact Hr | lia ].
      + exfalso. apply N. left. split; [ reflexivity | split; [ lia | ] ]. intros r Hr Hz.
        assert (Q : existsb (fun r => (oo + fst r <=? z) && (z <? oo + snd r)) XB2 = true); [ | congruence ].
        apply existsb_exists. exists r. split; [ exact Hr | ].
        rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
    - right. right. split; [ exact Nb | split; [ exact V | ] ]. intros I. apply N. right. exact I.
  Qed.

  Lemma X2_glob : forall g b z, Genv.find_symbol G g = Some b -> mem_i g OF.allow_n = false ->
    Pos.eqb g object_list_processor._gObjectPool = false -> ~ X2 b z.
  Proof.
    intros g b z Sg N1 N2 [(E & _) | (x & Hx & Sx)].
    - subst b. exact (ne_sym G _ _ _ _ Sg Sob N2 eq_refl).
    - assert (E : x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. exact (mem_i_false _ _ N1 Hx).
  Qed.
  Definition Half (m : mem) : Prop := exists i, Mem.load Mint16signed m Ob oo = Some (Vint i).
  Lemma X2_pool : forall z, X2 Ob z -> ~ rng Ob oo 2 Ob z /\ ~ rng Ob (oo + 536) 4 Ob z.
  Proof.
    intros z [(_ & _ & N) | (x & Hx & Sx)]; [ | exfalso ].
    { split; intros (_ & Hz); [ apply (N (0, 2) (or_introl eq_refl)) | apply (N (536, 540) (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) ];
        cbn [fst snd]; lia. }
    assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
    revert Hx. apply mem_i_false. reflexivity.
  Qed.
  Lemma X2_half : forall m m', Mem.valid_block m Ob -> Half m -> fr X2 m m' -> Half m'.
  Proof.
    intros m m' V (i & L) R. exists i. rewrite (fr_load _ _ _ _ _ _ R V); [ exact L | ].
    cbn [size_chunk]. intros j Hj I. apply (proj1 (X2_pool j I)). split; [ reflexivity | lia ].
  Qed.
  Lemma X2_kc : forall A m m' a, K A m a -> Half m -> fr X2 m m' -> K A m' a.
  Proof.
    intros A m m' a [[H8 Hh Hn Hs] N1 S1 G1 O1 VP Vd VO] HH R.
    assert (Kp : forall g b v, Genv.find_symbol G g = Some b -> mem_i g OF.allow_n = false ->
      Pos.eqb g object_list_processor._gObjectPool = false -> Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v).
    { intros g b v Sg E1 E2 L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. exact (X2_glob g b i Sg E1 E2). }
    assert (NP : forall z, ~ X2 P z).
    { intros z [(E & _) | (x & _ & Sx)]; [ exact (Gl _ _ Sob (eq_sym E)) | exact (Gl _ _ Sx eq_refl) ]. }
    destruct (X2_half m m' VO HH R) as (i & L16).
    constructor; try (apply (fr_valid _ _ _ _ R); assumption).
    - constructor; [ exact H8 | | | ].
      + intros z v L. rewrite (fr_load _ _ _ _ _ _ R Vd) in L; [ exact (Hh _ _ L) | ].
        intros j _. exact (X2_glob _ _ j Sdp eq_refl eq_refl).
      + intros o v Ao L. rewrite (fr_load _ _ _ _ _ _ R VP) in L; [ exact (Hn _ _ Ao L) | intros j _; apply NP ].
      + intros v L. rewrite ocu2 in L. pose proof (half_np _ _ _ _ _ L16 L) as Nv.
        destruct v; try exact I. exfalso. exact (Nv _ _ eq_refl).
    - exact (Kp _ _ _ Snp eq_refl eq_refl N1).
    - exact (Kp _ _ _ Ssp eq_refl eq_refl S1).
    - exact (Kp _ _ _ Ssa eq_refl eq_refl G1).
    - exact (Kp _ _ _ Sco eq_refl eq_refl O1).
  Qed.

  (* what the load needs, beside Kc *)
  Definition Need (m : mem) : Prop :=
    globs_valid m /\ Half m /\ OW.mesh_ok G OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) m
    /\ exists B, Genv.find_symbol G OW.BOXM = Some B /\ Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B Ptrofs.zero).
  Lemma X2_need : forall m m', Mem.valid_block m Ob -> Need m -> fr X2 m m' -> Need m' /\ OW.tsa G m' = OW.tsa G m.
  Proof.
    intros m m' VO (GV & HH & (B & SB & MO) & (B' & SB' & LC)) R.
    split; [ split; [ | split; [ exact (X2_half m m' VO HH R) | split ] ] | ].
    - intros g b Sg. exact (fr_valid _ _ _ _ R (GV g b Sg)).
    - exists B. split; [ exact SB | ]. intros j x Hj. rewrite (fr_load _ _ _ _ _ _ R (GV _ _ SB)); [ exact (MO j x Hj) | ].
      intros i _. exact (X2_glob _ _ i SB eq_refl eq_refl).
    - exists B'. split; [ exact SB' | ]. rewrite (fr_load _ _ _ _ _ _ R VO); [ exact LC | ].
      cbn [size_chunk]. intros i Hi I. apply (proj2 (X2_pool i I)). split; [ reflexivity | lia ].
    - unfold OW.tsa. destruct (Genv.find_symbol G SL._gTimeStopState) as [b|] eqn:Sg; [ | reflexivity ].
      rewrite (fr_load _ _ _ _ _ _ R (GV _ _ Sg)); [ reflexivity | ].
      intros i _. exact (X2_glob _ _ i Sg eq_refl eq_refl).
  Qed.

  Lemma si_gv : forall A m a, K A m a -> globs_valid m ->
    SI Ob bco oc m /\ GV al2 G (Mem.nextblock m) Ob bco m.
  Proof.
    intros A m a H V. split; [ exact (k_co _ _ _ _ _ _ _ _ _ _ _ _ _ H) | ].
    split; [ exact (V _ _ Sob) | ]. intros b [-> | (_ & Q & _)]; [ exact (V _ _ Sco) | exact Q ].
  Qed.
  Lemma hoc2 : Ptrofs.unsigned oc + OF.OSZ <= Ptrofs.max_unsigned.
  Proof. rewrite ocu2. change OF.OSZ with 608. change Ptrofs.max_unsigned with 4294967295. lia. Qed.

  Lemma pre2_fr : forall A m a t m' vr, K A m a -> globs_valid m ->
    eval_funcall function_entry2 G m (Internal pre2) [] t m' vr -> fr X2 m m'.
  Proof.
    intros A m a t m' vr H V Hev. destruct (si_gv A m a H V) as (H1 & H2). apply (sfr_X2 m m' V).
    refine (s_fun_frame al2 XB2 G (Mem.nextblock m) Ob bco oc OF.OSZ Sob Sco hoc2 (OF.s_tab_of T2) (OF.sLeafS lp)
              (OF.s_leaf_ok lp H12 Hsq Ob bco oc al2 XB2 (Mem.nextblock m))
              (OF.s_tab_good lp H12 al2 XB2 T2 T2_ok)
              [] (Internal pre2) m [] t m' vr _ Hev (Forall2_nil _) H1 H2).
    left. exists pre2, (prog_comp_env BO.prog). split; [ reflexivity | split; [ | exact pre2_ok ] ].
    intros id co Hc. refine (linkorder_comp_env_extends lp _ id co _ Hc).
    exact (ObjKit.oLO lp H12 9 BO.prog eq_refl).
  Qed.
  Lemma scale_fr : forall A m a b fd v t m' vr, K A m a -> globs_valid m ->
    Genv.find_symbol G BO._cur_obj_scale = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    (forall b o, v <> Vptr b o) ->
    eval_funcall function_entry2 G m fd [v] t m' vr -> fr X2 m m'.
  Proof.
    intros A m a b fd v t m' vr H V Hs Hff Nv Hev. destruct (si_gv A m a H V) as (H1 & H2). apply (sfr_X2 m m' V).
    destruct T2_scale as (k & Hin & Hk).
    refine (OF.obj_body_frame_x lp H12 Hsq Ob bco oc Sob Sco hoc2 al2 XB2 (Mem.nextblock m) T2 T2_ok
              _ _ _ b fd m [v] t m' vr Hin Hs Hff Hev _ H1 H2).
    constructor; [ | constructor ]. destruct Hk as [-> | ->]; [ exact I | ]. intros b0 o0 E. exfalso. exact (Nv _ _ E).
  Qed.

  (* ---- act_2 ---- *)
  Notation bound m a a' := (a <= a' <= a + (if OW.tsa G m then 0 else OW.D_BOX)).
  Lemma dbox_pos : 0 <= OW.D_BOX. Proof. vm_compute. discriminate. Qed.
  Lemma bound0 : forall m a, bound m a a.
  Proof. intros m a. pose proof dbox_pos. destruct (OW.tsa G m); lia. Qed.
  Lemma sq_calls : forall va m v m', calls G SL._sqrtf va m v m' -> m' = m.
  Proof. intros va m v m' (b & fd & t & Hs & Hff & Hev). exact (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t m' v Hs Hff Hev). Qed.
  Lemma cenv_sl : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
  Proof.
    intros id co Hc. refine (linkorder_comp_env_extends lp _ id co _ Hc). exact (ObjKit.oLO lp H12 31 SL.prog eq_refl).
  Qed.
  Ltac idx := first [ solve [ apply (is_fn_lp 31); vm_compute; reflexivity ] | solve [ apply (is_fn_lp 21); vm_compute; reflexivity ]
    | solve [ apply (is_fn_lp 13); vm_compute; reflexivity ] | solve [ apply (is_fn_lp 14); vm_compute; reflexivity ] ].
  Lemma fns_lp : fns G.
  Proof. constructor; idx. Qed.
  Lemma fns2_lp : fns2 G.
  Proof. constructor; idx. Qed.

  (* what the box's own code and one load may write *)
  Definition X3 : reg := fun b z => X2 b z \/ Fall P bna bsa bdp Ob oo b z.
  Lemma x2_3 : forall m m', fr X2 m m' -> fr X3 m m'.
  Proof. intros m m' R. eapply fr_impl; [ | exact R ]. intros b z _ I. left. exact I. Qed.

  Lemma act2_ctr : forall A m t m' vr a, K A m a -> Need m ->
    eval_funcall function_entry2 G m (Internal BO.f_exclamation_box_act_2) [] t m' vr ->
    fr X3 m m' /\ exists a', bound m a a' /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
  Proof.
    intros A m t m' vr a H N Hev. destruct act2_shape as (s1 & s2 & s3 & E1 & E2).
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rewrite E1 in Hx; apply cut_exec in Hx; rename Hx into HX end.
    match type of H with K _ ?MM _ => rename MM into m end.
    assert (PR : forall tr le1 m1 o v, exec_stmt function_entry2 G empty_env (create_undef_temps (fn_temps pre2)) m (fn_body pre2) tr le1 m1 o ->
      outcome_result_value o tvoid v m1 -> fr X2 m m1).
    { intros tr le1 m1 o v Hx Ho. apply (pre2_fr A m a tr m1 v H (proj1 N)).
      eapply eval_funcall_internal with (e := empty_env); [ | exact Hx | exact Ho | reflexivity ].
      constructor; [ exact (list_norepet_nil _) | exact (list_norepet_nil _) | intros ? ? [] | exact (alloc_variables_nil _ _ _) | reflexivity ]. }
    destruct HX as [(t1 & le1 & m1 & t2 & Hx1 & Hx2) | Hx].
    - rewrite <- E2 in Hx1. pose proof (PR _ _ _ _ Vundef Hx1 eq_refl) as R.
      destruct (X2_need m m1 (k_vO _ _ _ _ _ _ _ _ _ _ _ _ _ H) N R) as (N1 & T1).
      pose proof (X2_kc A m m1 a H (proj1 (proj2 N)) R) as K1. rewrite <- T1.
      unfold LOADC in Hx2. inv Hx2.
      match goal with Hy : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hy end.
      match goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy end;
        [ match goal with Hz : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in Hz; discriminate Hz end | ].
      match goal with Hy : classify_fun _ = _ |- _ => cbn in Hy; injection Hy as <- <- <- end.
      match goal with Hy : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hy end.
      match goal with Hy : deref_loc _ _ _ _ _ _ |- _ =>
        inv Hy; try (match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; discriminate Hz end) end.
      match goal with Hs : Genv.find_symbol _ _ = Some ?l, Hff : Genv.find_funct _ (Vptr ?l _) = Some ?fd, Hc : eval_funcall _ _ m1 ?fd _ _ _ _ |- _ =>
        assert (Efd : fd = Internal SL.f_load_object_collision_model)
          by (refine (is_fn_lp 31 _ _ _ _ _ Hs Hff); vm_compute; reflexivity); rewrite Efd in Hc; rename Hc into HC end.
      destruct N1 as (V1 & _ & M1 & (B & SB & L1)).
      destruct (box_ctr G cenv_sl P no so bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl fns_lp fns2_lp sq_calls Ob oo Sob Hoo
                  B SB A m1 _ _ _ a V1 M1 K1 L1 HC) as (Rl & Q). split; [ | exact Q ].
      eapply fr_trans; [ exact (x2_3 _ _ R) | eapply fr_impl; [ | exact Rl ] ]. intros b z _ I. right. exact I.
    - rewrite <- E2 in Hx. pose proof (PR _ _ _ _ _ Hx ltac:(eassumption)) as R.
      split; [ exact (x2_3 _ _ R) | ]. exists a. split; [ apply bound0 | ]. exact (k_sa _ _ _ _ _ _ _ _ _ _ _ _ _ (X2_kc A m _ a H (proj1 (proj2 N)) R)).
  Qed.

  (* ---- the native ---- *)
  Variables (la fl bpg gol : block) (k : Z).
  Hypothesis Sla : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
  Hypothesis Sfl : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
  Hypothesis Sbp : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Sgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
  Hypothesis Ek : oo = k * OW.OSZ.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.

  (* THE LINKS: LinkWalk's invariant (LinkBox.linv_of: from obj_w and lvl_w) *)
  Definition Links (m : mem) : Prop := LinkWalk.LInv lp Ob bco la fl gol k nb0 m.

  Lemma X2_links : forall m m', globs_valid m -> fr X2 m m' -> Links m -> Links m'.
  Proof.
    intros m m' GV R H.
    refine (proj1 (LinkWalk.d_inv lp Ob bco la fl bpg gol Sob Sco Sla Sfl Sbp Sgl k Hk nb0 Hnb0 m m' H _)).
    refine (Mem.unchanged_on_implies _ _ _ _ (proj2 R) _). intros b z D V. split; [ exact V | ].
    intros [(-> & O & N) | (x & Hx & Sx)].
    - destruct D as [(D & _) | (_ & (j & r & Hj & Hr & Hz))]; [ exact (LinkWalk.pool_PB lp Ob bco Sob Sco nb0 D) | ].
      rewrite <- XB2_XL in Hr. apply (N r Hr). rewrite Ek in *.
      assert (Rr : 0 <= fst r /\ snd r <= 608).
      { cbn [XB2 In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr. }
      change OF.OSZ with 608 in O. change OW.OSZ with 608 in *. assert (j = k) by lia. subst j. exact Hz.
    - assert (Ix : In x LinkWalk.al4s) by (unfold LinkWalk.al4s; apply in_or_app; left; exact Hx).
      destruct D as [([-> | (_ & _ & D)] & _) | (-> & _)].
      + assert (E : x = SL._gCurrentObject) by (eapply Genv.genv_vars_inj; eassumption). subst x.
        revert Hx. apply mem_i_false. reflexivity.
      + apply D. exists x. split; [ exact Ix | exact Sx ].
      + assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
        revert Hx. apply mem_i_false. reflexivity.
  Qed.

  (* THE NATIVE'S FRAME: every block under nb0 but skipl's globals and what a
     load writes, and the running slot's RSL cells past the type *)
  Definition GKb (b : block) (z : Z) : Prop :=
    (LinkWalk.GK lp nb0 b z /\ b <> P /\ b <> bdp /\ b <> bna /\ b <> bsa) \/ (LinkWalk.RSC Ob k b z /\ oo + 2 <= z).
  Definition NR (m m' : mem) : Prop := Mem.unchanged_on GKb m m'.
  Lemma nr_trans : forall m1 m2 m3, NR m1 m2 -> NR m2 m3 -> NR m1 m3.
  Proof. intros m1 m2 m3 A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.
  Lemma nr_rel : forall m m', LinkWalk.LRel lp Ob k nb0 m m' -> NR m m'.
  Proof. intros m m' R. refine (Mem.unchanged_on_implies _ _ _ _ R _). intros b z [(H & _) | (H & _)] _; [ left | right ]; exact H. Qed.
  Lemma oo_rng : 0 <= oo /\ oo + 608 <= 4294967296.
  Proof. rewrite Ek. change OW.OSZ with 608. change OW.NSLOT with 240 in Hk. lia. Qed.
  Lemma X3_nr : forall m m', fr X3 m m' -> NR m m'.
  Proof.
    intros m m' R. refine (Mem.unchanged_on_implies _ _ _ _ (proj2 R) _). intros b z D V. split; [ exact V | ].
    pose proof (Nob G P bnp bna bdp Snp Sna Sdp Gl Ob Sob) as (O0 & _ & O2 & O3). pose proof (Nob2 G bsp bsa bco Ssp Ssa Sco Ob Sob) as (O4 & _ & _).
    destruct D as [(Kx & N1 & N2 & N3 & N4) | ((-> & r & Hr & Hz) & Hz2)].
    - pose proof (LinkWalk.gk_ne lp nb0 b z Kx) as Nx. assert (NO : b <> Ob) by (intros ->; exact (Nx object_list_processor._gObjectPool eq_refl eq_refl Sob)).
      intros [[(E & _) | (x & Hx & Sx)] | [E | [E | [E | [E | (E & _)]]]]]; try contradiction.
      refine (Nx x _ _ Sx); [ apply (LinkWalk.skip_l x [] LinkWalk.al4 _ eq_refl); unfold LinkWalk.al4; apply in_or_app; left; exact Hx | ].
      apply Pos.eqb_neq. intros ->. apply mem_i_in in Hx. discriminate Hx.
    - rewrite <- Ek in Hz. intros [[(_ & _ & N) | (x & Hx & Sx)] | [E | [E | [E | [E | (_ & E)]]]]]; try contradiction.
      + apply (N r); [ | exact Hz ]. cbn [LinkWalk.RSL In] in Hr. cbn [XB2 In]. tauto.
      + assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
        revert Hx. apply mem_i_false. reflexivity.
      + cbn [LinkWalk.RSL In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd] in Hz; lia | ]). destruct Hr.
  Qed.
  Lemma X3_links : forall m m', fr X3 m m' -> Links m -> Links m'.
  Proof.
    intros m m' R H.
    refine (LinkWalk.dvm_inv lp Ob bco la fl bpg gol Sob Sco Sla Sfl Sbp Sgl k Hk nb0 Hnb0 m m' H _).
    refine (Mem.unchanged_on_implies _ _ _ _ (proj2 R) _). intros b z (D & NV) V. split; [ exact V | ].
    intros [[(-> & O & N) | (x & Hx & Sx)] | F].
    - destruct D as [(D & _) | (_ & (j & r & Hj & Hr & Hz))]; [ exact (LinkWalk.pool_PB lp Ob bco Sob Sco nb0 D) | ].
      rewrite <- XB2_XL in Hr. apply (N r Hr). rewrite Ek in *.
      assert (Rr : 0 <= fst r /\ snd r <= 608).
      { cbn [XB2 In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd]; lia | ]). destruct Hr. }
      change OF.OSZ with 608 in O. change OW.OSZ with 608 in *. assert (j = k) by lia. subst j. exact Hz.
    - assert (Ix : In x LinkWalk.al4s) by (unfold LinkWalk.al4s; apply in_or_app; left; exact Hx).
      destruct D as [([-> | (_ & _ & D)] & _) | (-> & _)].
      + assert (E : x = SL._gCurrentObject) by (eapply Genv.genv_vars_inj; eassumption). subst x.
        revert Hx. apply mem_i_false. reflexivity.
      + apply D. exists x. split; [ exact Ix | exact Sx ].
      + assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
        revert Hx. apply mem_i_false. reflexivity.
    - destruct F as [-> | [-> | [-> | [-> | (-> & F)]]]].
      + apply NV. right. left. intros g Sg. exact (Gl g P Sg eq_refl).
      + apply NV. left. eexists. split; [ | exact Sdp ]. reflexivity.
      + apply NV. left. eexists. split; [ | exact Sna ]. reflexivity.
      + apply NV. left. eexists. split; [ | exact Ssa ]. reflexivity.
      + destruct D as [(D & _) | (_ & (j & r & Hj & Hr & Hz))]; [ exact (LinkWalk.pool_PB lp Ob bco Sob Sco nb0 D) | ].
        assert (NV' : ~ (oo <= z < oo + 2)) by (intros Q; apply NV; right; right; split; [ reflexivity | right; left; rewrite <- Ek; exact Q ]).
        rewrite Ek in *. change OW.OSZ with 608 in *.
        cbn [LinkWalk.XL In] in Hr. repeat (destruct Hr as [<- | Hr]; [ cbn [fst snd] in Hz; lia | ]). destruct Hr.
  Qed.

  (* actions 0, 3 and 5 spawn nothing: the own-slot frame *)
  Definition three : list ident := [BO._exclamation_box_act_0; BO._exclamation_box_act_3; BO._exclamation_box_act_5].
  Lemma T3_three : forall f, In f three -> In (f, 9%nat, []) T3.
  Proof.
    assert (C : forallb (fun f => existsb (fun en => let '(g, i, ks) := en in Pos.eqb g f && Nat.eqb i 9 && match ks with [] => true | _ => false end) T3) three = true)
      by (vm_compute; reflexivity).
    intros f Hf. pose proof (proj1 (forallb_forall _ _) C f Hf) as E. cbv beta in E.
    apply existsb_exists in E as ([[g i] ks] & Hin & E). apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
    apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. destruct ks; [ | discriminate E3 ]. subst g i. exact Hin.
  Qed.
  Lemma three_fr : forall f A m a b fd t m' vr, In f three -> K A m a -> globs_valid m ->
    Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m' vr -> fr X2 m m'.
  Proof.
    intros f A m a b fd t m' vr Hf H V Hs Hff Hev. destruct (si_gv A m a H V) as (H1 & H2). apply (sfr_X2 m m' V).
    exact (OF.obj_body_frame_x lp H12 Hsq Ob bco oc Sob Sco hoc2 al2 XB2 (Mem.nextblock m) T3 T3_ok
              _ _ _ b fd m [] t m' vr (T3_three f Hf) Hs Hff Hev (Forall2_nil _) H1 H2).
  Qed.

  (* the two spawning actions leave the counter alone (LinkBox) *)
  Variable tb : block.
  Hypothesis Stb : Genv.find_symbol G BO._sExclamationBoxContents = Some tb.
  Definition two : list ident := [BO._exclamation_box_act_1; BO._exclamation_box_act_4].
  Lemma spawn_quiet : forall f m b fd t m' vr, In f two -> Links m ->
    Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m' vr -> (Links m' /\ NR m m') /\ Mem.load Mint32 m' bsa 0 = Mem.load Mint32 m bsa 0.
  Proof.
    intros f m b fd t m' vr Hin H Hs Hff Hev.
    assert (R : Links m' /\ LinkWalk.LRel lp Ob k nb0 m m').
    { destruct Hin as [<- | [<- | []]].
      - refine ((LinkBox.ter_nat_ok lp H12 Hsq Ob bco la fl bpg gol Sob Sco Sla Sfl Sbp Sgl k Hk nb0 Hnb0 _ _ b fd Hs Hff m t m' vr Hev H)).
        do 3 right. left. reflexivity.
      - assert (Efd : fd = Internal BO.f_exclamation_box_act_4)
          by (refine (is_fn_lp 9 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
        rewrite Efd in Hev.
        destruct (LinkBox.act4_ok lp H12 Hsq Ob bco la fl bpg gol Sob Sco Sla Sfl Sbp Sgl k Hk nb0 Hnb0 tb Stb m [] t m' vr Hev (Forall2_nil _) H) as (Q1 & Q2 & _). exact (conj Q1 Q2). }
    destruct R as (R0 & R). split; [ exact (conj R0 (nr_rel m m' R)) | ].
    exact (LinkWalk.r_ld lp Ob k nb0 Hnb0 Mint32 m m' _ bsa 0 (LinkWalk.i_nb _ _ _ _ _ _ _ _ _ H) R Ssa eq_refl).
  Qed.
  Definition five : list ident := three ++ two.

  Lemma act_ctr : forall f, In f (BO._exclamation_box_act_2 :: five) -> forall A m t m' vr a b fd, K A m a -> Need m -> Links m -> TABS G m ->
    Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m' vr ->
    (Links m' /\ NR m m') /\ exists a', bound m a a' /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
  Proof.
    intros f Hf A m t m' vr a b fd H N R T Hs Hff Hev. destruct Hf as [<- | Hf].
    - assert (Efd : fd = Internal BO.f_exclamation_box_act_2)
        by (refine (is_fn_lp 9 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
      rewrite Efd in Hev. destruct (act2_ctr A m t m' vr a H N Hev) as (Rx & Q).
      exact (conj (conj (X3_links m m' Rx R) (X3_nr m m' Rx)) Q).
    - apply in_app_iff in Hf as [Hf | Hf].
      + pose proof (three_fr f A m a b fd t m' vr Hf H (proj1 N) Hs Hff Hev) as Rx.
        split; [ exact (conj (X3_links m m' (x2_3 _ _ Rx) R) (X3_nr m m' (x2_3 _ _ Rx))) | ]. exists a. split; [ apply bound0 | ].
        exact (k_sa _ _ _ _ _ _ _ _ _ _ _ _ _ (X2_kc A m m' a H (proj1 (proj2 N)) Rx)).
      + destruct (spawn_quiet f m b fd t m' vr Hf R Hs Hff Hev) as (Q & ->). split; [ exact Q | ]. exists a. split; [ apply bound0 | ]. exact (k_sa _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  Qed.

  (* TABS: what a load of the action table gives *)
  Lemma act_cell : forall m bt z v, TABS G m -> Genv.find_symbol G BO._sExclamationBoxActions = Some bt ->
    Mem.load Mint32 m bt z = Some v ->
    exists f b, In f (BO._exclamation_box_act_2 :: five) /\ Genv.find_symbol G f = Some b /\ v = Vptr b Ptrofs.zero.
  Proof.
    intros m bt z v T Sb L.
    destruct (Tabs.tini_in BO._sExclamationBoxActions (gvar_init BO.v_sExclamationBoxActions) (or_intror (or_introl eq_refl))) as (Ht & Et).
    destruct (Tabs.tabs_load4 G m _ bt Mint32 z v T Ht Sb ltac:(rewrite Et; reflexivity) eq_refl L) as (n & d & _ & Hn & C).
    rewrite Et in Hn. apply nth_error_In in Hn. cbn [gvar_init BO.v_sExclamationBoxActions In] in Hn.
    repeat (destruct Hn as [<- | Hn];
      [ cbn [Tabs.cell_val] in C; destruct C as (w & L1 & W); rewrite L in L1; injection L1 as <-;
        destruct W as (b & Sb1 & ->); eexists; exists b; split; [ | split; [ exact Sb1 | reflexivity ] ]; cbn [In five three two app]; tauto | ]).
    destruct Hn.
  Qed.

  Ltac noenv := match goal with Hz : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in Hz; discriminate Hz end.
  Ltac bytac := match goal with Hy : deref_loc _ _ _ _ _ _ |- _ =>
    inv Hy; try (match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; discriminate Hz end) end.
  Ltac notmp := match goal with Hy : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hy end.

  Lemma call_act_ctr : forall A m bt t m' vr a, K A m a -> Need m -> Links m -> TABS G m ->
    Genv.find_symbol G BO._sExclamationBoxActions = Some bt ->
    eval_funcall function_entry2 G m (Internal object_helpers.f_cur_obj_call_action_function) [Vptr bt Ptrofs.zero] t m' vr ->
    (Links m' /\ NR m m') /\ exists a', bound m a a' /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
  Proof.
    intros A m bt t m' vr a H N R T Sb Hev.
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match type of H with K _ ?MM _ => rename MM into m end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body object_helpers.f_cur_obj_call_action_function] in Hx; rename Hx into HX end.
    inv HX;
      [ | exfalso; repeat match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx end;
          repeat match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hx end; congruence ].
    match goal with Hx : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => rename Hx into HC end.
    repeat match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx; [ | congruence ] end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Sset _ (Evar _ _)) _ _ _ _ |- _ => inv Hx end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Sset object_helpers._t'2 _) _ _ _ _ |- _ => inv Hx end.
    match goal with Hx : exec_stmt _ _ _ _ _ (Sset object_helpers._actionFunction _) _ _ _ _ |- _ => inv Hx end.
    match goal with Hx : eval_expr _ _ _ _ (Ederef (Ebinop Oadd (Etempvar object_helpers._actionFunctions _) _ _) _) ?v |- _ => rename Hx into HA; rename v into vf end.
    match type of H with K _ ?MM _ => rename MM into m end.
    assert (Lf : exists z, Mem.load Mint32 m bt z = Some vf).
    { inv HA. match goal with Hx : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hx end.
      match goal with Hx : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
        inv Hx; [ | match goal with Hy : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hy end ] end.
      repeat match goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [ | notmp ] end.
      match goal with Hx : _ ! object_helpers._actionFunctions = Some ?v |- _ =>
        assert (Ev : v = Vptr bt Ptrofs.zero) by (cbn in Hx; injection Hx as <-; reflexivity); subst v end.
      match goal with Hx : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
        cbn [sem_binary_operation] in Hx; destruct (pi_add _ _ _ _ _ _ _ _ Hx eq_refl) as (o1 & Eo); injection Eo as <- <- end.
      bytac. match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; injection Hz as <- end.
      match goal with Hz : Mem.loadv _ _ _ = Some _ |- _ => eexists; exact Hz end. }
    destruct Lf as (z & Lf). destruct (act_cell m bt z vf T Sb Lf) as (f & b & Hf & Sf & ->).
    inv HC. match goal with Hy : classify_fun _ = _ |- _ => cbn in Hy; injection Hy as <- <- <- end.
    match goal with Hy : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Hy end.
    match goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hx; [ | notmp ] end.
    match goal with Hx : (PTree.set object_helpers._actionFunction _ _) ! _ = Some _ |- _ => rewrite PTree.gss in Hx; injection Hx as <- end.
    match goal with Hff : Genv.find_funct _ _ = Some ?fd, Hc : eval_funcall _ _ _ ?fd _ _ _ _ |- _ =>
      exact (act_ctr f Hf A m _ _ _ a b fd H N R T Sf Hff Hc) end.
  Qed.

  Theorem box_loop_ctr : forall A m t m' vr a, K A m a -> Need m -> Links m ->
    eval_funcall function_entry2 G m (Internal BO.f_bhv_exclamation_box_loop) [] t m' vr ->
    (Links m' /\ NR m m') /\ exists a', bound m a a' /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
  Proof.
    intros A m t m' vr a H N R Hev.
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match type of H with K _ ?MM _ => rename MM into m end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => cbn [fn_body BO.f_bhv_exclamation_box_loop] in Hx; rename Hx into HX end.
    assert (HL : SpawnNv.LV [] (Mem.nextblock m) empty_env).
    { split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; rewrite PTree.gempty in E; discriminate E | discriminate ] ]. }
    inv HX; [ | exfalso; match goal with Hx : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hx end; congruence ].
    match goal with H1 : exec_stmt _ _ _ _ m (Scall _ _ _) _ _ ?mm _, H2 : exec_stmt _ _ _ _ ?mm (Scall _ _ _) _ _ _ _ |- _ =>
      rename mm into m1; rename H1 into C1; rename H2 into C2 end.
    destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL eq_refl C1) as (b1 & fd1 & va1 & vr1 & S1 & F1 & E1 & Q1 & ->).
    destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL eq_refl C2) as (b2 & fd2 & va2 & vr2 & S2 & F2 & E2 & Q2 & _).
    assert (V : Mem.valid_block m bsa) by exact (proj1 N _ _ Ssa).
    inv E1. match goal with Hx : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hx end.
    match goal with Hx : eval_expr _ _ _ _ (Econst_single _ _) _ |- _ =>
      inv Hx; [ | match goal with Hy : eval_lvalue _ _ _ _ (Econst_single _ _) _ _ _ |- _ => inv Hy end ] end.
    match goal with Hx : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hx; injection Hx as <- end.
    assert (R1 : fr X2 m m1).
    { refine (scale_fr A m a b1 fd1 _ _ m1 vr1 H (proj1 N) S1 F1 _ Q1). intros; discriminate. }
    destruct (X2_need m m1 (k_vO _ _ _ _ _ _ _ _ _ _ _ _ _ H) N R1) as (N1 & T1).
    pose proof (X2_kc A m m1 a H (proj1 (proj2 N)) R1) as K1.
    pose proof (X2_links m m1 (proj1 N) R1 R) as RR1.
    pose proof (LinkWalk.i_tb _ _ _ _ _ _ _ _ _ RR1) as TT1.
    inv E2. match goal with Hx : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hx end.
    match goal with Hx : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hx end.
    match goal with Hy : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hy; [ noenv | ] end.
    bytac. match goal with Hx : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hx; injection Hx as <- end.
    assert (Efd : fd2 = Internal object_helpers.f_cur_obj_call_action_function)
      by (refine (is_fn_lp 21 _ _ _ _ _ S2 F2); vm_compute; reflexivity).
    rewrite Efd in Q2. rewrite <- T1.
    match goal with Hs : Genv.find_symbol _ BO._sExclamationBoxActions = Some ?bt |- _ =>
      destruct (call_act_ctr A m1 bt _ _ _ a K1 N1 RR1 TT1 Hs Q2) as ((L2 & R2) & Q);
      exact (conj (conj L2 (nr_trans _ _ _ (X3_nr _ _ (x2_3 _ _ R1)) R2)) Q) end.
  Qed.
End BOX.
