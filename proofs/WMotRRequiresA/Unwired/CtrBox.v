(* ===================================================================== *)
(* CtrBox (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): one call of the    *)
(* box's native moves gSurfacesAllocated by at most 12 (0 in a time stop).  *)
(*   act2_ctr   exclamation_box_act_2: the code before its one              *)
(*              load_object_collision_model writes only the running slot     *)
(*              (not bytes 0-3, not collisionData) and allow_n (pre2_fr);    *)
(*              then CtrLocm.box_ctr                                         *)
(*   box_loop_ctr  bhv_exclamation_box_loop: TABS makes the indirect call    *)
(*              one of the six real actions; five store nothing there        *)
(*              (CtrSound.ctr_all)                                           *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions surface_load object_helpers object_list_processor.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint RealFrameLinked AGates CensusV2 SpawnInit
  LinkedTwelve SpawnBodies.
From SM64.Proofs Require FpuFloor SaveDoSaveBody MtxfBody.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjFrame ObjTable SpawnNv ObjKit ObjWorld WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import NvTab ObjSelf.
From SM64.Proofs.WMotRRequiresA Require Tabs.
From SM64.Proofs.WMotRRequiresA Require Import TabDef.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfVerts Unwired.SurfObj Unwired.SurfLocm
  Unwired.CtrCell Unwired.CtrObj Unwired.CtrLocm Unwired.CtrFoot Unwired.CtrWalk Unwired.CtrSound.
Import ListNotations.
Local Open Scope Z_scope.
Module OF := ObjFrame.
Module BO := behavior_actions.

(* ---------------------------------------------------------------------- *)
(* 1. The own-slot table: what runs before the load.                        *)
(* ---------------------------------------------------------------------- *)
Definition XB2 : list (Z * Z) := [(0, 4); (536, 540)].
Definition al2 : option (list ident) := Some OF.allow_n.
Definition nm2 : list ident := [BO._obj_set_hitbox; BO._cur_obj_unhide; BO._cur_obj_become_tangible;
  BO._cur_obj_was_attacked_or_ground_pounded; BO._cur_obj_become_intangible; BO._cur_obj_scale; object_helpers._obj_scale_xyz; object_helpers._obj_scale].
Definition T2 : list OF.s_cand := OF.s_rounds al2 XB2 8 (filter (fun c => let '(f, _, _) := c in mem_i f nm2) OF.s_start).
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
  Definition X2 : reg := fun b z => (b = Ob /\ ~ rng Ob oo 4 b z /\ ~ rng Ob (oo + 536) 4 b z)
    \/ exists x, In x OF.allow_n /\ Genv.find_symbol G x = Some b.
  Lemma ocu2 : Ptrofs.unsigned oc = oo.
  Proof. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
  Lemma sfr_X2 : forall m m', globs_valid m -> SFR al2 XB2 G (Mem.nextblock m) Ob bco oc OF.OSZ m m' -> fr X2 m m'.
  Proof.
    intros m m' GV H. split; [ exact (Mem.unchanged_on_nextblock _ _ _ H) | ].
    eapply Mem.unchanged_on_implies; [ exact H | ]. intros b z (V & N) _.
    destruct (peq b Ob) as [-> | Nb].
    - left. split; [ reflexivity | ]. right. unfold obad. rewrite ocu2.
      destruct (zle oo z), (zlt z (oo + 4));
        [ exists (0, 4); split; [ left; reflexivity | cbn; lia ] | | | ].
      all: destruct (zle (oo + 536) z), (zlt z (oo + 540));
        [ exists (536, 540); split; [ right; left; reflexivity | cbn; lia ] | | | ].
      all: exfalso; apply N; left; split; [ reflexivity | unfold rng; split; intros (_ & Q); lia ].
    - right. right. split; [ exact Nb | split; [ exact V | ] ]. intros I. apply N. right. exact I.
  Qed.

  Lemma X2_glob : forall g b z, Genv.find_symbol G g = Some b -> mem_i g OF.allow_n = false ->
    Pos.eqb g object_list_processor._gObjectPool = false -> ~ X2 b z.
  Proof.
    intros g b z Sg N1 N2 [(E & _) | (x & Hx & Sx)].
    - subst b. exact (ne_sym G _ _ _ _ Sg Sob N2 eq_refl).
    - assert (E : x = g) by (eapply Genv.genv_vars_inj; eassumption). subst x. exact (mem_i_false _ _ N1 Hx).
  Qed.
  Lemma X2_kc : forall A m m' a, K A m a -> fr X2 m m' -> K A m' a.
  Proof.
    intros A m m' a H R.
    refine (kc_fr G P no so bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl Ob oo Sob Hoo A X2 m m' a H R _).
    intros b z _ I. 
    assert (Q : forall g b1, Genv.find_symbol G g = Some b1 -> mem_i g OF.allow_n = false ->
      Pos.eqb g object_list_processor._gObjectPool = false -> b <> b1).
    { intros g b1 Sg N1 N2 ->. exact (X2_glob g b1 z Sg N1 N2 I). }
    split; [ destruct I as [(-> & _) | (x & _ & Sx)]; [ exact (Gl _ _ Sob) | exact (Gl _ _ Sx) ] | ].
    split; [ exact (Q _ _ Sdp eq_refl eq_refl) | ]. split; [ exact (Q _ _ Snp eq_refl eq_refl) | ].
    split; [ exact (Q _ _ Ssp eq_refl eq_refl) | ]. split; [ exact (Q _ _ Ssa eq_refl eq_refl) | ].
    split; [ exact (Q _ _ Sco eq_refl eq_refl) | ].
    destruct I as [(_ & N & _) | (x & Hx & Sx)]; [ exact N | ]. intros (E & _). subst b.
    assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
    revert Hx. apply mem_i_false. reflexivity.
  Qed.

  (* what the load needs, beside Kc *)
  Definition Need (m : mem) : Prop :=
    globs_valid m /\ OW.mesh_ok G OW.BOXM (WMotRLevel.shorts WMotRLevel.box_init) m
    /\ exists B, Genv.find_symbol G OW.BOXM = Some B /\ Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B Ptrofs.zero).
  Lemma X2_need : forall m m', Mem.valid_block m Ob -> Need m -> fr X2 m m' -> Need m' /\ OW.tsa G m' = OW.tsa G m.
  Proof.
    intros m m' VO (GV & (B & SB & MO) & (B' & SB' & LC)) R.
    split; [ split; [ | split ] | ].
    - intros g b Sg. exact (fr_valid _ _ _ _ R (GV g b Sg)).
    - exists B. split; [ exact SB | ]. intros j x Hj. rewrite (fr_load _ _ _ _ _ _ R (GV _ _ SB)); [ exact (MO j x Hj) | ].
      intros i _. exact (X2_glob _ _ i SB eq_refl eq_refl).
    - exists B'. split; [ exact SB' | ]. rewrite (fr_load _ _ _ _ _ _ R VO); [ exact LC | ].
      cbn [size_chunk]. intros i Hi [(_ & _ & N) | (x & Hx & Sx)]; [ apply N; split; [ reflexivity | lia ] | ].
      assert (E : x = object_list_processor._gObjectPool) by (eapply Genv.genv_vars_inj; eassumption). subst x.
      revert Hx. apply mem_i_false. reflexivity.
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
End BOX.
