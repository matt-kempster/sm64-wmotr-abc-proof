(* ======================================================================= *)
(* MpiText (GOAL 2, 2026-12-25): interact_text's handler row, PROVED from  *)
(* the generated bodies.                                                   *)
(*                                                                         *)
(* Signs and NPCs start a dialog only when mario_can_talk answers yes,     *)
(* which it does only in an idle action or ACT_WALKING (gate0, mct_val):   *)
(* both grounded, so the change to ACT_READING_SIGN / ACT_READING_NPC_     *)
(* DIALOG is a catalog move (MpiCap.talk_move).  Otherwise the handler     *)
(* keeps every value cell; push_mario_out_of_object moves only pos[0] and  *)
(* pos[2] (MpiPush.push_stp).                                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Reals Lra Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors Linking.
From SM64.Generated Require mario level_update object_list_processor interaction math_util.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue RealFrameLinked LinkedTwelve.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows MpiVal MpiBreak MpiWall MpiCap MpiPush.
From SM64.Proofs.WMotRRequiresA Require RegRange AnimKeep InteractFoot InteractPole MpiKeep CollWalk ObjLoop FloorList FloorExec GeoCalls FpuFloor.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Lemma dm_mct : (prog_defmap INT.prog) ! INT._mario_can_talk = Some (Gfun (Internal INT.f_mario_can_talk)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ofm : (prog_defmap INT.prog) ! INT._object_facing_mario = Some (Gfun (Internal INT.f_object_facing_mario)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_push : (prog_defmap INT.prog) ! INT._push_mario_out_of_object = Some (Gfun (Internal INT.f_push_mario_out_of_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_crs1 : (prog_defmap INT.prog) ! INT._check_read_sign = Some (Gfun (Internal INT.f_check_read_sign)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cnt : (prog_defmap INT.prog) ! INT._check_npc_talk = Some (Gfun (Internal INT.f_check_npc_talk)).
Proof. vm_compute. reflexivity. Qed.

Definition vgt : list ident := [INT._mario_can_talk; INT._object_facing_mario; INT._mario_obj_angle_to_object].
Definition cx (MO : list ident) : IF.HC := IF.mkHC MO [] [] [] [] [] [INT._set_mario_action] [] vgt.
(* check_read_sign's temps that hold m->marioObj *)
Definition MOs : list ident := [INT._t'11; INT._t'9; INT._t'7].

Notation pushT := (Tfunction [tptr IF.tMSx; IF.tObjx; tfloat] tvoid cc_default).

Section MT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation xs := (exec_stmt function_entry2 ge empty_env).
  Notation slotv k := (Vptr pb (Ptrofs.repr (k * 608))).

  (* ==================================================================== *)
  (* mario_can_talk answers 0 outside the talk actions                     *)
  (* ==================================================================== *)
  Lemma mct_val : forall m a z t m' vr, Mem.load Mint32 m bm 12 = Some (Vint a) -> talk a = false ->
    eval_funcall function_entry2 ge m (Internal INT.f_mario_can_talk) [Vptr bm Ptrofs.zero; z] t m' vr ->
    vr = Vint Int.zero.
  Proof.
    intros m a z t m' vr La T H.
    unfold talk in T. apply orb_false_iff in T as (T1 & T2). apply negb_false_iff in T1.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [INT.f_mario_can_talk fn_params] in (fn_params INT.f_mario_can_talk) in
    change (fn_params INT.f_mario_can_talk) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_s; reflexivity); generalize dependent L end.
    intros le0 Hx Lm. cbv [INT.f_mario_can_talk fn_body] in Hx.
    assert (P1 : forall t1 le1 m1 out1, xs le0 m (match fn_body INT.f_mario_can_talk with Ssequence p _ => p | _ => Sskip end)
              t1 le1 m1 out1 -> m1 = m /\ out1 = Out_normal /\ le1 ! INT._m = Some (Vptr bm Ptrofs.zero)).
    { intros t1 le1 m1 out1 X. cbv [INT.f_mario_can_talk fn_body] in X.
      apply (seq_n lp) in X as (t3 & le3 & m3 & t4 & A & X); [| reflexivity].
      apply set_inv in A as (w & Ew & -> & -> & _).
      pose proof (IF.ev_mf lp bm _ _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) Lm Ew) as Lw.
      rewrite La in Lw. injection Lw as <-. clear Ew.
      apply if_inv in X as (vv & b & Ev & Bv & X).
      apply ev_binop in Ev as (v1 & v2 & E1 & E2 & E3). apply ev_const in E2. subst v2.
      match type of E1 with eval_expr _ _ ?L _ _ _ => assert (L6 : L ! INT._t'6 = Some (Vint a)) by apply PTree.gss end.
      mask E1 (Int.repr 4194304) L6. cbn in E3. injection E3 as <-.
      change (Int.repr 0) with Int.zero in Bv. rewrite T1 in Bv. cbn in Bv. injection Bv as <-.
      apply skip_inv in X as (-> & -> & ->). split; [reflexivity |]. split; [reflexivity |]. le_s. exact Lm. }
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & A & Hx) | (A & N)].
    2: { exfalso. exact (N (proj1 (proj2 (P1 _ _ _ _ A)))). }
    destruct (P1 _ _ _ _ A) as (-> & _ & Lm1). clear P1 A.
    assert (P2 : forall t1 le2 m1 out1, xs le1 m (match fn_body INT.f_mario_can_talk with Ssequence _ (Ssequence p _) => p | _ => Sskip end)
              t1 le2 m1 out1 -> out1 = Out_normal).
    { intros t3 le2 m1 out1 X. cbv [INT.f_mario_can_talk fn_body] in X.
      apply (seq_n lp) in X as (t5 & le3 & m3 & t4 & A & X); [| reflexivity].
      apply set_inv in A as (w & Ew & -> & -> & _).
      pose proof (IF.ev_mf lp bm _ _ INT._m INT._action tuint Mint32 12 w (IF.fo_act lp H12) eq_refl ltac:(lia) Lm1 Ew) as Lw.
      rewrite La in Lw. injection Lw as <-. clear Ew.
      apply if_inv in X as (vv & b & Ev & Bv & X).
      match type of Ev with eval_expr _ _ ?L _ _ _ => assert (L3 : L ! INT._t'3 = Some (Vint a)) by apply PTree.gss end.
      rewrite (ev_eqc _ _ _ _ _ _ _ L3 Ev), T2 in Bv. cbn in Bv. injection Bv as <-.
      exact (proj2 (proj2 (skip_inv _ _ _ _ _ _ _ _ X))). }
    apply seq_inv in Hx as [(t3 & le2 & m2 & t4 & A & Hx) | (A & N)]; [| exfalso; exact (N (P2 _ _ _ _ A))].
    apply ret_inv in Hx as (_ & v & Ev & ->). apply ev_const in Ev. subst v.
    destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. reflexivity.
  Qed.

  (* t := (input & ..) ? mario_can_talk(m, z) : 0 *)
  Lemma gate0 : forall tq cr cnd tv z tr le m t le' m' out a, tq <> INT._m ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> Mem.load Mint32 m bm 12 = Some (Vint a) -> talk a = false ->
    xs le m (Ssequence (Sset tq cr)
      (Sifthenelse cnd
        (Ssequence (Scall (Some tv) (Evar INT._mario_can_talk (Tfunction [tptr IF.tMSx; tuint] tuint cc_default))
                      [Etempvar INT._m (tptr IF.tMSx); Econst_int z tint])
                   (Sset tr (Ecast (Etempvar tv tuint) tbool)))
        (Sset tr (Econst_int (Int.repr 0) tint)))) t le' m' out -> le' ! tr = Some (Vint Int.zero).
  Proof.
    intros tq cr cnd tv z tr le m t le' m' out a Nq Lm La T H.
    apply (seq_n lp) in H as (t1 & le1 & m1 & t2 & A & H); [| reflexivity].
    apply set_inv in A as (w & _ & -> & -> & _). apply if_inv in H as (vv & b & _ & _ & H). destruct b.
    - apply (seq_n lp) in H as (t3 & le3 & m3 & t4 & A & H); [| reflexivity].
      apply call_inv in A as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
      rewrite (IF.fun_int lp H12 _ _ dm_mct _ _ Hsf Hff) in Hcall.
      destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & _ & _).
      injection E as <- _. apply ev_temp in E1. rewrite PTree.gso, Lm in E1 by congruence. injection E1 as <-.
      cbn in C1. injection C1 as <-.
      rewrite (mct_val _ _ _ _ _ _ La T Hcall) in H.
      apply set_inv in H as (v & Ev & -> & _). rewrite PTree.gss. apply ev_castb in Ev as (v1 & Ev & Cv).
      apply ev_temp in Ev. cbn [set_opttemp] in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
      cbn in Cv. injection Cv as <-. reflexivity.
    - apply set_inv in H as (v & Ev & -> & _). apply ev_const in Ev. subst v. apply PTree.gss.
  Qed.

  (* ==================================================================== *)
  (* what push_mario_out_of_object's footprint gives                       *)
  (* ==================================================================== *)
  Lemma nst : forall id b, In id [level_update._gMarioStates; object_list_processor._gObjectPool] ->
    Genv.find_symbol ge id = Some b -> ~ FloorList.is_static ge b.
  Proof.
    intros id b Hi Hs S. destruct (stc_nk _ _ S) as (id' & Hs' & N). apply N. rewrite (IF.sym_inj lp _ _ _ Hs' Hs).
    unfold IF.mpi_kept_a, IF.mpi_kept. cbn [app In] in Hi |- *. tauto.
  Qed.

  Lemma pstp_inv : forall km m m1 m2, GN lp m -> IF.Inv lp bm pb km m AUD 0 m1 -> GC.Stp ge bm PWS m1 m2 ->
    IF.Inv lp bm pb km m AUD 0 m2.
  Proof.
    intros km m m1 m2 G (U1 & A & P1) S. pose proof S as (U & P).
    assert (Vbm : Mem.valid_block m bm) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) G).
    assert (Vb1 : Mem.valid_block m1 bm) by exact (Mem.valid_block_unchanged_on _ _ _ _ U1 Vbm).
    split; [| split].
    - refine (Mem.unchanged_on_trans _ _ _ _ U1 _). eapply Mem.unchanged_on_implies; [exact U |]. intros b z N _. split.
      + intros Hs. apply N. right. right. left. destruct (stc_nk _ _ Hs) as (id & Hs' & Nk). exists id.
        split; [exact Hs' |]. unfold IF.mpi_kept_a in Nk. split; intros X; apply Nk; apply in_or_app; [left | right]; exact X.
      + intros -> d s Hd Hr. apply N. left. split; [reflexivity |]. unfold PWS in Hd. cbn [In] in Hd.
        destruct Hd as [E | [E | []]]; injection E as <- <-; unfold IF.bm_prot; lia.
    - destruct A as (A & O).
      pose proof (fun d => GC.stp_bm ge bm (nst _ _ (or_introl eq_refl) Hbm) PWS _ _ Mint32 d S Vb1) as T. split.
      + intros a L. apply A. rewrite <- L. symmetry. exact (T 12 eq_refl).
      + intros z Hz. rewrite (T z) by (destruct Hz as [-> | ->]; reflexivity). exact (O z Hz).
    - intros b o k p Hp. pose proof (P1 _ _ _ _ Hp) as Hp1. exact (proj1 (P b o k p (Mem.perm_valid_block _ _ _ _ _ Hp1)) Hp1).
  Qed.

  Lemma pstp_kv : forall PX m1 m2, GC.Stp ge bm PWS m1 m2 -> MpiVal.KV bm pb PX m1 m2.
  Proof.
    intros PX m1 m2 (U & _). eapply Mem.unchanged_on_implies; [exact U |]. intros b z [(-> & (p & Hp & Hr)) | (-> & _)] _.
    - split; [exact (nst _ _ (or_introl eq_refl) Hbm) |]. intros _ d s Hd Hr2. unfold PWS in Hd. unfold VRL in Hp.
      cbn [In] in Hd, Hp. destruct Hd as [E | [E | []]]; injection E as <- <-;
        destruct Hp as [<- | [<- | [<- | [<- | [<- | []]]]]]; cbn [fst snd] in Hr; lia.
    - split; [exact (nst _ _ (or_intror (or_introl eq_refl)) Hpb) |].
      intros E. exfalso. exact (IF.bm_pb lp bm pb Hbm Hpb (eq_sym E)).
  Qed.

  (* ==================================================================== *)
  (* one handler call                                                      *)
  (* ==================================================================== *)
  Section CALL.
    Variables km k : Z.
    Variable m : mem.
    Variable c : cells.
    Hypothesis FW : fworld lp bm m.
    Hypothesis HIn : mpi_in bm m.
    Hypothesis HF : FR bm m.
    Hypothesis HA : AT bm pb km m.
    Hypothesis Hk : IF.coll_at pb km m k.
    Hypothesis Hc : read_cells bm m c.
    Hypothesis Hb : budget_ok c.
    (* the object is an INTERACT_TEXT one *)
    Hypothesis HTK : MarioFoot.talked bm m.

    Notation PX := (fun o : Z => km * 608 <= o < km * 608 + 608).
    Notation VS0 := (VS bm (c_action c) (c_state c) (c_timer c) (c_posy c) (c_vely c)).
    Notation OUTc := (fun m1 => OUT lp bm True m m1 c).

    Let Hkm : 0 <= km < 240 := proj1 HA.
    Let Hmo : Mem.load Mint32 m bm 136 = Some (slotv km) := proj1 (proj2 HA).
    Let Hcl := proj2 (proj2 HA).
    Let Hgn : GN lp m := w_gn lp bm m FW.

    Definition HQ (MO : list ident) (le : temp_env) (m1 : mem) : Prop :=
      IF.PT bm pb km m 0 (cx MO) k le /\ IF.Inv lp bm pb km m AUD 0 m1 /\ CK lp bm m le m1.
    Definition J1 MO le m1 : Prop := HQ MO le m1 /\ MpiVal.KV bm pb PX m m1.
    Definition JV MO le m1 : Prop := HQ MO le m1 /\ VS0 m1.

    Lemma v0 : VS0 m.
    Proof. destruct Hc as (C1 & C2 & C3 & C4 & C5 & _). repeat split; assumption. Qed.
    Lemma knp : forall x z, MpiVal.KV bm pb PX x z -> MpiVal.KV bm pb (fun _ => False) x z.
    Proof. intros x z K. apply (Mem.unchanged_on_implies _ _ _ _ K). intros b0 o0 [X | (_ & [])] _. left. exact X. Qed.
    Lemma j1v : forall MO le m1, J1 MO le m1 -> JV MO le m1.
    Proof. intros MO le m1 (A & B). split; [exact A | exact (vs_kv bm pb _ _ _ _ _ _ _ (knp _ _ B) v0)]. Qed.
    Lemma hq_gn : forall MO le m1, HQ MO le m1 -> GN lp m1.
    Proof. intros MO le m1 (_ & I1 & _). exact (Ple_trans _ _ _ Hgn (Mem.unchanged_on_nextblock _ _ _ (proj1 I1))). Qed.

    Lemma kgs : forall BX (m0 : mem), GN lp m0 -> forall KX, incl KX AUD -> forall g, In g vgt -> IF.KG lp bm pb km m0 KX BX g.
    Proof.
      intros BX m0 G0 KX IX.
      assert (Ka : IF.KG lp bm pb km m0 KX BX math_util._atan2s)
        by (apply (IF.kg_a2s lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX]).
      assert (Ko : IF.KG lp bm pb km m0 KX BX INT._mario_obj_angle_to_object)
        by (apply (IF.kg_moa lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX]).
      assert (Kc : IF.KG lp bm pb km m0 KX BX INT._mario_can_talk).
      { intros b fd Hs Hf X m1 va t1 m2 vr1 HQ1 H.
        rewrite (IF.fun_int lp H12 _ _ dm_mct _ _ Hs Hf) in H.
        refine (IF.gw_body lp bm pb km m0 KX BX _ _ _ [] INT.f_mario_can_talk eq_refl ltac:(vm_compute; reflexivity) _ X m1 va t1 m2 vr1 HQ1 H);
          first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX | intros g []]. }
      assert (Kf : IF.KG lp bm pb km m0 KX BX INT._object_facing_mario).
      { intros b fd Hs Hf X m1 va t1 m2 vr1 HQ1 H.
        rewrite (IF.fun_int lp H12 _ _ dm_ofm _ _ Hs Hf) in H.
        refine (IF.gw_body lp bm pb km m0 KX BX _ _ _ [INT._atan2s] INT.f_object_facing_mario eq_refl ltac:(vm_compute; reflexivity) _ X m1 va t1 m2 vr1 HQ1 H);
          first [exact Hbm | exact Hpb | exact Hkm | exact G0 | exact IX | intros g [<- | []]; exact Ka]. }
      intros g [<- | [<- | [<- | []]]]; assumption.
    Qed.
    Lemma vgs : forall g, In g vgt -> VG lp bm pb PX g.
    Proof.
      intros g Hg. apply (vg_of_kg lp bm pb Hbm Hpb PX km g Hkm (fun o H => H)). intros m0 G0.
      exact (kgs 1 m0 G0 [] (incl_nil_l _) g Hg).
    Qed.

    (* the two sides of a step *)
    Lemma st1 : forall MO le m1 s t1 le1 m2 out, HQ MO le m1 -> IF.hw_chk (cx MO) s = true -> xs le m1 s t1 le1 m2 out -> HQ MO le1 m2.
    Proof.
      intros MO le m1 s t1 le1 m2 out (P & I1 & K) Hs Hx.
      pose proof (w_held lp bm m FW) as Hhe. pose proof (w_ridden lp bm m FW) as Hri. pose proof (w_act lp bm m FW) as Hac.
      destruct (IF.hw_walk lp H12 bm pb km m AUD 0 Hbm Hpb Hkm Hgn Hmo Hcl (incl_refl _) eq_refl Hhe Hri Hac
                  (cx MO) k (Mem.load Mint32 m1 bm 164)
                  ltac:(intros g []) ltac:(intros g [<- | []]; apply (IF.sma_ks lp H12); first [exact Hbm | exact Hpb | exact Hkm | exact Hgn | exact Hmo | exact Hcl | exact (incl_refl _) | reflexivity | exact Hhe | exact Hri | exact Hac])
                  ltac:(intros g []) (kgs 0 m Hgn AUD (incl_refl _))
                  _ _ _ _ _ _ _ _ Hx eq_refl Hs P (conj I1 eq_refl)) as ((I2 & _) & P2).
      split; [exact P2 | split; [exact I2 | exact (ck_step lp bm _ _ _ _ _ _ _ _ K Hx)]].
    Qed.
    Lemma st2 : forall MO le m1 s t1 le1 m2 out, HQ MO le m1 -> vk_chk vgt [] s = true -> xs le m1 s t1 le1 m2 out ->
      MpiVal.KV bm pb PX m1 m2.
    Proof.
      intros MO le m1 s t1 le1 m2 out Q Hs Hx.
      exact (proj1 (vk_walk lp H12 bm pb Hbm Hpb PX vgt [] vgs ltac:(intros g []) _ _ _ _ _ _ _ Hx Hs (proj1 (proj1 Q)) (hq_gn _ _ _ Q))).
    Qed.
    Lemma sj1 : forall MO le m1 s t1 le1 m2 out, J1 MO le m1 -> IF.hw_chk (cx MO) s = true -> vk_chk vgt [] s = true ->
      xs le m1 s t1 le1 m2 out -> J1 MO le1 m2.
    Proof.
      intros MO le m1 s t1 le1 m2 out (A & B) H1 H2 Hx. split; [exact (st1 _ _ _ _ _ _ _ _ A H1 Hx) |].
      exact (kv_trans _ _ _ _ _ _ B (st2 _ _ _ _ _ _ _ _ A H2 Hx)).
    Qed.
    Lemma sjv : forall MO le m1 s t1 le1 m2 out, JV MO le m1 -> IF.hw_chk (cx MO) s = true -> vk_chk vgt [] s = true ->
      xs le m1 s t1 le1 m2 out -> JV MO le1 m2.
    Proof.
      intros MO le m1 s t1 le1 m2 out (A & B) H1 H2 Hx. split; [exact (st1 _ _ _ _ _ _ _ _ A H1 Hx) |].
      exact (vs_kv bm pb _ _ _ _ _ _ _ (knp _ _ (st2 _ _ _ _ _ _ _ _ A H2 Hx)) B).
    Qed.

    (* a store through a temp that holds m->marioObj *)
    Lemma raw_vs : forall MO le m1 x fu ety idx rhs ch t le1 m2 out,
      (forall co, (genv_cenv ge) ! INT.__764 = Some co -> union_field_offset ge fu (co_members co) = OK (0, Full)) ->
      In ety [tint; tuint; tfloat] -> access_mode ety = By_value ch -> 0 <= idx < 80 -> In x MO ->
      JV MO le m1 ->
      xs le m1 (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x IF.tObjx) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) fu (tarray ety 80)) (Econst_int (Int.repr idx) tint) (tptr ety)) ety)
         rhs) t le1 m2 out -> VS0 m2.
    Proof.
      intros MO le m1 x fu ety idx rhs ch t le1 m2 out Hu Hty Ha Hi Hx ((P & _) & V) H.
      assert (Lx : le ! x = Some (slotv km)).
      { pose proof H as H0. apply assign_inv in H0 as (b & o & bf & v2 & v & Hl & _).
        destruct (CollWalk.lv_rawk lp H12 _ _ x _ _ _ _ _ _ Hu Hl) as (b0 & o0 & Lx & _).
        destruct (proj1 (proj2 (proj2 P)) x _ Hx Lx) as [E | E]; [discriminate E |]. rewrite Lx, E. reflexivity. }
      destruct (IP.st_raw lp H12 pb _ _ _ _ ety idx _ ch km _ _ _ _ Hu Hty Ha Hi Hkm Lx H) as (_ & _ & v2 & v & _ & _ & S).
      refine (vs_kv bm pb _ _ _ _ _ _ _ _ V).
      exact (kv_store_out bm pb (fun _ => False) _ _ _ _ _ _ S (or_introl (not_eq_sym (IF.bm_pb lp bm pb Hbm Hpb))) (or_intror (fun _ F => F))).
    Qed.

    (* m->usedObj := .. *)
    Lemma uo_vs : forall MO le m1 rhs t le1 m2 out, JV MO le m1 ->
      xs le m1 (Sassign (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) INT._usedObj IF.tObjx) rhs) t le1 m2 out -> VS0 m2.
    Proof.
      intros MO le m1 rhs t le1 m2 out ((P & _) & (V1 & V2 & V3 & V4 & V5)) H.
      destruct (IP.st_mf lp bm _ _ _ IF.tObjx _ 128 Mint32 _ _ _ _ (IP.fo_uo lp H12) eq_refl ltac:(lia) (proj1 P) H)
        as (_ & _ & v2 & v & _ & _ & S).
      repeat split; (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [assumption | right; cbn [size_chunk]; lia]).
    Qed.

    (* push_mario_out_of_object(m, o, pad) *)
    Lemma push_step : forall MO le m1 pad t le1 m2 out, JV MO le m1 ->
      xs le m1 (Scall None (Evar INT._push_mario_out_of_object pushT)
                  [Etempvar INT._m (tptr IF.tMSx); Etempvar INT._o IF.tObjx; pad]) t le1 m2 out ->
      HQ MO le1 m2 /\ MpiVal.KV bm pb PX m1 m2.
    Proof.
      intros MO le m1 pad t le1 m2 out ((P & I1 & K) & V) H.
      pose proof (ck_step lp bm _ _ _ _ _ _ _ _ K H) as K2. pose proof (ck_clk lp bm _ _ _ K) as HK.
      assert (FF : ffw ge bm m1).
      { pose proof FW as (_ & _ & _ & _ & X & _).
        exact (MK.mk_ffw lp bm pb Hbm Hpb km 0 m m1 Hkm Hmo FW I1 HK X). }
      destruct FF as (_ & (d & F) & _).
      assert (Hsr : forall b, FloorList.is_static ge b -> RegRange.rblk (AnimKeep.ff_rlB bm d) b).
      { intros b (id & Hin & Hs). apply (AnimKeep.ff_rlB_sym ge bm m1 d id b F); [| exact Hs].
        unfold FloorList.ff_statics in Hin. unfold FfWorld.ffw_reg_ids. cbn [In] in Hin |- *.
        destruct Hin as [<- | [<- | [<- | []]]]; auto. }
      assert (Vbm : Mem.valid_block m1 bm)
        by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) (hq_gn MO le m1 (conj P (conj I1 K)))).
      apply call_inv in H as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      destruct (CollWalk.evf ge m1 _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
      rewrite (IF.fun_int lp H12 _ _ dm_push _ _ Hsf Hff) in Hcall.
      destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
        as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & _ & _ & _ & _).
      injection E as <- _ _. apply ev_temp in E1. rewrite (proj1 P) in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
      pose proof (push_stp lp H12 bm Hsq m1 _ _ Hsr (AnimKeep.ff_rlB_bm bm d) (nst _ _ (or_introl eq_refl) Hbm)
                    (AnimKeep.WffB_of _ _ _ _ _ (FfWorld.ff_W _ _ _ _ F)) Vbm _ (proj1 (proj2 (proj2 (proj2 V)))) _ _ _ _ _ Hcall) as S.
      split; [| exact (pstp_kv _ _ _ S)].
      split; [exact P |]. split; [exact (pstp_inv km m m1 m2 Hgn I1 S) | exact K2].
    Qed.

    (* the two finishes *)
    Lemma fin1 : forall MO le m1, J1 MO le m1 -> OUTc m1.
    Proof.
      intros MO le m1 ((P & I1 & K) & B).
      exact (fin_kv lp bm pb Hbm Hpb PX km m m1 c HA FW HIn HF Hc I1 (ck_clk lp bm _ _ _ K) (fun o H => H) B).
    Qed.
    Lemma fint : forall MO w o le m1 t le1 m2 out, In w [4872; 4874; 4925] -> talk (c_action c) = true -> JV MO le m1 ->
      xs le m1 (Scall o (Evar INT._set_mario_action (Tfunction [tptr IF.tMSx; tuint; tuint] tuint cc_default))
           [Etempvar INT._m (tptr IF.tMSx); Econst_int (Int.repr w) tint; Econst_int (Int.repr 0) tint]) t le1 m2 out ->
      IF.hw_chk (cx MO) (Scall o (Evar INT._set_mario_action (Tfunction [tptr IF.tMSx; tuint; tuint] tuint cc_default))
           [Etempvar INT._m (tptr IF.tMSx); Econst_int (Int.repr w) tint; Econst_int (Int.repr 0) tint]) = true -> OUTc m2.
    Proof.
      intros MO w o le m1 t le1 m2 out Hw T (Q & V) H C.
      destruct (st1 _ _ _ _ _ _ _ _ Q C H) as (_ & I2 & K2).
      destruct (sma256_vs lp H12 bm _ _ _ _ _ _ _ _ _ _ _ _ _ Hw (proj1 (proj1 Q)) V H) as (W1 & W2 & W3 & W4 & W5).
      refine (fin_other lp bm pb Hbm Hpb km m m2 c (Int.repr w) Int.zero Int.zero (c_vely c)
                HA FW HIn HF Hc I2 (ck_clk lp bm _ _ _ K2) W1 W2 W3 W4 W5 (cut_used w Hw) _ (fun _ => or_intror (conj Logic.I HTK))).
      apply talk_move; [exact Hb | exact (w_act lp bm m FW _ (proj1 Hc)) | exact T | exact Hw].
    Qed.

    Ltac stp MO S J H J' :=
      lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
        let C1 := fresh in let C2 := fresh in
        assert (C1 : IF.hw_chk (cx MO) s = true) by (vm_compute; reflexivity);
        assert (C2 : vk_chk vgt [] s = true) by (vm_compute; reflexivity);
        pose proof (S MO _ _ _ _ _ _ _ J C1 C2 H) as J'; clear C1 C2 end.
    Ltac stpq MO J H J' :=
      lazymatch type of H with exec_stmt _ _ _ _ _ ?s _ _ _ _ =>
        let C1 := fresh in
        assert (C1 : IF.hw_chk (cx MO) s = true) by (vm_compute; reflexivity);
        pose proof (st1 MO _ _ _ _ _ _ _ (proj1 J) C1 H) as J'; clear C1 end.
    (* the first statement of a sequence, always ending normally *)
    Ltac cut1 Hx A :=
      apply (seq_n lp) in Hx as (?tt & ?lq & ?mq & ?tt & A & Hx); [| vm_compute; reflexivity].
    Ltac walk1 MO S J Hx :=
      let A := fresh "A" in let J' := fresh "J" in
      cut1 Hx A; stp MO S J A J'; clear J A; rename J' into J.

    (* the entry of f(m, o) *)
    Lemma entry : forall MO f le, bind_parameter_temps (fn_params f) [Vptr bm Ptrofs.zero; slotv k] (create_undef_temps (fn_temps f)) = Some le ->
      le ! INT._m = Some (Vptr bm Ptrofs.zero) -> le ! INT._o = Some (slotv k) ->
      (forall y w, In y MO -> le ! y = Some w -> w = Vundef) -> J1 MO le m.
    Proof.
      intros MO f le Hbp Lm Lo Hu. split; [| apply kv_refl].
      split; [| split; [apply IF.Inv_refl |]].
      - apply IF.pt_gen; [exact Hkm | exact Lm | intros v Hv; right; split; [exact (IF.own0 _ _ _ 0 k eq_refl Hk) |]; rewrite Lo in Hv; injection Hv as <-; reflexivity |].
        intros y w Hy. unfold cx in Hy. cbn [IF.h_mo IF.h_nt IF.h_at IF.h_zt IF.h_kt app] in Hy. rewrite app_nil_r in Hy.
        exact (Hu y w Hy).
      - refine (ck_init lp bm pb Hpb m f _ le Hbp _). intros v [<- | [<- | []]]; auto.
    Qed.

    (* ---- check_read_sign ---- *)
    Lemma rs_ok : forall t m' vr,
      eval_funcall function_entry2 ge m (Internal INT.f_check_read_sign) [Vptr bm Ptrofs.zero; slotv k] t m' vr -> OUTc m'.
    Proof.
      intros t m' vr H. destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hbp & Hx & _).
      assert (J0 : J1 MOs le m).
      { apply (entry MOs _ le Hbp);
          (let p := eval cbv [INT.f_check_read_sign fn_params] in (fn_params INT.f_check_read_sign) in
           change (fn_params INT.f_check_read_sign) with p in Hbp);
          cbn [bind_parameter_temps] in Hbp; injection Hbp as <-; [le_s; reflexivity | le_s; reflexivity |].
        intros y w [<- | [<- | [<- | []]]] Hw; cbn in Hw; injection Hw as <-; reflexivity. }
      clear Hbp H. cbv [INT.f_check_read_sign fn_body] in Hx.
      assert (IFS : forall t9 le9 m9 out9, xs le m (match fn_body INT.f_check_read_sign with Ssequence p _ => p | _ => Sskip end)
                t9 le9 m9 out9 -> OUTc m9).
      { clear Hx. intros t9 le9 m9 out9 Hx. cbv [INT.f_check_read_sign fn_body] in Hx.
        cut1 Hx A.
        assert (TT : talk (c_action c) = false -> lq ! INT._t'5 = Some (Vint Int.zero)).
        { intros T. cut1 A Ag.
          assert (Nq : INT._t'20 <> INT._m) by (apply Pos.eqb_neq; vm_compute; reflexivity).
          pose proof (gate0 INT._t'20 _ _ INT._t'4 _ INT._t'3 le m _ _ _ _ (c_action c) Nq (proj1 (proj1 (proj1 J0))) (proj1 Hc) T Ag) as L3.
          apply if_inv in A as (vv & b & Ev & Bv & A). apply ev_temp in Ev. rewrite L3 in Ev. injection Ev as <-.
          cbn in Bv. injection Bv as <-.
          apply set_inv in A as (v & Ev & -> & _). apply ev_const in Ev. subst v. apply PTree.gss. }
        stp MOs sj1 J0 A JJ. clear J0 A.
        apply if_inv in Hx as (vv & b & Ev & Bv & Hx). apply ev_temp in Ev. destruct b.
        2: { apply skip_inv in Hx as (-> & _). exact (fin1 _ _ _ JJ). }
        assert (T : talk (c_action c) = true).
        { destruct (talk (c_action c)); [reflexivity |]. rewrite (TT eq_refl) in Ev. injection Ev as <-. cbn in Bv. discriminate Bv. }
        clear Ev Bv TT.
        walk1 MOs sj1 JJ Hx. walk1 MOs sj1 JJ Hx.
        apply if_inv in Hx as (vv2 & b & _ & _ & Hx). destruct b.
        2: { apply skip_inv in Hx as (-> & _). exact (fin1 _ _ _ JJ). }
        walk1 MOs sj1 JJ Hx. walk1 MOs sj1 JJ Hx.
        apply j1v in JJ.
        (* three stores to Mario's object *)
        cut1 Hx A. walk1 MOs sjv JJ A. stpq MOs JJ A Q.
        pose proof (raw_vs MOs _ _ INT._t'11 _ tint 32 _ Mint32 _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) ltac:(cbn; tauto) JJ A) as V.
        clear JJ A. pose proof (conj Q V : JV MOs _ _) as JJ. clear Q V.
        cut1 Hx A. walk1 MOs sjv JJ A. walk1 MOs sjv JJ A. stpq MOs JJ A Q.
        pose proof (raw_vs MOs _ _ INT._t'9 _ tfloat 33 _ Mfloat32 _ _ _ _ (IF.ufo_f lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) ltac:(cbn; tauto) JJ A) as V.
        clear JJ A. pose proof (conj Q V : JV MOs _ _) as JJ. clear Q V.
        cut1 Hx A. walk1 MOs sjv JJ A. walk1 MOs sjv JJ A. stpq MOs JJ A Q.
        pose proof (raw_vs MOs _ _ INT._t'7 _ tfloat 34 _ Mfloat32 _ _ _ _ (IF.ufo_f lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) ltac:(cbn; tauto) JJ A) as V.
        clear JJ A. pose proof (conj Q V : JV MOs _ _) as JJ. clear Q V.
        (* interactObj, usedObj, the action *)
        walk1 MOs sjv JJ Hx.
        cut1 Hx A. stpq MOs JJ A Q. pose proof (uo_vs MOs _ _ _ _ _ _ _ JJ A) as V.
        clear JJ A. pose proof (conj Q V : JV MOs _ _) as JJ. clear Q V.
        cut1 Hx A. apply ret_inv in Hx as (-> & _).
        exact (fint MOs 4872 _ _ _ _ _ _ _ ltac:(cbn; tauto) T JJ A ltac:(vm_compute; reflexivity)). }
      apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & A & Hr) | (A & _)]; [| exact (IFS _ _ _ _ A)].
      apply ret_inv in Hr as (-> & _). exact (IFS _ _ _ _ A).
    Qed.

    (* ---- check_npc_talk ---- *)
    Lemma npc_ok : forall t m' vr,
      eval_funcall function_entry2 ge m (Internal INT.f_check_npc_talk) [Vptr bm Ptrofs.zero; slotv k] t m' vr -> OUTc m'.
    Proof.
      intros t m' vr H. destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hbp & Hx & _).
      assert (X0 : J1 [] le m /\ le ! INT._o = Some (slotv k)).
      { assert (Lo : le ! INT._o = Some (slotv k)).
        { let p := eval cbv [INT.f_check_npc_talk fn_params] in (fn_params INT.f_check_npc_talk) in
          change (fn_params INT.f_check_npc_talk) with p in Hbp.
          cbn [bind_parameter_temps] in Hbp; injection Hbp as <-. le_s; reflexivity. }
        split; [| exact Lo]. apply (entry [] _ le Hbp); [| exact Lo | intros y w []].
        let p := eval cbv [INT.f_check_npc_talk fn_params] in (fn_params INT.f_check_npc_talk) in
          change (fn_params INT.f_check_npc_talk) with p in Hbp.
        cbn [bind_parameter_temps] in Hbp; injection Hbp as <-. le_s; reflexivity. }
      destruct X0 as (J0 & Lo). clear Hbp H. cbv [INT.f_check_npc_talk fn_body] in Hx.
      assert (IFS : forall t9 le9 m9 out9, xs le m (match fn_body INT.f_check_npc_talk with Ssequence p _ => p | _ => Sskip end)
                t9 le9 m9 out9 -> (out9 = Out_normal /\ J1 [] le9 m9) \/ (out9 <> Out_normal /\ OUTc m9)).
      { clear Hx. intros t9 le9 m9 out9 Hx. cbv [INT.f_check_npc_talk fn_body] in Hx.
        cut1 Hx A.
        assert (TT : talk (c_action c) = false -> lq ! INT._t'4 = Some (Vint Int.zero))
          by (assert (Nq : INT._t'7 <> INT._m) by (apply Pos.eqb_neq; vm_compute; reflexivity);
              intros T; exact (gate0 INT._t'7 _ _ INT._t'5 _ INT._t'4 le m _ _ _ _ (c_action c) Nq (proj1 (proj1 (proj1 J0))) (proj1 Hc) T A)).
        assert (Lo1 : lq ! INT._o = Some (slotv k))
          by (rewrite (nts_keep _ _ _ _ _ _ _ _ _ INT._o A ltac:(vm_compute; reflexivity)); exact Lo).
        stp (@nil ident) sj1 J0 A JJ. clear J0 A Lo.
        apply if_inv in Hx as (vv & b & Ev & Bv & Hx). apply ev_temp in Ev. destruct b.
        2: { apply skip_inv in Hx as (-> & -> & ->). left. exact (conj eq_refl JJ). }
        assert (T : talk (c_action c) = true).
        { destruct (talk (c_action c)); [reflexivity |]. rewrite (TT eq_refl) in Ev. injection Ev as <-. cbn in Bv. discriminate Bv. }
        clear Ev Bv TT.
        cut1 Hx A. pose proof (nts_keep _ _ _ _ _ _ _ _ _ INT._o A ltac:(vm_compute; reflexivity)) as Lo2. rewrite Lo1 in Lo2.
        stp (@nil ident) sj1 JJ A J'. clear JJ A Lo1. rename J' into JJ.
        cut1 Hx A. pose proof (nts_keep _ _ _ _ _ _ _ _ _ INT._o A ltac:(vm_compute; reflexivity)) as Lo3. rewrite Lo2 in Lo3.
        stp (@nil ident) sj1 JJ A J'. clear JJ A Lo2. rename J' into JJ.
        apply if_inv in Hx as (vv2 & b & _ & _ & Hx). destruct b.
        2: { apply skip_inv in Hx as (-> & -> & ->). left. exact (conj eq_refl JJ). }
        right.
        (* o->oInteractStatus *)
        cut1 Hx A.
        assert (J' : J1 [] lq2 mq2).
        { stpq (@nil ident) JJ A Q. split; [exact Q |].
          pose proof (IP.coll_ne pb km m Hcl k Hk) as Nk. pose proof (proj1 Hk) as Hkr.
          destruct (IP.st_raw lp H12 pb _ _ _ _ tint 43 _ Mint32 k _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkr Lo3 A)
            as (_ & _ & v2 & v & _ & _ & S).
          refine (kv_trans _ _ _ _ _ _ (proj2 JJ) _).
          apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). change IF.SLOT with 608. change IF.NSL with 240 in Hkr.
          cbn [size_chunk]. intros i Hi [(E & _) | (_ & X)];
            [exact (IF.bm_pb lp bm pb Hbm Hpb (eq_sym E)) | cbn beta in X; lia]. }
        clear JJ A Lo3. rename J' into JJ.
        walk1 (@nil ident) sj1 JJ Hx. apply j1v in JJ.
        cut1 Hx A. stpq (@nil ident) JJ A Q. pose proof (uo_vs [] _ _ _ _ _ _ _ JJ A) as V.
        clear JJ A. pose proof (conj Q V : JV [] _ _) as JJ. clear Q V.
        cut1 Hx A. destruct (push_step [] _ _ _ _ _ _ _ JJ A) as (Q & KP).
        pose proof (conj Q (vs_kv bm pb _ _ _ _ _ _ _ (knp _ _ KP) (proj2 JJ)) : JV [] _ _) as J'. clear JJ A Q KP.
        cut1 Hx A. apply ret_inv in Hx as (-> & v & _ & ->). split; [discriminate |].
        exact (fint [] 4874 _ _ _ _ _ _ _ ltac:(cbn; tauto) T J' A ltac:(vm_compute; reflexivity)). }
      apply seq_inv in Hx as [(t9 & le9 & m9 & t10 & A & Hx) | (A & N)].
      2: { destruct (IFS _ _ _ _ A) as [(E & _) | (_ & O)]; [exfalso; exact (N E) | exact O]. }
      destruct (IFS _ _ _ _ A) as [(_ & JJ) | (N & _)]; [| exfalso; exact (N eq_refl)].
      cut1 Hx B. apply ret_inv in Hx as (-> & _).
      destruct (push_step [] _ _ _ _ _ _ _ (j1v _ _ _ JJ) B) as (Q & KP).
      exact (fin1 [] _ _ (conj Q (kv_trans _ _ _ _ _ _ (proj2 JJ) KP))).
    Qed.

    (* ---- a call f(m, o) from the handler ---- *)
    Lemma call_mo : forall fid f x le t le1 m1 out, J1 [] le m ->
      (prog_defmap INT.prog) ! fid = Some (Gfun (Internal f)) ->
      (forall t0 m0 vr, eval_funcall function_entry2 ge m (Internal f) [Vptr bm Ptrofs.zero; slotv k] t0 m0 vr -> OUTc m0) ->
      xs le m (Scall x (Evar fid (Tfunction [tptr IF.tMSx; IF.tObjx] tuint cc_default))
                 [Etempvar INT._m (tptr IF.tMSx); Etempvar INT._o IF.tObjx]) t le1 m1 out -> OUTc m1.
    Proof.
      intros fid f x le t le1 m1 out ((P & _) & _) Hd HO H.
      apply call_inv in H as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      destruct (CollWalk.evf ge m _ _ _ vf Evf eq_refl) as (bf & Hsf & ->).
      rewrite (IF.fun_int lp H12 _ _ Hd _ _ Hsf Hff) in Hcall.
      destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ty1 & ty2 & w1 & w2 & u1 & u2 & E & -> & E1 & C1 & E2 & C2).
      injection E as <- <-. apply ev_temp in E1. rewrite (proj1 P) in E1. injection E1 as <-. cbn in C1. injection C1 as <-.
      apply ev_temp in E2. destruct (proj1 (proj2 P) _ E2) as [-> | (_ & ->)]; [discriminate C2 |].
      cbn in C2. injection C2 as <-. exact (HO _ _ _ Hcall).
    Qed.

    Lemma text_ok : forall ty t m' vr,
      eval_funcall function_entry2 ge m (Internal INT.f_interact_text) [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr -> OUTc m'.
    Proof.
      intros ty t m' vr H. destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hbp & Hx & _).
      assert (J0 : J1 [] le m).
      { pose proof (ck_init lp bm pb Hpb m _ _ _ Hbp (h_args bm pb ty k)) as K0.
        let p := eval cbv [INT.f_interact_text fn_params] in (fn_params INT.f_interact_text) in
          change (fn_params INT.f_interact_text) with p in Hbp.
        cbn [bind_parameter_temps] in Hbp. injection Hbp as <-.
        split; [| apply kv_refl]. split; [| split; [apply IF.Inv_refl | exact K0]].
        apply IF.pt_gen; [exact Hkm | le_s; reflexivity | | intros y w []].
        intros v Hv. right. split; [exact (IF.own0 _ _ _ 0 k eq_refl Hk) |]. revert Hv. le_s. intros Hv. injection Hv as <-. reflexivity. }
      clear Hbp H. cbv [INT.f_interact_text fn_body] in Hx.
      cut1 Hx A. pose proof A as A'. apply set_inv in A' as (w1 & _ & _ & -> & _).
      stp (@nil ident) sj1 J0 A JJ. clear J0 A.
      cut1 Hx B. apply ret_inv in Hx as (-> & _).
      cut1 B A. pose proof A as A'. apply set_inv in A' as (w2 & _ & _ & -> & _).
      stp (@nil ident) sj1 JJ A J'. clear JJ A. rename J' into JJ.
      apply if_inv in B as (vv & b & _ & _ & B). destruct b.
      - cut1 B A. apply set_inv in B as (_ & _ & _ & -> & _). exact (call_mo _ _ _ _ _ _ _ _ JJ dm_crs1 rs_ok A).
      - cut1 B A. pose proof A as A'. apply set_inv in A' as (w3 & _ & _ & -> & _).
        stp (@nil ident) sj1 JJ A J'. clear JJ A. rename J' into JJ.
        apply if_inv in B as (vv2 & b & _ & _ & B). destruct b.
        + cut1 B A. apply set_inv in B as (_ & _ & _ & -> & _). exact (call_mo _ _ _ _ _ _ _ _ JJ dm_cnt npc_ok A).
        + destruct (push_step [] _ _ _ _ _ _ _ (j1v _ _ _ JJ) B) as (Q & KP).
          exact (fin1 [] _ _ (conj Q (kv_trans _ _ _ _ _ _ (proj2 JJ) KP))).
    Qed.
  End CALL.

  Theorem text_row : hrow lp bm pb MWF True INT._interact_text INT.f_interact_text.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev.
    assert (HTK : MarioFoot.talked bm m).
    { pose proof HA as (Hkm & Hmo & Hcl). pose proof (IP.coll_ne pb km m Hcl k Hk) as Nk.
      assert (Ety : ty = Int.repr MarioFoot.INTERACT_TEXT).
      { rewrite <- (Int.repr_unsigned ty). f_equal. clear - Hh. unfold IF.live_h in Hh. cbn [In] in Hh.
        repeat (destruct Hh as [Hh | Hh]; [pose proof (f_equal fst Hh) as E1; pose proof (f_equal snd Hh) as E2; cbn [fst snd] in E1, E2;
           first [exact (eq_sym E1) | exfalso; clear - E2; vm_compute in E2; discriminate E2] |]).
        destruct Hh. }
      subst ty. pose proof Hk as (Hkr & n & i & Ln & Hi & Hi4 & Li). change IF.SLOT with 608 in *. change IF.NSL with 240 in Hkr.
      exists pb, (Ptrofs.repr (km * 608)), k. split; [exact Hmo |]. split; [exact Hkr |].
      split; [unfold MarioFoot.apart_mo; rewrite (us km Hkm); lia |]. split; [| exact Lt].
      exists n, i. rewrite (us km Hkm). unfold NUMCOLL_OFF, COLL_OFF. auto. }
    exact (text_ok km k m c FW HIn HF HA Hk Hc Hb HTK ty t m' vr Hev).
  Qed.
End MT.
