(* ======================================================================= *)
(* InteractPole (GOAL 2, C15, 2026-11-30): the VALUE walk of the real      *)
(* interact_pole (interaction.c), from the generated Clight.               *)
(*                                                                         *)
(* InteractFoot proves interact_pole's FOOTPRINT (pole_hcon: Inv kept).    *)
(* The interaction row of NaSplit.na_open needs more: what the handler     *)
(* stores.  THE LEMMA (pole_val), in InteractFoot's world at the call      *)
(* (Section IF's hypotheses), for the collided slot k it is handed:        *)
(*   - either it returns 0 and memory is UNCHANGED (Mario not airborne,    *)
(*     or the pole test fails: no store on that path);                     *)
(*   - or it returns 1 and                                                 *)
(*       m->action   = ACT_GRAB_POLE_SLOW or ACT_GRAB_POLE_FAST            *)
(*       m->usedObj  = o (slot k)                                          *)
(*       m->vel[1]   = +0                                                  *)
(*       marioObj->oMarioPolePos = pos[1] -f o->oPosY, both read at the    *)
(*                                 call (binary32 sub)                     *)
(*     and every byte outside Mario's state block and outside Mario's      *)
(*     object's rawData[32..34] is unchanged (so slot k, the pole, keeps   *)
(*     oPosY / hitboxHeight / hitboxDownOffset: k <> km by Hcl).           *)
(* Walked callees (generated bodies): mario_stop_riding_and_holding,       *)
(* mario_drop_held_object, mario_stop_riding_object and reset_mario_pitch  *)
(* leave memory UNCHANGED (id_walk: their stores sit under tests that are  *)
(* false here -- held / ridden NULL, an R_noA action -- InteractFoot's     *)
(* dead_true); set_mario_action(m, GRAB_POLE_*, 0) stores only bytes       *)
(* [4,8) and [12,32) of Mario's state and leaves m->action = its argument  *)
(* (sma_val: the group-0x140 switch arm is empty).                         *)
(* ======================================================================= *)

From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require interaction mario level_update object_list_processor.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require Import NoAActions.
From SM64.Proofs.WMotRRequiresA Require Import RenderAnim.
From SM64.Proofs.WMotRRequiresA Require CollWalk ObjLoop InteractFoot.
From SM64.Proofs Require AudioBodies.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module INT := interaction.
Module IF := InteractFoot.

(* ---------------------------------------------------------------------- *)
(* 0. Straight-line statements complete normally.                         *)
(* ---------------------------------------------------------------------- *)
Fixpoint sl (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => sl s1 && sl s2
  | _ => false
  end.

Lemma sl_normal : forall (ge : genv) e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> sl s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros Hs; cbn [sl] in Hs; try discriminate Hs; auto.
  - apply andb_prop in Hs as [Ha Hb]. exact (IHexec_stmt2 Hb).
  - apply andb_prop in Hs as [Ha Hb]. exfalso. match goal with N : _ <> Out_normal |- _ => exact (N (IHexec_stmt Ha)) end.
  - apply andb_prop in Hs as [Ha Hb]. destruct b; auto.
Qed.

(* set-only statements: memory unchanged *)
Fixpoint so (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ => true
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => so s1 && so s2
  | _ => false
  end.

Lemma so_mem : forall (ge : genv) e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> so s = true -> m' = m /\ out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros Hs; cbn [so] in Hs; try discriminate Hs; auto.
  - apply andb_prop in Hs as [Ha Hb]. destruct (IHexec_stmt1 Ha) as [-> _]. exact (IHexec_stmt2 Hb).
  - apply andb_prop in Hs as [Ha Hb]. exfalso. match goal with N : _ <> Out_normal |- _ => exact (N (proj2 (IHexec_stmt Ha))) end.
  - apply andb_prop in Hs as [Ha Hb]. destruct b; auto.
Qed.

Section IP.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables bm pb : block.
  Variable km : Z.
  Variable m0 : mem.
  Hypothesis Hbm : Genv.find_symbol ge IF.LU._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge IF.OLP._gObjectPool = Some pb.
  Hypothesis Hkm : 0 <= km < IF.NSL.
  Hypothesis Hnb : Ple (Genv.genv_next ge) (Mem.nextblock m0).
  Hypothesis Hmo : Mem.load Mint32 m0 bm 136 = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT))).
  Hypothesis Hheld : Mem.load Mint32 m0 bm 124 = Some Vnullptr.
  Hypothesis Hridden : Mem.load Mint32 m0 bm 132 = Some Vnullptr.
  Hypothesis Hact0 : forall a, Mem.load Mint32 m0 bm 12 = Some (Vint a) -> R_noA a.

  Notation Inv := (IF.Inv lp bm pb km m0).
  Notation PT := (IF.PT bm pb km m0).

  (* ==================================================================== *)
  (* 1. The identity walk: no store reached, calls only to identities.    *)
  (* ==================================================================== *)
  Definition id_call_ok (ids : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
    match o with None => true | Some _ => false end
    && match a with
       | Evar fid (Tfunction targs _ _) => IF.imem fid ids && IF.tleq targs [tptr IF.tMSx] && IF.al_m al
       | _ => false
       end.

  Fixpoint id_chk (c : IF.HC) (ids : list ident) (s : statement) : bool :=
    match s with
    | Sskip | Sbreak | Scontinue | Sreturn _ => true
    | Sset x a => IF.set_ok c x a
    | Scall o a al => id_call_ok ids o a al
    | Ssequence s1 s2 => id_chk c ids s1 && id_chk c ids s2
    | Sifthenelse e s1 s2 => (IF.dead_true c e || id_chk c ids s1) && id_chk c ids s2
    | _ => false
    end.

  (* a callee that, on Mario's state, returns memory unchanged *)
  Definition KI (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall m t m' vr, Inv m ->
      eval_funcall function_entry2 ge m fd [Vptr bm Ptrofs.zero] t m' vr -> m' = m.

  Lemma id_call_sound : forall ids c k le m o a al t le' m' out, id_call_ok ids o a al = true ->
    (forall g, In g ids -> KI g) -> PT c k le -> Inv m ->
    exec_stmt function_entry2 ge empty_env le m (Scall o a al) t le' m' out -> m' = m /\ le' = le.
  Proof.
    intros ids c k le m o a al t le' m' out Hok HK Hp HI Hx.
    unfold id_call_ok in Hok. apply andb_prop in Hok as [Ho Hok].
    destruct o; [ discriminate Ho | ].
    destruct a; try discriminate Hok. destruct t0; try discriminate Hok.
    apply andb_prop in Hok as [Hok Ha]. apply andb_prop in Hok as [Hi Ht].
    apply IF.imem_in in Hi. apply IF.tleq_ok in Ht. subst.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le i _ vf Evf eq_refl) as (bf & Hsf & ->).
    destruct al as [ | a0 al']; [ discriminate Ha | ].
    destruct a0; try discriminate Ha. destruct al'; [ | discriminate Ha ].
    cbn [IF.al_m] in Ha. apply andb_prop in Ha as [Ex Et].
    apply Pos.eqb_eq in Ex. apply IF.teq_ok in Et. subst.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite (proj1 Hp) in E1. injection E1 as <-.
    cbn in C1. injection C1 as <-.
    split; [ exact (HK _ Hi bf fd Hsf Hff m t m' vres HI Hcall) | reflexivity ].
  Qed.

  Lemma id_walk : forall c ids k, (forall g, In g ids -> KI g) ->
    forall e1 le m s t le' m' out,
    exec_stmt function_entry2 ge e1 le m s t le' m' out -> e1 = empty_env ->
    id_chk c ids s = true -> PT c k le -> Inv m -> m' = m /\ PT c k le'.
  Proof.
    intros c ids k HK e1 le m s t le' m' out Hexec.
    induction Hexec; intros He Hchk Hp HI; subst; cbn [id_chk] in Hchk; try discriminate Hchk.
    - split; [ reflexivity | exact Hp ].
    - split; [ reflexivity | ].
      match goal with Hev : eval_expr _ _ _ _ _ _ |- _ =>
        exact (IF.set_sound lp H12 bm pb km m0 Hbm Hpb Hkm Hnb Hmo Hheld Hridden Hact0
                 c k le m id a v Hchk Hp HI Hev) end.
    - assert (Hx : exec_stmt function_entry2 ge empty_env le m (Scall optid a al) t
                     (set_opttemp optid vres le) m' Out_normal) by (econstructor; eassumption).
      destruct (id_call_sound ids c k le m optid a al t _ m' Out_normal Hchk HK Hp HI Hx) as [-> E].
      rewrite E. split; [ reflexivity | exact Hp ].
    - apply andb_prop in Hchk as [H1 H2].
      destruct (IHHexec1 eq_refl H1 Hp HI) as [-> Hp1]. exact (IHHexec2 eq_refl H2 Hp1 HI).
    - apply andb_prop in Hchk as [H1 _]. exact (IHHexec eq_refl H1 Hp HI).
    - apply andb_prop in Hchk as [H1 H2]. apply IHHexec; [ reflexivity | | exact Hp | exact HI ].
      destruct b; [ | exact H2 ].
      apply orb_true_iff in H1 as [Hd | H1]; [ | exact H1 ].
      exfalso.
      match goal with Hev : eval_expr _ _ _ _ _ _, Hbv : bool_val _ _ _ = Some true |- _ =>
        pose proof (IF.dead_sound lp bm pb km m0 c k le m a _ true Hd Hp Hev Hbv) as E; discriminate E end.
    - split; [ reflexivity | exact Hp ].
    - split; [ reflexivity | exact Hp ].
    - split; [ reflexivity | exact Hp ].
    - split; [ reflexivity | exact Hp ].
  Qed.

  Lemma id_body : forall c ids f, fn_vars f = nil -> id_chk c ids (fn_body f) = true -> IF.cls_ok c = true ->
    (forall g, In g ids -> KI g) -> fn_params f = [(INT._m, tptr IF.tMSx)] ->
    forall m t m' vr, Inv m -> eval_funcall function_entry2 ge m (Internal f) [Vptr bm Ptrofs.zero] t m' vr -> m' = m.
  Proof.
    intros c ids f Hv Hc Hcls HK Hpar m t m' vr HI H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H Hv) as (le & le' & out & Hb & Hx & _).
    rewrite Hpar in Hb. cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    exact (proj1 (id_walk c ids 0 HK _ _ _ _ _ _ _ _ Hx eq_refl Hc
                    (IF.pt_m bm pb km m0 Hkm c 0 (fn_temps f) Hcls) HI)).
  Qed.

  Lemma ki_drop : KI INT._mario_drop_held_object.
  Proof.
    intros b fd Hs Hf m t m' vr HI H. rewrite (IF.fun_int lp H12 _ _ IF.dm_drop _ _ Hs Hf) in H.
    exact (id_body IF.c_drop [] INT.f_mario_drop_held_object eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
             (fun g Hg => match Hg with end) eq_refl m t m' vr HI H).
  Qed.

  Lemma ki_sro : KI INT._mario_stop_riding_object.
  Proof.
    intros b fd Hs Hf m t m' vr HI H. rewrite (IF.fun_int lp H12 _ _ IF.dm_sro _ _ Hs Hf) in H.
    exact (id_body IF.c_sro [] INT.f_mario_stop_riding_object eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
             (fun g Hg => match Hg with end) eq_refl m t m' vr HI H).
  Qed.

  Lemma ki_srh : KI INT._mario_stop_riding_and_holding.
  Proof.
    intros b fd Hs Hf m t m' vr HI H. rewrite (IF.fun_int lp H12 _ _ IF.dm_srh _ _ Hs Hf) in H.
    refine (id_body IF.c_srh [INT._mario_drop_held_object; INT._mario_stop_riding_object] INT.f_mario_stop_riding_and_holding eq_refl
              ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) _ eq_refl m t m' vr HI H).
    intros g [<- | [<- | []]]; [ exact ki_drop | exact ki_sro ].
  Qed.

  Lemma ki_rmp : KI INT._reset_mario_pitch.
  Proof.
    intros b fd Hs Hf m t m' vr HI H. rewrite (IF.fun_int lp H12 _ _ IF.dm_rmp _ _ Hs Hf) in H.
    exact (id_body IF.c_rmp [] INT.f_reset_mario_pitch eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
             (fun g Hg => match Hg with end) eq_refl m t m' vr HI H).
  Qed.

  (* ==================================================================== *)
  (* 2. set_mario_action(m, ACT_GRAB_POLE_SLOW / _FAST, z'): its switch    *)
  (*    arm (group 0x140) is empty; the tail stores m->flags, prevAction, *)
  (*    action := its argument, actionArg, actionState, actionTimer.      *)
  (* ==================================================================== *)
  Definition inR (R : list (Z * Z)) (ofs : Z) : Prop := exists p, In p R /\ fst p <= ofs < snd p.
  Definition in_rng (R : list (Z * Z)) (lo len : Z) : bool :=
    existsb (fun p => (fst p <=? lo) && (lo + len <=? snd p)) R.

  Lemma in_rng_ok : forall R lo len, in_rng R lo len = true -> forall i, lo <= i < lo + len -> inR R i.
  Proof.
    intros R lo len H i Hi. apply existsb_exists in H as (p & Hp & E).
    apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
    exists p. split; [ exact Hp | lia ].
  Qed.

  (* m->f := rhs, f's bytes inside R *)
  Definition ms_store_ok (R : list (Z * Z)) (lv rhs : expr) : bool :=
    match IF.mfld lv with
    | Some (f, ty) =>
        match access_mode ty, IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f with
        | By_value ch, Some d => in_rng R d (size_chunk ch) && (0 <=? d) && (d <? 1024)
        | _, _ => false
        end
    | None => false
    end.

  Definition QW (R : list (Z * Z)) (mA m : mem) : Prop :=
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ inR R ofs)) mA m.

  Lemma ms_store_sound : forall R mA lv rhs le m t le' m' out,
    ms_store_ok R lv rhs = true -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out ->
    QW R mA m -> QW R mA m'.
  Proof.
    intros R mA lv rhs le m t le' m' out Hok Hm Hx HQ. unfold ms_store_ok in Hok.
    destruct (IF.mfld lv) as [[f ty] |] eqn:Em; [ | discriminate Hok ].
    apply IF.mfld_ok in Em. subst lv.
    destruct (IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f) as [d |] eqn:Ef;
      destruct (access_mode ty) as [ch | | | ] eqn:Ea; try discriminate Hok.
    apply (IF.fo_get_ok lp H12) in Ef.
    apply andb_prop in Hok as [Hok H2]. apply andb_prop in Hok as [Hr H1].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
    destruct (lv_fld ge empty_env m le INT._m INT._MarioState f ty b o bf d Ef Hl) as (o0 & Hm' & -> & ->).
    rewrite Hm in Hm'. injection Hm' as <- <-.
    cbn [typeof] in As.
    apply (store_by_value ge ty _ _ _ _ _ _ ch Ea eq_refl) in As.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    refine (Mem.unchanged_on_trans _ _ _ _ HQ _).
    apply (Mem.store_unchanged_on _ _ _ _ _ _ _ As). intros i Hi Hn. apply Hn.
    split; [ reflexivity | exact (in_rng_ok R d (size_chunk ch) Hr i Hi) ].
  Qed.

  Definition PW (w : Z) (le : temp_env) : Prop :=
    le ! INT._m = Some (Vptr bm Ptrofs.zero) /\ le ! mario._action = Some (Vint (Int.repr w)).
  Definition pw_set (x : ident) (a : expr) : bool := negb (Pos.eqb x INT._m) && negb (Pos.eqb x mario._action).

  Lemma pw_walk : forall R mA w le m s t le' m' out,
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    AudioBodies.lw_chk pw_set (ms_store_ok R) (fun _ _ _ => false) s = true ->
    PW w le -> QW R mA m -> QW R mA m' /\ PW w le'.
  Proof.
    intros R mA w le m s t le' m' out Hx Hc Hp Hq.
    refine (AudioBodies.lw_walk ge empty_env (QW R mA) (PW w) pw_set (ms_store_ok R) (fun _ _ _ => false)
              _ _ _ empty_env le m s t le' m' out Hx eq_refl Hc Hp Hq).
    - intros id a le0 m1 v Hs (P1 & P2) _ _. unfold pw_set in Hs. apply andb_prop in Hs as [N1 N2].
      apply negb_true_iff, Pos.eqb_neq in N1. apply negb_true_iff, Pos.eqb_neq in N2.
      split; rewrite PTree.gso by congruence; assumption.
    - intros lv rhs le0 m1 t0 le1 m2 out0 Hok (P1 & _) Hx0 HQ.
      exact (ms_store_sound R mA lv rhs le0 m1 t0 le1 m2 out0 Hok P1 Hx0 HQ).
    - intros. discriminate.
  Qed.

  Ltac le_simp :=
    repeat first [ rewrite PTree.gss
                 | rewrite PTree.gso by (apply Pos.eqb_neq; vm_compute; reflexivity) ].

  Ltac seq_n H Ha :=
    let t1 := fresh "t" in let le1 := fresh "le" in let m1 := fresh "m" in let t2 := fresh "t" in
    let Hn := fresh "Hn" in
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & Ha & H) | (Ha & Hn)];
    [ | exfalso; exact (Hn (sl_normal _ _ _ _ _ _ _ _ _ Ha eq_refl)) ].

  Lemma sma_val : forall m w z' t m' vr, (w = 1049409 \/ w = 1049410) ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action)
      [Vptr bm Ptrofs.zero; Vint (Int.repr w); Vint z'] t m' vr ->
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) m m'
    /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ vr = Vint Int.one.
  Proof.
    intros m w z' t m' vr Hw H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [mario.f_set_mario_action fn_params] in (fn_params mario.f_set_mario_action) in
    change (fn_params mario.f_set_mario_action) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ => set (le0 := L) in Hx end.
    assert (P0 : PW w le0) by (unfold PW, le0; split; le_simp; reflexivity).
    clearbody le0.
    assert (Ea : Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 320)
      by (destruct Hw as [-> | ->]; vm_compute; reflexivity).
    rewrite IF.sma_shape in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & Hsw & Hx) | (Hsw & Hn)].
    2: { exfalso. inv Hsw.
         match goal with Hev : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
           apply ev_binop in Hev as (v1 & v2 & E1 & E2 & E3) end.
         apply ev_temp in E1. rewrite (proj2 P0) in E1. injection E1 as <-. apply ev_const in E2. subst v2.
         cbn in E3. injection E3 as <-.
         match goal with Ha : sem_switch_arg _ _ = Some _ |- _ => cbn in Ha; injection Ha as <- end.
         match goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
           rewrite Ea, IF.sw_320 in Hs; apply skip_inv in Hs as (_ & _ & ->) end.
         apply Hn. reflexivity. }
    assert (SW : m1 = m /\ le1 = le0).
    { inv Hsw.
      match goal with Hev : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
        apply ev_binop in Hev as (v1 & v2 & E1 & E2 & E3) end.
      apply ev_temp in E1. rewrite (proj2 P0) in E1. injection E1 as <-. apply ev_const in E2. subst v2.
      cbn in E3. injection E3 as <-.
      match goal with Ha : sem_switch_arg _ _ = Some _ |- _ => cbn in Ha; injection Ha as <- end.
      match goal with Hs : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
        rewrite Ea, IF.sw_320 in Hs; apply skip_inv in Hs as (-> & -> & _) end.
      auto. }
    destruct SW as [-> ->]. clear Hsw.
    cbv [IF.sma_tail mario.f_set_mario_action fn_body] in Hx.
    seq_n Hx HA. seq_n Hx HB. seq_n Hx HC. seq_n Hx HD.
    assert (Q0 : QW [(4, 8); (16, 20)] m m) by apply Mem.unchanged_on_refl.
    destruct (pw_walk [(4, 8); (16, 20)] m w _ _ _ _ _ _ _ HA ltac:(vm_compute; reflexivity) P0 Q0) as [QA PA].
    destruct (pw_walk [(4, 8); (16, 20)] m w _ _ _ _ _ _ _ HB ltac:(vm_compute; reflexivity) PA QA) as [QB PB].
    destruct (pw_walk [(4, 8); (16, 20)] m w _ _ _ _ _ _ _ HC ltac:(vm_compute; reflexivity) PB QB) as [QC PC].
    (* m->action := action *)
    apply assign_inv in HD as (b & o & bf & v2 & v & Hl & Ev & Ec & As & -> & _).
    destruct (lv_fld ge empty_env _ _ INT._m INT._MarioState INT._action _ b o bf 12
                (IF.fo_act lp H12) Hl) as (o0 & Hm' & -> & ->).
    rewrite (proj1 PC) in Hm'. injection Hm' as <- <-.
    apply ev_temp in Ev. rewrite (proj2 PC) in Ev. injection Ev as <-.
    cbn in Ec. injection Ec as <-. cbn [typeof] in As.
    apply (store_by_value ge tuint _ _ _ _ _ _ Mint32 eq_refl eq_refl) in As.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    assert (QD : QW [(4, 8); (12, 32)] m m4).
    { refine (Mem.unchanged_on_trans _ _ _ _ _ _).
      - apply (Mem.unchanged_on_implies _ _ _ _ QC). intros b0 ofs0 N _ (-> & (p & Hp & Hr)). apply N.
        split; [ reflexivity | ]. cbn [In] in Hp.
        destruct Hp as [<- | [<- | []]]; cbn in Hr; [ exists (4, 8) | exists (12, 32) ]; cbn; split; try tauto; lia.
      - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ As). intros i Hi N. apply N. split; [ reflexivity | ].
        exists (12, 32). cbn in Hi |- *. split; [ tauto | lia ]. }
    assert (LD : Mem.load Mint32 m4 bm 12 = Some (Vint (Int.repr w))).
    { rewrite (Mem.load_store_same _ _ _ _ _ _ As). reflexivity. }
    (* the rest: actionArg, actionState, actionTimer, return 1 *)
    pose proof Hx as Hx'.
    destruct (pw_walk [(4, 8); (16, 32)] m4 w _ _ _ _ _ _ _ Hx' ltac:(vm_compute; reflexivity) PC
                (Mem.unchanged_on_refl _ _)) as [QE _].
    seq_n Hx HE1. seq_n Hx HE2. seq_n Hx HE3.
    apply ret_inv in Hx as (_ & rv & Erv & ->).
    apply ev_const in Erv. subst rv.
    split; [ | split ].
    - assert (QE' : QW [(4, 8); (12, 32)] m4 m').
      { apply (Mem.unchanged_on_implies _ _ _ _ QE).
        intros b0 ofs0 N _ (-> & (p & Hp & Hr)). apply N. split; [ reflexivity | ].
        destruct Hp as [<- | [<- | []]]; cbn in Hr; [ exists (4, 8) | exists (12, 32) ]; cbn; split; try tauto; lia. }
      apply (Mem.unchanged_on_implies _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ QD QE')).
      intros b0 ofs0 N _ (-> & (p & Hp & Hr)). apply N. split; [ reflexivity | ].
      destruct Hp as [<- | [<- | []]]; cbn in Hr; lia.
    - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ QE _ LD).
      intros i Hi (_ & (p & Hp & Hr)). cbn in Hi. destruct Hp as [<- | [<- | []]]; cbn in Hr; lia.
    - destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. reflexivity.
  Qed.

End IP.
