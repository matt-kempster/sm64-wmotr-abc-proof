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

(* the temps a set-only statement leaves alone *)
Fixpoint so_sets (x : ident) (s : statement) : bool :=
  match s with
  | Sset y _ => Pos.eqb x y
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 => so_sets x s1 || so_sets x s2
  | _ => false
  end.

Lemma so_keep : forall (ge : genv) e le m s t le' m' out x,
  exec_stmt function_entry2 ge e le m s t le' m' out -> so s = true -> so_sets x s = false -> le' ! x = le ! x.
Proof.
  intros ge e le m s t le' m' out x H. induction H; intros Hs Hx; cbn [so so_sets] in Hs, Hx;
    try discriminate Hs; auto.
  - apply Pos.eqb_neq in Hx. rewrite PTree.gso by congruence. reflexivity.
  - apply andb_prop in Hs as [Ha Hb]. apply orb_false_iff in Hx as [Hx1 Hx2].
    rewrite (IHexec_stmt2 Hb Hx2). exact (IHexec_stmt1 Ha Hx1).
  - apply andb_prop in Hs as [Ha Hb]. apply orb_false_iff in Hx as [Hx1 Hx2]. exact (IHexec_stmt Ha Hx1).
  - apply andb_prop in Hs as [Ha Hb]. apply orb_false_iff in Hx as [Hx1 Hx2]. destruct b; auto.
Qed.

(* the pieces of interact_pole's body *)
Definition ip_A : statement :=
  match fn_body INT.f_interact_pole with Ssequence a _ => a | _ => Sskip end.
Definition ip_X : statement :=
  match fn_body INT.f_interact_pole with Ssequence _ (Ssequence x _) => x | _ => Sskip end.
Definition ip_SG : statement :=
  match fn_body INT.f_interact_pole with
  | Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ (Sifthenelse _ sg _)) _)) _) => sg
  | _ => Sskip
  end.
Lemma ip_shape : fn_body INT.f_interact_pole =
  Ssequence ip_A (Ssequence ip_X (Sreturn (Some (Econst_int (Int.repr 0) tint)))).
Proof. reflexivity. Qed.

Section IP.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Variables bm pb : block.
  Variable km : Z.
  Variable m0 : mem.
  Variable KX : list ident.
  Hypothesis Hbm : Genv.find_symbol ge IF.LU._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge IF.OLP._gObjectPool = Some pb.
  Hypothesis Hkm : 0 <= km < IF.NSL.
  Hypothesis Hnb : Ple (Genv.genv_next ge) (Mem.nextblock m0).
  Hypothesis Hmo : Mem.load Mint32 m0 bm 136 = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT))).
  Hypothesis Hheld : Mem.load Mint32 m0 bm 124 = Some Vnullptr.
  Hypothesis Hridden : Mem.load Mint32 m0 bm 132 = Some Vnullptr.
  Hypothesis Hact0 : forall a, Mem.load Mint32 m0 bm 12 = Some (Vint a) -> R_noA a.

  Notation Inv := (IF.Inv lp bm pb km m0 KX 0).
  Notation PT := (IF.PT bm pb km m0 0).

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
        exact (IF.set_sound lp H12 bm pb km m0 KX 0 Hbm Hpb Hkm Hnb Hmo Hheld Hridden Hact0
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
        pose proof (IF.dead_sound lp bm pb km m0 0 c k le m a _ true Hd Hp Hev Hbv) as E; discriminate E end.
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
                    (IF.pt_m bm pb km m0 0 Hkm c 0 (fn_temps f) Hcls) HI)).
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

  (* m->f := rhs *)
  Lemma st_mf : forall le m f ty rhs d ch t le' m' out,
    IF.FOK lp INT._MarioState f d -> access_mode ty = By_value ch -> 0 <= d < 1024 ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) f ty) rhs) t le' m' out ->
    le' = le /\ out = Out_normal /\ exists v2 v, eval_expr ge empty_env le m rhs v2
      /\ sem_cast v2 (typeof rhs) ty m = Some v /\ Mem.store ch m bm d v = Some m'.
  Proof.
    intros le m f ty rhs d ch t le' m' out Hf Ha Hd Lm Hx.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & Ev & Ec & As & -> & ->).
    destruct (lv_fld ge empty_env m le INT._m INT._MarioState f ty b o bf d Hf Hl) as (o0 & Hm' & -> & ->).
    rewrite Lm in Hm'. injection Hm' as <- <-.
    cbn [typeof] in As, Ec. apply (store_by_value ge ty _ _ _ _ _ _ ch Ha eq_refl) in As.
    rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
    split; [ reflexivity | split; [ reflexivity | eauto 6 ] ].
  Qed.

  Lemma fo_arg : IF.FOK lp INT._MarioState INT._actionArg 28.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_ast : IF.FOK lp INT._MarioState INT._actionState 24.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_atm : IF.FOK lp INT._MarioState INT._actionTimer 26.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.

  (* actionState = actionTimer = 0 *)
  Definition st0 (m : mem) : Prop :=
    Mem.load Mint16unsigned m bm 24 = Some (Vint Int.zero) /\ Mem.load Mint16unsigned m bm 26 = Some (Vint Int.zero).

  (* set_mario_action after its switch, w in its temp: the action stored, state and timer 0 *)
  Lemma sma_tail_val : forall m w le0 t le' m' out, PW w le0 ->
    exec_stmt function_entry2 ge empty_env le0 m IF.sma_tail t le' m' out ->
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) m m'
    /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ out = Out_return (Some (Vint Int.one, tint)) /\ st0 m'.
  Proof.
    intros m w le0 t le' m' out P0 Hx.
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
    destruct (st_mf _ _ _ tuint _ 28 Mint32 _ _ _ _ fo_arg eq_refl ltac:(lia) (proj1 PC) HE1) as (-> & _ & _).
    destruct (st_mf _ _ _ tushort _ 24 Mint16unsigned _ _ _ _ fo_ast eq_refl ltac:(lia) (proj1 PC) HE2)
      as (-> & _ & ze1 & ze2 & Ez1 & Ez2 & SE2).
    destruct (st_mf _ _ _ tushort _ 26 Mint16unsigned _ _ _ _ fo_atm eq_refl ltac:(lia) (proj1 PC) HE3)
      as (-> & _ & ze3 & ze4 & Ez3 & Ez4 & SE3).
    apply ev_const in Ez1. subst ze1. cbn in Ez2. injection Ez2 as <-.
    apply ev_const in Ez3. subst ze3. cbn in Ez4. injection Ez4 as <-.
    apply ret_inv in Hx as (Em' & rv & Erv & ->).
    apply ev_const in Erv. subst rv.
    split; [ | split; [ | split ] ].
    - assert (QE' : QW [(4, 8); (12, 32)] m4 m').
      { apply (Mem.unchanged_on_implies _ _ _ _ QE).
        intros b0 ofs0 N _ (-> & (p & Hp & Hr)). apply N. split; [ reflexivity | ].
        destruct Hp as [<- | [<- | []]]; cbn in Hr; [ exists (4, 8) | exists (12, 32) ]; cbn; split; try tauto; lia. }
      apply (Mem.unchanged_on_implies _ _ _ _ (Mem.unchanged_on_trans _ _ _ _ QD QE')).
      intros b0 ofs0 N _ (-> & (p & Hp & Hr)). apply N. split; [ reflexivity | ].
      destruct Hp as [<- | [<- | []]]; cbn in Hr; lia.
    - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ QE _ LD).
      intros i Hi (_ & (p & Hp & Hr)). cbn in Hi. destruct Hp as [<- | [<- | []]]; cbn in Hr; lia.
    - reflexivity.
    - rewrite Em'. split.
      + rewrite (Mem.load_store_other _ _ _ _ _ _ SE3) by (right; cbn [size_chunk]; lia).
        rewrite (Mem.load_store_same _ _ _ _ _ _ SE2). reflexivity.
      + rewrite (Mem.load_store_same _ _ _ _ _ _ SE3). reflexivity.
  Qed.

  Lemma sma_val : forall m w z' t m' vr, Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 320 ->
    eval_funcall function_entry2 ge m (Internal mario.f_set_mario_action)
      [Vptr bm Ptrofs.zero; Vint (Int.repr w); Vint z'] t m' vr ->
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) m m'
    /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ vr = Vint Int.one /\ st0 m'.
  Proof.
    intros m w z' t m' vr Ea H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [mario.f_set_mario_action fn_params] in (fn_params mario.f_set_mario_action) in
    change (fn_params mario.f_set_mario_action) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ => set (le0 := L) in Hx end.
    assert (P0 : PW w le0) by (unfold PW, le0; split; le_simp; reflexivity).
    clearbody le0.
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
    destruct (sma_tail_val _ _ _ _ _ _ _ P0 Hx) as (A & B & -> & C).
    destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. auto.
  Qed.

  (* ==================================================================== *)
  (* 3. interact_pole, by value.                                           *)
  (* ==================================================================== *)
  Lemma fo_io : IF.FOK lp INT._MarioState INT._interactObj 120.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_uo : IF.FOK lp INT._MarioState INT._usedObj 128.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_fv : IF.FOK lp INT._MarioState INT._forwardVel 84.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_vel : IF.FOK lp INT._MarioState INT._vel 72.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.
  Lemma fo_pos : IF.FOK lp INT._MarioState INT._pos 60.
  Proof. apply (IF.fo_get_ok lp H12). vm_compute. reflexivity. Qed.

  (* m->f[i] := rhs *)
  Lemma st_marr : forall le m f ety n a i pt rhs d ch t le' m' out,
    IF.FOK lp INT._MarioState f d -> access_mode ety = By_value ch -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= d -> 0 < IF.esz ety -> 0 <= Int.signed i -> d + IF.esz ety * Int.signed i + IF.esz ety <= 1024 ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) f (Tarray ety n a))
                          (Econst_int i tint) pt) ety) rhs) t le' m' out ->
    le' = le /\ out = Out_normal /\ exists v2 v, eval_expr ge empty_env le m rhs v2
      /\ sem_cast v2 (typeof rhs) ety m = Some v /\ Mem.store ch m bm (d + IF.esz ety * Int.signed i) v = Some m'.
  Proof.
    intros le m f ety n a i pt rhs d ch t le' m' out Hf Ha Lm H0 H1 H2 H3 Hx.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & Ev & Ec & As & -> & ->).
    destruct (IF.lv_marr lp bm le m f ety n a i pt b o bf d Hf Lm H0 H1 H2 H3 Hl) as (-> & Eo & ->).
    cbn [typeof] in As, Ec. apply (store_by_value ge ety _ _ _ _ _ _ ch Ha eq_refl) in As.
    rewrite Eo in As. split; [ reflexivity | split; [ reflexivity | eauto 6 ] ].
  Qed.

  (* x->rawData.fu[idx] := rhs, x a slot *)
  Lemma st_raw : forall le m x fu ety idx rhs ch k0 t le' m' out,
    (forall co, (genv_cenv ge) ! INT.__764 = Some co -> union_field_offset ge fu (co_members co) = OK (0, Full)) ->
    In ety [tint; tuint; tfloat] -> access_mode ety = By_value ch -> 0 <= idx < 80 -> 0 <= k0 < IF.NSL ->
    le ! x = Some (Vptr pb (Ptrofs.repr (k0 * IF.SLOT))) ->
    exec_stmt function_entry2 ge empty_env le m
      (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar x IF.tObjx) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) fu (tarray ety 80)) (Econst_int (Int.repr idx) tint) (tptr ety)) ety)
         rhs) t le' m' out ->
    le' = le /\ out = Out_normal /\ exists v2 v, eval_expr ge empty_env le m rhs v2
      /\ sem_cast v2 (typeof rhs) ety m = Some v /\ Mem.store ch m pb (k0 * IF.SLOT + (136 + 4 * idx)) v = Some m'.
  Proof.
    intros le m x fu ety idx rhs ch k0 t le' m' out Hu Hin Ha Hi Hk Lx Hx.
    apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & Ev & Ec & As & -> & ->).
    destruct (CollWalk.lv_rawk lp H12 m le x fu ety idx b o bf Hu Hl) as (b0 & o0 & Hx0 & -> & Hs).
    rewrite Lx in Hx0. injection Hx0 as <- <-.
    destruct (IF.raw_k3 lp pb b k0 idx o m ety Hk Hi Hin Hs) as (-> & Eo).
    cbn [typeof] in As, Ec. apply (store_by_value ge ety _ _ _ _ _ _ ch Ha eq_refl) in As.
    rewrite Eo in As. split; [ reflexivity | split; [ reflexivity | eauto 6 ] ].
  Qed.

  (* m->f[i], read *)
  Lemma ev_marr : forall le m f ety n a i pt d ch v,
    IF.FOK lp INT._MarioState f d -> access_mode ety = By_value ch -> le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    0 <= d -> 0 < IF.esz ety -> 0 <= Int.signed i -> d + IF.esz ety * Int.signed i + IF.esz ety <= 1024 ->
    eval_expr ge empty_env le m (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar INT._m (tptr IF.tMSx)) IF.tMSx) f
                                     (Tarray ety n a)) (Econst_int i tint) pt) ety) v ->
    Mem.load ch m bm (d + IF.esz ety * Int.signed i) = Some v.
  Proof.
    intros le m f ety n a i pt d ch v Hf Ha Lm H0 H1 H2 H3 H. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (IF.lv_marr lp bm le m f ety n a i pt _ _ _ d Hf Lm H0 H1 H2 H3 Hl) as (-> & Eo & ->) end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; cbn [typeof] in *; try congruence.
    match goal with Ha' : access_mode ety = By_value _ |- _ =>
      tryif constr_eq Ha' Ha then fail else (rewrite Ha in Ha'; injection Ha' as <-) end.
    cbn [Mem.loadv] in *. rewrite Eo in *. assumption.
  Qed.

  (* o->oPosY (rawData.asF32[6 + 1]), read *)
  Lemma ev_posy : forall le m k0 v, 0 <= k0 < IF.NSL -> le ! INT._o = Some (Vptr pb (Ptrofs.repr (k0 * IF.SLOT))) ->
    eval_expr ge empty_env le m
      (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar INT._o IF.tObjx) (Tstruct INT._Object noattr))
          INT._rawData (Tunion INT.__764 noattr)) INT._asF32 (tarray tfloat 80))
          (Ebinop Oadd (Econst_int (Int.repr 6) tint) (Econst_int (Int.repr 1) tint) tint) (tptr tfloat)) tfloat) v ->
    Mem.load Mfloat32 m pb (k0 * IF.SLOT + 164) = Some v.
  Proof.
    intros le m k0 v Hk Lo H. inv H.
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      destruct (CollWalk.lv_rawf lp H12 m le INT._o _ _ _ _ Hl) as (b0 & o0 & vi & Hx0 & -> & Evi & Hs) end.
    rewrite Lo in Hx0. injection Hx0 as <- <-.
    apply ev_binop in Evi as (u1 & u2 & U1 & U2 & U3). apply ev_const in U1. apply ev_const in U2. subst u1 u2.
    assert (E7 : sem_binary_operation ge Oadd (Vint (Int.repr 6)) tint (Vint (Int.repr 1)) tint m
                 = Some (Vint (Int.repr 7))) by reflexivity.
    cbn [typeof] in U3, Hs. rewrite E7 in U3. injection U3 as <-.
    destruct (IF.raw_k3 lp pb _ k0 7 _ m tfloat Hk ltac:(lia) ltac:(cbn; tauto) Hs) as (-> & Eo).
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; cbn [typeof] in *;
      try (match goal with E : access_mode tfloat = _ |- _ => cbn in E; discriminate E end).
    match goal with E : access_mode tfloat = By_value _ |- _ => cbn in E; injection E as <- end.
    match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite Eo in Hl; exact Hl end.
  Qed.

  (* f(m), f an identity *)
  Lemma call1_id : forall fid tr cc le m t le' m' out, KI fid ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> Inv m ->
    exec_stmt function_entry2 ge empty_env le m
      (Scall None (Evar fid (Tfunction [tptr IF.tMSx] tr cc)) [Etempvar INT._m (tptr IF.tMSx)]) t le' m' out ->
    m' = m /\ le' = le.
  Proof.
    intros fid tr cc le m t le' m' out HK Lm HI Hx.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le fid _ vf Evf eq_refl) as (bf & Hsf & ->).
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal) as (ty1 & w1 & u1 & E & -> & E1 & C1).
    injection E as <-. apply ev_temp in E1. rewrite Lm in E1. injection E1 as <-.
    cbn in C1. injection C1 as <-.
    split; [ exact (HK bf fd Hsf Hff m t m' vres HI Hcall) | reflexivity ].
  Qed.

  (* set_mario_action(m, w, 0) into a temp *)
  Lemma sma_call : forall x w le m t le' m' out, Int.unsigned (Int.and (Int.repr w) (Int.repr 448)) = 320 ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m
      (Scall (Some x) (Evar INT._set_mario_action (Tfunction [tptr IF.tMSx; tuint; tuint] tuint cc_default))
         [Etempvar INT._m (tptr IF.tMSx); Econst_int (Int.repr w) tint; Econst_int (Int.repr 0) tint]) t le' m' out ->
    le' = PTree.set x (Vint Int.one) le
    /\ Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) m m'
    /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ st0 m'.
  Proof.
    intros x w le m t le' m' out Hw Lm Hx.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le _ _ vf Evf eq_refl) as (bf & Hsf & ->).
    rewrite (IF.fun_mario lp H12 _ _ IF.dm_sma _ _ Hsf Hff) in Hcall.
    destruct (CollWalk.exl3 _ _ _ _ _ _ _ _ _ Eal)
      as (ty1 & ty2 & ty3 & w1 & w2 & w3 & u1 & u2 & u3 & E & -> & E1 & C1 & E2 & C2 & E3 & C3).
    injection E as <- <- <-. apply ev_temp in E1. rewrite Lm in E1. injection E1 as <-.
    apply ev_const in E2. apply ev_const in E3. subst w2 w3.
    cbn in C1, C2, C3. injection C1 as <-. injection C2 as <-. injection C3 as <-.
    destruct (sma_val m w _ t m' vres Hw Hcall) as (U & L & -> & S0).
    split; [ reflexivity | auto ].
  Qed.

  (* what the grab leaves *)
  Definition UP (b : block) (ofs : Z) : Prop :=
    (b <> bm \/ 60 <= ofs < 72) /\ ~ (b = pb /\ km * IF.SLOT + 264 <= ofs < km * IF.SLOT + 276).

  Definition grab_post (m m' : mem) (k : Z) : Prop :=
    exists w, (w = 1049409 \/ w = 1049410)
      /\ (Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)) /\ st0 m')
      /\ Mem.load Mint32 m' bm 128 = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))
      /\ Mem.load Mfloat32 m' bm 76 = Some (Vsingle Float32.zero)
      /\ (exists p1 oy, Mem.load Mfloat32 m bm 64 = Some (Vsingle p1)
            /\ Mem.load Mfloat32 m pb (k * IF.SLOT + 164) = Some (Vsingle oy)
            /\ Mem.load Mfloat32 m' pb (km * IF.SLOT + 272) = Some (Vsingle (Float32.sub p1 oy)))
      /\ Mem.unchanged_on UP m m'.

  (* the facts before the last set_mario_action *)
  Definition FA (m M : mem) (k : Z) : Prop :=
    Mem.load Mint32 M bm 128 = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))
    /\ Mem.load Mfloat32 M bm 76 = Some (Vsingle Float32.zero)
    /\ (exists p1 oy, Mem.load Mfloat32 m bm 64 = Some (Vsingle p1)
          /\ Mem.load Mfloat32 m pb (k * IF.SLOT + 164) = Some (Vsingle oy)
          /\ Mem.load Mfloat32 M pb (km * IF.SLOT + 272) = Some (Vsingle (Float32.sub p1 oy)))
    /\ Mem.unchanged_on UP m M.

  Lemma up_bm : forall m ch d v m', Mem.store ch m bm d v = Some m' ->
    d + size_chunk ch <= 60 \/ 72 <= d -> Mem.unchanged_on UP m m'.
  Proof.
    intros m ch d v m' S Hd. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S).
    intros i Hi ([N | N] & _); [ exact (N eq_refl) | lia ].
  Qed.

  Lemma up_mo : forall m ch d v m', Mem.store ch m pb (km * IF.SLOT + d) v = Some m' ->
    264 <= d -> d + size_chunk ch <= 276 -> Mem.unchanged_on UP m m'.
  Proof.
    intros m ch d v m' S H1 H2. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S).
    intros i Hi (_ & N). apply N. split; [ reflexivity | lia ].
  Qed.

  Lemma fa_raw33 : forall m M M' k v, FA m M k -> k <> km ->
    Mem.store Mint32 M pb (km * IF.SLOT + (136 + 4 * 33)) v = Some M' -> FA m M' k.
  Proof.
    intros m M M' k v (L1 & L2 & (p1 & oy & P1 & P2 & P3) & U) Nk S.
    pose proof (IF.bm_pb lp bm pb Hbm Hpb) as Nbp.
    split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nbp); exact L1 | ].
    split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nbp); exact L2 | ].
    split; [ exists p1, oy; split; [ exact P1 | split; [ exact P2 | ] ] | ].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia). exact P3.
    - exact (Mem.unchanged_on_trans _ _ _ _ U (up_mo _ _ _ _ _ S ltac:(lia) ltac:(cbn [size_chunk]; lia))).
  Qed.

  Lemma fa_post : forall m M M' k w, FA m M k -> (w = 1049409 \/ w = 1049410) ->
    Mem.unchanged_on (fun b ofs => ~ (b = bm /\ (4 <= ofs < 8 \/ 12 <= ofs < 32))) M M' ->
    Mem.load Mint32 M' bm 12 = Some (Vint (Int.repr w)) /\ st0 M' -> grab_post m M' k.
  Proof.
    intros m M M' k w (L1 & L2 & (p1 & oy & P1 & P2 & P3) & U) Hw U' LA.
    exists w. split; [ exact Hw | split; [ exact LA | ] ].
    split; [ refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ L1); intros i Hi (_ & X); cbn in Hi; lia | ].
    split; [ refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ L2); intros i Hi (_ & X); cbn in Hi; lia | ].
    split.
    - exists p1, oy. split; [ exact P1 | split; [ exact P2 | ] ].
      refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U' _ P3). intros i _ (E & _).
      exact (IF.bm_pb lp bm pb Hbm Hpb (eq_sym E)).
    - refine (Mem.unchanged_on_trans _ _ _ _ U (Mem.unchanged_on_implies _ _ _ _ U' _)).
      intros b ofs ([N | N] & _) _ (E & X); [ exact (N E) | lia ].
  Qed.

  Ltac seq_x H Ha le1 m1 :=
    let t1 := fresh "t" in let t2 := fresh "t" in let Hn := fresh "Hn" in
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & Ha & H) | (Ha & Hn)];
    [ | exfalso; exact (Hn (sl_normal _ _ _ _ _ _ _ _ _ Ha eq_refl)) ].

  Ltac lso S := rewrite (Mem.load_store_other _ _ _ _ _ _ S)
    by first [ left; congruence | right; cbn [size_chunk]; unfold IF.SLOT, IF.NSL in *; lia ].

  Ltac lso_in S H := rewrite (Mem.load_store_other _ _ _ _ _ _ S) in H
    by first [ left; congruence | right; cbn [size_chunk]; unfold IF.SLOT, IF.NSL in *; lia ].

  Lemma zero_bits : Float32.of_bits (Int.repr 0) = Float32.zero.
  Proof. reflexivity. Qed.

  Lemma sg_spec : forall m k le t le' m' out, Inv m -> IF.coll_at pb km m0 k -> k <> km ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> le ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))) ->
    exec_stmt function_entry2 ge empty_env le m ip_SG t le' m' out ->
    out = Out_return (Some (Vint Int.one, tuint)) /\ grab_post m m' k.
  Proof.
    intros m k le t le' m' out HI Hcoll Nk Lm Lo Hx. pose proof (proj1 Hcoll) as Hk.
    pose proof (IF.bm_pb lp bm pb Hbm Hpb) as Nbp.
    cbv [ip_SG INT.f_interact_pole fn_body] in Hx.
    (* t'8 := forwardVel; lowSpeed := t'8 <= 10 *)
    seq_x Hx HG1 le1 m1.
    destruct (so_mem _ _ _ _ _ _ _ _ _ HG1 eq_refl) as [-> _].
    assert (Lm1 : le1 ! INT._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._m HG1 eq_refl ltac:(vm_compute; reflexivity)); exact Lm).
    assert (Lo1 : le1 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._o HG1 eq_refl ltac:(vm_compute; reflexivity)); exact Lo).
    clear HG1.
    (* marioObj := m->marioObj *)
    seq_x Hx HMO le2 m2.
    apply set_inv in HMO as (vmo & Emo & -> & -> & _).
    pose proof (IF.mo_val lp H12 bm pb km m0 KX 0 Hbm Hpb Hkm Hnb Hmo m le1 vmo HI Lm1 Emo) as ->. clear Emo.
    set (le2 := PTree.set INT._marioObj (Vptr pb (Ptrofs.repr (km * IF.SLOT))) le1) in Hx.
    assert (Lm2 : le2 ! INT._m = Some (Vptr bm Ptrofs.zero)) by (unfold le2; le_simp; exact Lm1).
    assert (Lo2 : le2 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))) by (unfold le2; le_simp; exact Lo1).
    assert (Lx2 : le2 ! INT._marioObj = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT)))) by (unfold le2; le_simp; reflexivity).
    clearbody le2. clear Lm1 Lo1.
    (* mario_stop_riding_and_holding(m): identity *)
    seq_x Hx HSRH le3 m3.
    destruct (call1_id _ _ _ _ _ _ _ _ _ ki_srh Lm2 HI HSRH) as [-> ->]. clear HSRH.
    (* the six stores *)
    seq_x Hx HS4 le4 m4.
    destruct (st_mf _ _ _ IF.tObjx _ 120 Mint32 _ _ _ _ fo_io eq_refl ltac:(lia) Lm2 HS4) as (-> & _ & v2a & va & Eva & Eca & S4).
    apply ev_temp in Eva. rewrite Lo2 in Eva. injection Eva as <-. cbn in Eca. injection Eca as <-.
    seq_x Hx HS5 le5 m5.
    destruct (st_mf _ _ _ IF.tObjx _ 128 Mint32 _ _ _ _ fo_uo eq_refl ltac:(lia) Lm2 HS5) as (-> & _ & v2b & vb & Evb & Ecb & S5).
    apply ev_temp in Evb. rewrite Lo2 in Evb. injection Evb as <-. cbn in Ecb. injection Ecb as <-.
    seq_x Hx HS6 le6 m6.
    destruct (st_marr _ _ _ tfloat _ _ (Int.repr 1) _ _ 72 Mfloat32 _ _ _ _ fo_vel eq_refl Lm2 ltac:(lia) ltac:(cbn; lia)
                ltac:(change (Int.signed (Int.repr 1)) with 1; lia)
                ltac:(change (Int.signed (Int.repr 1)) with 1; cbn; lia) HS6) as (-> & _ & v2c & vc & Evc & Ecc & S6).
    apply ev_single in Evc. subst v2c. cbn in Ecc. injection Ecc as <-. rewrite zero_bits in S6.
    change (72 + IF.esz tfloat * Int.signed (Int.repr 1)) with 76 in S6.
    seq_x Hx HS7 le7 m7.
    destruct (st_mf _ _ _ tfloat _ 84 Mfloat32 _ _ _ _ fo_fv eq_refl ltac:(lia) Lm2 HS7) as (-> & _ & wS7a & wS7 & _ & _ & S7).
    seq_x Hx HS8 le8 m8.
    destruct (st_raw _ _ _ _ tint 32 _ Mint32 km _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkm Lx2 HS8)
      as (-> & _ & wS8a & wS8 & _ & _ & S8).
    seq_x Hx HS9 le9 m9.
    destruct (st_raw _ _ _ _ tint 33 _ Mint32 km _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkm Lx2 HS9)
      as (-> & _ & wS9a & wS9 & _ & _ & S9).
    (* polePos := pos[1] - o->oPosY *)
    seq_x Hx HSP le10 m10.
    seq_x HSP H6 leA mA. apply set_inv in H6 as (v6 & Ev6 & -> & -> & _).
    pose proof (ev_marr _ _ _ tfloat _ _ (Int.repr 1) _ 60 Mfloat32 v6 fo_pos eq_refl Lm2 ltac:(lia) ltac:(cbn; lia)
                  ltac:(change (Int.signed (Int.repr 1)) with 1; lia)
                  ltac:(change (Int.signed (Int.repr 1)) with 1; cbn; lia) Ev6) as L6.
    change (60 + IF.esz tfloat * Int.signed (Int.repr 1)) with 64 in L6. clear Ev6.
    seq_x HSP H7 leB mB. apply set_inv in H7 as (v7 & Ev7 & -> & -> & _).
    match type of Ev7 with eval_expr _ _ ?L _ _ _ => assert (Lk1 : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))) by (le_simp; exact Lo2) end.
    pose proof (ev_posy _ _ k v7 Hk Lk1 Ev7) as L7. clear Ev7.
    match type of HSP with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Lk2 : L ! INT._marioObj = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT)))) by (le_simp; exact Lx2) end.
    destruct (st_raw _ _ _ _ tfloat 34 _ Mfloat32 km _ _ _ _ (IF.ufo_f lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkm
                Lk2 HSP) as (-> & _ & v2d & vd & Evd & Ecd & S10).
    apply ev_binop in Evd as (u6 & u7 & U6 & U7 & U8).
    apply ev_temp in U7. rewrite PTree.gss in U7. injection U7 as <-.
    apply ev_temp in U6. rewrite PTree.gso in U6 by (apply Pos.eqb_neq; vm_compute; reflexivity).
    rewrite PTree.gss in U6. injection U6 as <-.
    destruct v6 as [ | | | | p1 | ]; try (cbn in U8; discriminate U8);
      destruct v7 as [ | | | | oy | ]; try (cbn in U8; discriminate U8).
    cbn in U8. injection U8 as <-. cbn in Ecd. injection Ecd as <-.
    change (136 + 4 * 34) with 272 in S10.
    (* back to m *)
    lso_in S9 L6. lso_in S8 L6. lso_in S7 L6. lso_in S6 L6. lso_in S5 L6. lso_in S4 L6.
    lso_in S9 L7. lso_in S8 L7. lso_in S7 L7. lso_in S6 L7. lso_in S5 L7. lso_in S4 L7.
    assert (FA10 : FA m m10 k).
    { split; [ | split; [ | split ] ].
      - lso S10. lso S9. lso S8. lso S7. lso S6. rewrite (Mem.load_store_same _ _ _ _ _ _ S5). reflexivity.
      - lso S10. lso S9. lso S8. lso S7. rewrite (Mem.load_store_same _ _ _ _ _ _ S6). reflexivity.
      - exists p1, oy. split; [ exact L6 | split; [ exact L7 | ] ].
        rewrite (Mem.load_store_same _ _ _ _ _ _ S10). reflexivity.
      - refine (Mem.unchanged_on_trans _ _ _ _ (up_bm _ _ _ _ _ S4 ltac:(cbn; lia)) _).
        refine (Mem.unchanged_on_trans _ _ _ _ (up_bm _ _ _ _ _ S5 ltac:(cbn; lia)) _).
        refine (Mem.unchanged_on_trans _ _ _ _ (up_bm _ _ _ _ _ S6 ltac:(cbn; lia)) _).
        refine (Mem.unchanged_on_trans _ _ _ _ (up_bm _ _ _ _ _ S7 ltac:(cbn; lia)) _).
        refine (Mem.unchanged_on_trans _ _ _ _ (up_mo _ _ _ _ _ S8 ltac:(lia) ltac:(cbn; lia)) _).
        refine (Mem.unchanged_on_trans _ _ _ _ (up_mo _ _ _ _ _ S9 ltac:(lia) ltac:(cbn; lia)) _).
        exact (up_mo _ _ _ _ _ S10 ltac:(lia) ltac:(cbn; lia)). }
    (* Inv at m10 (for reset_mario_pitch) *)
    assert (Q10 : IF.QX lp bm pb km m0 KX 0 (Mem.load Mint32 m bm 164) m10).
    { assert (Q0 : IF.QX lp bm pb km m0 KX 0 (Mem.load Mint32 m bm 164) m) by (split; [ exact HI | reflexivity ]).
      pose proof (IF.q_store_obj lp bm pb km m0 KX 0 eq_refl _ _ _ _ _ (Z.le_refl 0) Q0 (or_introl eq_refl) Hcoll S4) as Q4.
      pose proof (IF.q_store_obj lp bm pb km m0 KX 0 eq_refl _ _ _ _ _ (Z.le_refl 0) Q4 (or_intror eq_refl) Hcoll S5) as Q5.
      pose proof (IF.q_store_bm lp bm pb km m0 KX 0 eq_refl _ _ _ _ _ _ Q5 S6 ltac:(vm_compute; reflexivity)) as Q6.
      pose proof (IF.q_store_bm lp bm pb km m0 KX 0 eq_refl _ _ _ _ _ _ Q6 S7 ltac:(vm_compute; reflexivity)) as Q7.
      assert (Np : forall d, 264 <= d -> d + 4 <= 276 -> forall j, d <= j < d + 4 -> ~ IF.slot_prot pb km m0 0 km j)
        by (intros d H1 H2 j Hj; unfold IF.slot_prot; lia).
      pose proof (IF.q_store_pool lp bm pb km m0 KX 0 Hbm Hpb _ _ Mint32 km (136 + 4 * 32) _ _ Q7 (or_introl eq_refl) ltac:(lia)
                    ltac:(cbn; unfold IF.SLOT; lia) (Np (136 + 4 * 32) ltac:(lia) ltac:(lia)) S8) as Q8.
      pose proof (IF.q_store_pool lp bm pb km m0 KX 0 Hbm Hpb _ _ Mint32 km (136 + 4 * 33) _ _ Q8 (or_introl eq_refl) ltac:(lia)
                    ltac:(cbn; unfold IF.SLOT; lia) (Np (136 + 4 * 33) ltac:(lia) ltac:(lia)) S9) as Q9.
      exact (IF.q_store_pool lp bm pb km m0 KX 0 Hbm Hpb _ _ Mfloat32 km 272 _ _ Q9 (or_introl eq_refl) ltac:(lia)
                    ltac:(cbn; unfold IF.SLOT; lia) (Np 272 ltac:(lia) ltac:(lia)) S10). }
    clear S4 S5 S6 S7 S8 S9 S10 L6 L7.
    (* if (lowSpeed) return set_mario_action(m, GRAB_POLE_SLOW, 0); ... *)
    apply seq_inv in Hx as [(ta & leI & mI & tb & HIF & Hx) | (HIF & Hn)].
    - apply if_inv in HIF as (vb & bb & _ & _ & HIF). destruct bb.
      + exfalso. apply seq_inv in HIF as [(? & ? & ? & ? & _ & Hr) | (Hc & Hn)].
        * apply ret_inv in Hr as (_ & ? & _ & E). discriminate E.
        * apply call_inv in Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn E).
      + apply skip_inv in HIF as (-> & -> & _).
        seq_x Hx H58 leB mB.
        seq_x H58 H5 leC mC. apply set_inv in H5 as (v5 & _ & -> & -> & _).
        match type of H58 with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Lk3 : L ! INT._marioObj = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT)))) by (le_simp; exact Lx2) end.
        destruct (st_raw _ _ _ _ tint 33 _ Mint32 km _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkm
                    Lk3 H58) as (-> & _ & wS11a & wS11 & _ & _ & S11).
        pose proof (fa_raw33 _ _ _ _ _ FA10 Nk S11) as FA11.
        assert (HI11 : Inv mB).
        { assert (Np : forall j, 136 + 4 * 33 <= j < 136 + 4 * 33 + size_chunk Mint32 -> ~ IF.slot_prot pb km m0 0 km j)
            by (intros j Hj; unfold IF.slot_prot; cbn in Hj; lia).
          exact (proj1 (IF.q_store_pool lp bm pb km m0 KX 0 Hbm Hpb _ _ Mint32 km (136 + 4 * 33) _ _ Q10 (or_introl eq_refl) ltac:(lia)
                    ltac:(cbn; unfold IF.SLOT; lia) Np S11)). }
        seq_x Hx HRMP leD mD.
        match type of HRMP with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Lk4 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Lm2) end.
        destruct (call1_id _ _ _ _ _ _ _ _ _ ki_rmp Lk4 HI11 HRMP) as [-> ->].
        seq_x Hx HSMA leE mE.
        match type of HSMA with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Lk5 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Lm2) end.
        destruct (sma_call _ 1049410 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) Lk5 HSMA)
          as (-> & U & LA).
        apply ret_inv in Hx as (-> & rv & Erv & ->).
        apply ev_temp in Erv. rewrite PTree.gss in Erv. injection Erv as <-.
        split; [ reflexivity | exact (fa_post _ _ _ _ _ FA11 (or_intror eq_refl) U LA) ].
    - apply if_inv in HIF as (vb & bb & _ & _ & HIF). destruct bb.
      + apply seq_inv in HIF as [(ta & leI & mI & tb & HSMA & Hr) | (Hc & Hn')].
        * match type of HSMA with exec_stmt _ _ _ ?L _ _ _ _ _ _ => assert (Lk6 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Lm2) end.
          destruct (sma_call _ 1049409 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) Lk6 HSMA)
            as (-> & U & LA).
          apply ret_inv in Hr as (-> & rv & Erv & ->).
          apply ev_temp in Erv. rewrite PTree.gss in Erv. injection Erv as <-.
          split; [ reflexivity | exact (fa_post _ _ _ _ _ FA10 (or_introl eq_refl) U LA) ].
        * exfalso. apply call_inv in Hc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). exact (Hn' E).
      + exfalso. apply skip_inv in HIF as (_ & _ & E). exact (Hn E).
  Qed.

  Lemma ip_X_spec : forall m k le t le' m' out, Inv m -> IF.coll_at pb km m0 k -> k <> km ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> le ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))) ->
    exec_stmt function_entry2 ge empty_env le m ip_X t le' m' out ->
    (out = Out_normal /\ m' = m) \/ (out = Out_return (Some (Vint Int.one, tuint)) /\ grab_post m m' k).
  Proof.
    intros m k le t le' m' out HI Hcoll Nk Lm Lo Hx. pose proof (proj1 Hcoll) as Hk.
    cbv [ip_X INT.f_interact_pole fn_body] in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & HB1 & Hx) | (HB1 & Hn)];
      [ | exfalso; exact (Hn (proj2 (so_mem _ _ _ _ _ _ _ _ _ HB1 eq_refl))) ].
    destruct (so_mem _ _ _ _ _ _ _ _ _ HB1 eq_refl) as [-> _].
    assert (Lm1 : le1 ! INT._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._m HB1 eq_refl ltac:(vm_compute; reflexivity)); exact Lm).
    assert (Lo1 : le1 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._o HB1 eq_refl ltac:(vm_compute; reflexivity)); exact Lo).
    clear HB1.
    apply if_inv in Hx as (v & b & _ & _ & Hx). destruct b.
    2: { apply skip_inv in Hx as (-> & _ & ->). left. auto. }
    apply seq_inv in Hx as [(t3 & le2 & m2 & t4 & HC1 & Hx) | (HC1 & Hn)];
      [ | exfalso; exact (Hn (proj2 (so_mem _ _ _ _ _ _ _ _ _ HC1 eq_refl))) ].
    destruct (so_mem _ _ _ _ _ _ _ _ _ HC1 eq_refl) as [-> _].
    assert (Lm2 : le2 ! INT._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._m HC1 eq_refl ltac:(vm_compute; reflexivity)); exact Lm1).
    assert (Lo2 : le2 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._o HC1 eq_refl ltac:(vm_compute; reflexivity)); exact Lo1).
    clear HC1.
    apply if_inv in Hx as (v' & b' & _ & _ & Hx). destruct b'.
    2: { apply skip_inv in Hx as (-> & _ & ->). left. auto. }
    right. exact (sg_spec m k le2 t4 le' m' out HI Hcoll Nk Lm2 Lo2 Hx).
  Qed.

  (* a collided slot is not Mario's (Hcl, InteractFoot's world at the call) *)
  Hypothesis Hcl : forall i v, 0 <= i < 4 ->
    Mem.load Mint32 m0 pb (km * IF.SLOT + 120 + 4 * i) = Some v ->
    v = Vint Int.zero \/ exists k, 0 <= k < IF.NSL /\ k <> km /\ v = Vptr pb (Ptrofs.repr (k * IF.SLOT)).

  Lemma coll_ne : forall k, IF.coll_at pb km m0 k -> k <> km.
  Proof.
    intros k (Hk & n & i & Ln & Hi & Hi4 & Li) E. subst k.
    destruct (Hcl i _ ltac:(lia) Li) as [E | (k' & Hk' & N & E)]; [ discriminate E | ].
    assert (E2 : Ptrofs.repr (km * IF.SLOT) = Ptrofs.repr (k' * IF.SLOT)) by congruence.
    clear E. rename E2 into E. apply N. apply (f_equal Ptrofs.unsigned) in E.
    rewrite !Ptrofs.unsigned_repr in E by (unfold IF.SLOT, IF.NSL in *; rewrite CollWalk.maxu; lia).
    unfold IF.SLOT in E. lia.
  Qed.

  (* ==================================================================== *)
  (* THE VALUE LEMMA: the real interact_pole on Mario and a collided slot  *)
  (* ==================================================================== *)
  Theorem pole_val : forall m k ty t m' vr, Inv m -> IF.coll_at pb km m0 k ->
    eval_funcall function_entry2 ge m (Internal INT.f_interact_pole)
      [Vptr bm Ptrofs.zero; Vint ty; Vptr pb (Ptrofs.repr (k * IF.SLOT))] t m' vr ->
    (m' = m /\ vr = Vint Int.zero) \/ (vr = Vint Int.one /\ grab_post m m' k).
  Proof.
    intros m k ty t m' vr HI Hk H.
    pose proof (coll_ne k Hk) as Nk. pose proof (proj1 Hk) as Hkr.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho).
    let p := eval cbv [INT.f_interact_pole fn_params] in (fn_params INT.f_interact_pole) in
    change (fn_params INT.f_interact_pole) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; reflexivity);
      assert (Lo : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))) by (le_simp; reflexivity) end.
    rewrite ip_shape in Hx.
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & HA & Hx) | (HA & Hn)];
      [ | exfalso; exact (Hn (proj2 (so_mem _ _ _ _ _ _ _ _ _ HA ltac:(vm_compute; reflexivity)))) ].
    destruct (so_mem _ _ _ _ _ _ _ _ _ HA ltac:(vm_compute; reflexivity)) as [-> _].
    assert (Lm1 : le1 ! INT._m = Some (Vptr bm Ptrofs.zero))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._m HA ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); exact Lm).
    assert (Lo1 : le1 ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))))
      by (rewrite (so_keep _ _ _ _ _ _ _ _ _ INT._o HA ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); exact Lo).
    clear HA Lm Lo.
    apply seq_inv in Hx as [(t3 & le2 & m2 & t4 & HX & Hr) | (HX & Hn)].
    - destruct (ip_X_spec m k le1 t3 le2 m2 Out_normal HI Hk Nk Lm1 Lo1 HX) as [(_ & ->) | (E & _)];
        [ | discriminate E ].
      apply ret_inv in Hr as (-> & rv & Erv & ->). apply ev_const in Erv. subst rv.
      destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. left. auto.
    - destruct (ip_X_spec m k le1 t2 le' m' out HI Hk Nk Lm1 Lo1 HX) as [(E & _) | (-> & G)];
        [ exfalso; exact (Hn E) | ].
      destruct Ho as (_ & Ho). cbn in Ho. injection Ho as <-. right. auto.
  Qed.

  (* ==================================================================== *)
  (* interact_cannon_base, by value (2026-12-24): usedObj := the cannon,   *)
  (* action := ACT_IN_CANNON (4977), the cannon's oInteractStatus set      *)
  (* ==================================================================== *)
  Definition UC (k : Z) (b : block) (ofs : Z) : Prop :=
    (b <> bm \/ 32 <= ofs < 120) /\ ~ (b = pb /\ k * IF.SLOT + 308 <= ofs < k * IF.SLOT + 312).

  Definition cannon_post (m m' : mem) (k : Z) : Prop :=
    (Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 4977)) /\ st0 m')
    /\ Mem.load Mint32 m' bm 128 = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))
    /\ Mem.unchanged_on (UC k) m m'.

  Theorem cannon_val : forall m k ty t m' vr, Inv m -> IF.coll_at pb km m0 k ->
    eval_funcall function_entry2 ge m (Internal INT.f_interact_cannon_base)
      [Vptr bm Ptrofs.zero; Vint ty; Vptr pb (Ptrofs.repr (k * IF.SLOT))] t m' vr ->
    m' = m \/ cannon_post m m' k.
  Proof.
    intros m k ty t m' vr HI Hk H.
    pose proof (IF.bm_pb lp bm pb Hbm Hpb) as Nbp. pose proof (proj1 Hk) as Hkr.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H eq_refl) as (le & le' & out & Hb & Hx & Ho). clear Ho.
    let p := eval cbv [INT.f_interact_cannon_base fn_params] in (fn_params INT.f_interact_cannon_base) in
    change (fn_params INT.f_interact_cannon_base) with p in Hb.
    cbn [bind_parameter_temps] in Hb. injection Hb as <-.
    match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
      assert (Lm : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; reflexivity);
      assert (Lo : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))) by (le_simp; reflexivity);
      generalize dependent L end.
    intros le0 Hx Lm Lo.
    cbv [INT.f_interact_cannon_base fn_body] in Hx.
    assert (P1 : forall t1 le1 m1 out1, exec_stmt function_entry2 ge empty_env le0 m
        (match fn_body INT.f_interact_cannon_base with Ssequence a _ => a | _ => Sskip end) t1 le1 m1 out1 ->
        (m1 = m /\ out1 = Out_normal) \/ cannon_post m m1 k).
    { clear Hx. intros t1 le1 m1 out1 Hx. cbv [INT.f_interact_cannon_base fn_body] in Hx.
      seq_x Hx HG leA mA. apply set_inv in HG as (vG & _ & -> & -> & _).
      apply if_inv in Hx as (vb & bb & _ & _ & Hx). destruct bb.
      2: { apply skip_inv in Hx as (-> & _ & ->). left. auto. }
      right.
      match type of Hx with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
        assert (Lm1 : L ! INT._m = Some (Vptr bm Ptrofs.zero)) by (le_simp; exact Lm);
        assert (Lo1 : L ! INT._o = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))) by (le_simp; exact Lo);
        generalize dependent L end.
      intros le2 Hx Lm1 Lo1.
      seq_x Hx HSRH le3 m3.
      destruct (call1_id _ _ _ _ _ _ _ _ _ ki_srh Lm1 HI HSRH) as [-> ->]. clear HSRH.
      seq_x Hx HS1 le4 m4.
      destruct (st_raw _ _ _ _ tint 43 _ Mint32 k _ _ _ _ (IF.ufo_s lp H12) ltac:(cbn; tauto) eq_refl ltac:(lia) Hkr Lo1 HS1)
        as (-> & _ & w1a & w1 & _ & _ & S1).
      seq_x Hx HS2 le5 m5.
      destruct (st_mf _ _ _ IF.tObjx _ 120 Mint32 _ _ _ _ fo_io eq_refl ltac:(lia) Lm1 HS2) as (-> & _ & w2a & w2 & _ & _ & S2).
      seq_x Hx HS3 le6 m6.
      destruct (st_mf _ _ _ IF.tObjx _ 128 Mint32 _ _ _ _ fo_uo eq_refl ltac:(lia) Lm1 HS3) as (-> & _ & v3a & v3 & Ev3 & Ec3 & S3).
      apply ev_temp in Ev3. rewrite Lo1 in Ev3. injection Ev3 as <-. cbn in Ec3. injection Ec3 as <-.
      change (136 + 4 * 43) with 308 in S1.
      assert (U0 : Mem.unchanged_on (UC k) m m6).
      { refine (Mem.unchanged_on_trans _ _ m4 _ _ (Mem.unchanged_on_trans _ _ m5 _ _ _)).
        - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S1). intros i Hi (_ & N). apply N.
          cbn [size_chunk] in Hi. split; [ reflexivity | lia ].
        - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S2). cbn [size_chunk]. intros i Hi ([N | N] & _); [ exact (N eq_refl) | lia ].
        - apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S3). cbn [size_chunk]. intros i Hi ([N | N] & _); [ exact (N eq_refl) | lia ]. }
      assert (LU : Mem.load Mint32 m6 bm 128 = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT))))
        by (rewrite (Mem.load_store_same _ _ _ _ _ _ S3); reflexivity).
      assert (HC : forall t9 le9 m9 out9, exec_stmt function_entry2 ge empty_env le2 m6
          (Scall (Some INT._t'1) (Evar INT._set_mario_action (Tfunction [tptr IF.tMSx; tuint; tuint] tuint cc_default))
             [Etempvar INT._m (tptr IF.tMSx); Econst_int (Int.repr 4977) tint; Econst_int (Int.repr 0) tint]) t9 le9 m9 out9 ->
          cannon_post m m9 k).
      { intros tq leq mq outq HSMA.
        destruct (sma_call _ 4977 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) Lm1 HSMA) as (_ & U & LA).
        split; [ exact LA | split ].
        - refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ LU). cbn [size_chunk]. intros i Hi (_ & X). lia.
        - refine (Mem.unchanged_on_trans _ _ _ _ U0 (Mem.unchanged_on_implies _ _ _ _ U _)).
          intros b ofs ([N | N] & _) _ (E & X); [ exact (N E) | lia ]. }
      apply seq_inv in Hx as [(tq & leq & mq & tq2 & HSMA & Hr) | (HSMA & _)]; [ | exact (HC _ _ _ _ HSMA) ].
      apply ret_inv in Hr as (-> & _). exact (HC _ _ _ _ HSMA). }
    apply seq_inv in Hx as [(t1 & le1 & m1 & t2 & HX & Hr) | (HX & Hn)].
    - apply ret_inv in Hr as (-> & _). destruct (P1 _ _ _ _ HX) as [(E & _) | G]; [ left; exact E | right; exact G ].
    - destruct (P1 _ _ _ _ HX) as [(E & _) | G]; [ left; exact E | right; exact G ].
  Qed.

End IP.

(* ======================================================================= *)
(* 3. THE GRAB MEETS THE INVARIANT'S POLE CLAUSES (C15).                    *)
(* After pole_val's grab branch, with the pole a LOW pole (coll_pole_ok,    *)
(* C13) and pos[1] read at the call in [-11000, 1000000] (InRange's lower   *)
(* bound; the budget bounds it above): the action is GRAB_POLE_SLOW/FAST,   *)
(* usedObj = the pole, the pole is still low_pole_obj, used_apart,          *)
(* pole_pos_ok (oMarioPolePos = pos[1] -f -2739 is finite and >= -8261:     *)
(* C14's bound, now PROVED for the real store) and vel[1] = +0 <= 0.        *)
(* ======================================================================= *)
From Coq Require Import Reals Lra.
From Flocq Require Binary.
From SM64.Proofs Require Import WMotRWorld.
From SM64.Proofs Require WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require HeightFloatSteps FloorBound PoleFloat.

Lemma low_pole_base : forall base top, In (base, top) wmotr_low_pole_list -> base = -2739.
Proof.
  intros base top H. unfold wmotr_low_pole_list in H. rewrite WMotRLevel.pole_list_value in H.
  cbn in H. destruct H as [H | []]. injection H as <- _. reflexivity.
Qed.

Lemma pp_sub : forall p1, Binary.is_finite 24 128 p1 = true ->
  (-11000 <= Binary.B2R 24 128 p1 <= 1000000)%R ->
  Binary.is_finite 24 128 (Float32.sub p1 (Float32.of_int (Int.repr (-2739)))) = true
  /\ (-8261 <= Binary.B2R 24 128 (Float32.sub p1 (Float32.of_int (Int.repr (-2739)))))%R.
Proof.
  intros p1 F B.
  destruct (FloorBound.of_int_val (Int.repr (-2739))) as (Vb & Fb).
  { rewrite Int.signed_repr by (cbn; lia). apply Rabs_le. split; lra. }
  destruct (FloorBound.of_int_val (Int.repr 2000000)) as (Vc & Fc).
  { rewrite Int.signed_repr by (cbn; lia). apply Rabs_le. split; lra. }
  rewrite Int.signed_repr in Vb by (cbn; lia). rewrite Int.signed_repr in Vc by (cbn; lia).
  destruct (PoleFloat.f32_sub_dom p1 _ (Float32.of_int (Int.repr 2000000)) F Fb) as (V & Fq).
  { rewrite Vb, Vc. rewrite (Rabs_pos_eq (IZR 2000000)) by lra. apply Rabs_le. split; lra. }
  split; [ exact Fq | ]. rewrite V, Vb.
  pose proof (PoleFloat.rnd_ge_int (Binary.B2R 24 128 p1 - IZR (-2739)) (-8261) ltac:(lia) ltac:(lra)).
  lra.
Qed.

Theorem grab_used : forall bm pb km m m' k,
  pb <> bm -> 0 <= km < IF.NSL -> 0 <= k < IF.NSL -> k <> km ->
  grab_post bm pb km m m' k ->
  coll_pole_ok m pb (k * IF.SLOT) ->
  (forall p1, Mem.load Mfloat32 m bm 64 = Some (Vsingle p1) ->
     Binary.is_finite 24 128 p1 = true /\ (-11000 <= Binary.B2R 24 128 p1 <= 1000000)%R) ->
  Mem.load Mint32 m' bm MARIOOBJ_OFF = Some (Vptr pb (Ptrofs.repr (km * IF.SLOT))) ->
  (exists w, (w = 1049409 \/ w = 1049410) /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr w)))
  /\ Mem.load Mint32 m' bm USED_OFF = Some (Vptr pb (Ptrofs.repr (k * IF.SLOT)))
  /\ low_pole_obj m' pb (Ptrofs.unsigned (Ptrofs.repr (k * IF.SLOT)))
  /\ used_apart bm m' pb (Ptrofs.repr (k * IF.SLOT))
  /\ pole_pos_ok bm m' pb (Ptrofs.repr (k * IF.SLOT))
  /\ (forall v, Mem.load Mfloat32 m' bm 76 = Some (Vsingle v) -> (Binary.B2R 24 128 v <= 0)%R).
Proof.
  intros bm pb km m m' k Npb Hkm Hk Nk (w & Hw & (LA & _) & LU & LV & (p1 & oy & P1 & P2 & P3) & U) Hcp Hp1 Lmo.
  pose proof CollWalk.maxu as MX.
  assert (Uk : Ptrofs.unsigned (Ptrofs.repr (k * IF.SLOT)) = k * IF.SLOT)
    by (apply Ptrofs.unsigned_repr; rewrite MX; unfold IF.SLOT, IF.NSL in *; lia).
  assert (Ukm : Ptrofs.unsigned (Ptrofs.repr (km * IF.SLOT)) = km * IF.SLOT)
    by (apply Ptrofs.unsigned_repr; rewrite MX; unfold IF.SLOT, IF.NSL in *; lia).
  (* the pole's cells survive the grab: it writes only Mario's state and
     Mario's object's rawData[32..34] (k <> km) *)
  assert (Keep : forall d v, (d = O_POSY \/ d = HITBOX_DOWN_OFF \/ d = HITBOX_H_OFF) ->
      Mem.load Mfloat32 m pb (k * IF.SLOT + d) = Some v -> Mem.load Mfloat32 m' pb (k * IF.SLOT + d) = Some v).
  { intros d v Hd L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ L).
    intros i Hi. unfold UP. split; [ left; exact Npb | ]. intros (_ & Hr).
    unfold O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF, IF.SLOT, IF.NSL in *.
    cbn [size_chunk] in Hi. lia. }
  destruct Hcp as (base & top & Hin & C1 & C2 & C3).
  pose proof (low_pole_base _ _ Hin) as Eb. subst base.
  assert (Eoy : oy = Float32.of_int (Int.repr (-2739))).
  { unfold O_POSY, RAW_OFF in C1. replace (k * IF.SLOT + (136 + 4 * 7)) with (k * IF.SLOT + 164) in C1 by lia.
    rewrite P2 in C1. unfold f32z in C1. congruence. }
  subst oy.
  split; [ exists w; split; [ exact Hw | exact LA ] | ].
  split; [ exact LU | ].
  split.
  { rewrite Uk. apply coll_pole_iff. exists (-2739), top. split; [ exact Hin | ].
    split; [ exact (Keep O_POSY _ ltac:(tauto) C1) | ].
    split; [ exact (Keep HITBOX_DOWN_OFF _ ltac:(tauto) C2) | exact (Keep HITBOX_H_OFF _ ltac:(tauto) C3) ]. }
  split.
  { split; [ exact Npb | ]. intros mb mo L. rewrite Lmo in L. injection L as <- <-.
    right. rewrite Uk, Ukm. unfold OBJ_SPAN, IF.SLOT in *. lia. }
  split.
  { split; [ rewrite Uk; unfold Ptrofs.max_unsigned in MX; unfold OBJ_SPAN, IF.SLOT, IF.NSL in *; lia | ].
    intros mb mo L. rewrite Lmo in L. injection L as <- <-. split; [ reflexivity | ].
    exists (Float32.sub p1 (Float32.of_int (Int.repr (-2739)))). rewrite Ukm.
    unfold POLEPOS_OFF, RAW_OFF. replace (km * IF.SLOT + (136 + 4 * 34)) with (km * IF.SLOT + 272) by lia.
    split; [ exact P3 | ]. destruct (Hp1 p1 P1) as (F & B). exact (pp_sub p1 F B). }
  intros v L. rewrite LV in L. injection L as <-. change (Binary.B2R 24 128 Float32.zero) with 0%R. lra.
Qed.
