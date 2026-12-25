(* ====================================================================== *)
(* MvRun (GOAL 2): the moving-group handlers, walked on the link.         *)
(*                                                                        *)
(* The same walker and start state as the airborne cases, with            *)
(* KbRun.xcK's contracts and three more kinds (xcM): MvXc's five helpers, *)
(* mtxf_align_terrain_triangle (MvAlign, for align_with_floor; so         *)
(* sFloorAlignMatrix is a named global, MvKeep.gtabM), and find_floor     *)
(* with its height under an aligned name (padk).  perform_ground_step has *)
(* no contract: its real body is walked, all four quarter steps, the      *)
(* outcomes of each quarter step joined, m->wall kept apart.  Each        *)
(* outcome passes MvClass.mv_ok (a MoveChain from the grounded entry),    *)
(* MvKeep.fkT_ok (the world is kept; throwMatrix may point into the       *)
(* matrix), RetOk.ret_ok.  mv_kfinal is MvKeep.kfinalV, *)
(* which KbRow.kb_rowT takes.  The position box (BoxCheck) is not checked: *)
(* the moving rows do not claim it, and check_ledge_climb_down (walking)  *)
(* sets pos[0/2] 20 units off a wall.  A walk names its action, its       *)
(* handler, and the calls whose outcomes it joins (mg; mergeM is the      *)
(* usual set).  Nothing here is about the moving group: any grounded      *)
(* action's handler can be walked.  The walks are one file each (MvSk:    *)
(* act_slide_kick_slide).                                                 *)
(* ====================================================================== *)

From Coq Require Import List ZArith Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Generated Require mario_step mario mario_actions_airborne mario_actions_moving level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.SymJoin Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor MarioModel.MathGeomGated HeightInvariant HeightMoveCatalog WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import FloorHeight FloorExec AirXc AirRun AirWr WallExec AirMatch AirMove SmaXc AirSum FpuFloor FpWalk ExtInert FfClass AirStart FfKeepCheck RetOk FfRun WithGe KbRun.
From SM64.Proofs.WMotRRequiresA Require Import BoxCheck MvClass MvXc MvAlign MvKeep PoleXc.
From SM64.Proofs Require MtxfBody.
Import ListNotations.

Module MOV := mario_actions_moving.

(* st: pos[1] and floorHeight are kept whatever the outcome returns *)
Definition mvk_okS (st : bool) (acn : Z) (g : genv) (c : cpath) : bool :=
  mv_ok NBF (R0F g) (kvM acn g) RM RO kH (fst c)
  && fkT_ok NBF (R0F g) (kvM acn g) RM RO RLD RFA kS clokT (fst c)
  && ret_ok NBF (R0F g) (kvM acn g) RM (if st then (fst c, Sconst Vundef) else c).

Definition mvk_ok := mvk_okS false.

(* the airborne table, and the ground helpers' footprints *)
(* find_floor's height under a name rounded up to a multiple of 256: the
   paths of one quarter step give their hit the same name, so a later join
   keeps the chain of hits (MvClass.climb).  Only the height: the floor
   pointer keeps its own name (one name for every path's floor would keep
   the position terms whole, and their joins then never end) *)
Definition nxup (n : positive) : positive :=
  Pos.mul 256 (Pos.succ (Pos.div2 (Pos.div2 (Pos.div2 (Pos.div2
    (Pos.div2 (Pos.div2 (Pos.div2 (Pos.div2 n))))))))).
Definition ren (n h : positive) (f : fact) : fact :=
  match f with
  | Fuser k [Sfresh n'; ay] => if Pos.eqb k kH && Pos.eqb n n' then Fuser k [Sfresh h; ay] else f
  | _ => f
  end.
Definition alias (h : positive) (c : cpath) : cpath :=
  match c with
  | (g, Sfresh n) =>
      if Pos.leb (g_nx g) h
      then (mkg (g_sm g) (map (ren n h) (g_pc g)) (Pos.succ h) (g_loc g) (g_cl g), Sfresh h) else c
  | _ => c
  end.
Definition padk (k : xcontract) : xcontract :=
  fun a g => option_map (map (alias (nxup (Pos.add 32 (g_nx g))))) (k a g).

Definition xcM (acn : Z) (g : genv) (id : ident) : option xcontract :=
  if Pos.eqb id MOV._mtxf_align_terrain_triangle then Some (c_mtx NBF (R0F g) gtabM RFA RFI RMISS RCALLS) else
  if Pos.eqb id mario._set_mario_anim_with_accel then
    Some (c_smawa NBF (R0F g) gtabF (kvM acn g) RLD RBUF RIOM RMQ RRM kB) else
  if Pos.eqb id mario._is_anim_past_frame || Pos.eqb id mario._is_anim_at_end then Some xc_fresh else
  match mvfind g id with
  | Some ws => Some (c_wri NBF (R0F g) ws)
  | None => match xcK acn g id with
            | Some k => Some (if Pos.eqb id mario._find_floor then padk k else k)
            | None => None
            end
  end.

Lemma sok_up : forall nb n n' a, sok nb n a -> Ple n n' -> sok nb n' a.
Proof. intros nb n n' a [H1 H2] L. split; [exact (nlt_up _ _ _ H1 L) | exact H2]. Qed.

Lemma MM_up : forall ge nb R0 gt kv m0 uf gp E m g n', Ple (g_nx g) n' ->
  MMg ge nb R0 gt kv m0 uf gp E m g ->
  MMg ge nb R0 gt kv m0 uf gp E m (mkg (g_sm g) (g_pc g) n' (g_loc g) (g_cl g)).
Proof.
  intros ge nb R0 gt kv m0 uf gp E m g n' L (EO & NB & ENT & FR & VP & NX & PC & LOC & LINJ).
  unfold MMg; cbn [g_nx g_loc g_sm g_pc g_cl].
  split; [exact EO |]. split; [exact (Ple_trans _ _ _ NB L) |].
  split; [| split; [exact FR | split; [exact VP | split; [exact NX | split; [| split; [| exact LINJ]]]]]].
  - intros r o ch sv I. destruct (ENT r o ch sv I) as (IB & S & LD). split; [exact IB |].
    split; [exact (sok_up _ _ _ _ S L) | exact LD].
  - intros f I. destruct (PC f I) as (N & H). split; [| exact H].
    destruct f; cbn [fact_nlt] in *; try (eapply nlt_up; eassumption).
    eapply Forall_impl; [| exact N]. intros a Ha. eapply nlt_up; eassumption.
  - intros r I. destruct (LOC r I) as (A & B & C). split; [exact A |].
    split; [exact (Plt_Ple_trans _ _ _ B L) | exact C].
Qed.

Lemma alias_CM : forall ge nb R0 gt kv m0 uf gp E n0 gl m v h c,
  CM ge nb R0 gt kv m0 uf gp E n0 gl m v c -> CM ge nb R0 gt kv m0 uf gp E n0 gl m v (alias h c).
Proof.
  intros ge nb R0 gt kv m0 uf gp E n0 gl m v h [g r] H.
  destruct r as [ | | | | | n | | | | ]; try exact H.
  cbn [alias]. destruct (Pos.leb (g_nx g) h) eqn:Lb; [| exact H]. apply Pos.leb_le in Lb.
  destruct H as (E1 & X1 & M1 & D1 & S1 & P1 & GL).
  pose proof (MM_up _ _ _ _ _ _ _ _ _ _ _ h Lb M1) as M2.
  assert (VO : val_old gp v).
  { pose proof (proj1 M1) as (_ & _ & _ & _ & _ & A6). exact (A6 n v D1). }
  destruct (fresh_cm ge nb R0 gt kv (fun _ => None) (fun _ => false) m0 uf gp E1 m _ v M2 VO)
    as (E3 & X3 & M3 & D3 & S3 & P3 & GL3). cbn [g_nx gfresh g_sm g_pc g_loc g_cl] in *.
  assert (Nh : Plt n h) by exact (Plt_Ple_trans _ _ _ (proj1 S1) Lb).
  exists E3. split; [eapply Ext_trans; [exact X1 | exact X3 | exact (Ple_trans _ _ _ P1 Lb)] |].
  split; [| split; [exact D3 | split; [exact S3 | split; [exact (Ple_trans _ _ _ P1 (Ple_trans _ _ _ Lb (Ple_succ h))) | exact GL]]]].
  destruct M3 as (EO & NB & ENT & FR & VP & NX & PC & LOC & LINJ). cbn [g_nx gfresh g_sm g_pc g_loc g_cl] in *.
  split; [exact EO | split; [exact NB | split; [| split; [exact FR | split; [exact VP | split; [exact NX | split; [| split; [exact LOC | exact LINJ]]]]]]]].
  - intros r o ch sv I. destruct (ENT r o ch sv I) as (IB & R). split; [exact IB | exact R].
  - intros f I. cbn [g_pc g_nx] in *. apply in_map_iff in I as (f0 & <- & I). pose proof (PC f0 I) as F0.
    destruct f0 as [ | | | k args]; try exact F0. cbn [ren].
    destruct args as [| [ | | | | | n' | | | | ] [| ay [| ? ?]]]; try exact F0.
    destruct (Pos.eqb k kH && Pos.eqb n n') eqn:Q; [| exact F0].
    apply andb_true_iff in Q as [_ Q]. apply Pos.eqb_eq in Q. subst n'.
    destruct F0 as (N0 & H0). split.
    + inversion N0; subst. constructor; [unfold Plt; cbn [nlt]; unfold Plt; lia | assumption].
    + cbn [fact_holds map] in H0 |- *. replace (den ge m0 E3 (Sfresh h)) with (den ge m0 E3 (Sfresh n)); [exact H0 |].
      rewrite D3. cbn [den] in D1 |- *. destruct (X3 n Nh) as (_ & _ & ->). exact D1.
Qed.

Definition mergeM (id : ident) : bool :=
  mergeK id || Pos.eqb id mario_step._perform_ground_quarter_step
  || Pos.eqb id MOV._update_sliding || Pos.eqb id MOV._update_sliding_angle
  || Pos.eqb id mario._resolve_and_return_wall_collisions.

(* mg: the calls whose outcomes are joined; pcx: more start facts *)
Definition g0M (pcx : list fact) (g : genv) : gst := mkg nil ((pcx ++ pc0F g) ++ box_facts kX (mario_box_cells RM)) NBF nil nil.

(* anim_and_audio_for_walk loops on m->actionTimer until a speed range
   matches; the speeds are symbolic, so round by round it never ends.  Its
   loop runs once from the state its rounds can change (walkh): the timer,
   an integer; the sounds, particles, animation and pitch cells; the
   collision counters *)
Definition walkh : jhav :=
  mkjh [(RM, 26, Mint16unsigned)]
    ([(RM, 8, Mint32); (RO, 56, Mint16signed); (RO, 58, Mint16signed); (RO, 60, Mint32);
      (RO, 64, Mint16signed); (RO, 66, Mint16signed); (RO, 68, Mint16signed); (RO, 70, Mint16signed);
      (RO, 72, Mint16signed); (RO, 74, Mint16signed); (RLD, 4, Mint16signed); (RLD, 6, Mint16signed);
      (RFI, 0, Mint16signed); (RMISS, 0, Mint16signed); (RMISS, 2, Mint16signed); (RCALLS, 0, Mint16signed)])
    [RBUF; RIOM; RMQ; RRM; RSR; RSRC].
(* what keeps paths apart in jx's joins: pos[1], floorHeight, gfx.pos[1]
   and the chain of floor hits (kH) below them.  A join would give two
   chains one new name, and MvClass.climb would lose the way to the entry *)
Fixpoint hits (n : nat) (pc : list fact) (s : sval) : list fact :=
  match n with
  | O => nil
  | S n' => flat_map (fun f => match f with
      | Fuser k [a; c] => if Pos.eqb k kH && sveqb a s then f :: hits n' pc c else nil
      | _ => nil end) pc
  end.
Definition jkJ (acn : Z) (g : genv) (gs : gst) : list fact :=
  flat_map (fun k : positive * Z => match sload NBF (R0F g) (kvM acn g) gs (fst k) (snd k) Mfloat32 with
    | Some s => Fuser kH [s] :: hits 4 (g_pc gs) s | None => nil end) [(RM, 64); (RM, 112); (RO, 36)].
Definition c_walk (acn : Z) (g : genv) : xcontract := fun args gs =>
  jx_call g NBF (R0F g) gtabM (kvM acn g) (xcM acn g) (jkI g) (fun _ => true) true 3000 (jkJ acn g) (Some walkh) gs
    (Internal MOV.f_anim_and_audio_for_walk) args.
Definition xcW (acn : Z) (g : genv) (id : ident) : option xcontract :=
  if Pos.eqb id MOV._anim_and_audio_for_walk then Some (c_walk acn g) else xcM acn g id.

(* helpers with their real bodies, walked like the handler itself: joined
   after each statement.  SymExec2 alone joins only at a call's end, so a
   long helper's independent branches would multiply inside it *)
Definition jhelp : Type := list (ident * function).
Definition jfind (js : jhelp) (id : ident) : option function :=
  option_map snd (find (fun x : ident * function => Pos.eqb (fst x) id) js).
Definition jhelp_ok (js : jhelp) : Prop := forall id f, In (id, f) js ->
  forall lp, linked12 lp -> forall fd, sfun_lookup (globalenv lp) id = Some fd -> fd = Internal f.
Lemma jfind_in : forall js id f, jfind js id = Some f -> In (id, f) js.
Proof.
  intros js id f H. unfold jfind in H. destruct (find _ js) as [[i f'] |] eqn:F; [| discriminate H].
  injection H as ->. apply find_some in F as (I & E). apply Pos.eqb_eq in E. cbn in E. subst i. exact I.
Qed.
Definition c_help (mg : ident -> bool) (acn : Z) (g : genv) (f : function) : xcontract := fun args gs =>
  jx_call g NBF (R0F g) gtabM (kvM acn g) (xcW acn g) (jkI g) mg true 3000 (jkJ acn g) None gs (Internal f) args.
Definition xcJ (js : jhelp) (mg : ident -> bool) (acn : Z) (g : genv) (id : ident) : option xcontract :=
  match jfind js id with Some f => Some (c_help mg acn g f) | None => xcW acn g id end.

(* j = Some js: also join after each statement of the handler (SymJoin) and
   of the helpers js, and use c_walk *)
Definition mv_run (j : option jhelp) (pcx : list fact) (mg : ident -> bool) (acn : Z) (g : genv) (fK : function)
    : option (list cpath) :=
  match j with
  | Some js => jx_call g NBF (R0F g) gtabM (kvM acn g) (xcJ js mg acn g) (jkI g) mg true 3000 (jkJ acn g) None (g0M pcx g)
              (Internal fK) argsF
  | None => sx_call g NBF (R0F g) gtabM (kvM acn g) (xcM acn g) (jkI g) mg true 3000 (g0M pcx g)
         (Internal fK) argsF
  end.
Definition mv_walkX (j : option jhelp) (pcx : list fact) (st : bool) (mg : ident -> bool) (acn : Z) (fK : function) : bool :=
  with_ge ge12 false (fun g =>
    match mv_run j pcx mg acn g fK with
    | Some cs => forallb (mvk_okS st acn g) cs
    | None => false end).
(* m->actionTimer holds an integer at entry (read_cells) *)
Definition tmpcx : list fact := [Fbits (Sinit RM 26 Mint16unsigned) Int.zero].
(* a notation: as a constant, matching it against mv_walkX unfolds the walk *)
Notation mv_walk := (mv_walkX None tmpcx false).

(* several walks in one file, for one run of ge12 (about five minutes) *)
Definition wk : Type := (option jhelp * (ident -> bool) * Z * function)%type.
Definition mv_walks (l : list wk) : bool :=
  with_ge ge12 false (fun g => forallb (fun w : wk => let '(j, mg, acn, fK) := w in
    match mv_run j tmpcx mg acn g fK with
    | Some cs => forallb (mvk_okS false acn g) cs
    | None => false end) l).
Lemma mv_walks_in : forall l, mv_walks l = true ->
  forall j mg acn fK, In (j, mg, acn, fK) l -> mv_walkX j tmpcx false mg acn fK = true.
Proof.
  unfold mv_walks, mv_walkX, with_ge. intros l H j mg acn fK I.
  destruct ge12 as [g |]; [| discriminate H].
  exact (proj1 (forallb_forall _ _) H _ I).
Qed.

Lemma dm_smawa_mv : (prog_defmap mario.prog) ! mario._set_mario_anim_with_accel
  = Some (Gfun (Internal mario.f_set_mario_anim_with_accel)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ipf_mv : (prog_defmap mario.prog) ! mario._is_anim_past_frame
  = Some (Gfun (Internal mario.f_is_anim_past_frame)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_iae_mv : (prog_defmap mario.prog) ! mario._is_anim_at_end
  = Some (Gfun (Internal mario.f_is_anim_at_end)).
Proof. vm_compute. reflexivity. Qed.

Lemma dm_walk_mv : (prog_defmap MOV.prog) ! MOV._anim_and_audio_for_walk
  = Some (Gfun (Internal MOV.f_anim_and_audio_for_walk)).
Proof. vm_compute. reflexivity. Qed.

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.

Variable j : option jhelp.
Variable mg : ident -> bool.
Variable acn : Z.
Variable fK : function.
Variable pcx : list fact.
Variable st : bool.
Hypothesis Hnx : forall f, In f pcx -> fact_nlt NBF f.
Hypothesis Hjs : forall js, j = Some js -> jhelp_ok js.
Hypothesis Hwalk : mv_walkX j pcx st mg acn fK = true.
(* a grounded action at any state, other than ACT_LEDGE_GRAB *)
Hypothesis Hgnd : forall st, mode_of_action (Int.repr acn) st = M_Ground.
Hypothesis Hnl : Int.repr acn <> ACT_LEDGE_GRAB.

Theorem xcM_sound : forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall id k args g cps fd E m vargs t m' vres,
  xcM acn G id = Some k -> k args g = Some cps -> sfun_lookup G id = Some fd ->
  MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m fd vargs t m' vres ->
  exists c, In c cps /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV.
  unfold xcM in Hx. destruct (Pos.eqb id MOV._mtxf_align_terrain_triangle) eqn:Emx.
  { apply Pos.eqb_eq in Emx. subst id. injection Hx as <-.
    pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_math lp H12) MtxfBody.mu_dm_mtxf) Hl) as ->.
    exact (c_mtx_sound lp H12 Hsq NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO
             (fun gg b Hs => Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) HGN)
             RFA RFI RMISS RCALLS args g cps E m vargs t m' vres Hk MM HA EV). }
  pose proof (proj1 (proj2 MM)) as Lnx. pose proof (MM_F _ _ _ _ _ _ _ _ _ _ MM) as MF.
  destruct (Pos.eqb_spec id mario._set_mario_anim_with_accel) as [-> | _].
  { injection Hx as <-.
    pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_smawa_mv) Hl) as ->.
    destruct (c_smawa_sound lp H12 Hdma NBF (R0F G) gtabF (kvM acn G) m0 (ufF G m0 gp) gp GPO MC RLD RBUF RIOM RMQ RRM kB
                (uf_kB_k lp m0 gp) args g cps E m vargs t m' vres Hk MF HA EV) as (c & I & C).
    exists c. split; [exact I | exact (CM_M _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lnx MM _ C)]. }
  destruct (Pos.eqb_spec id mario._is_anim_past_frame) as [-> | _].
  { injection Hx as <-.
    pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_ipf_mv) Hl) as ->.
    destruct (past_frame_value_contract _ _ _ _ _ _ EV) as (-> & i & ->).
    exact (xc_fresh_sound G NBF (R0F G) gtabM (kvM acn G) (fun _ => None) (fun _ => false) m0 (ufF G m0 gp) gp
             E m g (Vint i) args cps Hk MM I). }
  destruct (Pos.eqb_spec id mario._is_anim_at_end) as [-> | _]; cbn [orb] in Hx.
  { injection Hx as <-.
    pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mario lp H12) dm_iae_mv) Hl) as ->.
    destruct (anim_end_value_contract _ _ _ _ _ _ EV) as (-> & i & ->).
    exact (xc_fresh_sound G NBF (R0F G) gtabM (kvM acn G) (fun _ => None) (fun _ => false) m0 (ufF G m0 gp) gp
             E m g (Vint i) args cps Hk MM I). }
  destruct (mvfind G id) as [ws |] eqn:Hf.
  - injection Hx as <-. destruct (mvfind_spec lp H12 id ws fd Hf Hl) as (f & -> & SP & ND).
    exact (c_wri_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO ws f args g cps E m vargs t m' vres
             ND SP Hk MM HA EV).
  - destruct (xcK acn G id) as [k0 |] eqn:Hx0; [| discriminate Hx].
    destruct (Pos.eqb id mario._find_floor); injection Hx as <-.
    2: { destruct (xcK_sound lp H12 Hdma Hsq Hsqf acn m0 gp GPO MC FD id k0 args g cps fd E m vargs t m' vres
             Hx0 Hk Hl (MM_kv _ _ _ _ _ _ _ _ _ _ _ _ (incl_appl _ (incl_refl _)) MF) HA EV) as (c & I & C).
         exists c. split; [exact I | exact (CM_M _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lnx MM _ (CM_kv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lnx (incl_appl _ (incl_refl _)) MF _ C))]. }
    unfold padk in Hk. destruct (k0 args g) as [cps0 |] eqn:Hk0; [| discriminate Hk]. injection Hk as <-.
    destruct (xcK_sound lp H12 Hdma Hsq Hsqf acn m0 gp GPO MC FD id k0 args g cps0 fd E m vargs t m' vres
             Hx0 Hk0 Hl (MM_kv _ _ _ _ _ _ _ _ _ _ _ _ (incl_appl _ (incl_refl _)) MF) HA EV) as (c & I & C).
    eexists. split; [exact (in_map _ _ _ I) | exact (CM_M _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lnx MM _ (alias_CM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (CM_kv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lnx (incl_appl _ (incl_refl _)) MF _ C)))].
Qed.

Theorem xcW_sound : forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall id k args g cps fd E m vargs t m' vres,
  xcW acn G id = Some k -> k args g = Some cps -> sfun_lookup G id = Some fd ->
  MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m fd vargs t m' vres ->
  exists c, In c cps /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV.
  unfold xcW in Hx. destruct (Pos.eqb_spec id MOV._anim_and_audio_for_walk) as [-> | _].
  - injection Hx as <-.
    pose proof (sfun_res _ _ _ _ (res_link lp _ _ _ (linked12_LO_mov lp H12) dm_walk_mv) Hl) as ->.
    exact (jx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcM acn G) (jkI G) (fun _ => true) true 3000 (jkJ acn G) (Some walkh)
             m0 (ufF G m0 gp) gp GPO MC (xcM_sound m0 gp GPO MC FD HGN) g _ args cps E m vargs t m' vres Hk MM HA EV).
  - exact (xcM_sound m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV).
Qed.

Theorem xcJ_sound : forall (js : jhelp), jhelp_ok js -> forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data G m0 -> Ple (Genv.genv_next G) (Mem.nextblock m0) ->
  forall id k args g cps fd E m vargs t m' vres,
  xcJ js mg acn G id = Some k -> k args g = Some cps -> sfun_lookup G id = Some fd ->
  MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m fd vargs t m' vres ->
  exists c, In c cps /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros js Hj m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV.
  unfold xcJ in Hx. destruct (jfind js id) as [f |] eqn:Hf.
  - injection Hx as <-. pose proof (Hj _ _ (jfind_in _ _ _ Hf) lp H12 _ Hl) as ->.
    exact (jx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcW acn G) (jkI G) mg true 3000 (jkJ acn G) None
             m0 (ufF G m0 gp) gp GPO MC (xcW_sound m0 gp GPO MC FD HGN) g _ args cps E m vargs t m' vres Hk MM HA EV).
  - exact (xcW_sound m0 gp GPO MC FD HGN id k args g cps fd E m vargs t m' vres Hx Hk Hl MM HA EV).
Qed.

Lemma mvcheck_lp : exists cs,
  mv_run j pcx mg acn G fK = Some cs
  /\ forall c, In c cs -> mvk_okS st acn G c = true.
Proof.
  pose proof Hwalk as W. unfold mv_walkX, with_ge in W. rewrite (ge12_ok lp H12) in W.
  exact (consume _ (mvk_okS st acn G) W).
Qed.

(* THE THEOREM: every execution of the case's real handler from a memory
   the start state describes is a MoveChain of Phi's cells *)
Theorem mv_kfinal : kfinalV lp (kvM acn G) pcx st False fK.
Proof.
  intros m0 gp GPO MC FD HGN E t m' vres c0 EO PC PX EV RC Hb FRO.
  destruct mvcheck_lp as (cs & RUN & W).
  assert (MM0 : MMg G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E m0 (g0M pcx G)).
  { apply MMg_init; [exact EO | apply Ple_refl |].
    apply (box_start G (R0F G) m0 _ E kX _ (ufF_kXo G m0 gp)); [| exact mbc_nlt | exact (mario_entry_box _ _ _ _ _ _ _ _ RM EO eq_refl)].
    intros f Hf. apply in_app_or in Hf as [Hf | Hf];
      [split; [exact (Hnx f Hf) | exact (PX f Hf)] | split; [exact (pc0F_nlt_k lp f Hf) | exact (PC f Hf)]]. }
  assert (ARGS : Forall2 (fun a v => den G m0 E a = Some v /\ sok NBF (g_nx (g0M pcx G)) a) argsF
                   [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)]).
  { constructor; [| constructor].
    split; [reflexivity |]. cbn [sok nlt g0M g_nx]. split; [unfold Plt, Pos.lt; reflexivity | exact Logic.I]. }
  assert (OUT : exists c, In c cs /\ CM G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp E
            (g_nx (g0M pcx G)) (g_loc (g0M pcx G)) m' vres c).
  { unfold mv_run in RUN. destruct j as [js |].
    - exact (jx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcJ js mg acn G) (jkI G) mg true 3000 (jkJ acn G) None
               m0 (ufF G m0 gp) gp GPO MC (xcJ_sound js (Hjs js eq_refl) m0 gp GPO MC FD HGN)
               (g0M pcx G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV).
    - exact (sx_call_sound G NBF (R0F G) gtabM (kvM acn G) (xcM acn G) (jkI G) mg true m0 (ufF G m0 gp) gp
               GPO MC (xcM_sound m0 gp GPO MC FD HGN)
               3000 (g0M pcx G) _ argsF cs E m0 _ t m' vres RUN MM0 ARGS EV). }
  destruct OUT as (c & Hin & CMc).
  destruct c as [gs r]. destruct CMc as (E' & X & MM & DR & _).
  pose proof (W _ Hin) as OK. unfold mvk_okS in OK. cbn [fst] in OK.
  apply andb_true_iff in OK as [OK RT]. apply andb_true_iff in OK as [OK FK].
  exists E', gs. split; [exact X | split; [exact (MM_F _ _ _ _ _ _ _ _ _ _ MM) | split; [exact FK |]]].
  split; [intros [] |].
  destruct EO as (_ & _ & _ & GT & KV & _).
  destruct (GT level_update._gMarioStates RM eq_refl) as (_ & HbM & _).
  destruct (X RM ltac:(vm_compute; reflexivity)) as (BM & BaM & _).
  destruct (X RO ltac:(vm_compute; reflexivity)) as (BO & BaO & _).
  assert (HO0 : Mem.load Mint32 m0 (e_blk E' RM) oMO = Some (Vptr (e_blk E' RO) (e_base E' RO))).
  { destruct (KV RM (AirRun.fo G mario._MarioState mario._marioObj) Mint32 (Sptr RO Ptrofs.zero))
      as (_ & _ & L); [unfold kvM, kvK; cbn [app]; left; reflexivity |].
    rewrite BM, BaO, BO. rewrite (proj1 (layout_lp lp H12)) in L.
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    cbn [SymExec2.den] in L. rewrite Ptrofs.add_zero in L. exact L. }
  split; [rewrite <- BM; destruct st;
          [exact (ret_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO RM E' m' gs MM
                    ltac:(rewrite BaM; exact HbM) (Sconst Vundef) Vundef eq_refl RT)
          | exact (ret_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO RM E' m' gs MM
                     ltac:(rewrite BaM; exact HbM) r vres DR RT)] |].
  assert (Hact0 : c_action c0 = Int.repr acn).
  { destruct (KV RM 12%Z Mint32 (Sconst (Vint (Int.repr acn)))) as (_ & _ & L);
      [unfold kvM, kvK; cbn [app]; right; left; reflexivity |].
    unfold addr in L. rewrite HbM, Ptrofs.unsigned_zero, Z.add_0_l in L.
    destruct RC as (HA & _). change OFS_ACTION with 12%Z in HA. rewrite HA in L. cbn [den] in L.
    injection L as ->. reflexivity. }
  assert (GR : grounded c0).
  { split; [unfold mode_of; rewrite Hact0; exact (Hgnd _) |]. split; [rewrite Hact0; exact Hnl | exact Hb]. }
  rewrite <- BM in RC |- *.
  exact (mv_sound G NBF (R0F G) gtabM (kvM acn G) m0 (ufF G m0 gp) gp GPO RM RO kH
           (uf_kH_out_k lp m0 gp) FD E' m' gs MM ltac:(rewrite BaM; exact HbM) c0 RC GR FRO HO0 OK).
Qed.
End LP.
