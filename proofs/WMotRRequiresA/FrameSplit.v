(* ======================================================================= *)
(* FrameSplit: GOAL 2's frame rows, split at execute_mario_action's calls. *)
(*                                                                         *)
(* HeightFrame used to assume three whole-frame rows: one real             *)
(* execute_mario_action keeps the action in R_noA, keeps the WMotR world,  *)
(* and moves Mario's cells by a MoveChain.  The body of                    *)
(* execute_mario_action (generated/mario.v) is a fixed sequence of calls   *)
(* (FrameCalls.cl computes them: 17 `f(gMarioState)` calls, 5 others) and  *)
(* two stores to Mario's object.  This file proves the three frame facts   *)
(* from one row per call, and proves the two stores itself:                *)
(*   seg_call / seg_any   each call keeps the frame world (fworld) and      *)
(*                        moves the cells by a MoveChain                    *)
(*   mem_ok at each call  GOAL 1's per-call result (frame_call_ok_linked12) *)
(*   the two stores       proved here (flags, oInteractStatus = 0)          *)
(* The per-call rows are what later walks discharge one by one (the        *)
(* airborne dispatcher first: act_freefall is FfRun.ff_move).              *)
(*                                                                         *)
(* THE STAGED SPLIT (frame_stage, 2026-10-21; the spine uses it).  The     *)
(* body is read off the generated AST in order (ema_split, body_shape):    *)
(* flags, reset_bodystate, update_mario_inputs, handle_special_floors,     *)
(* process_interactions, the floor-NULL return, the dispatch loop, the     *)
(* post-action calls.  The rows (seg_call_rows_fr) carry the dispatch's    *)
(* floor refresh (FfWorld.fresh): update_mario_inputs leaves it           *)
(* fresh, the two calls after it keep it, and each dispatcher, entered     *)
(* fresh-when-airborne, returns 0 (inLoop = 0: the loop ends) or leaves it *)
(* fresh-when-airborne (the loop goes on, with no new refresh).  The loop  *)
(* invariant J is proved over the real `while (inLoop) switch ...`.        *)
(* The other calls are collected path-sensitively (clw, 2026-10-23).     *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Relations Rdefinitions.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory
  Globalenvs Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario level_update.
From SM64.Proofs Require Import Flying Taint ActionValue ActionValueFrame
  RealFrameValue RealFrameLinked AGates SymbolicLinking.
From SM64.Proofs Require Import CensusV2 EngineV2Consumer.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld
  NoAActions FrameCalls.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep.
From SM64.Proofs.WMotRRequiresA Require Import CollSlots MarioFoot.
From SM64.Proofs Require Import Generic.ClosedMem.
Import ListNotations.

Definition tyMSp : type := tptr (Tstruct mario._MarioState noattr).

(* the obligations of the real body, computed from the generated AST *)
Definition ema_obls : list obl :=
  match cl mario._gMarioState tyMSp (fn_body mario.f_execute_mario_action) with
  | Some l => l
  | None => []
  end.

Lemma ema_cl : cl mario._gMarioState tyMSp (fn_body mario.f_execute_mario_action) = Some ema_obls.
Proof.
  unfold ema_obls.
  destruct (cl mario._gMarioState tyMSp (fn_body mario.f_execute_mario_action)) eqn:E.
  - reflexivity.
  - vm_compute in E. discriminate E.
Qed.

Definition ema_calls : list ident :=
  flat_map (fun o => match o with OCall f => [f] | _ => [] end) ema_obls.

Lemma ema_calls_root : forallb (fun f => mem_id f root_called_ids) ema_calls = true.
Proof. vm_compute. reflexivity. Qed.

Definition ema_anys : list (ident * type * list expr) :=
  flat_map (fun o => match o with OAny f fty al => [(f, fty, al)] | _ => [] end) ema_obls.

Definition ema_blks : list statement :=
  flat_map (fun o => match o with OBlk s => [s] | _ => [] end) ema_obls.

Definition not_ms_head (tl : list type) : bool :=
  match tl with
  | Tpointer (Tstruct sid _) _ :: _ => negb (Pos.eqb sid mario._MarioState)
  | _ => true
  end.

Definition any_chk (x : ident * type * list expr) : bool :=
  match x with
  | (f, fty, _) =>
      match classify_fun fty with
      | fun_case_f tl r c =>
          mem_id f root_called_ids && negb (is_wty (Tfunction tl r c)) && not_ms_head tl
      | _ => false
      end
  end.

Lemma ema_anys_ok : forallb any_chk ema_anys = true.
Proof. vm_compute. reflexivity. Qed.

Lemma marg_exempt_of : forall fd tl r c,
  type_of_fundef fd = Tfunction tl r c -> not_ms_head tl = true -> marg_exempt fd = true.
Proof.
  intros fd tl r c Ht Hn. destruct fd as [f | ef targs tres cc]; [| reflexivity].
  cbn in Ht. unfold type_of_function in Ht. injection Ht as Htl _ _. subst tl.
  unfold marg_exempt. destruct (fn_params f) as [| [id ty] ps]; [reflexivity |].
  cbn in Hn |- *. destruct ty as [| | | | t0 a0 | | | | ]; try reflexivity.
  destruct t0; try reflexivity. exact Hn.
Qed.

Lemma exprlist_sub32 : forall ge e le m al tl vargs,
  eval_exprlist ge e le m al tl vargs -> forallb sub32i tl = true ->
  Forall (fun v => exists n, v = Vint n) vargs.
Proof.
  intros ge e le m al tl vargs H. induction H; intros Hs; [constructor |].
  cbn in Hs. apply andb_prop in Hs. destruct Hs as (Ha & Hb).
  constructor; [| exact (IHeval_exprlist Hb)].
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => exact (sem_cast_sub32i_vint _ _ _ _ _ Ha Hc) end.
Qed.

(* ---- the body's two store blocks (the text of generated/mario.v, tied to
   the body by ema_blks_eq) ---- *)
Definition blk_flags_t : statement :=
  (Ssequence (Sset mario._t'48 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr)))) (Ssequence (Sset mario._t'49 (Efield (Ederef (Etempvar mario._t'48 (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._marioObj (tptr (Tstruct mario._Object noattr)))) (Ssequence (Sset mario._t'50 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr)))) (Ssequence (Sset mario._t'51 (Efield (Ederef (Etempvar mario._t'50 (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._marioObj (tptr (Tstruct mario._Object noattr)))) (Ssequence (Sset mario._t'52 (Efield (Efield (Efield (Efield (Ederef (Etempvar mario._t'51 (tptr (Tstruct mario._Object noattr))) (Tstruct mario._Object noattr)) mario._header (Tstruct mario._ObjectNode noattr)) mario._gfx (Tstruct mario._GraphNodeObject noattr)) mario._node (Tstruct mario._GraphNode noattr)) mario._flags tshort)) (Sassign (Efield (Efield (Efield (Efield (Ederef (Etempvar mario._t'49 (tptr (Tstruct mario._Object noattr))) (Tstruct mario._Object noattr)) mario._header (Tstruct mario._ObjectNode noattr)) mario._gfx (Tstruct mario._GraphNodeObject noattr)) mario._node (Tstruct mario._GraphNode noattr)) mario._flags tshort) (Ebinop Oand (Etempvar mario._t'52 tshort) (Eunop Onotint (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr 4) tint) tint) tint) tint))))))).

Definition blk_status_t : statement :=
  (Ssequence (Sset mario._t'12 (Evar mario._gMarioState (tptr (Tstruct mario._MarioState noattr)))) (Ssequence (Sset mario._t'13 (Efield (Ederef (Etempvar mario._t'12 (tptr (Tstruct mario._MarioState noattr))) (Tstruct mario._MarioState noattr)) mario._marioObj (tptr (Tstruct mario._Object noattr)))) (Sassign (Ederef (Ebinop Oadd (Efield (Efield (Ederef (Etempvar mario._t'13 (tptr (Tstruct mario._Object noattr))) (Tstruct mario._Object noattr)) mario._rawData (Tunion mario.__764 noattr)) mario._asS32 (tarray tint 80)) (Econst_int (Int.repr 43) tint) (tptr tint)) tint) (Econst_int (Int.repr 0) tint)))).

Lemma ema_blks_eq : ema_blks = [blk_flags_t; blk_status_t].
Proof. vm_compute. reflexivity. Qed.

(* field offsets in mario.prog's own composite env: a small readback.
   Stated over an abstract env and instantiated, so no proof term ever
   reduces a concrete composite env (coq-perf trap). *)
Definition fo_of (env : composite_env) (sid f : ident) : option (Z * bitfield) :=
  match env ! sid with
  | Some co =>
      if complete_members env (co_members co) then
        match field_offset env f (co_members co) with
        | Errors.OK d => Some d | Errors.Error _ => None end
      else None
  | None => None
  end.

Definition ufo_of (env : composite_env) (sid f : ident) : option (Z * bitfield) :=
  match env ! sid with
  | Some co =>
      if complete_members env (co_members co) then
        match union_field_offset env f (co_members co) with
        | Errors.OK d => Some d | Errors.Error _ => None end
      else None
  | None => None
  end.

Lemma fo_of_ext : forall (envm envl : composite_env) sid f co d,
  (forall id c, envm ! id = Some c -> envl ! id = Some c) ->
  fo_of envm sid f = Some d -> envl ! sid = Some co ->
  field_offset envl f (co_members co) = Errors.OK d.
Proof.
  intros envm envl sid f co d Hext Hm Hco. unfold fo_of in Hm.
  destruct (envm ! sid) as [co0|] eqn:E; [| discriminate Hm].
  destruct (complete_members envm (co_members co0)) eqn:Ec; [| discriminate Hm].
  destruct (field_offset envm f (co_members co0)) eqn:Ef; [| discriminate Hm].
  injection Hm as <-.
  rewrite (Hext _ _ E) in Hco. injection Hco as <-.
  rewrite (field_offset_stable envm envl Hext f _ Ec). exact Ef.
Qed.

Lemma ufo_of_ext : forall (envm envl : composite_env) sid f co d,
  (forall id c, envm ! id = Some c -> envl ! id = Some c) ->
  ufo_of envm sid f = Some d -> envl ! sid = Some co ->
  union_field_offset envl f (co_members co) = Errors.OK d.
Proof.
  intros envm envl sid f co d Hext Hm Hco. unfold ufo_of in Hm.
  destruct (envm ! sid) as [co0|] eqn:E; [| discriminate Hm].
  destruct (complete_members envm (co_members co0)) eqn:Ec; [| discriminate Hm].
  destruct (union_field_offset envm f (co_members co0)) eqn:Ef; [| discriminate Hm].
  injection Hm as <-.
  rewrite (Hext _ _ E) in Hco. injection Hco as <-.
  rewrite (union_field_offset_stable envm envl Hext f _ Ec). exact Ef.
Qed.

Notation mario_fo := (fo_of (prog_comp_env mario.prog)).
Notation mario_ufo := (ufo_of (prog_comp_env mario.prog)).

Lemma mario_offsets :
  mario_fo mario._Object mario._header = Some (0, Full)
  /\ mario_fo mario._ObjectNode mario._gfx = Some (0, Full)
  /\ mario_fo mario._GraphNodeObject mario._node = Some (0, Full)
  /\ mario_fo mario._GraphNode mario._flags = Some (2, Full)
  /\ mario_fo mario._Object mario._rawData = Some (136, Full)
  /\ mario_ufo mario.__764 mario._asS32 = Some (0, Full).
Proof. vm_compute. repeat split. Qed.


(* ======================================================================= *)
(* THE STAGED BODY (for the dispatch's floor refresh).  The body is, in    *)
(* order: the flags block, mario_reset_bodystate, update_mario_inputs      *)
(* (the floor refresh), mario_handle_special_floors,                       *)
(* mario_process_interactions, the floor-NULL return, the dispatch loop    *)
(* `while (inLoop) switch (action & 0x1C0) { case k: inLoop = disp_k(m);   *)
(* break; ... }`, and the post-action calls.  The pieces are read off the  *)
(* generated body (ema_split); body_shape checks the split by computation. *)
(* ======================================================================= *)
Record ema_pieces : Type := mkPieces {
  p_a0 : statement; p_s8 : statement; p_s9 : statement; p_e9 : expr;
  p_fl : statement; p_rs : statement; p_u : statement; p_h : statement; p_mp : statement;
  p_fc : statement; p_ei : expr; p_lb : statement; p_suf : statement; p_r0 : statement }.

Definition ema_split (s : statement) : option ema_pieces :=
  match s with
  | Ssequence a0 (Ssequence (Ssequence s8 (Ssequence s9 (Sifthenelse e9
      (Ssequence fl (Ssequence rs (Ssequence u (Ssequence h (Ssequence mp (Ssequence fc
         (Ssequence (Sloop (Ssequence (Sifthenelse ei Sskip Sbreak) lb) Sskip) suf)))))))
      Sskip))) r0) => Some (mkPieces a0 s8 s9 e9 fl rs u h mp fc ei lb suf r0)
  | _ => None
  end.

Definition EP : ema_pieces :=
  match ema_split (fn_body mario.f_execute_mario_action) with
  | Some p => p
  | None => mkPieces Sskip Sskip Sskip (Etempvar 1%positive tint) Sskip Sskip Sskip Sskip Sskip Sskip
              (Etempvar 1%positive tint) Sskip Sskip Sskip
  end.

Lemma body_shape : fn_body mario.f_execute_mario_action =
  Ssequence (p_a0 EP) (Ssequence (Ssequence (p_s8 EP) (Ssequence (p_s9 EP) (Sifthenelse (p_e9 EP)
    (Ssequence (p_fl EP) (Ssequence (p_rs EP) (Ssequence (p_u EP) (Ssequence (p_h EP)
      (Ssequence (p_mp EP) (Ssequence (p_fc EP)
         (Ssequence (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip) (p_suf EP))))))))
    Sskip))) (p_r0 EP)).
Proof. vm_compute. reflexivity. Qed.

(* statements that touch no memory *)
Fixpoint fs_pure (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sreturn _ | Sbreak | Scontinue => true
  | Ssequence a b | Sifthenelse _ a b => fs_pure a && fs_pure b
  | _ => false
  end.

Lemma fs_pure_mem : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> fs_pure s = true -> m' = m.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros Hp; cbn [fs_pure] in Hp;
    try discriminate Hp; try reflexivity;
    repeat match goal with Hq : _ && _ = true |- _ => apply andb_prop in Hq as [?Ha ?Hb] end.
  all: first [ rewrite IHexec_stmt2 by assumption; apply IHexec_stmt1; assumption
             | apply IHexec_stmt; assumption
             | match goal with b : bool |- _ => destruct b; cbn in IHexec_stmt; auto end ].
Qed.

Lemma pieces_pure : fs_pure (p_a0 EP) && fs_pure (p_s8 EP) && fs_pure (p_s9 EP) && fs_pure (p_fc EP)
                    && fs_pure (p_r0 EP) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pieces_calls :
  gms_call mario._gMarioState tyMSp (p_u EP) = Some mario._update_mario_inputs
  /\ gms_call mario._gMarioState tyMSp (p_h EP) = Some mario._mario_handle_special_floors
  /\ gms_call mario._gMarioState tyMSp (p_mp EP) = Some mario._mario_process_interactions.
Proof. vm_compute. repeat split; try reflexivity. Qed.

(* the prefix before update_mario_inputs: the flags store, then the
   mario_reset_bodystate call *)
Lemma pieces_early : p_fl EP = blk_flags_t
  /\ gms_call mario._gMarioState tyMSp (p_rs EP) = Some mario._mario_reset_bodystate.
Proof. vm_compute. split; reflexivity. Qed.

Lemma pieces_test : p_ei EP = Etempvar mario._inLoop tint.
Proof. vm_compute. reflexivity. Qed.

(* a dispatch case `t = gMarioState; y = disp(t); inLoop = y; break;` *)
Definition disp_case (s : statement) : option ident :=
  match s with
  | Ssequence (Ssequence (Ssequence (Sset tv a) (Scall (Some y') fe al)) (Sset x (Etempvar y _))) Sbreak =>
      if Pos.eqb x mario._inLoop && Pos.eqb y y'
      then gms_call mario._gMarioState tyMSp (Ssequence (Sset tv a) (Scall (Some y') fe al))
      else None
  | _ => None
  end.

Fixpoint disp_ls (ls : labeled_statements) : option (list ident) :=
  match ls with
  | LSnil => Some []
  | LScons None _ _ => None
  | LScons (Some _) s rest =>
      match disp_case s, disp_ls rest with
      | Some f, Some l => Some (f :: l)
      | _, _ => None
      end
  end.

(* the loop body: two temps (not inLoop), then the switch of dispatch cases *)
Definition lb_disps (s : statement) : option (list ident) :=
  match s with
  | Ssequence (Sset x1 _) (Ssequence (Sset x2 _) (Sswitch _ ls)) =>
      if negb (Pos.eqb x1 mario._inLoop) && negb (Pos.eqb x2 mario._inLoop) then disp_ls ls else None
  | _ => None
  end.

Definition disps : list ident :=
  match lb_disps (p_lb EP) with Some l => l | None => [] end.

Lemma lb_disps_eq : lb_disps (p_lb EP) = Some disps.
Proof. vm_compute. reflexivity. Qed.

Lemma disps_eq : disps = [mario._mario_execute_stationary_action; mario._mario_execute_moving_action;
  mario._mario_execute_airborne_action; mario._mario_execute_submerged_action;
  mario._mario_execute_cutscene_action; mario._mario_execute_automatic_action;
  mario._mario_execute_object_action].
Proof. vm_compute. reflexivity. Qed.

(* each dispatcher's case label, i.e. its action group (m->action &
   ACT_GROUP_MASK), read off the generated switch (2026-10-23, NaSplit):
   a dispatcher is called only from its own case, so its row may assume
   the action is in its group *)
Fixpoint disp_tab_ls (ls : labeled_statements) : list (Z * ident) :=
  match ls with
  | LSnil => []
  | LScons (Some k) s rest =>
      match disp_case s with Some f => (k, f) :: disp_tab_ls rest | None => disp_tab_ls rest end
  | LScons None _ rest => disp_tab_ls rest
  end.

Definition lb_ls (s : statement) : labeled_statements :=
  match s with
  | Ssequence (Sset _ _) (Ssequence (Sset _ _) (Sswitch _ ls)) => ls
  | _ => LSnil
  end.

Definition disp_tab : list (Z * ident) := disp_tab_ls (lb_ls (p_lb EP)).

Lemma disp_tab_eq : disp_tab = [(0, mario._mario_execute_stationary_action);
  (64, mario._mario_execute_moving_action); (128, mario._mario_execute_airborne_action);
  (192, mario._mario_execute_submerged_action); (256, mario._mario_execute_cutscene_action);
  (320, mario._mario_execute_automatic_action); (384, mario._mario_execute_object_action)].
Proof. vm_compute. reflexivity. Qed.

Definition disp_grp (f : ident) : Z :=
  match find (fun p => Pos.eqb (snd p) f) disp_tab with Some (k, _) => k | None => -1 end.

Lemma disp_grp_tab : forall n f, In (n, f) disp_tab -> disp_grp f = n.
Proof.
  intros n f H. unfold disp_grp. rewrite disp_tab_eq in *.
  destruct H as [E | [E | [E | [E | [E | [E | [E | []]]]]]]];
    injection E as <- <-; vm_compute; reflexivity.
Qed.

(* the loop body's two temps and the switch on m->action & 448 *)
Lemma lb_full : p_lb EP =
  Ssequence (Sset mario._t'33 (Evar mario._gMarioState tyMSp))
    (Ssequence (Sset mario._t'34 (Efield (Ederef (Etempvar mario._t'33 tyMSp)
                                    (Tstruct mario._MarioState noattr)) mario._action tuint))
       (Sswitch (Ebinop Oand (Etempvar mario._t'34 tuint) (Econst_int (Int.repr 448) tint) tuint)
          (lb_ls (p_lb EP)))).
Proof. vm_compute. reflexivity. Qed.

Lemma lb_temps : mario._t'33 <> mario._inLoop /\ mario._t'34 <> mario._inLoop
  /\ mario._t'33 <> mario._t'34.
Proof. repeat split; intros E; vm_compute in E; discriminate E. Qed.

Lemma lb_ls_disps : disp_ls (lb_ls (p_lb EP)) = Some disps.
Proof. vm_compute. reflexivity. Qed.

Lemma action_fo : mario_fo mario._MarioState mario._action = Some (12, Full).
Proof. vm_compute. reflexivity. Qed.

Lemma sw_and_448 : forall (ce : composite_env) v m v3,
  sem_binary_operation ce Oand v tuint (Vint (Int.repr 448)) tint m = Some v3 ->
  exists a, v = Vint a /\ v3 = Vint (Int.and a (Int.repr 448)).
Proof.
  intros ce v m v3 H. destruct v; cbn in H; try discriminate H.
  exists i. injection H as <-. split; reflexivity.
Qed.

Lemma sw_arg_ui : forall i, sem_switch_arg (Vint i) tuint = Some (Int.unsigned i).
Proof. reflexivity. Qed.

(* the calls whose rows carry the floor refresh *)
Definition is_umi (f : ident) : bool := Pos.eqb f mario._update_mario_inputs.
Definition is_fk (f : ident) : bool :=
  Pos.eqb f mario._mario_handle_special_floors || Pos.eqb f mario._mario_process_interactions.
Definition is_disp (f : ident) : bool := existsb (Pos.eqb f) disps.

Definition nonspecial (o : obl) : bool :=
  match o with OCall f => negb (is_umi f || is_fk f || is_disp f) | _ => true end.

Definition obls_of (s : statement) : list obl :=
  match cl mario._gMarioState tyMSp s with Some l => l | None => [] end.

(* the obligations, piece by piece *)
Lemma ema_obls_split : ema_obls =
  obls_of (p_fl EP) ++ obls_of (p_rs EP)
  ++ [OCall mario._update_mario_inputs; OCall mario._mario_handle_special_floors;
      OCall mario._mario_process_interactions]
  ++ map OCall disps ++ obls_of (p_suf EP).
Proof. vm_compute. reflexivity. Qed.

Lemma pieces_cl : cl mario._gMarioState tyMSp (p_fl EP) = Some (obls_of (p_fl EP))
  /\ cl mario._gMarioState tyMSp (p_rs EP) = Some (obls_of (p_rs EP))
  /\ cl mario._gMarioState tyMSp (p_suf EP) = Some (obls_of (p_suf EP)).
Proof. vm_compute. repeat split; try reflexivity. Qed.

Lemma pieces_nonspecial :
  forallb nonspecial (obls_of (p_fl EP) ++ obls_of (p_rs EP) ++ obls_of (p_suf EP)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma specials_distinct : is_umi mario._mario_handle_special_floors = false
  /\ is_umi mario._mario_process_interactions = false
  /\ forallb (fun f => negb (is_umi f || is_fk f)) disps = true
  /\ is_disp mario._update_mario_inputs = false
  /\ is_fk mario._update_mario_inputs = false
  /\ is_disp mario._mario_handle_special_floors = false
  /\ is_disp mario._mario_process_interactions = false.
Proof. vm_compute. repeat split; try reflexivity. Qed.

(* ======================================================================= *)
(* THE PATH-SENSITIVE SUFFIX (2026-10-23).  FOUND (phantom forall): the    *)
(* old row Hseg_any asked EVERY non-gMarioState call of the body to keep   *)
(* the frame world from ANY fworld memory with ANY arguments, among them   *)
(* the linked spawn_wind_particles (twice).  Its real body                 *)
(* (behavior_actions.c) calls spawn_object three times, which pops the     *)
(* head of gFreeObjectList and re-initialises that slot (copying Mario's   *)
(* position into it).  fworld says nothing about gFreeObjectList, and all  *)
(* objects share gObjectPool's block, so a memory whose free-list head is  *)
(* usedObj (a pole, in a pole action) met every premise, and one call     *)
(* rewrites the pole's oPosY: used_ok fails -- the row was FALSE as        *)
(* stated.  In the game the call is dead in WMotR: both call sites sit     *)
(* under `if (m->floor->type == SURFACE_HORIZONTAL_WIND (44) /             *)
(* SURFACE_VERTICAL_WIND (56))`, and fworld's wmotr_world says m->floor    *)
(* points at a surface whose type is a WMotR collision type, computed from *)
(* the generated terrain ([5; 10; 21; 55; 0], WMotRWorld).                 *)
(* clw is cl with that branch condition read: a block                      *)
(*   t1 = gMarioState; t2 = t1->floor; t3 = t2->type; if (t3 == n) s1      *)
(* with n not a WMotR surface type contributes NO obligation; guard_mem    *)
(* proves its run leaves memory unchanged under the frame world.           *)
(* ======================================================================= *)
Definition tySurfp : type := tptr (Tstruct mario._Surface noattr).

(* THE OOB GUARD (mario.c, execute_mario_action, right after
   mario_process_interactions): `if (gMarioState->floor == NULL) return 0;`.
   No dispatch case runs with a NULL floor. *)
Lemma pieces_fc : p_fc EP =
  Ssequence (Sset mario._t'42 (Evar mario._gMarioState tyMSp))
    (Ssequence (Sset mario._t'43 (Efield (Ederef (Etempvar mario._t'42 tyMSp)
                                   (Tstruct mario._MarioState noattr)) mario._floor tySurfp))
      (Sifthenelse (Ebinop Oeq (Etempvar mario._t'43 tySurfp)
                      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
         (Sreturn (Some (Econst_int (Int.repr 0) tint))) Sskip)).
Proof. vm_compute. reflexivity. Qed.

Lemma floor_fo : mario_fo mario._MarioState mario._floor = Some (104, Full).
Proof. vm_compute. reflexivity. Qed.

Definition wind_guard (t1 t2 t3 : ident) (n : int) (s1 : statement) : statement :=
  Ssequence (Sset t1 (Evar mario._gMarioState tyMSp))
    (Ssequence (Sset t2 (Efield (Ederef (Etempvar t1 tyMSp) (Tstruct mario._MarioState noattr))
                          mario._floor tySurfp))
      (Ssequence (Sset t3 (Efield (Ederef (Etempvar t2 tySurfp) (Tstruct mario._Surface noattr))
                            mario._type tshort))
        (Sifthenelse (Ebinop Oeq (Etempvar t3 tshort) (Econst_int n tint) tint) s1 Sskip))).

Definition dead_guard (s : statement) : bool :=
  match s with
  | Ssequence (Sset t1 (Evar g ty0))
      (Ssequence (Sset t2 (Efield (Ederef (Etempvar t1' ty1) sty1) ff fty))
        (Ssequence (Sset t3 (Efield (Ederef (Etempvar t2' ty2) sty2) ft tty))
          (Sifthenelse (Ebinop Oeq (Etempvar t3' ty3) (Econst_int n ty4) ty5) _ Sskip))) =>
      Pos.eqb g mario._gMarioState && type_eq ty0 tyMSp && Pos.eqb t1' t1 && type_eq ty1 tyMSp
      && type_eq sty1 (Tstruct mario._MarioState noattr) && Pos.eqb ff mario._floor
      && type_eq fty tySurfp && Pos.eqb t2' t2 && type_eq ty2 tySurfp
      && type_eq sty2 (Tstruct mario._Surface noattr) && Pos.eqb ft mario._type
      && type_eq tty tshort && Pos.eqb t3' t3 && type_eq ty3 tshort
      && type_eq ty4 tint && type_eq ty5 tint
      && negb (existsb (Z.eqb (Int.signed n)) wmotr_surface_types)
  | _ => false
  end.

Lemma dead_guard_spec : forall s, dead_guard s = true ->
  exists t1 t2 t3 n s1, s = wind_guard t1 t2 t3 n s1 /\ ~ In (Int.signed n) wmotr_surface_types.
Proof.
  intros s H. unfold dead_guard in H.
  repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x; try discriminate H
  end.
  repeat match type of H with
  | _ && _ = true => apply andb_prop in H as [H ?H]
  end.
  repeat match goal with
  | Hq : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in Hq; subst
  | Hq : proj_sumbool (type_eq ?a ?b) = true |- _ =>
      destruct (type_eq a b); [subst | discriminate Hq]; clear Hq
  end.
  match goal with Hq : negb _ = true |- _ => rename Hq into Hn end.
  do 5 eexists. split; [reflexivity |].
  intros Hin. apply negb_true_iff, Bool.not_true_iff_false in Hn. apply Hn.
  apply existsb_exists. eexists. split; [exact Hin | apply Z.eqb_refl].
Qed.

(* the guard-aware collector, on a sequence spine *)
Definition cl_head (s : statement) : bool :=
  match gms_call mario._gMarioState tyMSp s with
  | Some _ => true
  | None => straight s && has_asg s
  end.

Fixpoint clw (s : statement) : option (list obl) :=
  match s with
  | Ssequence a b =>
      if dead_guard a then clw b
      else if cl_head (Ssequence a b) then cl mario._gMarioState tyMSp (Ssequence a b)
      else ocat (cl mario._gMarioState tyMSp a) (clw b)
  | _ => cl mario._gMarioState tyMSp s
  end.

Definition obls_ofw (s : statement) : list obl :=
  match clw s with Some l => l | None => [] end.

Lemma suf_clw : clw (p_suf EP) = Some (obls_ofw (p_suf EP)).
Proof. vm_compute. reflexivity. Qed.

(* the path-sensitive suffix drops exactly the two wind blocks' four calls
   (spawn_wind_particles and play_sound, twice) *)
Lemma suf_obls_w : obls_ofw (p_suf EP) = firstn 6 (obls_of (p_suf EP)) ++ skipn 10 (obls_of (p_suf EP)).
Proof. vm_compute. reflexivity. Qed.

Lemma suf_dropped : map (fun o => match o with OAny f _ _ => Some f | _ => None end)
    (firstn 4 (skipn 6 (obls_of (p_suf EP))))
  = [Some mario._spawn_wind_particles; Some mario._play_sound;
     Some mario._spawn_wind_particles; Some mario._play_sound].
Proof. vm_compute. reflexivity. Qed.

Lemma suf_w_nonspecial : forallb nonspecial (obls_ofw (p_suf EP)) = true.
Proof. vm_compute. reflexivity. Qed.

(* the obligations that stay live in WMotR *)
Definition ema_live : list obl := obls_of (p_fl EP) ++ obls_of (p_rs EP) ++ obls_ofw (p_suf EP).

(* ... and the one non-gMarioState call among them: the unlinked
   play_infinite_stairs_music() (no arguments) *)
Lemma ema_live_anys :
  flat_map (fun o => match o with OAny f _ _ => [f] | _ => [] end) ema_live
  = [mario._play_infinite_stairs_music].
Proof. vm_compute. reflexivity. Qed.

Lemma ema_live_incl : forall o, In o ema_live -> In o ema_obls.
Proof.
  intros o Ho. rewrite ema_obls_split. unfold ema_live in Ho.
  apply in_app_or in Ho as [Ho | Ho]; [apply in_or_app; left; exact Ho |].
  apply in_or_app; right.
  apply in_app_or in Ho as [Ho | Ho]; [apply in_or_app; left; exact Ho |].
  do 3 (apply in_or_app; right).
  rewrite suf_obls_w in Ho. rewrite <- (firstn_skipn 6 (obls_of (p_suf EP))).
  apply in_app_or in Ho as [Ho | Ho]; apply in_or_app; [left; exact Ho |].
  right. rewrite <- (firstn_skipn 4 (skipn 6 (obls_of (p_suf EP)))). apply in_or_app. right.
  rewrite skipn_skipn. exact Ho.
Qed.

Lemma guard_offsets : mario_fo mario._MarioState mario._floor = Some (104, Full)
  /\ mario_fo mario._Surface mario._type = Some (0, Full).
Proof. vm_compute. split; reflexivity. Qed.

(* the floor slack WITHOUT FfWorld.fresh_fl's soft bonk exemption, assumed
   by mario_process_interactions' row alone (mpi_in).
   FOUND (2026-12-24, by reading): grabbing a pole out of a soft bonk changes
   the action, so that row's `fresh` post was FALSE from a memory that uses
   the exemption.  The game has none there: the exemption is for a soft bonk
   entered inside the dispatch loop, and update_mario_inputs refreshes the
   floor (at most pos[1] + 80) before the interactions of the next frame. *)
Definition fl_slack (bm : block) (m : mem) : Prop :=
  forall y fh, Mem.load Mfloat32 m bm OFS_POSY = Some (Vsingle y) ->
    Mem.load Mfloat32 m bm OFS_FLOORH = Some (Vsingle fh) ->
    (R2 fh = -11000)%R \/ (R2 fh <= R2 y + FRESH_SLACK)%R.

Section FrameSplit.
  Variable lp : Clight.program.
  Hypothesis LO_mario : linkorder mario.prog lp.
  Variable bm : block.
  Variable SafeB : block -> Prop.
  Variable MWF : mem -> Prop.

  Notation ge := (lp_ge lp).
  Notation mem_ok := (mem_ok_lp bm MWF).

  (* ---- GOAL 1's per-call facts (NoAImpliesNoFlyTwelve.frame_call_ok_linked12) *)
  Hypothesis Hcall : reach_value_preserves_reached_g not_tainted bm ge (NoA_real bm) MWF
                       (call_gate bm SafeB) (reached_v2 lp).
  Hypothesis Hgms : forall m, MWF m -> gms_cond_lp lp m bm.
  Hypothesis Hnoa : forall m, MWF m -> NoA_real bm m.

  (* ---- the world the frame keeps ---- *)

  (* Mario's object stays off the world: no surface lives in its block, and
     a collided object is Mario's own or a whole Object away.  In the game
     surfaces are in sSurfacePool and objects are distinct gObjectPool slots
     (OBJ_SIZE = sizeof(struct Object)).  Needed for the frame's own stores
     to Mario's object (flags, oInteractStatus). *)
  Definition OBJ_SIZE : Z := 608.

  Definition mobj_apart (m : mem) : Prop :=
    forall mb mo,
      Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
      Ptrofs.unsigned mo + OBJ_SIZE <= Ptrofs.modulus
      /\ (forall off sb so, (off = WALL_OFF \/ off = CEIL_OFF \/ off = FLOOR_OFF) ->
         Mem.load Mint32 m bm off = Some (Vptr sb so) -> sb <> mb)
      /\ (forall i cb co, 0 <= i < 4 ->
         Mem.load Mint32 m mb (Ptrofs.unsigned mo + COLL_OFF + 4 * i) = Some (Vptr cb co) ->
         cb <> mb \/ co = mo
         \/ Ptrofs.unsigned co + OBJ_SIZE <= Ptrofs.unsigned mo
         \/ Ptrofs.unsigned mo + OBJ_SIZE <= Ptrofs.unsigned co).

  (* what holds at every call boundary of the frame, besides GOAL 1's mem_ok *)
  Definition fworld (m : mem) : Prop :=
    action_sat R_noA m bm /\ wmotr_world bm m /\ mobj_apart m
    /\ a_down_real bm m = false /\ ffw ge bm m /\ used_ok bm m
    (* the animation world (AnimWorld, 2026-10-23): the DMA table, gMarioAnims,
       the buffer, and in a pole action after the grab the animation state *)
    /\ AnimWorld.anim_w ge bm m
    (* the level cells (FfWorld.lvl_w, 2026-10-23): gCurrLevelNum = WMotR
       and sPlayingInfiniteStairs = FALSE, what keeps the real
       play_infinite_stairs_music out of the audio code (ProRows) *)
    /\ lvl_w ge m.

  Lemma fworld_bm : forall m, fworld m -> Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Proof.
    intros m (_ & _ & _ & _ & _ & _ & (ab & bga & bauc & btab & otab & bt & ot & mb & mo & B & _) & _).
    pose proof B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & Hbm0). exact Hbm0.
  Qed.

  Notation MC := (MoveChain wmotr_floor wmotr_pole wmotr_cannon).

  (* the frame's state relative to its start: the start cells, and the
     start memory's kept part (MarioFoot.MF, 2026-12-26) *)
  Definition FS (c0 : start) (m : mem) : Prop :=
    mem_ok m /\ fworld m /\ exists c, read_cells bm m c /\ MC c0 c /\ MFq (st_tk c0) ge bm (st_m c0) m.

  Lemma FS_start : forall c m, mem_ok m -> fworld m -> read_cells bm m c -> FS (Build_start c m) m.
  Proof.
    intros c m A B C. exact (conj A (conj B (ex_intro _ c (conj C (conj (rt_refl _ _ c) (MF_refl ge bm m)))))).
  Qed.
  Lemma FS_out : forall c m m', FS (Build_start c m) m' ->
    MF ge bm m m' /\ fworld m' /\ exists c', read_cells bm m' c' /\ MC c c'.
  Proof.
    intros c m m' (_ & B & c' & C & D & E). exact (conj E (conj B (ex_intro _ c' (conj C D)))).
  Qed.

  (* ---- THE ROW SHAPE: one call keeps the frame world and moves the cells
     by a MoveChain, and keeps what MarioFoot.MF names.  It may assume
     GOAL 1's mem_ok before and after. ---- *)
  Definition seg_ok (fd : Clight.fundef) (vargs : list val) (pre : mem -> Prop) : Prop :=
    forall m t m' vr c,
      mem_ok m -> fworld m -> pre m -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m fd vargs t m' vr ->
      MF ge bm m m' /\ fworld m' /\ exists c', read_cells bm m' c' /\ MC c c'.

  (* the row shape with a postcondition on the memory after and the
     returned value (FrameStage: the dispatch's floor refresh) *)
  (* tk: the call is mario_process_interactions (MarioFoot.MFg) *)
  Definition seg_okG (tk : Prop) (fd : Clight.fundef) (vargs : list val) (pre : mem -> Prop)
      (post : mem -> val -> Prop) : Prop :=
    forall m t m' vr c,
      mem_ok m -> fworld m -> pre m -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m fd vargs t m' vr ->
      MFq tk ge bm m m' /\ fworld m' /\ (exists c', read_cells bm m' c' /\ MC c c') /\ post m' vr.
  Definition seg_okR := seg_okG False.
  Lemma seg_okG_mono : forall (a b : Prop) fd vargs pre post, (a -> b) -> seg_okG a fd vargs pre post -> seg_okG b fd vargs pre post.
  Proof.
    intros a b fd vargs pre post I H m t m' vr c A B C D E F G.
    destruct (H m t m' vr c A B C D E F G) as (K & X). exact (conj (mf_mono a b ge bm m m' I K) X).
  Qed.

  Lemma seg_okR_ok : forall fd vargs pre post, seg_okR fd vargs pre post -> seg_ok fd vargs pre.
  Proof.
    intros fd vargs pre post H m t m' vr c A B C D E F G.
    destruct (H m t m' vr c A B C D E F G) as (K & X & Y & _). exact (conj K (conj X Y)).
  Qed.

  (* the argument of an `f(gMarioState)` call is the global's value *)
  Definition gms_val (v : val) (m : mem) : Prop :=
    exists gb, Genv.find_symbol ge mario._gMarioState = Some gb
               /\ Mem.loadv Mptr m (Vptr gb Ptrofs.zero) = Some v.

  Definition resolves (f : ident) (fd : Clight.fundef) : Prop :=
    exists b, Genv.find_symbol ge f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd.

  (* ---- generic plumbing ---- *)
  Lemma eval_Evar_fn : forall le m f tyl rt cc b,
    Genv.find_symbol ge f = Some b ->
    eval_expr ge empty_env le m (Evar f (Tfunction tyl rt cc)) (Vptr b Ptrofs.zero).
  Proof.
    intros. eapply eval_Elvalue.
    - apply eval_Evar_global; [apply PTree.gempty | exact H].
    - apply deref_loc_reference. reflexivity.
  Qed.

  Lemma eval_gms : forall le m v,
    eval_expr ge empty_env le m (Evar mario._gMarioState tyMSp) v -> gms_val v m.
  Proof.
    intros le m v H. inv H;
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
    - match goal with He : empty_env ! _ = Some _ |- _ =>
        rewrite PTree.gempty in He; discriminate He end.
    - match goal with Hs : Genv.find_symbol _ _ = Some ?l, Hd : deref_loc _ _ _ _ _ _ |- _ =>
        exists l; split; [exact Hs |]; inv Hd end;
      match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; try discriminate Ha end.
      injection H as <-. assumption.
  Qed.

  Lemma mem_ok_call : forall f fd m t m' vr vargs tyargs rt cc,
    mem_id f root_called_ids = true ->
    resolves f fd ->
    type_of_fundef fd = Tfunction tyargs rt cc ->
    is_wty (Tfunction tyargs rt cc) = false ->
    (marg_exempt fd = false -> marg_ok bm vargs) ->
    sargs_ok fd vargs ->
    mem_ok m -> eval_funcall function_entry2 ge m fd vargs t m' vr -> mem_ok m'.
  Proof.
    intros f fd m t m' vr vargs tyargs rt cc Hr (b & Hb & Hff) Hty Hw Hmarg Hs
           (Hv & Hnt & HM) Hev.
    assert (Hreach : reached_v2 lp fd).
    { eapply (root_call_resolves lp LO_mario None (Evar f (Tfunction tyargs rt cc)) nil
                (PTree.empty val) m); [ | apply eval_Evar_fn; exact Hb | exact Hff ].
      cbn. unfold root_RID. exact Hr. }
    assert (HG : call_gate bm SafeB fd vargs).
    { unfold call_gate. rewrite Hty. exact (wgate_nonwriter bm SafeB _ vargs Hw). }
    destruct (Hcall m fd vargs t m' vr Hreach (Hnoa m HM) HM Hmarg Hs HG Hev Hv Hnt)
      as (Hv' & Hnt' & HM').
    exact (conj Hv' (conj Hnt' HM')).
  Qed.

  Lemma chain_step : forall (c0 : MarioFoot.start) m m' (Hstep : forall c, read_cells bm m c -> budget_ok c ->
                         MF ge bm m m' /\ fworld m' /\ exists c', read_cells bm m' c' /\ MC c c'),
    budget_ok c0 -> FS c0 m -> mem_ok m' -> FS c0 m'.
  Proof.
    intros c0 m m' Hstep Hb (Hok & Hw & c & Hc & Hmc & K0) Hok'.
    pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                  wmotr_cannon wmotr_cannons_proved c0 c Hb Hmc) as Hbc.
    destruct (Hstep c Hc Hbc) as (K & Hw' & c' & Hc' & Hmc').
    refine (conj Hok' (conj Hw' (ex_intro _ c' (conj Hc' (conj _ (MF_trans _ _ _ _ _ K0 (mf_mono _ _ _ _ _ _ (False_ind _) K))))))).
    exact (rt_trans _ _ _ _ _ Hmc Hmc').
  Qed.

  Lemma is_wty_ms : forall rt cc, is_wty (Tfunction [tyMSp] rt cc) = false.
  Proof.
    intros rt cc. unfold is_wty, T_ffc, T_f32w, T_v3fcopy, T_v3fset, T_v3scopy, T_vfc.
    repeat (destruct (type_eq _ _) as [E|]; [inversion E |]). reflexivity.
  Qed.

  Lemma in_calls : forall f, In (OCall f) ema_obls -> mem_id f root_called_ids = true.
  Proof.
    intros f H. pose proof ema_calls_root as R. rewrite forallb_forall in R. apply R.
    unfold ema_calls. apply in_flat_map. exists (OCall f). split; [exact H | left; reflexivity].
  Qed.

  Lemma ocall_ok : forall (c0 : MarioFoot.start) f,
    budget_ok c0 -> In (OCall f) ema_obls ->
    (forall fd v, resolves f fd -> seg_ok fd [v] (gms_val v)) ->
    obl_ok ge mario._gMarioState tyMSp (FS c0) (OCall f).
  Proof.
    intros c0 f Hb Hin Hrow. cbn [obl_ok].
    intros le bf fd m v v' rt cc t m' vr Hev Hc Hbf Hff Hty HP Hf.
    assert (v' = v) as ->.
    { unfold tyMSp, tptr, sem_cast in Hc. cbn in Hc.
      destruct v; try discriminate Hc; injection Hc as <-; reflexivity. }
    pose proof (eval_gms _ _ _ Hev) as Hgv.
    destruct HP as (Hok & Hw & Hcells).
    assert (Hok' : mem_ok m').
    { eapply (mem_ok_call f fd m t m' vr [v] [tyMSp] rt cc (in_calls f Hin)
                (ex_intro _ bf (conj Hbf Hff)) Hty (is_wty_ms rt cc)); [ | | exact Hok | exact Hf ].
      - intros _. destruct v; cbn; try exact I.
        destruct Hgv as (gb & Hg & Hl).
        exact (Hgms m (proj2 (proj2 Hok)) gb b i Hg Hl).
      - unfold sargs_ok, sig_sub32. rewrite Hty. cbn. discriminate. }
    apply (chain_step c0 m m'); [ | exact Hb | exact (conj Hok (conj Hw Hcells)) | exact Hok' ].
    intros c Hrc Hbc.
    exact (Hrow fd v (ex_intro _ bf (conj Hbf Hff)) m t m' vr c Hok Hw Hgv Hok' Hrc Hbc Hf).
  Qed.

  Lemma oany_ok : forall (c0 : MarioFoot.start) f fty al,
    budget_ok c0 -> In (OAny f fty al) ema_obls ->
    (forall fd vargs, resolves f fd -> seg_ok fd vargs (fun _ => True)) ->
    obl_ok ge mario._gMarioState tyMSp (FS c0) (OAny f fty al).
  Proof.
    intros c0 f fty al Hb Hin Hrow. cbn [obl_ok].
    intros le bf fd m tyargs tyres cc vargs t m' vr Hcl Hbf Hff Hty Hel HP Hf.
    assert (Hchk : any_chk (f, fty, al) = true).
    { pose proof ema_anys_ok as R. rewrite forallb_forall in R. apply R.
      unfold ema_anys. apply in_flat_map. exists (OAny f fty al).
      split; [exact Hin | left; reflexivity]. }
    unfold any_chk in Hchk. rewrite Hcl in Hchk.
    apply andb_prop in Hchk. destruct Hchk as (Hchk & Hnm).
    apply andb_prop in Hchk. destruct Hchk as (Hr & Hw).
    apply negb_true_iff in Hw.
    destruct HP as (Hok & Hwd & Hcells).
    assert (Hok' : mem_ok m').
    { eapply (mem_ok_call f fd m t m' vr vargs tyargs tyres cc Hr
                (ex_intro _ bf (conj Hbf Hff)) Hty Hw); [ | | exact Hok | exact Hf ].
      - intros He. rewrite (marg_exempt_of fd tyargs tyres cc Hty Hnm) in He. discriminate He.
      - intros Hs. unfold sig_sub32 in Hs. rewrite Hty in Hs.
        exact (exprlist_sub32 _ _ _ _ _ _ _ Hel Hs). }
    apply (chain_step c0 m m'); [ | exact Hb | exact (conj Hok (conj Hwd Hcells)) | exact Hok' ].
    intros c Hrc Hbc.
    exact (Hrow fd vargs (ex_intro _ bf (conj Hbf Hff)) m t m' vr c Hok Hwd I Hok' Hrc Hbc Hf).
  Qed.

  (* linking keeps those offsets *)
  Lemma lp_cenv_ext : forall id c,
    (prog_comp_env mario.prog) ! id = Some c -> (genv_cenv ge) ! id = Some c.
  Proof. intros id c H. exact (linkorder_comp_env_extends lp mario.prog id c LO_mario H). Qed.

  Lemma lp_fo : forall sid f co d,
    (genv_cenv ge) ! sid = Some co -> mario_fo sid f = Some d ->
    field_offset (genv_cenv ge) f (co_members co) = Errors.OK d.
  Proof.
    intros sid f co d Hco Hm.
    exact (fo_of_ext (prog_comp_env mario.prog) (genv_cenv ge) sid f co d lp_cenv_ext Hm Hco).
  Qed.

  Lemma lp_ufo : forall sid f co d,
    (genv_cenv ge) ! sid = Some co -> mario_ufo sid f = Some d ->
    union_field_offset (genv_cenv ge) f (co_members co) = Errors.OK d.
  Proof.
    intros sid f co d Hco Hm.
    exact (ufo_of_ext (prog_comp_env mario.prog) (genv_cenv ge) sid f co d lp_cenv_ext Hm Hco).
  Qed.

  (* ---- reading the two store blocks ---- *)
  Lemma seq_set_inv : forall le m x a s t le' m' out,
    exec_stmt function_entry2 ge empty_env le m (Ssequence (Sset x a) s) t le' m' out ->
    exists v, eval_expr ge empty_env le m a v
      /\ exec_stmt function_entry2 ge empty_env (PTree.set x v le) m s t le' m' out.
  Proof.
    intros le m x a s t le' m' out H. inv H;
      match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H1 end.
    - eexists; split; eassumption.
    - congruence.
  Qed.

  Lemma lv_field : forall le m a sid f ty loc ofs bf d,
    eval_lvalue ge empty_env le m (Efield a f ty) loc ofs bf ->
    typeof a = Tstruct sid noattr -> mario_fo sid f = Some d ->
    exists o0, eval_expr ge empty_env le m a (Vptr loc o0)
      /\ ofs = Ptrofs.add o0 (Ptrofs.repr (fst d)) /\ bf = snd d.
  Proof.
    intros le m a sid f ty loc ofs bf [dz dbf] H Ht Hd.
    apply eval_lvalue_Efield_inv in H as (o0 & id & att & co & delta & Hb & Hco & Hofs & Hcase).
    rewrite Ht in Hcase.
    destruct Hcase as [(Hty & Hfo) | (Hty & Hfo)]; [| discriminate Hty].
    injection Hty as <- <-.
    rewrite (lp_fo _ _ _ _ Hco Hd) in Hfo. injection Hfo as <- <-.
    exists o0. cbn [fst snd]. auto.
  Qed.

  Lemma lv_ufield : forall le m a sid f ty loc ofs bf d,
    eval_lvalue ge empty_env le m (Efield a f ty) loc ofs bf ->
    typeof a = Tunion sid noattr -> mario_ufo sid f = Some d ->
    exists o0, eval_expr ge empty_env le m a (Vptr loc o0)
      /\ ofs = Ptrofs.add o0 (Ptrofs.repr (fst d)) /\ bf = snd d.
  Proof.
    intros le m a sid f ty loc ofs bf [dz dbf] H Ht Hd.
    apply eval_lvalue_Efield_inv in H as (o0 & id & att & co & delta & Hb & Hco & Hofs & Hcase).
    rewrite Ht in Hcase.
    destruct Hcase as [(Hty & Hfo) | (Hty & Hfo)]; [discriminate Hty |].
    injection Hty as <- <-.
    rewrite (lp_ufo _ _ _ _ Hco Hd) in Hfo. injection Hfo as <- <-.
    exists o0. cbn [fst snd]. auto.
  Qed.

  (* an aggregate-typed field or deref evaluates to its own address *)
  Lemma ex_agg : forall le m a loc o,
    eval_expr ge empty_env le m a (Vptr loc o) ->
    (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
    (match a with Efield _ _ _ | Ederef _ _ => True | _ => False end) ->
    exists bf, eval_lvalue ge empty_env le m a loc o bf.
  Proof.
    intros le m a loc o H Hm Ha.
    destruct a; try contradiction; inv H;
      match goal with
      | Hl : eval_lvalue _ _ _ _ _ ?l ?of ?b, Hd : deref_loc _ _ _ _ _ _ |- _ =>
          apply deref_loc_aggregate_eq in Hd as [-> ->]; [eexists; exact Hl | exact Hm]
      end.
  Qed.

  Lemma mobj_of_tmp : forall x le m v48 v49 loc o0,
    MWF m ->
    eval_expr ge empty_env le m (Evar mario._gMarioState tyMSp) v48 ->
    eval_expr ge empty_env (PTree.set x v48 le) m
      (Efield (Ederef (Etempvar x tyMSp) (Tstruct mario._MarioState noattr))
              mario._marioObj (tptr (Tstruct mario._Object noattr))) v49 ->
    v49 = Vptr loc o0 ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr loc o0).
  Proof.
    intros x le m v48 v49 loc o0 HM E48 E49 ->.
    pose proof (eval_gms _ _ _ E48) as (gb & Hg & Hl).
    assert (Ht : forall b o', (PTree.set x v48 le) ! x = Some (Vptr b o') ->
                              b = bm /\ o' = Ptrofs.zero).
    { intros b o' Hb. rewrite PTree.gss in Hb. injection Hb as ->.
      exact (Hgms m HM gb b o' Hg Hl). }
    exact (RealFrameLinked.eval_marioObj_load_lp lp LO_mario x empty_env _ m bm loc o0
             Ht E49).
  Qed.

  (* the dispatch's switch reads the action cell through gMarioState *)
  Lemma act_of_tmp : forall x le m v1 v2,
    MWF m ->
    eval_expr ge empty_env le m (Evar mario._gMarioState tyMSp) v1 ->
    eval_expr ge empty_env (PTree.set x v1 le) m
      (Efield (Ederef (Etempvar x tyMSp) (Tstruct mario._MarioState noattr)) mario._action tuint) v2 ->
    Mem.load Mint32 m bm 12 = Some v2.
  Proof.
    intros x le m v1 v2 HM E1 E2.
    pose proof (eval_gms _ _ _ E1) as (gb & Hg & Hl).
    apply eval_expr_Efield_load in E2 as (loc & ofs & bf & L & D).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L eq_refl action_fo) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst bf.
    destruct (ex_agg _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite PTree.gss in L0. injection L0 as ->.
    destruct (Hgms m HM gb loc o0 Hg Hl) as [-> ->].
    inv D; match goal with Hm : access_mode tuint = _ |- _ => cbn in Hm end;
      try discriminate.
    match goal with Hm : By_value _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      injection Hm as <-; cbn [fst Mem.loadv] in Hl;
      rewrite Ptrofs.add_zero_l in Hl; change (Ptrofs.unsigned (Ptrofs.repr 12)) with 12 in Hl;
      exact Hl end.
  Qed.

  (* the OOB guard reads the floor cell through gMarioState *)
  Lemma floor_of_tmp : forall x le m v1 v2,
    MWF m ->
    eval_expr ge empty_env le m (Evar mario._gMarioState tyMSp) v1 ->
    eval_expr ge empty_env (PTree.set x v1 le) m
      (Efield (Ederef (Etempvar x tyMSp) (Tstruct mario._MarioState noattr)) mario._floor tySurfp) v2 ->
    Mem.load Mint32 m bm FFW_FLOOR = Some v2.
  Proof.
    intros x le m v1 v2 HM E1 E2.
    pose proof (eval_gms _ _ _ E1) as (gb & Hg & Hl).
    apply eval_expr_Efield_load in E2 as (loc & ofs & bf & L & D).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L eq_refl floor_fo) as (o0 & E0 & -> & Hbf).
    cbn [fst snd] in Hbf. subst bf.
    destruct (ex_agg _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite PTree.gss in L0. injection L0 as ->.
    destruct (Hgms m HM gb loc o0 Hg Hl) as [-> ->].
    inv D; match goal with Hm : access_mode tySurfp = _ |- _ => cbn in Hm end;
      try discriminate.
    match goal with Hm : By_value _ = By_value ?c, Hl : Mem.loadv ?c _ _ = Some _ |- _ =>
      injection Hm as <-; cbn [fst Mem.loadv] in Hl;
      rewrite Ptrofs.add_zero_l in Hl; change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hl;
      exact Hl end.
  Qed.

  (* the OOB guard: with a NULL floor it returns, so it never falls through *)
  Lemma fc_null_returns : forall le m t le' m',
    MWF m -> floor_null bm m ->
    exec_stmt function_entry2 ge empty_env le m (p_fc EP) t le' m' Out_normal -> False.
  Proof.
    intros le m t le' m' HM Hn H. rewrite pieces_fc in H.
    apply seq_set_inv in H as (v1 & E1 & H).
    apply seq_set_inv in H as (v2 & E2 & H).
    pose proof (floor_of_tmp _ _ _ _ _ HM E1 E2) as L.
    unfold floor_null in Hn. rewrite Hn in L. injection L as <-.
    inv H.
    match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
    repeat match goal with
    | He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <-
    | He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
        inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end]
    | He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
        inv He; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end]
    end.
    repeat match goal with
    | Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <-
    end.
    match goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      cbn in Hs; injection Hs as <- end.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ Out_normal |- _ =>
      cbn in Hx; inv Hx end.
  Qed.

  (* ---- a store into Mario's object at the flags or interact-status cell
     keeps the frame world and the cells ---- *)
  Section ObjStore.
    Variables (m m' : mem) (ch : memory_chunk) (lo : Z) (v : val) (mb : block) (mo : ptrofs).
    Hypothesis Hst : Mem.store ch m mb lo v = Some m'.
    Hypothesis Hmo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo).
    Hypothesis Hmb : mb <> bm.
    Hypothesis Hlo : (lo = Ptrofs.unsigned mo + 2 /\ ch = Mint16signed)
                     \/ (lo = Ptrofs.unsigned mo + O_INTERACT_STATUS /\ ch = Mint32).
    Hypothesis Hstat : exists s', Mem.load Mint32 m' mb (Ptrofs.unsigned mo + O_INTERACT_STATUS)
                                  = Some (Vint s') /\ Int.and s' (Int.repr STOMP_BITS) = Int.zero.
    Hypothesis Hab : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ab <> mb.
    Hypothesis Hbc : forall bc oc, Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> bc <> mb.

    Lemma LD : forall ch' b' o',
      b' <> mb \/ o' + size_chunk ch' <= lo \/ lo + size_chunk ch <= o' ->
      Mem.load ch' m' b' o' = Mem.load ch' m b' o'.
    Proof. intros ch' b' o' H. exact (Mem.load_store_other _ _ _ _ _ _ Hst _ _ _ H). Qed.

    Lemma LDbm : forall ch' o', Mem.load ch' m' bm o' = Mem.load ch' m bm o'.
    Proof. intros ch' o'. apply LD. left. congruence. Qed.

    Lemma LDo : forall ch' o', 0 <= Ptrofs.unsigned mo ->
      (Ptrofs.unsigned mo + 4 <= o' /\ o' + size_chunk ch' <= Ptrofs.unsigned mo + O_INTERACT_STATUS)
      \/ Ptrofs.unsigned mo + O_INTERACT_STATUS + 4 <= o'
      \/ o' + size_chunk ch' <= Ptrofs.unsigned mo + 2 ->
      Mem.load ch' m' mb o' = Mem.load ch' m mb o'.
    Proof.
      intros ch' o' Hp H. apply LD. right.
      unfold O_INTERACT_STATUS, RAW_OFF in *.
      destruct Hlo as [[-> ->] | [-> ->]]; cbn [size_chunk]; lia.
    Qed.

    Lemma surface_keep : forall sv, surface_ok m sv ->
      (forall sb so, sv = Vptr sb so -> sb <> mb) -> surface_ok m' sv.
    Proof.
      intros sv [Hn | (b & o & t & -> & Hl & Hin)] Hne; [left; exact Hn |].
      right. exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
      rewrite LD; [exact Hl | left; exact (Hne b o eq_refl)].
    Qed.

    Lemma mo_range : 0 <= Ptrofs.unsigned mo.
    Proof. apply Ptrofs.unsigned_range. Qed.

    (* a load of at most 4 bytes in the gaps around the two written cells is unchanged *)
    Lemma LDk : forall ch' o', size_chunk ch' <= 4 ->
      (Ptrofs.unsigned mo + 4 <= o' /\ o' + 4 <= Ptrofs.unsigned mo + O_INTERACT_STATUS)
      \/ Ptrofs.unsigned mo + O_INTERACT_STATUS + 4 <= o' ->
      Mem.load ch' m' mb o' = Mem.load ch' m mb o'.
    Proof.
      intros ch' o' Hs Hk. apply LDo; [exact mo_range |].
      unfold O_INTERACT_STATUS, RAW_OFF in *. lia.
    Qed.

    (* a collided object's fields avoid the two written cells *)
    Lemma coll_keep : forall cv, coll_obj_ok m cv ->
      (forall cb co, cv = Vptr cb co ->
         cb <> mb \/ co = mo
         \/ Ptrofs.unsigned co + OBJ_SIZE <= Ptrofs.unsigned mo
         \/ Ptrofs.unsigned mo + OBJ_SIZE <= Ptrofs.unsigned co) ->
      coll_obj_ok m' cv.
    Proof.
      intros cv (b & o & t & -> & Hl & Hin & Hpole & Hcan) Hap.
      pose proof (Ptrofs.unsigned_range o) as Ro. pose proof mo_range as Rmo.
      assert (K : forall ch' k, size_chunk ch' = 4 ->
                  k = O_POSY \/ k = O_INTERACT_TYPE \/ k = HITBOX_H_OFF \/ k = HITBOX_DOWN_OFF ->
                  Mem.load ch' m' b (Ptrofs.unsigned o + k) = Mem.load ch' m b (Ptrofs.unsigned o + k)).
      { intros ch' k Hs Hk. apply LD. rewrite Hs.
        unfold O_POSY, O_INTERACT_TYPE, HITBOX_H_OFF, HITBOX_DOWN_OFF, RAW_OFF in Hk.
        destruct (Hap b o eq_refl) as [Hne | [-> | [Ha | Ha]]]; [left; exact Hne | | |];
          right; unfold OBJ_SIZE in *;
          destruct Hlo as [[-> ->] | [-> ->]]; cbn [size_chunk];
          unfold O_INTERACT_STATUS, RAW_OFF; lia. }
      exists b, o, t. split; [reflexivity |].
      split; [rewrite K; [exact Hl | reflexivity | right; left; reflexivity] |].
      split; [exact Hin |]. split.
      - intros Ht. destruct (Hpole Ht) as (base & top & Hb & H1 & H2 & H3).
        exists base, top. split; [exact Hb |].
        rewrite !K by (reflexivity || tauto). tauto.
      - intros Ht. destruct (Hcan Ht) as (y & Hy & H1).
        exists y. split; [exact Hy |]. rewrite K by (reflexivity || tauto). exact H1.
    Qed.

    Lemma obj_store_mobj : mobj_apart m -> mobj_apart m'.
    Proof.
      intros Hap mb' mo' Hl'. rewrite LDbm in Hl'.
      destruct (Hap mb' mo' Hl') as (Hmod & Hs & Hc).
      rewrite Hmo in Hl'. injection Hl' as E1 E2. subst mb' mo'.
      split; [exact Hmod |]. split.
      - intros off sb so Hoff Hl2. rewrite LDbm in Hl2. exact (Hs off sb so Hoff Hl2).
      - intros i cb co Hi Hl2.
                rewrite LDk in Hl2; [| cbn; lia | pose proof mo_range; unfold COLL_OFF, O_INTERACT_STATUS, RAW_OFF in *; lia].
        exact (Hc i cb co Hi Hl2).
    Qed.


    Lemma obj_store_world : mobj_apart m -> wmotr_world bm m -> wmotr_world bm m'.
    Proof.
      intros Hap (Hw & Hc & Hf & Hh & Hr & Hq & Ho).
      destruct (Hap mb mo Hmo) as (_ & Hsurf & Hcoll).
      assert (Hne : forall off, off = WALL_OFF \/ off = CEIL_OFF \/ off = FLOOR_OFF ->
                forall v1, Mem.load Mint32 m bm off = Some v1 ->
                forall sb so, v1 = Vptr sb so -> sb <> mb).
      { intros off Hoff v1 Hl sb so ->. exact (Hsurf off sb so Hoff Hl). }
      split; [| split].
      { exact I. }
      { exact I. }
      repeat split; rewrite ?LDbm.
      - intros v1 Hl. apply surface_keep; [exact (Hf v1 Hl) |].
        exact (Hne FLOOR_OFF (or_intror (or_intror eq_refl)) v1 Hl).
      - exact Hh.
      - exact Hr.
      - exact Hq.
      - destruct Ho as (mb' & mo' & s0 & n & Hl & _ & _ & Hn & Hn4 & Hall).
        rewrite Hmo in Hl. injection Hl as E1 E2. subst mb' mo'.
        destruct Hstat as (s' & Hs' & Hz).
        exists mb, mo, s', n. split; [rewrite LDbm; exact Hmo |].
        split; [exact Hs' |]. split; [exact Hz |].
        split; [rewrite LDk by (pose proof mo_range; cbn [size_chunk]; unfold NUMCOLL_OFF, O_INTERACT_STATUS, RAW_OFF; lia); exact Hn |].
        split; [exact Hn4 |].
        intros i v0 Hi Hl2.
        rewrite LDk in Hl2 by (pose proof mo_range; cbn [size_chunk]; unfold COLL_OFF, O_INTERACT_STATUS, RAW_OFF in *; lia).
        apply coll_keep; [exact (Hall i v0 Hi Hl2) |].
        intros cb co ->. exact (Hcoll i cb co (ltac:(lia)) Hl2).
    Qed.

    Lemma obj_store_adown : a_down_real bm m' = a_down_real bm m.
    Proof.
      unfold a_down_real. rewrite LDbm.
      destruct (Mem.load Mptr m bm 156) as [[] |] eqn:E; try reflexivity.
      rewrite LD; [reflexivity | left; exact (Hbc _ _ eq_refl)].
    Qed.

    (* the walk's world (FfWorld.ffw): the store is inside Mario's object *)
    Lemma obj_store_ffw : ffw ge bm m -> ffw ge bm m'.
    Proof.
      intros Hf.
      assert (HC' : forall gp, closed_by gp m -> gp mb = Some (mb, 0) -> closed_by gp m').
      { intros gp HC Hg. apply (store_closed gp m m' ch mb lo v Hst HC Hg).
        destruct Hlo as [(_ & ->) | (-> & ->)]; [left; reflexivity |].
        right. intros b' o' ->. destruct Hstat as (s' & Hs' & _).
        rewrite (Mem.load_store_same _ _ _ _ _ _ Hst) in Hs'. cbn in Hs'. discriminate Hs'. }
      refine (ffw_keep ge bm m m' mb mo (Mem.nextblock_store _ _ _ _ _ _ Hst)
                (fun b ofs k p => Mem.perm_store_1 _ _ _ _ _ _ Hst b ofs k p)
                (fun ch' b z Hb => LD ch' b z (or_introl Hb)) _ _ _ Hmo Hmb Hab HC' Hf).
      - apply LDk; [cbn; lia |].
        pose proof mo_range. unfold FFW_THROW, O_INTERACT_STATUS, RAW_OFF. lia.
      - intros i Hi. apply LDk; [cbn; lia |].
        pose proof mo_range. unfold FFW_COLL, O_INTERACT_STATUS, RAW_OFF. lia.
      - intros z Hz. apply LDk; [cbn; lia |].
        pose proof mo_range. destruct Hz as [-> | ->]; unfold FFW_HH, FFW_HD, O_INTERACT_STATUS, RAW_OFF; lia.
    Qed.

    (* the used object (WMotRWorld.used_ok) lies apart from Mario's object *)
    Lemma obj_store_used : used_ok bm m -> used_ok bm m'.
    Proof.
      apply used_ok_keep.
      - intros o ch' _. apply LDbm.
      - intros ub uo _ A z Hz. apply LD.
        pose proof mo_range as Rmo. pose proof (Ptrofs.unsigned_range uo) as Ruo.
        destruct (proj2 A mb mo Hmo) as [Hne | [Ha | Ha]]; [left; exact Hne | |]; right;
          unfold OBJ_SPAN, O_POSY, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF in *;
          destruct Hlo as [[-> ->] | [-> ->]]; cbn [size_chunk];
          unfold O_INTERACT_STATUS, RAW_OFF; lia.
      - intros mb' mo' Hl. rewrite Hmo in Hl. injection Hl as <- <-.
        apply LD. right. pose proof mo_range.
        unfold POLEPOS_OFF, O_INTERACT_STATUS, RAW_OFF in *.
        destruct Hlo as [[-> ->] | [-> ->]]; cbn [size_chunk]; lia.
      - intros mb' mo' Hl i Hi. rewrite Hmo in Hl. injection Hl as <- <-.
        apply LDk; [cbn; lia | pose proof mo_range; unfold COLL_OFF, O_INTERACT_STATUS, RAW_OFF in *; lia].
    Qed.

    (* the animation world (AnimWorld.anim_w): the store is inside Mario's
       object, away from its animation cells *)
    Lemma obj_store_anim_w : ffw ge bm m -> AnimWorld.anim_w ge bm m -> AnimWorld.anim_w ge bm m'.
    Proof.
      intros (Hgn & EX & FD) AW.
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite Hmo in Lo'. injection Lo' as <- <-.
      pose proof AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & _).
      pose proof B as (Sab & _ & _ & _ & L8 & Lm & _ & _ & _ & D3' & _).
      assert (ab' = ab) by congruence. subst ab'.
      rewrite Lb in L8. injection L8 as <- <-.
      assert (Lm' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb' mo')) by exact Lm.
      rewrite Hmo in Lm'. injection Lm' as <- <-.
      assert (Hab0 : ab <> mb) by exact (Hab ab S5).
      apply (AnimKeep.anim_w_keep ge bm m m' _ FWF AW); cbn [fw_ab fw_bo fw_oo fw_bt fw_ot].
      - rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). apply Ple_refl.
      - intros b ofs k p _ Hp. exact (Mem.perm_store_1 _ _ _ _ _ _ Hst b ofs k p Hp).
      - intros ch' b z _ Hr. apply LD. left. exact (ffw_roffF_bo _ _ _ _ _ _ _ FWF Hr).
      - apply LDbm.
      - apply LD. left. exact Hab0.
      - apply LD. left. exact Hab0.
      - apply LDbm.
      - apply LDbm.
      - right. split; [apply LDbm |]. split; [apply LD; left; exact Hab0 |]. split.
        + intros o ch' Hin. apply LDo; [exact mo_range |].
          destruct Hin as [E | [E | [E | [E | []]]]]; injection E as <- <-; cbn [size_chunk];
            unfold O_INTERACT_STATUS, RAW_OFF; left; lia.
        + intros k rel ch' v' _ _. apply LD. left. exact D3'.
    Qed.

    Lemma obj_store_fworld : fworld m -> fworld m'.
    Proof.
      intros (Ha & Hw & Hmob & Hd & Hf & Hu & Haw & Hlv).
      split; [intros v1 Hl; unfold action_sat in Ha; rewrite LDbm in Hl; exact (Ha v1 Hl) |].
      split; [exact (obj_store_world Hmob Hw) |].
      split; [exact (obj_store_mobj Hmob) |].
      split; [rewrite obj_store_adown; exact Hd |].
      split; [exact (obj_store_ffw Hf) |].
      split; [exact (obj_store_used Hu) |].
      split; [exact (obj_store_anim_w Hf Haw) |].
      (* the level cells are globals' blocks, not Mario's object (ffw's D4) *)
      apply (AnimKeep.lvl_w_keep_ne ge m m' (fun b => b <> mb)); [| intros ch' b z Hb; exact (LD ch' b z (or_introl Hb)) | exact Hlv].
      (* ... and the camera cells are no global's but lvl_w's (cam_w) *)
      intros b Hb.
      destruct Hf as (_ & EX & _).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite Hmo in Lo'. injection Lo' as <- <-.
      exact (FfWorld.lvl_rd_not_sym ge m b _ _ Hlv Hb (FfWorld.ff_Spool _ _ _ _ FWF) ltac:(vm_compute; reflexivity)).
    Qed.

    Lemma obj_store_cells : forall c, read_cells bm m c -> read_cells bm m' c.
    Proof.
      intros c (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
      rewrite <- !LDbm in H1, H2, H3, H4, H5, H6.
      repeat split; try assumption.
      exists bo, oo. split; [rewrite LDbm; exact H7 |].
      assert (E : Mem.load Mint32 m bm OFS_MARIOOBJ = Some (Vptr bo oo)) by exact H7.
      unfold OFS_MARIOOBJ in E. fold MARIOOBJ_OFF in E. rewrite Hmo in E.
      injection E as E1 E2. subst bo oo. rewrite LDk; [exact H8 | cbn; lia |].
      pose proof mo_range. unfold OFS_GFXY, O_INTERACT_STATUS, RAW_OFF. lia.
    Qed.
  End ObjStore.

  Lemma gso_t : forall (x y : ident) (v : val) le, x <> y -> (PTree.set y v le) ! x = le ! x.
  Proof. intros. apply PTree.gso. assumption. Qed.

  Lemma gro_t : forall (i j : ident) (le : temp_env), i <> j ->
    (PTree.remove j le) ! i = le ! i.
  Proof. intros. apply PTree.gro. assumption. Qed.

  Ltac ids_ne := apply Pos.eqb_neq; vm_compute; reflexivity.

  Lemma add_small : forall mo k, 0 <= k ->
    Ptrofs.unsigned mo + k < Ptrofs.modulus ->
    Ptrofs.unsigned (Ptrofs.add mo (Ptrofs.repr k)) = Ptrofs.unsigned mo + k.
  Proof.
    intros mo k Hk Hm. pose proof (Ptrofs.unsigned_range mo).
    rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr k)
      by (unfold Ptrofs.max_unsigned; lia).
    apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
  Qed.

  (* the flags block: one 16-bit store into Mario's object at offset 2 *)
  Lemma blk_flags_eff : forall le m t le' m' out,
    MWF m -> exec_stmt function_entry2 ge empty_env le m blk_flags_t t le' m' out ->
    exists mb mo vv le5 a1 a2,
      Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo)
      /\ Mem.store Mint16signed m mb (Ptrofs.unsigned (Ptrofs.add mo (Ptrofs.repr 2))) vv = Some m'
      /\ le5 ! mario._t'49 = Some (Vptr mb mo)
      /\ (forall i, In i (temps_of a1 ++ temps_of a2) -> i <> mario._t'13)
      /\ RealFrameValue.prov_ok (Sassign a1 a2)
      /\ exec_stmt function_entry2 ge empty_env le5 m (Sassign a1 a2) t le' m' out.
  Proof.
    intros le m t le' m' out HM H. unfold blk_flags_t in H.
    apply seq_set_inv in H as (v48 & E48 & H).
    apply seq_set_inv in H as (v49 & E49 & H).
    apply seq_set_inv in H as (v50 & E50 & H).
    apply seq_set_inv in H as (v51 & E51 & H).
    apply seq_set_inv in H as (v52 & E52 & H).
    pose proof H as Hx. inv H.
    destruct mario_offsets as (O1 & O2 & O3 & O4 & O5 & O6).
    match goal with Hl : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Ha : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      rename Hl into L4; rename Ha into HA end.
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L4 eq_refl O4) as (o3 & E3 & -> & ->).
    destruct (ex_agg _ _ _ _ _ E3 (or_intror eq_refl) I) as (bf3 & L3).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L3 eq_refl O3) as (o2 & E2 & -> & _).
    destruct (ex_agg _ _ _ _ _ E2 (or_intror eq_refl) I) as (bf2 & L2).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L2 eq_refl O2) as (o1 & E1 & -> & _).
    destruct (ex_agg _ _ _ _ _ E1 (or_intror eq_refl) I) as (bf1 & L1).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L1 eq_refl O1) as (o0 & E0 & -> & _).
    destruct (ex_agg _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    pose proof L0 as H49.
    rewrite !gso_t in L0 by ids_ne. rewrite PTree.gss in L0. injection L0 as Hv49.
    pose proof (mobj_of_tmp _ _ _ _ _ _ _ HM E48 E49 Hv49) as Hmo.
    cbn [fst snd] in *.
    inv HA; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    change (Ptrofs.repr 0) with Ptrofs.zero in *. rewrite !Ptrofs.add_zero in *.
    do 6 eexists. split; [exact Hmo |]. split; [eassumption |]. split; [exact H49 |].
    split; [| split; [left; split; reflexivity | exact Hx]].
    cbn [temps_of app]. intros i [<- | [<- | []]]; ids_ne.
  Qed.

  (* the status block: oInteractStatus = 0, a 32-bit store at rawData + 4*43 *)
  Lemma blk_status_eff : forall le m t le' m' out,
    MWF m -> exec_stmt function_entry2 ge empty_env le m blk_status_t t le' m' out ->
    exists mb mo le5 a1 a2,
      Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo)
      /\ Mem.store Mint32 m mb
           (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add mo (Ptrofs.repr 136))
                                        (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43)))))
           (Vint Int.zero) = Some m'
      /\ le5 ! mario._t'13 = Some (Vptr mb mo)
      /\ (forall i, In i (temps_of a1 ++ temps_of a2) -> i <> mario._t'49)
      /\ RealFrameValue.prov_ok (Sassign a1 a2)
      /\ exec_stmt function_entry2 ge empty_env le5 m (Sassign a1 a2) t le' m' out.
  Proof.
    intros le m t le' m' out HM H. unfold blk_status_t in H.
    apply seq_set_inv in H as (v12 & E12 & H).
    apply seq_set_inv in H as (v13 & E13 & H).
    pose proof H as Hx. inv H.
    destruct mario_offsets as (O1 & O2 & O3 & O4 & O5 & O6).
    match goal with Hl : eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf, Ha : assign_loc _ _ _ _ _ _ _ _,
                    Hc : sem_cast _ _ _ _ = Some _ |- _ =>
      rename Hl into LD0; rename Ha into HA; rename Hc into HC end.
    inv LD0.
    match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv He end;
      [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end].
    repeat match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
      inv Hc; try match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ =>
                    solve [inv Hl] end end.
    match goal with He : eval_expr _ _ _ _ (Efield _ _ _) ?va |- _ => rename He into EA end.
    apply eval_expr_Efield_load in EA as (la & oa & bfa & LA & DA).
    destruct (lv_ufield _ _ _ _ _ _ _ _ _ _ LA eq_refl O6) as (o5 & E5 & Ho5 & Hbfa).
    cbn [snd] in Hbfa. subst bfa.
    inv DA; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    destruct (ex_agg _ _ _ _ _ E5 (or_intror eq_refl) I) as (bf5 & L5).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L5 eq_refl O5) as (o0 & E0 & Ho0 & _).
    destruct (ex_agg _ _ _ _ _ E0 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    pose proof L0 as H13.
    rewrite PTree.gss in L0. injection L0 as Hv13.
    pose proof (mobj_of_tmp _ _ _ _ _ _ _ HM E12 E13 Hv13) as Hmo.
    cbn [fst snd] in *. subst.
    match goal with Hop : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ =>
      cbn in Hop; injection Hop as <- <- end.
    cbn in HC. injection HC as <-.
    inv HA; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    change (Ptrofs.repr 0) with Ptrofs.zero in *. rewrite !Ptrofs.add_zero in *.
    do 5 eexists. split; [exact Hmo |]. split; [eassumption |]. split; [exact H13 |].
    split; [| split; [right; split; reflexivity | exact Hx]].
    cbn [temps_of app]. intros i [<- | []]; ids_ne.
  Qed.

  (* ---- the two store blocks keep the frame state ---- *)
  (* GOAL 1's statement-level facts (frame_call_ok_linked12) and the SafeB
     facts the twelve-TU capstone derives from SafeB_syms_ok *)
  Hypothesis Hchase : chase_safe_stmt bm SafeB MWF.
  Hypothesis Hstore : store_safe_stmt lp bm SafeB MWF.
  Hypothesis HnsBM : ~ SafeB bm.
  Hypothesis HnsAB : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ~ SafeB ab.
  Hypothesis HnsBC : forall m bc oc, MWF m -> Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> ~ SafeB bc.

  Lemma mobj_safe : forall m mb mo, MWF m ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> SafeB mb.
  Proof.
    intros m mb mo HM Hmo.
    assert (Hlv : Mem.loadv Mptr m (Vptr bm (Ptrofs.repr 136)) = Some (Vptr mb mo)) by exact Hmo.
    exact (Hchase 136 m mb mo marioObj_offset_mario HM Hlv).
  Qed.

  (* the two stores are in Mario's own object, off the cells MF keeps *)
  Lemma obj_store_MF : forall m m' ch lo v mb mo,
    Mem.store ch m mb lo v = Some m' ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) -> mb <> bm ->
    (lo = Ptrofs.unsigned mo + 2 /\ ch = Mint16signed)
      \/ (lo = Ptrofs.unsigned mo + O_INTERACT_STATUS /\ ch = Mint32) ->
    fworld m -> MF ge bm m m'.
  Proof.
    intros m m' ch lo v mb mo Hst Hmo Hmb Hlo Hw. pose proof Hw as (_ & _ & _ & _ & Hf & _ & _ & HL).
    apply (mf_hole_t ge bm (fworld_bm m Hw) m m' mb mo [] Hf HL).
    - rewrite (Mem.nextblock_store _ _ _ _ _ _ Hst). apply Ple_refl.
    - exact Hmo.
    - reflexivity.
    - left. reflexivity.
    - intros ch' b z _ _ _ H. apply (Mem.load_store_other _ _ _ _ _ _ Hst). unfold ocell, O_INTERACT_STATUS, RAW_OFF in *.
      destruct H as [N | H]; [left; exact N | right].
      destruct Hlo as [(-> & ->) | (-> & ->)]; cbn [size_chunk]; lia.
    - left. reflexivity.
    - intros o _. apply (Mem.load_store_other _ _ _ _ _ _ Hst). left. exact (not_eq_sym Hmb).
    - intros o _. apply (Mem.load_store_other _ _ _ _ _ _ Hst). left. exact (not_eq_sym Hmb).
  Qed.

  Lemma obj_store_FS : forall (c0 : MarioFoot.start) m m' ch lo v mb mo,
    budget_ok c0 -> FS c0 m -> mem_ok m' ->
    Mem.store ch m mb lo v = Some m' ->
    Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr mb mo) ->
    (lo = Ptrofs.unsigned mo + 2 /\ ch = Mint16signed)
      \/ (lo = Ptrofs.unsigned mo + O_INTERACT_STATUS /\ ch = Mint32) ->
    (exists s', Mem.load Mint32 m' mb (Ptrofs.unsigned mo + O_INTERACT_STATUS) = Some (Vint s')
                /\ Int.and s' (Int.repr STOMP_BITS) = Int.zero) ->
    FS c0 m'.
  Proof.
    intros c0 m m' ch lo v mb mo Hb HF Hok' Hst Hmo Hlo Hstat.
    destruct HF as (Hok & Hw & Hcells).
    pose proof (proj2 (proj2 Hok)) as HM.
    pose proof (mobj_safe m mb mo HM Hmo) as Hsafe.
    assert (Hmb : mb <> bm) by (intros ->; exact (HnsBM Hsafe)).
    assert (Hab : forall ab, Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab -> ab <> mb)
      by (intros ab Hab ->; exact (HnsAB mb Hab Hsafe)).
    assert (Hbc : forall bc oc, Mem.load Mptr m bm 156 = Some (Vptr bc oc) -> bc <> mb)
      by (intros bc oc Hl ->; exact (HnsBC m mb oc HM Hl Hsafe)).
    apply (chain_step c0 m m'); [ | exact Hb | exact (conj Hok (conj Hw Hcells)) | exact Hok' ].
    intros c Hrc _. split; [exact (obj_store_MF m m' ch lo v mb mo Hst Hmo Hmb Hlo Hw) | split].
    - exact (obj_store_fworld m m' ch lo v mb mo Hst Hmo Hmb Hlo Hstat Hab Hbc Hw).
    - exists c. split; [exact (obj_store_cells m m' ch lo v mb mo Hst Hmo Hmb Hlo c Hrc) |].
      apply rt_refl.
  Qed.

  Lemma store_mem_ok : forall m m' ch lo v mb a1 a2 le0 t out,
    mem_ok m -> Mem.store ch m mb lo v = Some m' -> mb <> bm ->
    RealFrameValue.prov_ok (Sassign a1 a2) ->
    (forall b o, le0 ! mario._t'49 = Some (Vptr b o) -> SafeB b) ->
    (forall b o, le0 ! mario._t'13 = Some (Vptr b o) -> SafeB b) ->
    exec_stmt function_entry2 ge empty_env le0 m (Sassign a1 a2) t le0 m' out ->
    mem_ok m'.
  Proof.
    intros m m' ch lo v mb a1 a2 le0 t out (Hv & Hnt & HM) Hst Hmb Hprov H49 H13 Hx.
    destruct (Hstore empty_env le0 m a1 a2 t le0 m' out (Hnoa m HM) HM Hprov H49 H13 Hx)
      as (_ & HM').
    split; [exact (Mem.store_valid_block_1 _ _ _ _ _ _ Hst _ Hv) |].
    split; [| exact HM'].
    intros v1 Hl. apply Hnt.
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst) in Hl; [exact Hl | left; congruence].
  Qed.

  Lemma oblk_flags_ok : forall (c0 : MarioFoot.start), budget_ok c0 ->
    obl_ok ge mario._gMarioState tyMSp (FS c0) (OBlk blk_flags_t).
  Proof.
    intros c0 Hb. cbn [obl_ok]. intros le m t le' m' out HF Hx.
    pose proof HF as (Hok & (_ & Hw & Hmob & _) & _).
    pose proof (proj2 (proj2 Hok)) as HM.
    destruct (blk_flags_eff le m t le' m' out HM Hx)
      as (mb & mo & vv & le5 & a1 & a2 & Hmo & Hst & H49 & Ht & Hprov & Hasg).
    pose proof (mobj_safe m mb mo HM Hmo) as Hsafe.
    destruct (Hmob mb mo Hmo) as (Hmod & _ & _).
    rewrite add_small in Hst by (unfold OBJ_SIZE in Hmod; lia).
    pose proof (exec_assign_agree _ _ (PTree.remove mario._t'13 le5) _ _ _ _ _ _ _ Hasg
                  (fun i Hi => gro_t _ _ _ (Ht i Hi))) as Hasg0.
    assert (Hok' : mem_ok m').
    { refine (store_mem_ok m m' _ _ _ mb a1 a2 _ _ _ Hok Hst _ Hprov _ _ Hasg0).
      - intros ->. exact (HnsBM Hsafe).
      - intros b o Hl. rewrite PTree.gro in Hl by ids_ne. rewrite H49 in Hl.
        injection Hl as <- _. exact Hsafe.
      - intros b o Hl. rewrite PTree.grs in Hl. discriminate Hl. }
    refine (obj_store_FS c0 m m' _ _ _ mb mo Hb HF Hok' Hst Hmo (or_introl (conj eq_refl eq_refl)) _).
    destruct Hw as (_ & _ & _ & _ & _ & _ & mb' & mo' & s0 & n & Hl & Hs & Hz & _).
    rewrite Hmo in Hl. injection Hl as E1 E2. subst mb' mo'.
    exists s0. split; [| exact Hz].
    rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hs |].
    right. right. cbn [size_chunk]. unfold O_INTERACT_STATUS, RAW_OFF. lia.
  Qed.

  Lemma oblk_status_ok : forall (c0 : MarioFoot.start), budget_ok c0 ->
    obl_ok ge mario._gMarioState tyMSp (FS c0) (OBlk blk_status_t).
  Proof.
    intros c0 Hb. cbn [obl_ok]. intros le m t le' m' out HF Hx.
    pose proof HF as (Hok & (_ & _ & Hmob & _) & _).
    pose proof (proj2 (proj2 Hok)) as HM.
    destruct (blk_status_eff le m t le' m' out HM Hx)
      as (mb & mo & le5 & a1 & a2 & Hmo & Hst & H13 & Ht & Hprov & Hasg).
    pose proof (mobj_safe m mb mo HM Hmo) as Hsafe.
    destruct (Hmob mb mo Hmo) as (Hmod & _ & _).
    assert (E172 : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43))) = 172)
      by (vm_compute; reflexivity).
    assert (Hoff : Ptrofs.unsigned (Ptrofs.add (Ptrofs.add mo (Ptrofs.repr 136))
                     (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr 43))))
                   = Ptrofs.unsigned mo + O_INTERACT_STATUS).
    { pose proof (Ptrofs.unsigned_range mo).
      rewrite Ptrofs.add_unsigned, E172, add_small by (unfold OBJ_SIZE in Hmod; lia).
      rewrite Ptrofs.unsigned_repr; [unfold O_INTERACT_STATUS, RAW_OFF; lia |].
      unfold Ptrofs.max_unsigned, OBJ_SIZE in *. lia. }
    rewrite Hoff in Hst.
    pose proof (exec_assign_agree _ _ (PTree.remove mario._t'49 le5) _ _ _ _ _ _ _ Hasg
                  (fun i Hi => gro_t _ _ _ (Ht i Hi))) as Hasg0.
    assert (Hok' : mem_ok m').
    { refine (store_mem_ok m m' _ _ _ mb a1 a2 _ _ _ Hok Hst _ Hprov _ _ Hasg0).
      - intros ->. exact (HnsBM Hsafe).
      - intros b o Hl. rewrite PTree.grs in Hl. discriminate Hl.
      - intros b o Hl. rewrite PTree.gro in Hl by ids_ne. rewrite H13 in Hl.
        injection Hl as <- _. exact Hsafe. }
    refine (obj_store_FS c0 m m' _ _ _ mb mo Hb HF Hok' Hst Hmo (or_intror (conj eq_refl eq_refl)) _).
    exists Int.zero. split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst) |].
    apply Int.and_zero_l.
  Qed.

  (* ======================================================================= *)
  (* THE OTHER CALLS' ROWS, path-sensitive (2026-10-23).  Only the calls     *)
  (* that stay live in WMotR (ema_live: the wind blocks' calls dropped by    *)
  (* clw) carry a row; computed, that is play_infinite_stairs_music() alone  *)
  (* (ema_live_anys).  The old row ranged over ema_obls, including the      *)
  (* linked spawn_wind_particles with ANY arguments from ANY fworld memory, *)
  (* and was FALSE as stated (the phantom free list; see clw above).  The   *)
  (* unstaged frame_split, which used it, is gone.                           *)
  (* ======================================================================= *)
  Definition seg_any_rows : Prop :=
    forall f fty al fd vargs, In (OAny f fty al) ema_live -> resolves f fd ->
      seg_ok fd vargs (fun _ => True).

  (* a dead floor-type guard leaves memory as it is, in the frame world:
     m->floor is a WMotR surface, whose type is not the guard's *)
  Lemma guard_mem : forall t1 t2 t3 n s1 le m t le' m' out,
    MWF m -> wmotr_world bm m -> ~ In (Int.signed n) wmotr_surface_types ->
    exec_stmt function_entry2 ge empty_env le m (wind_guard t1 t2 t3 n s1) t le' m' out -> m' = m.
  Proof.
    intros t1 t2 t3 n s1 le m t le' m' out HM Hw Hn H. unfold wind_guard in H.
    destruct guard_offsets as (Ofl & Oty).
    apply seq_set_inv in H as (v1 & E1 & H).
    apply seq_set_inv in H as (v2 & E2 & H).
    apply seq_set_inv in H as (v3 & E3 & H).
    pose proof (eval_gms _ _ _ E1) as (gb & Hg & Hl1).
    (* v2 = m->floor *)
    apply eval_expr_Efield_load in E2 as (l2 & o2 & bf2 & L2 & D2).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L2 eq_refl Ofl) as (o0 & B2 & -> & ->).
    destruct (ex_agg _ _ _ _ _ B2 (or_intror eq_refl) I) as (bf0 & L0).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L0.
    rewrite PTree.gss in L0. injection L0 as ->.
    destruct (Hgms m HM gb l2 o0 Hg Hl1) as [-> ->].
    inv D2; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    match goal with Hl : Mem.loadv _ _ _ = Some v2 |- _ => rename Hl into Hl2 end.
    change (Ptrofs.add Ptrofs.zero (Ptrofs.repr (fst (104, Full)))) with (Ptrofs.repr 104) in Hl2.
    cbn [Mem.loadv] in Hl2. change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hl2.
    (* v3 = floor->type: the guard dereferences m->floor, so v2 is a
       pointer here (the real code reaches it only past the `floor == NULL`
       return), and then a WMotR surface *)
    apply eval_expr_Efield_load in E3 as (l3 & o3 & bf3 & L3 & D3).
    destruct (lv_field _ _ _ _ _ _ _ _ _ _ L3 eq_refl Oty) as (o4 & B3 & -> & ->).
    destruct (ex_agg _ _ _ _ _ B3 (or_intror eq_refl) I) as (bf4 & L4).
    apply eval_lvalue_Ederef_base, eval_expr_Etempvar_val in L4.
    rewrite PTree.gss in L4. injection L4 as E4. subst v2.
    destruct Hw as (_ & _ & Hf & _).
    destruct (surface_ok_ptr _ _ _ _ eq_refl (Hf _ Hl2)) as (sb & so & ty & E & Hty & Hin).
    injection E as <- <-.
    inv D3; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
    match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
    match goal with Hl : Mem.loadv _ _ _ = Some v3 |- _ => rename Hl into Hl3 end.
    cbn [fst] in Hl3. rewrite Ptrofs.add_zero in Hl3. cbn [Mem.loadv] in Hl3.
    rewrite Hty in Hl3. injection Hl3 as <-.
    (* the test is false *)
    assert (Hne : Int.eq ty n = false).
    { destruct (Int.eq ty n) eqn:Eq; [| reflexivity].
      apply Int.same_if_eq in Eq. subst ty. exfalso. exact (Hn Hin). }
    inv H.
    match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv He end;
      [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end].
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He end;
      [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end].
    match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv He end;
      [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end].
    match goal with Hg3 : (PTree.set t3 _ _) ! t3 = Some _ |- _ =>
      rewrite PTree.gss in Hg3; injection Hg3 as <- end.
    match goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => rename Hs into Hsb end.
    cbv [sem_binary_operation sem_cmp] in Hsb. unfold sem_binarith in Hsb. cbn in Hsb.
    unfold sem_cast in Hsb. cbn in Hsb. cbv [Archi.ptr64] in Hsb. cbn in Hsb.
    rewrite Hne in Hsb. injection Hsb as <-.
    match goal with Hb : bool_val _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as <- end.
    match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
      change b with false in Hx; cbv beta iota in Hx; inv Hx end.
    reflexivity.
  Qed.

  Lemma guard_hs : forall (c0 : MarioFoot.start) s, dead_guard s = true -> forall le m t le' m' out,
    FS c0 m -> exec_stmt function_entry2 ge empty_env le m s t le' m' out -> FS c0 m'.
  Proof.
    intros c0 s Hd le m t le' m' out HF H.
    destruct (dead_guard_spec s Hd) as (t1 & t2 & t3 & n & s1 & -> & Hn).
    pose proof HF as ((_ & _ & HM) & (_ & Hw & _) & _).
    rewrite (guard_mem t1 t2 t3 n s1 le m t le' m' out HM Hw Hn H). exact HF.
  Qed.


  (* ======================================================================= *)
  (* THE STAGED SPLIT: the dispatch's floor refresh.  update_mario_inputs    *)
  (* leaves Mario's floorHeight a floor refresh of his height (fresh);       *)
  (* mario_handle_special_floors and mario_process_interactions keep it;    *)
  (* each dispatch case gets it (in every action group since 2026-12-24: the *)
  (* airborne / automatic condition left a stale floorHeight in the other   *)
  (* groups, whose handlers set pos[1] := floorHeight; MovSplit) and,       *)
  (* when it returns nonzero (the loop goes on), leaves it so again.  The   *)
  (* loop's invariant: inLoop = 0, or fresh.                                 *)
  (* ======================================================================= *)

  (* the extra precondition and the postcondition of each call's row *)
  (* a dispatcher is entered from its own case of the switch on
     m->action & ACT_GROUP_MASK (448): the action cell holds an integer in
     the dispatcher's group (2026-10-23, NaSplit; the rows used to range
     over every action, e.g. the submerged dispatcher over walking) *)
  Definition grp_ok (f : ident) (m : mem) : Prop :=
    exists a, Mem.load Mint32 m bm 12 = Some (Vint a)
      /\ Int.unsigned (Int.and a (Int.repr 448)) = disp_grp f.
  Definition xpre (f : ident) (m : mem) : Prop :=
    if is_fk f then (floor_null bm m \/ fresh bm m)
    else if is_disp f then (fresh bm m /\ grp_ok f m) else True.
  (* update_mario_inputs leaves the floor NULL (out of bounds: its second
     find_floor missed; the DEATH warp is set) or fresh; the two calls
     after it keep that *)
  Definition post_of (f : ident) (m' : mem) (vr : val) : Prop :=
    if is_umi f || is_fk f then (floor_null bm m' \/ fresh bm m')
    else if is_disp f then (vr = Vint Int.zero \/ fresh bm m') else True.
  Definition pre_of (f : ident) (v : val) (m : mem) : Prop := gms_val v m /\ xpre f m.

  (* COLLIDED LIST = POOL SLOTS (2026-12-24, CollSlots): only
     mario_process_interactions' row assumes it.  It is carried from the
     frame's start to that call by slot_rows: each call before it keeps it
     (a claim of its own, beside the call's row), with the floor slack
     (fl_slack), which update_mario_inputs leaves. *)
  Definition is_mpi (f : ident) : bool := Pos.eqb f mario._mario_process_interactions.
  Definition mpi_in (m : mem) : Prop := coll_slots bm m /\ fl_slack bm m.
  Definition spre (f : ident) (m : mem) : Prop := if is_mpi f then mpi_in m else True.
  Definition row_pre (f : ident) (v : val) (m : mem) : Prop := pre_of f v m /\ spre f m.
  Definition slot_row (Pin Pout : mem -> Prop) (f : ident) : Prop :=
    forall fd v m t m' vr c, resolves f fd ->
      mem_ok m -> fworld m -> pre_of f v m -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m fd [v] t m' vr ->
      Pin m -> Pout m'.
  Definition slot_rows : Prop :=
    slot_row (coll_slots bm) (coll_slots bm) mario._mario_reset_bodystate
    /\ slot_row (coll_slots bm) mpi_in mario._update_mario_inputs
    /\ slot_row mpi_in mpi_in mario._mario_handle_special_floors.

  (* a row with a weaker assumption is a row *)
  Lemma seg_okR_pre : forall tk fd vargs (pre pre' : mem -> Prop) post,
    (forall m, pre' m -> pre m) -> seg_okG tk fd vargs pre post -> seg_okG tk fd vargs pre' post.
  Proof.
    intros tk fd vargs pre pre' post Hp H m t m' vr c A B C D E F G.
    exact (H m t m' vr c A B (Hp m C) D E F G).
  Qed.

  (* THE ROWS: every `f(gMarioState)` call of the body *)
  Definition seg_call_rows_fr : Prop :=
    forall f fd v, In (OCall f) ema_obls -> resolves f fd -> seg_okG (is_mpi f = true) fd [v] (row_pre f v) (post_of f).

  (* ... the airborne dispatcher's apart (AirSplit.air_seg proves it) *)
  Definition seg_call_rows_naF : Prop :=
    forall f fd v, In (OCall f) ema_obls -> f <> mario._mario_execute_airborne_action ->
      resolves f fd -> seg_okG (is_mpi f = true) fd [v] (row_pre f v) (post_of f).

  Lemma seg_ok_pre : forall fd vargs (pre pre' : mem -> Prop),
    (forall m, pre' m -> pre m) -> seg_ok fd vargs pre -> seg_ok fd vargs pre'.
  Proof.
    intros fd vargs pre pre' Hp H m t m' vr c A B C D E F G. exact (H m t m' vr c A B (Hp m C) D E F G).
  Qed.

  (* the plain calls' obligations *)
  Lemma obl_FS : forall (c0 : MarioFoot.start) o, seg_call_rows_fr -> seg_any_rows -> budget_ok c0 ->
    In o ema_live -> nonspecial o = true ->
    obl_ok ge mario._gMarioState tyMSp (FS c0) o.
  Proof.
    intros c0 o Hrc Hra Hb Hlive Hns. pose proof (ema_live_incl o Hlive) as Hin.
    destruct o as [f | f fty al | st].
    - apply (ocall_ok c0 f Hb Hin). intros fd v Hr.
      apply (seg_ok_pre fd [v] (row_pre f v)); [| refine (seg_okR_ok _ _ _ _ (seg_okG_mono _ False _ _ _ _ _ (Hrc f fd v Hin Hr)));
        intros E; unfold is_mpi in E; cbn [nonspecial] in Hns; unfold is_fk in Hns; rewrite E, !orb_true_r in Hns; discriminate Hns].
      intros m Hg. cbn [nonspecial] in Hns.
      assert (Hsp : spre f m).
      { unfold spre, is_mpi. destruct (Pos.eqb f mario._mario_process_interactions) eqn:E; [| exact I].
        exfalso. unfold is_fk in Hns. rewrite E, !orb_true_r in Hns. discriminate Hns. }
      split; [| exact Hsp]. split; [exact Hg |]. unfold xpre.
      apply negb_true_iff in Hns. apply orb_false_iff in Hns as [Hns Hd].
      apply orb_false_iff in Hns as [_ Hf]. rewrite Hf, Hd. exact I.
    - exact (oany_ok c0 f fty al Hb Hin (fun fd vargs' Hr => Hra f fty al fd vargs' Hlive Hr)).
    - assert (Hs : In st ema_blks).
      { unfold ema_blks. apply in_flat_map. exists (OBlk st). split; [exact Hin | left; reflexivity]. }
      rewrite ema_blks_eq in Hs. destruct Hs as [<- | [<- | []]].
      + exact (oblk_flags_ok c0 Hb).
      + exact (oblk_status_ok c0 Hb).
  Qed.

  (* memory-only stages *)
  Definition hs (P Q : mem -> Prop) (s : statement) : Prop :=
    forall le m t le' m' out, P m -> exec_stmt function_entry2 ge empty_env le m s t le' m' out -> Q m'.

  Lemma hs_seq : forall (P Q R : mem -> Prop) s1 s2,
    hs P Q s1 -> hs Q R s2 -> (forall m, Q m -> R m) -> hs P R (Ssequence s1 s2).
  Proof.
    intros P Q R s1 s2 H1 H2 HQR le m t le' m' out HP H. inv H.
    - match goal with E1 : exec_stmt _ _ _ _ _ s1 _ _ _ _, E2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
        exact (H2 _ _ _ _ _ _ (H1 _ _ _ _ _ _ HP E1) E2) end.
    - match goal with E1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => exact (HQR _ (H1 _ _ _ _ _ _ HP E1)) end.
  Qed.

  Lemma hs_if : forall (P Q : mem -> Prop) a s1 s2, hs P Q s1 -> hs P Q s2 -> hs P Q (Sifthenelse a s1 s2).
  Proof.
    intros P Q a s1 s2 H1 H2 le m t le' m' out HP H. inv H.
    match goal with E : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
      destruct b; [exact (H1 _ _ _ _ _ _ HP E) | exact (H2 _ _ _ _ _ _ HP E)] end.
  Qed.

  Lemma hs_pure : forall (P Q : mem -> Prop) s, fs_pure s = true -> (forall m, P m -> Q m) -> hs P Q s.
  Proof.
    intros P Q s Hp HPQ le m t le' m' out HP H. rewrite (fs_pure_mem _ _ _ _ _ _ _ _ _ H Hp). exact (HPQ _ HP).
  Qed.

  Lemma hs_cl : forall (c0 : MarioFoot.start) s, seg_call_rows_fr -> seg_any_rows -> budget_ok c0 ->
    cl mario._gMarioState tyMSp s = Some (obls_of s) ->
    (forall o, In o (obls_of s) -> In o ema_live) ->
    forallb nonspecial (obls_of s) = true ->
    hs (FS c0) (FS c0) s.
  Proof.
    intros c0 s Hrc Hra Hb Hcl Hin Hns le m t le' m' out HP H.
    refine (cl_sound ge mario._gMarioState tyMSp (FS c0) s (obls_of s) Hcl _ le m t le' m' out HP H).
    apply Forall_forall. intros o Ho.
    rewrite forallb_forall in Hns.
    exact (obl_FS c0 o Hrc Hra Hb (Hin o Ho) (Hns o Ho)).
  Qed.

  (* the path-sensitive collector is sound: a dead floor guard keeps FS *)
  Lemma clw_sound : forall (c0 : MarioFoot.start) s l, clw s = Some l ->
    Forall (obl_ok ge mario._gMarioState tyMSp (FS c0)) l -> hs (FS c0) (FS c0) s.
  Proof.
    intros c0 s. induction s; intros ol E F; cbn [clw] in E;
      try exact (cl_sound ge mario._gMarioState tyMSp (FS c0) _ ol E F).
    destruct (dead_guard s1) eqn:Hd.
    - apply (hs_seq _ (FS c0)); [exact (guard_hs c0 s1 Hd) | exact (IHs2 ol E F) | intros; assumption].
    - destruct (cl_head (Ssequence s1 s2)).
      + exact (cl_sound ge mario._gMarioState tyMSp (FS c0) _ ol E F).
      + destruct (ocat_some _ _ _ E) as (x & y & Hx & Hy & ->).
        apply Forall_app in F. destruct F as (Fx & Fy).
        apply (hs_seq _ (FS c0)); [| exact (IHs2 y Hy Fy) | intros; assumption].
        exact (cl_sound ge mario._gMarioState tyMSp (FS c0) _ x Hx Fx).
  Qed.

  Lemma hs_clw : forall (c0 : MarioFoot.start) s, seg_call_rows_fr -> seg_any_rows -> budget_ok c0 ->
    clw s = Some (obls_ofw s) ->
    (forall o, In o (obls_ofw s) -> In o ema_live) ->
    forallb nonspecial (obls_ofw s) = true ->
    hs (FS c0) (FS c0) s.
  Proof.
    intros c0 s Hrc Hra Hb Hcl Hin Hns.
    apply (clw_sound c0 s (obls_ofw s) Hcl).
    apply Forall_forall. intros o Ho.
    rewrite forallb_forall in Hns.
    exact (obl_FS c0 o Hrc Hra Hb (Hin o Ho) (Hns o Ho)).
  Qed.

  (* one `t = gMarioState; f(t)` call, with its row's pre and post *)
  Lemma ocall_stepR : forall (c0 : MarioFoot.start) s f le m t le' m' out,
    budget_ok c0 -> gms_call mario._gMarioState tyMSp s = Some f -> In (OCall f) ema_obls -> (is_mpi f = true -> st_tk c0) ->
    (forall fd v, resolves f fd -> seg_okG (is_mpi f = true) fd [v] (row_pre f v) (post_of f)) ->
    FS c0 m -> xpre f m -> spre f m ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    FS c0 m' /\ out = Out_normal
    /\ exists tv o rt cc v vr,
         s = Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
               (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])
         /\ le' = set_opttemp o vr (PTree.set tv v le) /\ post_of f m' vr.
  Proof.
    intros c0 s f le m t le' m' out Hb Eg Hin Htk Hrow HF Hx Hsp H.
    destruct (gms_call_spec mario._gMarioState tyMSp s f Eg) as (tv & o & rt & cc & ->).
    inv H; [| match goal with E2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv E2 end;
              congruence].
    match goal with E1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv E1 end.
    match goal with E2 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv E2 end.
    match goal with Hv : eval_expr _ _ _ _ (Evar f _) _ |- _ =>
      destruct (eval_Evar_fun _ _ _ _ _ _ _ _ Hv) as (bf & Hbf & ->) end.
    match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
    match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht end.
    2: match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hg : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      rewrite PTree.gss in Hg; injection Hg as <- end.
    match goal with Hc : classify_fun _ = fun_case_f _ _ _ |- _ =>
      cbn in Hc; injection Hc as <- <- <- end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rename Hc into Hcast end.
    match goal with Hev : eval_expr _ _ _ _ (Evar mario._gMarioState tyMSp) ?v |- _ =>
      rename Hev into Hgv0; rename v into v0 end.
    match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd,
                    Ht' : type_of_fundef ?fd = _ |- _ =>
      rename Hf into Hev; rename Hff into Hff0; rename Ht' into Hty end.
    match type of Hcast with sem_cast _ _ _ _ = Some ?v' =>
      assert (v' = v0) as -> by (unfold tyMSp, tptr, sem_cast in Hcast; cbn in Hcast;
        destruct v0; try discriminate Hcast; injection Hcast as <-; reflexivity) end.
    pose proof (eval_gms _ _ _ Hgv0) as Hgv.
    destruct HF as (Hok & Hw & c1 & Hrc & Hmc & K0).
    assert (Hok' : mem_ok m').
    { eapply (mem_ok_call f _ _ _ _ _ [v0] [tyMSp] rt cc (in_calls f Hin)
                (ex_intro _ bf (conj Hbf Hff0)) Hty (is_wty_ms rt cc)); [ | | exact Hok | exact Hev ].
      - intros _. destruct v0; cbn; try exact I.
        destruct Hgv as (gb & Hg & Hl).
        exact (Hgms _ (proj2 (proj2 Hok)) gb b i Hg Hl).
      - unfold sargs_ok, sig_sub32. rewrite Hty. cbn. discriminate. }
    pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                  wmotr_cannon wmotr_cannons_proved c0 c1 Hb Hmc) as Hb1.
    destruct (Hrow _ v0 (ex_intro _ bf (conj Hbf Hff0)) _ _ _ _ c1 Hok Hw (conj (conj Hgv Hx) Hsp) Hok' Hrc Hb1 Hev)
      as (K & Hw' & (c2 & Hrc2 & Hmc2) & Hpost).
    split; [exact (conj Hok' (conj Hw' (ex_intro _ c2 (conj Hrc2 (conj (rt_trans _ _ _ _ _ Hmc Hmc2) (MF_trans _ _ _ _ _ K0 (mf_mono _ _ _ _ _ _ Htk K))))))) |].
    split; [reflexivity |].
    do 6 eexists. split; [reflexivity |]. split; [reflexivity | exact Hpost].
  Qed.

  Lemma hs_call : forall (c0 : MarioFoot.start) s f (Q : mem -> Prop) (P : mem -> Prop),
    budget_ok c0 -> gms_call mario._gMarioState tyMSp s = Some f -> In (OCall f) ema_obls -> (is_mpi f = true -> st_tk c0) ->
    seg_call_rows_fr -> (forall m, P m -> FS c0 m /\ xpre f m /\ spre f m) ->
    (forall m vr, FS c0 m -> post_of f m vr -> Q m) ->
    hs P Q s.
  Proof.
    intros c0 s f Q P Hb Eg Hin Htk Hrc HP HQ le m t le' m' out Hp H.
    destruct (HP m Hp) as (HF & Hx & Hsp).
    destruct (ocall_stepR c0 s f le m t le' m' out Hb Eg Hin Htk (fun fd v Hr => Hrc f fd v Hin Hr) HF Hx Hsp H)
      as (HF' & _ & _ & _ & _ & _ & _ & vr & _ & _ & Hpost).
    exact (HQ m' vr HF' Hpost).
  Qed.

  (* the run of a `t = gMarioState; f(t)` statement is one call *)
  Lemma ocall_ev : forall s f le m t le' m' out,
    gms_call mario._gMarioState tyMSp s = Some f ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    exists fd v t1 vr, resolves f fd /\ gms_val v m /\ eval_funcall function_entry2 ge m fd [v] t1 m' vr.
  Proof.
    intros s f le m t le' m' out Eg H.
    destruct (gms_call_spec mario._gMarioState tyMSp s f Eg) as (tv & o & rt & cc & ->).
    inv H; [| match goal with E2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv E2 end;
              congruence].
    match goal with E1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv E1 end.
    match goal with E2 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv E2 end.
    match goal with Hv : eval_expr _ _ _ _ (Evar f _) _ |- _ =>
      destruct (eval_Evar_fun _ _ _ _ _ _ _ _ Hv) as (bf & Hbf & ->) end.
    match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
    match goal with Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht end.
    2: match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hg : (PTree.set _ _ _) ! _ = Some _ |- _ =>
      rewrite PTree.gss in Hg; injection Hg as <- end.
    match goal with Hc : classify_fun _ = fun_case_f _ _ _ |- _ =>
      cbn in Hc; injection Hc as <- <- <- end.
    match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Hc; rename Hc into Hcast end.
    match goal with Hev : eval_expr _ _ _ _ (Evar mario._gMarioState tyMSp) ?v |- _ =>
      rename Hev into Hgv0; rename v into v0 end.
    match goal with Hf : eval_funcall _ _ _ ?fd _ _ _ _, Hff : Genv.find_funct _ _ = Some ?fd |- _ =>
      rename Hf into Hev; rename Hff into Hff0 end.
    match type of Hcast with sem_cast _ _ _ _ = Some ?v' =>
      assert (v' = v0) as -> by (unfold tyMSp, tptr, sem_cast in Hcast; cbn in Hcast;
        destruct v0; try discriminate Hcast; injection Hcast as <-; reflexivity) end.
    do 4 eexists. split; [exists bf; split; [exact Hbf | exact Hff0] |].
    split; [exact (eval_gms _ _ _ Hgv0) | exact Hev].
  Qed.

  (* a staged call before the interactions keeps the slots fact beside the
     frame state *)
  Lemma hs_slots : forall (c0 : MarioFoot.start) s f (P Q Pin Pout : mem -> Prop),
    budget_ok c0 -> gms_call mario._gMarioState tyMSp s = Some f -> slot_row Pin Pout f ->
    (forall m, P m -> FS c0 m /\ xpre f m) -> (forall m, Q m -> FS c0 m) ->
    hs P Q s -> hs (fun m => P m /\ Pin m) (fun m => Q m /\ Pout m) s.
  Proof.
    intros c0 s f P Q Pin Pout Hb Eg Hsr HP HQ Hs le m t le' m' out (Hp & Hsl) H.
    pose proof (Hs le m t le' m' out Hp H) as HQ'. split; [exact HQ' |].
    destruct (HP m Hp) as ((Hok & Hw & c & Hc & Hmc & _) & Hx). destruct (HQ m' HQ') as (Hok' & _).
    pose proof (chain_keeps_budget wmotr_floor wmotr_gap_proved wmotr_pole wmotr_poles_proved
                  wmotr_cannon wmotr_cannons_proved c0 c Hb Hmc) as Hbc.
    destruct (ocall_ev s f le m t le' m' out Eg H) as (fd & v & t1 & vr & Hr & Hgv & Hev).
    exact (Hsr fd v m t1 m' vr c Hr Hok Hw (conj Hgv Hx) Hok' Hc Hbc Hev Hsl).
  Qed.

  (* the flags store (gfx.node.flags, bytes 2..3 of Mario's object) misses it *)
  Lemma flags_slots : forall m, MWF m -> fworld m -> forall le t le' m' out,
    exec_stmt function_entry2 ge empty_env le m blk_flags_t t le' m' out ->
    coll_slots bm m -> coll_slots bm m'.
  Proof.
    intros m HM (_ & _ & Hmob & _ & Hf & _) le t le' m' out Hx Hsl.
    destruct (blk_flags_eff le m t le' m' out HM Hx) as (mb & mo & vv & _ & _ & _ & Hmo & Hst & _).
    destruct (Hmob mb mo Hmo) as (Hmod & _ & _).
    rewrite add_small in Hst by (unfold OBJ_SIZE in Hmod; lia).
    destruct Hf as (_ & (d & F) & _).
    pose proof (ff_D1 _ _ _ _ F) as D1. pose proof (ff_Lo _ _ _ _ F) as Lo.
    change FFW_OBJ with MARIOOBJ_OFF in Lo. rewrite Hmo in Lo. injection Lo as E1 E2.
    rewrite <- E1 in D1.
    refine (coll_slots_ext bm m m' _ _ Hsl).
    - intros o _. refine (Mem.load_store_other _ _ _ _ _ _ Hst _ _ _ _). left. exact (not_eq_sym D1).
    - intros mb' mo' i L Hi. rewrite Hmo in L. injection L as <- <-.
      refine (Mem.load_store_other _ _ _ _ _ _ Hst _ _ _ _). right. right.
      unfold COLL_OFF. cbn [size_chunk]. lia.
  Qed.

  (* ---- the dispatch loop ---- *)
  Definition J (c0 : start) (le : temp_env) (m : mem) : Prop :=
    FS c0 m /\ (le ! mario._inLoop = Some (Vint Int.zero) \/ fresh bm m).

  Lemma disp_case_spec : forall s f, disp_case s = Some f ->
    exists tv o rt cc y ty,
      s = Ssequence (Ssequence (Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
                                  (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp]))
                               (Sset mario._inLoop (Etempvar y ty))) Sbreak
      /\ o = Some y
      /\ gms_call mario._gMarioState tyMSp (Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
                                  (Scall o (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])) = Some f.
  Proof.
    intros s f H. unfold disp_case in H.
    repeat match type of H with
    | match ?x with _ => _ end = _ =>
        lazymatch x with
        | (_ && _) => fail
        | _ => destruct x; try discriminate H
        end
    end.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [| discriminate H] end.
    apply andb_true_iff in Eb as [E1 E2]. apply Pos.eqb_eq in E1, E2. subst.
    destruct (gms_call_spec mario._gMarioState tyMSp _ f H) as (tv' & o & rt & cc & Eq).
    injection Eq; intros; subst.
    do 6 eexists. split; [reflexivity |]. split; [reflexivity | exact H].
  Qed.

  Lemma disp_ls_in : forall ls l, disp_ls ls = Some l ->
    select_switch_default ls = LSnil
    /\ forall n s rest, select_switch_case n ls = Some (LScons (Some n) s rest) ->
         exists f, disp_case s = Some f /\ In f l /\ In (n, f) (disp_tab_ls ls).
  Proof.
    induction ls as [| [k|] s ls IH]; intros l H; cbn [disp_ls] in H.
    - split; [reflexivity |]. intros n s rest E. discriminate E.
    - destruct (disp_case s) as [f|] eqn:Ef; [| discriminate H].
      destruct (disp_ls ls) as [l'|] eqn:El; [| discriminate H]. injection H as <-.
      destruct (IH l' eq_refl) as (D & C). split; [exact D |].
      intros n s' rest E. cbn [select_switch_case] in E. cbn [disp_tab_ls]. rewrite Ef.
      destruct (zeq k n) as [<- | Hne].
      + injection E as <- <-. exists f. split; [exact Ef | split; left; reflexivity].
      + destruct (C n s' rest E) as (f' & E' & I' & T'). exists f'.
        split; [exact E' | split; right; assumption].
    - discriminate H.
  Qed.

  Lemma select_case_shape : forall n ls l', select_switch_case n ls = Some l' ->
    exists s rest, l' = LScons (Some n) s rest.
  Proof.
    induction ls as [| [k|] s ls IH]; intros l' E; cbn [select_switch_case] in E; [discriminate E | |].
    - destruct (zeq k n) as [<- | _]; [injection E as <-; eauto | exact (IH _ E)].
    - exact (IH _ E).
  Qed.

  Lemma in_disp_obls : forall f, In f disps -> In (OCall f) ema_obls.
  Proof.
    intros f H. rewrite ema_obls_split. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. left. apply in_map. exact H.
  Qed.

  Lemma disp_post : forall f m vr, In f disps -> post_of f m vr -> vr = Vint Int.zero \/ fresh bm m.
  Proof.
    intros f m vr H P. unfold post_of in P.
    pose proof (proj1 (proj2 (proj2 specials_distinct))) as D. rewrite forallb_forall in D.
    pose proof (D f H) as Df. apply negb_true_iff in Df. rewrite Df in P.
    assert (Hd : is_disp f = true) by (unfold is_disp; apply existsb_exists; exists f; split; [exact H | apply Pos.eqb_refl]).
    rewrite Hd in P. exact P.
  Qed.

  Lemma disp_xpre : forall f m, In f disps -> fresh bm m -> grp_ok f m -> xpre f m.
  Proof.
    intros f m H F G. unfold xpre.
    pose proof (proj1 (proj2 (proj2 specials_distinct))) as D. rewrite forallb_forall in D.
    pose proof (D f H) as Df. apply negb_true_iff, orb_false_iff in Df as [_ Df]. rewrite Df.
    assert (Hd : is_disp f = true) by (unfold is_disp; apply existsb_exists; exists f; split; [exact H | apply Pos.eqb_refl]).
    rewrite Hd. exact (conj F G).
  Qed.

  Lemma disp_spre : forall f m, In f disps -> spre f m.
  Proof.
    intros f m H. unfold spre, is_mpi.
    destruct (Pos.eqb f mario._mario_process_interactions) eqn:E; [| exact I].
    pose proof (proj1 (proj2 (proj2 specials_distinct))) as D. rewrite forallb_forall in D.
    specialize (D f H). unfold is_fk in D. rewrite E, !orb_true_r in D. discriminate D.
  Qed.

  (* one case of the dispatch *)
  Lemma disp_tk : forall f (P : Prop), In f disps -> is_mpi f = true -> P.
  Proof.
    intros f P Hf E. exfalso. assert (X : forallb (fun f => negb (is_mpi f)) disps = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in X. specialize (X f Hf). rewrite E in X. discriminate X.
  Qed.

  Lemma case_J : forall (c0 : MarioFoot.start) s f le m t le' m' out,
    budget_ok c0 -> seg_call_rows_fr -> disp_case s = Some f -> In f disps ->
    FS c0 m -> fresh bm m -> grp_ok f m ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' out -> J c0 le' m'.
  Proof.
    intros c0 s f le m t le' m' out Hb Hrc Hd Hf HF Hfr Hgr H.
    destruct (disp_case_spec s f Hd) as (tv & o & rt & cc & y & ty & -> & -> & Eg).
    assert (HcS : forall le1 m1 t1 le2 m2 out1,
              exec_stmt function_entry2 ge empty_env le1 m1
                (Ssequence (Sset tv (Evar mario._gMarioState tyMSp))
                   (Scall (Some y) (Evar f (Tfunction [tyMSp] rt cc)) [Etempvar tv tyMSp])) t1 le2 m2 out1 ->
              m1 = m ->
              FS c0 m2 /\ out1 = Out_normal
              /\ exists vr, le2 ! y = Some vr /\ (vr = Vint Int.zero \/ fresh bm m2)).
    { intros le1 m1 t1 le2 m2 out1 H1 ->.
      destruct (ocall_stepR c0 _ f le1 m t1 le2 m2 out1 Hb Eg (in_disp_obls f Hf) (disp_tk f _ Hf)
                  (fun fd v Hr => Hrc f fd v (in_disp_obls f Hf) Hr) HF (disp_xpre f m Hf Hfr Hgr)
                  (disp_spre f m Hf) H1)
        as (HF2 & Ho & tv' & o' & rt' & cc' & v & vr & Eq & -> & Hpost).
      injection Eq as _ <- _ _. split; [exact HF2 |]. split; [exact Ho |].
      exists vr. split; [cbn [set_opttemp]; apply PTree.gss | exact (disp_post f m2 vr Hf Hpost)]. }
    inv H.
    - (* the first two pieces normal: then Sbreak *)
      match goal with Hbk : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hbk end.
      match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset _ _)) _ _ _ _ |- _ => inv H2 end.
      + match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
          destruct (HcS _ _ _ _ _ _ Hc eq_refl) as (HF2 & _ & vr & Hy & Hpost) end.
        match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
        match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          apply eval_expr_Etempvar_val in He; rewrite Hy in He; injection He as <- end.
        split; [exact HF2 |]. rewrite PTree.gss.
        destruct Hpost as [-> | Hp]; [left; reflexivity | right; exact Hp].
      + match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
          destruct (HcS _ _ _ _ _ _ Hc eq_refl) as (_ & Ho & _) end.
        congruence.
    - match goal with H2 : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sset _ _)) _ _ _ _ |- _ => inv H2 end.
      + match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end. congruence.
      + match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
          destruct (HcS _ _ _ _ _ _ Hc eq_refl) as (_ & Ho & _) end.
        congruence.
  Qed.

  Lemma set_J : forall (c0 : MarioFoot.start) le m x v, x <> mario._inLoop -> J c0 le m -> J c0 (PTree.set x v le) m.
  Proof. intros c0 le m x v Hx (HF & H). split; [exact HF |]. rewrite PTree.gso by (intros E; apply Hx; symmetry; exact E). exact H. Qed.

  (* one iteration: the test, then the loop body *)
  Lemma lb_shape : exists x1 e1 x2 e2 esw ls,
    p_lb EP = Ssequence (Sset x1 e1) (Ssequence (Sset x2 e2) (Sswitch esw ls))
    /\ x1 <> mario._inLoop /\ x2 <> mario._inLoop /\ disp_ls ls = Some disps.
  Proof.
    pose proof lb_disps_eq as Ed. unfold lb_disps in Ed.
    destruct (p_lb EP) as [| | | | | a1 b1 | | | | | | | | ]; try discriminate Ed.
    destruct a1 as [| | x1 e1 | | | | | | | | | | | ]; try discriminate Ed.
    destruct b1 as [| | | | | a2 b2 | | | | | | | | ]; try discriminate Ed.
    destruct a2 as [| | x2 e2 | | | | | | | | | | | ]; try discriminate Ed.
    destruct b2 as [| | | | | | | | | | | esw ls | | ]; try discriminate Ed.
    destruct (negb (Pos.eqb x1 mario._inLoop) && negb (Pos.eqb x2 mario._inLoop)) eqn:Ex; [| discriminate Ed].
    apply andb_true_iff in Ex as [Ex1 Ex2]. apply negb_true_iff, Pos.eqb_neq in Ex1, Ex2.
    exists x1, e1, x2, e2, esw, ls. auto.
  Qed.

  Lemma iter_J : forall (c0 : MarioFoot.start) le m t le' m' out,
    budget_ok c0 -> seg_call_rows_fr -> J c0 le m ->
    exec_stmt function_entry2 ge empty_env le m
      (Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP)) t le' m' out ->
    J c0 le' m'.
  Proof.
    intros c0 le m t le' m' out Hb Hrc HJ H.
    inv H.
    2: { match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
         match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ =>
           destruct b; inv Hx; exact HJ end. }
    match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi end.
    match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _,
                    Hbv : bool_val _ _ _ = Some ?b |- _ =>
      destruct b; inv Hx; rename Hbv into Hbool end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in He; rename He into Hil end.
    match goal with HJ0 : J c0 _ ?M |- _ => assert (Hfr : fresh bm M) end.
    { destruct HJ as (_ & [Hz | Hf]); [| exact Hf]. rewrite Hz in Hil. injection Hil as <-.
      cbn in Hbool. discriminate Hbool. }
    pose proof (proj1 HJ) as HF.
    destruct lb_temps as (Ex1 & Ex2 & E12).
    match goal with Hl : exec_stmt _ _ _ _ _ ?S _ _ _ _ |- _ =>
      assert (ES : S = p_lb EP) by reflexivity; rewrite ES, lb_full in Hl; clear ES end.
    pose proof lb_ls_disps as Ed.
    set (ls := lb_ls (p_lb EP)) in *.
    assert (Etab : disp_tab_ls ls = disp_tab) by reflexivity.
    clearbody ls.
    destruct (disp_ls_in ls disps Ed) as (Ddef & Dcase).
    match goal with Hl : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename Hl into Hb1 end.
    inv Hb1; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
                 match goal with Hs : Out_normal <> Out_normal |- _ => congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'33 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Evar mario._gMarioState _) ?v |- _ =>
      rename He into E1; rename v into vg1 end.
    match goal with Hl : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => rename Hl into Hb2 end.
    inv Hb2; [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
                 match goal with Hs : Out_normal <> Out_normal |- _ => congruence end].
    match goal with Hs : exec_stmt _ _ _ _ _ (Sset mario._t'34 _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Efield _ mario._action _) ?v |- _ =>
      rename He into E2; rename v into vg2 end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ => inv Hs end.
    match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) ?v |- _ =>
      rename He into E3; rename v into vg3 end.
    match goal with Hw : sem_switch_arg _ _ = Some _ |- _ => rename Hw into Hsw end.
    (* the switch value is the action cell's group *)
    pose proof (act_of_tmp _ _ _ _ _ (proj2 (proj2 (proj1 HF))) E1 E2) as Lact.
    apply eval_expr_Ebinop_inv in E3 as (va & vb & Ea & Eb & Sb).
    apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea. injection Ea as <-.
    apply eval_expr_Econst_int_val in Eb. subst vb.
    cbn [typeof] in Sb, Hsw.
    destruct (sw_and_448 _ _ _ _ Sb) as (a & -> & ->).
    rewrite sw_arg_ui in Hsw. injection Hsw as <-.
    match type of Lact with Mem.load _ ?M _ _ = _ =>
      assert (Hgrp : forall f, In (Int.unsigned (Int.and a (Int.repr 448)), f) disp_tab -> grp_ok f M) end.
    { intros f Hin. exists a. split; [exact Lact |]. symmetry. exact (disp_grp_tab _ _ Hin). }
    match goal with Hx : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ => rename Hx into Kx end.
    match goal with |- J c0 _ _ => idtac end.
    unfold select_switch in Kx.
    destruct (select_switch_case _ ls) as [l'|] eqn:Esc.
    - destruct (select_case_shape _ _ _ Esc) as (s & rest & ->).
      destruct (Dcase _ s rest Esc) as (f & Ef & If & It).
      rewrite Etab in It.
      cbn [seq_of_labeled_statement] in Kx.
      inv Kx.
      + exfalso.
        destruct (disp_case_spec s f Ef) as (tv & o & rt & cc & y & ty & -> & _).
        match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) Sbreak) _ _ _ Out_normal |- _ =>
          inv Hs end;
          [match goal with Hbk : exec_stmt _ _ _ _ _ Sbreak _ _ _ Out_normal |- _ => inv Hbk end |
           match goal with Hn : Out_normal <> Out_normal |- _ => congruence end].
      + match goal with Hs : exec_stmt _ _ _ _ _ s _ _ _ _ |- _ =>
          exact (case_J c0 s f _ _ _ _ _ _ Hb Hrc Ef If HF Hfr (Hgrp f It) Hs) end.
    - rewrite Ddef in Kx. cbn in Kx. inv Kx.
      apply set_J; [exact Ex2 |]. apply set_J; [exact Ex1 | exact HJ].
  Qed.

  Lemma loop_J : forall (c0 : MarioFoot.start) s1 s2 le m t le' m' out,
    budget_ok c0 -> seg_call_rows_fr ->
    s1 = Ssequence (Sifthenelse (Etempvar mario._inLoop tint) Sskip Sbreak) (p_lb EP) -> s2 = Sskip ->
    J c0 le m -> exec_stmt function_entry2 ge empty_env le m (Sloop s1 s2) t le' m' out -> J c0 le' m'.
  Proof.
    intros c0 s1 s2 le m t le' m' out Hb Hrc E1 E2 HJ H. subst s1 s2.
    match type of H with exec_stmt _ _ _ _ _ ?L _ _ _ _ => remember L as S eqn:ES end.
    remember empty_env as e0 eqn:Ee.
    revert HJ. induction H; intros HJ; try discriminate ES; injection ES as -> ->; subst e.
    - match goal with X1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
        exact (iter_J c0 _ _ _ _ _ _ Hb Hrc HJ X1) end.
    - match goal with X1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _, X2 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ =>
        pose proof (iter_J c0 _ _ _ _ _ _ Hb Hrc HJ X1) as HJ1; inv X2; exact HJ1 end.
    - match goal with
      | X1 : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _, X2 : exec_stmt _ _ _ _ _ Sskip _ _ _ _,
        IH : Sloop _ _ = Sloop _ _ -> empty_env = empty_env -> J c0 _ _ -> J c0 _ _ |- _ =>
          pose proof (iter_J c0 _ _ _ _ _ _ Hb Hrc HJ X1) as HJ1; inv X2; exact (IH eq_refl eq_refl HJ1)
      end.
  Qed.

  Definition FSf (c0 : start) (m : mem) : Prop := FS c0 m /\ (floor_null bm m \/ fresh bm m).
  Definition FSr (c0 : start) (m : mem) : Prop := FS c0 m /\ fresh bm m.

  (* the OOB guard and the rest: a NULL floor returns at the guard (the
     frame is frozen: no dispatch); a fall-through has a fresh floor *)
  Lemma hs_fc : forall (c0 : MarioFoot.start) s, hs (FSr c0) (FS c0) s ->
    hs (FSf c0) (FS c0) (Ssequence (p_fc EP) s).
  Proof.
    intros c0 s Hs le m t le' m' out (HF & Hfl) H.
    pose proof pieces_pure as PP. repeat rewrite andb_true_iff in PP.
    destruct PP as ((((_ & _) & _) & Pfc) & _).
    set (pf := p_fc EP) in H, Pfc. assert (Epf : pf = p_fc EP) by reflexivity. clearbody pf.
    inv H.
    - match goal with Hp : fs_pure ?x = true, E1 : exec_stmt _ _ _ _ _ ?x _ _ _ Out_normal |- _ => rename E1 into Ef end.
      match goal with Hq : hs _ _ ?y, E2 : exec_stmt _ _ _ _ _ ?y _ _ _ _ |- _ => rename E2 into Es end.
      pose proof (fs_pure_mem _ _ _ _ _ _ _ _ _ Ef Pfc) as Em.
      destruct Hfl as [Hn | Hfr].
      + exfalso. destruct HF as ((_ & _ & HM) & _). try (rewrite Epf in Ef).
        exact (fc_null_returns _ _ _ _ _ HM Hn Ef).
      + rewrite Em in Es. exact (Hs _ _ _ _ _ _ (conj HF Hfr) Es).
    - match goal with Hp : fs_pure ?x = true, E1 : exec_stmt _ _ _ _ _ ?x _ _ _ _ |- _ =>
        rewrite (fs_pure_mem _ _ _ _ _ _ _ _ _ E1 Pfc); exact HF end.
  Qed.

  (* THE STAGED SPLIT: one real execute_mario_action keeps the frame state,
     with the dispatch's floor refresh carried from update_mario_inputs to
     each dispatch case *)
  Theorem frame_stage : forall (c0 : MarioFoot.start) m vargs t m' vr,
    seg_call_rows_fr -> slot_rows -> seg_any_rows -> st_tk c0 ->
    budget_ok c0 -> FS c0 m -> coll_slots bm m ->
    eval_funcall function_entry2 ge m (Internal mario.f_execute_mario_action) vargs t m' vr ->
    FS c0 m'.
  Proof.
    intros c0 m vargs t m' vr Hrc (Rrs & Ru & Rh) Hra Htk Hb HF Hsl0 Hev.
    pose proof pieces_pure as PP. repeat rewrite andb_true_iff in PP.
    destruct PP as ((((Pa0 & Ps8) & Ps9) & Pfc) & Pr0).
    destruct pieces_calls as (Cu & Ch & Cmp).
    destruct pieces_cl as (Lfl & Lrs & Lsuf).
    pose proof pieces_nonspecial as NS. rewrite !forallb_app in NS.
    apply andb_true_iff in NS as [NSfl NS]. apply andb_true_iff in NS as [NSrs NSsuf].
    assert (Ifl : forall o, In o (obls_of (p_fl EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; apply in_or_app; left; exact Ho).
    assert (Irs : forall o, In o (obls_of (p_rs EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; apply in_or_app; right; apply in_or_app; left; exact Ho).
    assert (Isuf : forall o, In o (obls_ofw (p_suf EP)) -> In o ema_live)
      by (intros o Ho; unfold ema_live; do 2 (apply in_or_app; right); exact Ho).
    assert (Iu : In (OCall mario._update_mario_inputs) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity).
    assert (Ih : In (OCall mario._mario_handle_special_floors) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; left; reflexivity).
    assert (Imp : In (OCall mario._mario_process_interactions) ema_obls)
      by (rewrite ema_obls_split; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; right; right; left; reflexivity).
    pose proof specials_distinct as (D1 & D2 & _ & D4 & D5 & D6 & D7).
    (* the stages *)
    assert (Sfl : hs (FS c0) (FS c0) (p_fl EP)) by exact (hs_cl c0 _ Hrc Hra Hb Lfl Ifl NSfl).
    assert (Srs : hs (FS c0) (FS c0) (p_rs EP)) by exact (hs_cl c0 _ Hrc Hra Hb Lrs Irs NSrs).
    assert (Ssuf : hs (FS c0) (FS c0) (p_suf EP))
      by exact (hs_clw c0 _ Hrc Hra Hb suf_clw Isuf suf_w_nonspecial).
    assert (Su : hs (FS c0) (FSf c0) (p_u EP)).
    { apply (hs_call c0 _ _ _ _ Hb Cu Iu (fun _ => Htk) Hrc).
      - intros m0 H0. split; [exact H0 |]. split; [unfold xpre; rewrite D5, D4; exact I | exact I].
      - intros m0 vr0 H0 Hp. unfold post_of in Hp. unfold is_umi in Hp. rewrite Pos.eqb_refl in Hp.
        exact (conj H0 Hp). }
    assert (Sh : hs (FSf c0) (FSf c0) (p_h EP)).
    { apply (hs_call c0 _ _ _ _ Hb Ch Ih (fun _ => Htk) Hrc).
      - intros m0 (H0 & H1). split; [exact H0 |]. split; [unfold xpre, is_fk; rewrite Pos.eqb_refl; exact H1 | exact I].
      - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, orb_true_r in Hp.
        exact (conj H0 Hp). }
    assert (Smp : hs (fun m0 => FSf c0 m0 /\ mpi_in m0) (FSf c0) (p_mp EP)).
    { apply (hs_call c0 _ _ _ _ Hb Cmp Imp (fun _ => Htk) Hrc).
      - intros m0 ((H0 & H1) & H2). split; [exact H0 |].
        split; [unfold xpre, is_fk; rewrite Pos.eqb_refl, orb_true_r; exact H1 |].
        unfold spre, is_mpi. rewrite Pos.eqb_refl. exact H2.
      - intros m0 vr0 H0 Hp. unfold post_of, is_fk in Hp. rewrite Pos.eqb_refl, !orb_true_r in Hp.
        exact (conj H0 Hp). }
    (* ... and the slots fact beside them, up to the interactions *)
    set (SL := fun (P : mem -> Prop) m0 => P m0 /\ coll_slots bm m0).
    set (SM := fun (P : mem -> Prop) m0 => P m0 /\ mpi_in m0).
    destruct pieces_early as (Efl & Crs).
    assert (Xfl : hs (SL (FS c0)) (SL (FS c0)) (p_fl EP)).
    { intros le m0 t0 le' m1 out (H0 & H1) Hx. split; [exact (Sfl _ _ _ _ _ _ H0 Hx) |].
      rewrite Efl in Hx. destruct H0 as ((_ & _ & HM0) & Hw0 & _).
      exact (flags_slots m0 HM0 Hw0 _ _ _ _ _ Hx H1). }
    assert (Xrs : hs (SL (FS c0)) (SL (FS c0)) (p_rs EP)).
    { refine (hs_slots c0 _ _ (FS c0) (FS c0) _ _ Hb Crs Rrs _ (fun _ H0 => H0) Srs).
      intros m0 H0. split; [exact H0 |]. unfold xpre. exact I. }
    assert (Xu : hs (SL (FS c0)) (SM (FSf c0)) (p_u EP)).
    { refine (hs_slots c0 _ _ (FS c0) (FSf c0) _ _ Hb Cu Ru _ (fun _ H0 => proj1 H0) Su).
      intros m0 H0. split; [exact H0 |]. unfold xpre. rewrite D5, D4. exact I. }
    assert (Xh : hs (SM (FSf c0)) (SM (FSf c0)) (p_h EP)).
    { refine (hs_slots c0 _ _ (FSf c0) (FSf c0) _ _ Hb Ch Rh _ (fun _ H0 => proj1 H0) Sh).
      intros m0 (H0 & H1). split; [exact H0 |]. unfold xpre, is_fk. rewrite Pos.eqb_refl. exact H1. }
    assert (Sloop' : hs (FSr c0) (FS c0)
                       (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip)).
    { intros le m0 t0 le' m1 out H0 Hx. rewrite pieces_test in Hx.
      destruct H0 as (HF0 & Hf0).
      exact (proj1 (loop_J c0 _ _ le m0 t0 le' m1 out Hb Hrc eq_refl eq_refl
                      (conj HF0 (or_intror Hf0)) Hx)). }
    assert (Ithen : hs (SL (FS c0)) (FS c0)
      (Ssequence (p_fl EP) (Ssequence (p_rs EP) (Ssequence (p_u EP) (Ssequence (p_h EP)
        (Ssequence (p_mp EP) (Ssequence (p_fc EP)
           (Ssequence (Sloop (Ssequence (Sifthenelse (p_ei EP) Sskip Sbreak) (p_lb EP)) Sskip) (p_suf EP))))))))).
    { apply (hs_seq _ (SL (FS c0))); [exact Xfl | | intros m0 H0; exact (proj1 H0)].
      apply (hs_seq _ (SL (FS c0))); [exact Xrs | | intros m0 H0; exact (proj1 H0)].
      apply (hs_seq _ (SM (FSf c0))); [exact Xu | | intros m0 H0; exact (proj1 (proj1 H0))].
      apply (hs_seq _ (SM (FSf c0))); [exact Xh | | intros m0 H0; exact (proj1 (proj1 H0))].
      apply (hs_seq _ (FSf c0)); [exact Smp | | intros m0 H0; exact (proj1 H0)].
      apply hs_fc.
      apply (hs_seq _ (FS c0)); [exact Sloop' | exact Ssuf | intros; assumption]. }
    assert (Hbody : hs (SL (FS c0)) (FS c0) (fn_body mario.f_execute_mario_action)).
    { rewrite body_shape.
      apply (hs_seq _ (SL (FS c0))); [exact (hs_pure _ _ _ Pa0 (fun m0 H0 => H0)) | | intros m0 H0; exact (proj1 H0)].
      apply (hs_seq _ (FS c0)); [| exact (hs_pure _ _ _ Pr0 (fun m0 H0 => H0)) | intros; assumption].
      apply (hs_seq _ (SL (FS c0))); [exact (hs_pure _ _ _ Ps8 (fun m0 H0 => H0)) | | intros m0 H0; exact (proj1 H0)].
      apply (hs_seq _ (SL (FS c0))); [exact (hs_pure _ _ _ Ps9 (fun m0 H0 => H0)) | | intros m0 H0; exact (proj1 H0)].
      apply hs_if; [exact Ithen | exact (hs_pure _ _ Sskip eq_refl (fun m0 H0 => proj1 H0))]. }
    inv Hev.
    match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
    match goal with Hav : alloc_variables _ _ _ _ _ _ |- _ =>
      change (fn_vars mario.f_execute_mario_action) with (@nil (ident * type)) in Hav; inv Hav end.
    match goal with Hfree : Mem.free_list _ _ = Some _ |- _ =>
      cbn in Hfree; injection Hfree as <- end.
    match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ =>
      exact (Hbody _ _ _ _ _ _ (conj HF Hsl0) Hx) end.
  Qed.

End FrameSplit.
