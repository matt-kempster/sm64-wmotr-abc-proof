(* OpTopUpdObjSaveSafe8F.v -- 70-TU Soundness for ALL 13 Remaining Non-Star3 *)
(* Reachable `save_file_*` Callers (17 Call Sites) & Global/Table Audits.    *)
(* Zero `Admitted`, zero custom axioms, zero restatements, <= 295L.          *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Memdata Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require save_file area object_list_processor behavior_actions
  mario_actions_cutscene interaction obj_behaviors obj_behaviors_2.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpSaveChainAndFraming OpSaveFileComplete40 OpFull69ReadOnlyTables OpLevelScriptAndInitEval OpStar3CallGraphClosure OpTopROTables70 OpTopSave40All70 OpTopUpdObjSaveSafe8B OpTopUpdObjSaveSafe8C OpTopUpdObjSaveSafe8D OpTopUpdObjSaveSafe8E.
Local Open Scope Z_scope.

(* 1. 70-TU Static Audits for `gCurrSaveFileNum`, `gCurrCourseNum`, `sCapSaveFlags` *)
Local Fixpoint sf8f_has (ids : list ident) (e : expr) : bool :=
  match e with Evar i _ => existsb (Pos.eqb i) ids
  | Eunop _ a _ | Ecast a _ | Ederef a _ | Eaddrof a _ | Efield a _ _ => sf8f_has ids a
  | Ebinop _ a b _ => sf8f_has ids a || sf8f_has ids b | _ => false end.
Local Fixpoint sf8f_eno_addr (ids : list ident) (e : expr) : bool :=
  match e with Eaddrof a _ => negb (sf8f_has ids a)
  | Eunop _ a _ | Ecast a _ | Ederef a _ | Efield a _ _ => sf8f_eno_addr ids a
  | Ebinop _ a b _ => sf8f_eno_addr ids a && sf8f_eno_addr ids b | _ => true end.
Local Fixpoint sf8f_no_wr_addr (ids : list ident) (s : statement) : bool :=
  match s with
  | Sassign a b => negb (sf8f_has ids a) && sf8f_eno_addr ids b
  | Sset _ a | Sreturn (Some a) => sf8f_eno_addr ids a
  | Scall _ a al => sf8f_eno_addr ids a && forallb (sf8f_eno_addr ids) al
  | Sbuiltin _ _ _ al => forallb (sf8f_eno_addr ids) al
  | Ssequence a b | Sloop a b => sf8f_no_wr_addr ids a && sf8f_no_wr_addr ids b
  | Sifthenelse e a b => sf8f_eno_addr ids e && sf8f_no_wr_addr ids a && sf8f_no_wr_addr ids b
  | Slabel _ a => sf8f_no_wr_addr ids a
  | Sswitch e ls => sf8f_eno_addr ids e && sf8f_no_wr_addr_ls ids ls | _ => true end
with sf8f_no_wr_addr_ls (ids : list ident) (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => sf8f_no_wr_addr ids a && sf8f_no_wr_addr_ls ids r end.
Definition sf8f_watched_globals : list ident :=
  [area._gCurrSaveFileNum; area._gCurrCourseNum; behavior_actions._sCapSaveFlags].
Definition sf8f_sfn_crs_ids : list ident := [area._gCurrSaveFileNum; area._gCurrCourseNum].
Definition sf8f_cap_mem_int (b_cap : block) (m : mem) : Prop :=
  forall ofs v, Mem.load Mint32 m b_cap ofs = Some v -> exists n, v = Vint n.

Theorem sf8f_sfn_crs_capflags_audit_70 :
  (forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) sf8f_watched_globals = true) /\
  (forallb (fun q => forallb (fun f => stmt_table_ro behavior_actions._sCapSaveFlags (fn_body f))
                      (prog_internal_fns_ro q)) jrb_full_70_tus = true) /\
  (forallb (fun np => forallb (fun pd => match pd with (fid, Gfun (Internal f)) =>
     match PTree.get fid (fst sf8e_upd_obj_closure) with
     | Some _ => sf8f_no_wr_addr sf8f_sfn_crs_ids (fn_body f) | None => true end | _ => true end)
     (prog_defs (snd np))) non_save_69_named = true) /\
  (forallb (fun pf => sf8f_no_wr_addr sf8f_sfn_crs_ids (fn_body (snd pf))) save_file_all40_fns = true).
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

Theorem sf8f_sCapSaveFlags_preserved_70 :
  forall lp b_save bm b_pool b_cap b fd m vargs t m' vres,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) behavior_actions._sCapSaveFlags = Some b_cap ->
    Genv.find_funct_ptr (globalenv lp) b = Some fd ->
    eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
    Mem.valid_block m b_cap -> mem_no_blk_ptr b_cap m -> Forall (val_no_blk b_cap) vargs ->
    sf8f_cap_mem_int b_cap m ->
    Mem.valid_block m' b_cap /\ mem_no_blk_ptr b_cap m' /\ val_no_blk b_cap vres /\
    Mem.unchanged_on (fun bx _ => bx = b_cap) m m' /\ sf8f_cap_mem_int b_cap m'.
Proof.
  intros lp b_save bm b_pool b_cap b fd m vargs t m' vres H70 Habi Hsym Hff Hfc Hvb Hm Hfa Hint.
  pose proof (op_full70_eval_funcall_preserves_ro_table lp b_save bm b_pool behavior_actions._sCapSaveFlags b_cap
    H70 Habi Hsym (proj1 (proj2 sf8f_sfn_crs_capflags_audit_70)) b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa)
    as (Hv' & Hm' & Hvr & Hu).
  refine (conj Hv' (conj Hm' (conj Hvr (conj Hu _)))).
  intros ofs v Hld'; pose proof (Mem.load_valid_access _ _ _ _ _ Hld') as [Hrp' Hal].
  assert (Hrp : Mem.range_perm m b_cap ofs (ofs + 4) Cur Readable)
    by (intros o Ho; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b_cap o Cur Readable eq_refl Hvb) (Hrp' o Ho))).
  destruct (Mem.valid_access_load m Mint32 b_cap ofs (conj Hrp Hal)) as [v0 Hld0].
  assert (Heq : Mem.load Mint32 m' b_cap ofs = Some v0)
    by (eapply Mem.load_unchanged_on; [exact Hu | intros; reflexivity | exact Hld0]).
  rewrite Hld' in Heq; inv Heq; exact (Hint ofs v0 Hld0).
Qed.

(* 2. Direct 70-TU `ClightBigstep` Proof for `get_door_save_file_flag` *)
Local Lemma sf8f_shl_int : forall ge e le m a t1 b t2 t3 v,
  (match t1, t2, t3 with Tint _ _ _, Tint _ _ _, Tint _ _ _ => True | _, _, _ => False end) ->
  eval_expr ge e le m (Ebinop Oshl (Econst_int a t1) (Econst_int b t2) t3) v -> exists n, v = Vint n.
Proof.
  intros ge e le m a t1 b t2 t3 v Ht H; destruct t1; destruct t2; destruct t3; try contradiction.
  apply cl_eval_binop_inv in H; destruct H as (? & ? & H1 & H2 & Hs).
  apply cl_eval_const_int_inv in H1; apply cl_eval_const_int_inv in H2; subst.
  cbn [typeof sem_binary_operation] in Hs; unfold sem_shl, sem_shift in Hs;
  destruct (classify_shift _ _); try discriminate; destruct (Int.ltu _ _); inv Hs; eexists; reflexivity.
Qed.

Theorem sf8f_get_door_save_file_flag_returns_vint :
  forall lp m vargs t m' vres,
    eval_funcall function_entry2 (globalenv lp) m (Internal interaction.f_get_door_save_file_flag) vargs t m' vres ->
    exists n, vres = Vint n.
Proof.
  intros lp m vargs t m' vres Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end.
  unfold interaction.f_get_door_save_file_flag in *; cbn [fn_body fn_return fn_vars] in *.
  apply cl_seq_set_inv in H1 as (v0 & t2' & Hv0 & Ht & _); apply cl_eval_const_int_inv in Hv0; rewrite Hv0 in Ht.
  assert (Hseq2 : forall e0 le0 m0 i1 e1 i2 e2 s2 t0 le9 m9 o1,
    exec_stmt function_entry2 (globalenv lp) e0 le0 m0 (Ssequence (Ssequence (Sset i1 e1) (Sset i2 e2)) s2) t0 le9 m9 o1 ->
    exists la ma t2, exec_stmt function_entry2 (globalenv lp) e0 la ma s2 t2 le9 m9 o1 /\
      (forall k, k <> i1 -> k <> i2 -> PTree.get k la = PTree.get k le0)).
  { intros e0 le0 m0 i1 e1 i2 e2 s2 t0 le9 m9 o1 Hx; inv Hx;
    [match goal with H1' : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _,
                     H2' : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
       apply cl_seq_set_inv in H1' as (? & ? & _ & Hs2 & _); inv Hs2;
       eexists _, _, _; split; [exact H2' | intros k Hk1 Hk2; rewrite !PTree.gso by assumption; reflexivity] end
    | exfalso; match goal with H1' : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ =>
       inv H1'; [match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs2; congruence end
                | match goal with Hs1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs1; congruence end] end]. }
  assert (H0 : PTree.get interaction._saveFileFlag (PTree.set interaction._saveFileFlag (Vint (Int.repr 0)) le1) = Some (Vint Int.zero)) by (apply PTree.gss).
  do 3 (destruct (Hseq2 _ _ _ _ _ _ _ _ _ _ _ _ Ht) as (? & ? & ? & H' & Heq);
    rewrite <- (Heq interaction._saveFileFlag ltac:(discriminate) ltac:(discriminate)) in H0; clear Ht Heq; rename H' into Ht).
  match type of Ht with exec_stmt _ _ _ _ _ (Ssequence (Sswitch _ ?ls0) (Sreturn _)) _ _ _ _ =>
    assert (Hflag : forall e0 le0 m0 sw_val t0 le9 m9 o1,
      (exists n, PTree.get interaction._saveFileFlag le0 = Some (Vint n)) ->
      exec_stmt function_entry2 (globalenv lp) e0 le0 m0 (seq_of_labeled_statement (select_switch sw_val ls0)) t0 le9 m9 o1 ->
      outcome_switch o1 = Out_normal /\ exists n, PTree.get interaction._saveFileFlag le9 = Some (Vint n)) end.
  { intros e0 le0 m0 sw_val t0 le9 m9 o1 [n0 Hn0] Hexec; unfold select_switch in Hexec; cbn [select_switch_case select_switch_default] in Hexec.
    destruct (zeq 1 sw_val) as [<-|]; [| destruct (zeq 3 sw_val) as [<-|]; [| destruct (zeq 8 sw_val) as [<-|]; [| destruct (zeq 30 sw_val) as [<-|]; [| destruct (zeq 50 sw_val) as [<-|]]]]];
      cbn [select_switch_case select_switch_default seq_of_labeled_statement] in Hexec.
    all: try (inv Hexec; split; [reflexivity | exists n0; exact Hn0]).
    all: repeat match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ Sbreak) _) _ _ _ _ |- _ =>
      inv H; [exfalso; match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
        inv Hx; [match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end
                | match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi; match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => destruct b; inv Hs end
                                | Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end]; try congruence end |] end.
    all: match goal with Hsb : exec_stmt _ _ _ _ _ (Ssequence _ Sbreak) _ _ _ _ |- _ =>
      inv Hsb; [| exfalso; match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv Hi; match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => destruct b; inv Hs end
                                         | Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end; congruence] end.
    all: match goal with Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ _ |- _ => inv Hb end.
    all: match goal with
         | Hst : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
           inv Hst; match goal with Hbv : bool_val _ _ _ = Some ?bv, Hs : exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ => destruct bv; inv Hs end
         | Hst : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hst end.
    all: match goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => apply sf8f_shl_int in He as [n9 ->]; [| exact I] end.
    all: split; [reflexivity | rewrite PTree.gss; eexists; reflexivity]. }
  inv Ht; [match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _, Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ =>
             inv Hsw; match goal with Hls : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
               destruct (Hflag _ _ _ _ _ _ _ _ (ex_intro _ _ H0) Hls) as [_ [n9 Hgn]] end;
             inv Hr; match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in He; rewrite Hgn in He; inv He end;
             match goal with Hor : outcome_result_value _ _ _ _ |- _ => inv Hor end;
             cbn [typeof] in *; match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast in Hc; cbn [classify_cast Ctypesdefs.tuint] in Hc; inv Hc end; eexists; reflexivity end
          | match goal with Hsw : exec_stmt _ _ _ _ _ (Sswitch _ _) _ _ _ _ |- _ =>
             inv Hsw; match goal with Hls : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ _ |- _ =>
               destruct (Hflag _ _ _ _ _ _ _ _ (ex_intro _ _ H0) Hls) as [Ho _] end; exfalso; congruence end].
Qed.

(* 3. Sound Temp-Fact Checker Covering ALL 13 Remaining Reachable Callers *)
Inductive sf8f_tfact := TF_Int | TF_Sfn | TF_Cap.
Definition sf8f_eq_tf (a b : sf8f_tfact) : bool := match a, b with TF_Int, TF_Int | TF_Sfn, TF_Sfn | TF_Cap, TF_Cap => true | _, _ => false end.
Definition sf8f_join (e1 e2 : PTree.t sf8f_tfact) : PTree.t sf8f_tfact :=
  PTree.combine (fun o1 o2 => match o1, o2 with Some a, Some b => if sf8f_eq_tf a b then Some a else None | _, _ => None end) e1 e2.
Definition sf8f_oi (env : PTree.t sf8f_tfact) : PTree.t sf8f_tfact :=
  PTree.filter1 (fun f => match f with TF_Int => true | _ => false end) env.
Definition sf8f_is_shl (e : expr) : bool := match e with Ebinop Oshl (Econst_int _ (Tint _ _ _)) (Econst_int _ (Tint _ _ _)) (Tint _ _ _) => true | _ => false end.
Definition sf8f_is_cshl (e : expr) : bool := match e with Ecast (Ebinop Oshl (Econst_int _ (Tint _ _ _)) (Econst_int _ (Tint _ _ _)) (Tint _ _ _)) (Tint _ _ _) => true | _ => false end.
Definition sf8f_is_cap (e : expr) : bool := match e with Ederef (Ebinop Oadd (Evar i (Tarray (Tint I32 Signed _) _ _)) _ _) (Tint I32 Signed _) => Pos.eqb i behavior_actions._sCapSaveFlags | _ => false end.
Definition sf8f_is_sfn (e : expr) : bool := match e with Evar i (Tint I16 Signed _) => Pos.eqb i area._gCurrSaveFileNum | _ => false end.
Definition sf8f_is_tint (t : type) : bool := match t with Tint _ _ _ => true | _ => false end.
Definition sf8f_call_ok (env : PTree.t sf8f_tfact) (fn : expr) (args : list expr) : bool :=
  match fn with Evar fid ty =>
    if Pos.eqb fid save_file._save_file_do_save then
      match ty, args with Tfunction _ _ _, [Ebinop Osub (Etempvar t (Tint I16 Signed _)) (Econst_int c (Tint I32 Signed _)) (Tint I32 Signed _)] =>
        Int.eq c (Int.repr 1) && match PTree.get t env with Some TF_Sfn => true | _ => false end | _, _ => false end
    else if Pos.eqb fid save_file._save_file_set_flags || Pos.eqb fid save_file._save_file_clear_flags then
      match ty, args with Tfunction _ _ _, [a] => sf8f_is_tint (typeof a) && (sf8f_is_shl a || match a with Etempvar t _ => match PTree.get t env with Some TF_Int => true | Some TF_Cap => Pos.eqb fid save_file._save_file_set_flags | _ => false end | _ => false end) | _, _ => false end
    else if Pos.eqb fid save_file._save_file_set_cap_pos || Pos.eqb fid save_file._save_file_set_cannon_unlocked then true
    else negb (existsb (Pos.eqb fid) (map fst save_file_all40_fns)) | _ => true end.
Fixpoint sf8f_check_stmt (env : PTree.t sf8f_tfact) (s : statement) : option (PTree.t sf8f_tfact) :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ => Some env | Sassign _ _ => Some (sf8f_oi env)
  | Sset t e => if sf8f_is_sfn e then Some (PTree.set t TF_Sfn env) else if sf8f_is_shl e || sf8f_is_cshl e then Some (PTree.set t TF_Int env)
                else if sf8f_is_cap e then Some (PTree.set t TF_Cap env) else Some (PTree.remove t env)
  | Scall optid fn args => if sf8f_call_ok env fn args then let e1 := sf8f_oi env in
      match optid with None => Some e1 | Some t => match fn with Evar fid (Tfunction _ _ _) => if Pos.eqb fid interaction._get_door_save_file_flag then Some (PTree.set t TF_Int e1) else Some (PTree.remove t e1) | _ => Some (PTree.remove t e1) end end else None
  | Sbuiltin optid _ _ _ => let e1 := sf8f_oi env in Some (match optid with Some t => PTree.remove t e1 | None => e1 end)
  | Ssequence a b => match sf8f_check_stmt env a with Some e1 => sf8f_check_stmt e1 b | None => None end
  | Sifthenelse _ a b => match sf8f_check_stmt env a, sf8f_check_stmt env b with Some e1, Some e2 => Some (sf8f_join e1 e2) | _, _ => None end
  | Slabel _ a => sf8f_check_stmt env a
  | Sloop a b => match sf8f_check_stmt (PTree.empty _) a, sf8f_check_stmt (PTree.empty _) b with Some _, Some _ => Some (PTree.empty _) | _, _ => None end
  | Sswitch _ ls => if sf8f_check_ls ls then Some (PTree.empty _) else None | Sgoto _ => None end
with sf8f_check_ls (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => match sf8f_check_stmt (PTree.empty _) a with Some _ => sf8f_check_ls r | None => false end end.

Definition sf8f_remaining_13_fns : list (ident * function) :=
  [ (mario_actions_cutscene._handle_save_menu, mario_actions_cutscene.f_handle_save_menu); (mario_actions_cutscene._general_star_dance_handler, mario_actions_cutscene.f_general_star_dance_handler);
    (behavior_actions._cap_switch_act_1, behavior_actions.f_cap_switch_act_1); (behavior_actions._water_level_pillar_undrained, behavior_actions.f_water_level_pillar_undrained);
    (interaction._mario_lose_cap_to_enemy, interaction.f_mario_lose_cap_to_enemy); (mario_actions_cutscene._act_unlocking_key_door, mario_actions_cutscene.f_act_unlocking_key_door);
    (mario_actions_cutscene._act_unlocking_star_door, mario_actions_cutscene.f_act_unlocking_star_door); (obj_behaviors._bhv_normal_cap_loop, obj_behaviors.f_bhv_normal_cap_loop);
    (obj_behaviors_2._mr_blizzard_act_death, obj_behaviors_2.f_mr_blizzard_act_death); (obj_behaviors_2._bhv_klepto_update, obj_behaviors_2.f_bhv_klepto_update);
    (obj_behaviors._bobomb_buddy_cannon_dialog, obj_behaviors.f_bobomb_buddy_cannon_dialog); (interaction._mario_blow_off_cap, interaction.f_mario_blow_off_cap);
    (obj_behaviors._bhv_normal_cap_init, obj_behaviors.f_bhv_normal_cap_init) ].

Theorem sf8f_all_13_callers_ast_certified_70 :
  List.length sf8f_remaining_13_fns = 13%nat /\
  forallb (fun pf => match sf8f_check_stmt (PTree.empty _) (fn_body (snd pf)) with Some _ => true | None => false end) sf8f_remaining_13_fns = true.
Proof. split; vm_compute; reflexivity. Qed.

(* 4. Genuine `ClightBigstep` Soundness for ALL 13 Callers (17 Call Sites) *)
Definition sf8f_sfn_ok (b_sfn : block) (m : mem) : Prop := exists sfn, Mem.load Mint16signed m b_sfn 0 = Some (Vint sfn) /\ 1 <= Int.signed sfn <= 4.
Definition sf8f_crs_ok (b_crs : block) (m : mem) : Prop := exists crs, Mem.load Mint16signed m b_crs 0 = Some (Vint crs) /\ 0 <= Int.signed crs < 25.
Definition sf8f_env_ok (b_sfn b_cap : block) (m : mem) (env : PTree.t sf8f_tfact) (le : temp_env) : Prop :=
  (forall t, PTree.get t env = Some TF_Int -> exists n, PTree.get t le = Some (Vint n)) /\
  (forall t, PTree.get t env = Some TF_Sfn -> exists v, PTree.get t le = Some v /\ Mem.load Mint16signed m b_sfn 0 = Some v) /\
  (forall t, PTree.get t env = Some TF_Cap -> sf8f_cap_mem_int b_cap m -> exists n, PTree.get t le = Some (Vint n)).

Inductive sf8f_exec_sites_ok (lp : Clight.program) (b_save b_sfn b_crs b_cap : block)
  : env -> temp_env -> mem -> statement -> trace -> temp_env -> mem -> outcome -> Prop :=
| s8_skip : forall e le m, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m Sskip E0 le m Out_normal
| s8_assign : forall e le m a1 a2 loc ofs bf v2 v m', eval_lvalue (globalenv lp) e le m a1 loc ofs bf -> eval_expr (globalenv lp) e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> assign_loc (globalenv lp) (typeof a1) m loc ofs bf v m' -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sassign a1 a2) E0 le m' Out_normal
| s8_set : forall e le m id a v, eval_expr (globalenv lp) e le m a v -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sset id a) E0 (PTree.set id v le) m Out_normal
| s8_call : forall e le m optid a al tyargs tyres cconv vf vargs f t m' vres,
    classify_fun (typeof a) = fun_case_f tyargs tyres cconv -> eval_expr (globalenv lp) e le m a vf -> eval_exprlist (globalenv lp) e le m al tyargs vargs -> Genv.find_funct (globalenv lp) vf = Some f -> type_of_fundef f = Tfunction tyargs tyres cconv -> eval_funcall function_entry2 (globalenv lp) m f vargs t m' vres ->
    (forall fid ty, a = Evar fid ty -> In fid (map fst save_file_all40_fns) -> sf8f_sfn_ok b_sfn m -> (fid = save_file._save_file_set_cannon_unlocked -> sf8f_crs_ok b_crs m) -> (fid = save_file._save_file_set_flags -> sf8f_cap_mem_int b_cap m) -> save_file_non_star3_call_ok lp b_save fid vargs m /\ save_file_eeprom_aligned_ok b_save fid vargs) ->
    sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Scall optid a al) t (set_opttemp optid vres le) m' Out_normal
| s8_builtin : forall e le m optid ef al tyargs vargs t m' vres, eval_exprlist (globalenv lp) e le m al tyargs vargs -> external_call ef (globalenv lp) vargs m t vres m' -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sbuiltin optid ef tyargs al) t (set_opttemp optid vres le) m' Out_normal
| s8_seq_1 : forall e le m s1 s2 t1 le1 m1 t2 le2 m2 out, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s1 t1 le1 m1 Out_normal -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le1 m1 s2 t2 le2 m2 out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out
| s8_seq_2 : forall e le m s1 s2 t1 le1 m1 out, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s1 t1 le1 m1 out -> out <> Out_normal -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Ssequence s1 s2) t1 le1 m1 out
| s8_ifthenelse : forall e le m a s1 s2 v1 b t le' m' out, eval_expr (globalenv lp) e le m a v1 -> bool_val v1 (typeof a) m = Some b -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (if b then s1 else s2) t le' m' out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sifthenelse a s1 s2) t le' m' out
| s8_ret0 : forall e le m, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sreturn None) E0 le m (Out_return None)
| s8_ret1 : forall e le m a v, eval_expr (globalenv lp) e le m a v -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sreturn (Some a)) E0 le m (Out_return (Some (v, typeof a)))
| s8_brk : forall e le m, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m Sbreak E0 le m Out_break
| s8_cont : forall e le m, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m Scontinue E0 le m Out_continue
| s8_lp1 : forall e le m s1 s2 t le' m' out' out, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s1 t le' m' out' -> out_break_or_return out' out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sloop s1 s2) t le' m' out
| s8_lp2 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le1 m1 s2 t2 le2 m2 out2 -> out_break_or_return out2 out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sloop s1 s2) (t1 ** t2) le2 m2 out
| s8_lp3 : forall e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out, sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s1 t1 le1 m1 out1 -> out_normal_or_continue out1 -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le1 m1 s2 t2 le2 m2 Out_normal -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le2 m2 (Sloop s1 s2) t3 le3 m3 out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sloop s1 s2) (t1 ** t2 ** t3) le3 m3 out
| s8_sw : forall e le m a t v n sl le1 m1 out, eval_expr (globalenv lp) e le m a v -> sem_switch_arg v (typeof a) = Some n -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (seq_of_labeled_statement (select_switch n sl)) t le1 m1 out -> sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m (Sswitch a sl) t le1 m1 (outcome_switch out).

Local Lemma sf8f_env_empty : forall bs bc m le, sf8f_env_ok bs bc m (PTree.empty _) le.
Proof. intros; repeat split; intros t H; rewrite PTree.gempty in H; discriminate. Qed.
Local Lemma sf8f_env_oi : forall bs bc m m' env le, sf8f_env_ok bs bc m env le -> sf8f_env_ok bs bc m' (sf8f_oi env) le.
Proof. intros ? ? ? ? ? ? [Hi _]; repeat split; intros t H; unfold sf8f_oi in H; rewrite PTree.gfilter1 in H; destruct (PTree.get t env) as [[]|] eqn:E; inv H; exact (Hi t E). Qed.
Local Lemma sf8f_env_join : forall bs bc m e1 e2 le, sf8f_env_ok bs bc m e1 le \/ sf8f_env_ok bs bc m e2 le -> sf8f_env_ok bs bc m (sf8f_join e1 e2) le.
Proof. intros ? ? ? e1 e2 le Hor; unfold sf8f_join; repeat split; intros t H; rewrite PTree.gcombine in H by reflexivity; destruct (PTree.get t e1) as [[]|] eqn:E1; destruct (PTree.get t e2) as [[]|] eqn:E2; cbn in H; inv H; destruct Hor as [(A & B & C) | (A & B & C)]; eauto. Qed.
Local Lemma sf8f_env_rm : forall bs bc m env le t v, sf8f_env_ok bs bc m env le -> sf8f_env_ok bs bc m (PTree.remove t env) (PTree.set t v le).
Proof. intros ? ? ? ? ? t v (A & B & C); repeat split; intros t0 H; rewrite PTree.grspec in H; destruct (PTree.elt_eq t0 t); try discriminate; rewrite PTree.gso by assumption; eauto. Qed.
Local Lemma sf8f_env_set : forall bs bc m env le t f v,
  match f with TF_Int => exists n, v = Vint n | TF_Sfn => Mem.load Mint16signed m bs 0 = Some v | TF_Cap => sf8f_cap_mem_int bc m -> exists n, v = Vint n end ->
  sf8f_env_ok bs bc m env le -> sf8f_env_ok bs bc m (PTree.set t f env) (PTree.set t v le).
Proof. intros ? ? ? ? ? t f v Hf (A & B & C); destruct f; repeat split; intros t0 H; rewrite PTree.gsspec in H |- *; destruct (peq t0 t); subst; try discriminate; eauto; [destruct Hf as [n ->]; eauto | intro Hc; destruct (Hf Hc) as [n ->]; eauto]. Qed.
Local Definition sf8f_sub (e1 e2 : PTree.t sf8f_tfact) : Prop := forall t f, PTree.get t e1 = Some f -> PTree.get t e2 = Some f.
Local Lemma sf8f_check_stmt_mono : forall s e0 e1, sf8f_check_stmt e0 s = Some e1 -> forall e', sf8f_sub e0 e' -> exists e2, sf8f_check_stmt e' s = Some e2 /\ sf8f_sub e1 e2.
Proof.
  assert (Hoi : forall e0 e', sf8f_sub e0 e' -> sf8f_sub (sf8f_oi e0) (sf8f_oi e'))
    by (intros e0 e' H t f Ht; unfold sf8f_oi in *; rewrite PTree.gfilter1 in Ht |- *; destruct (PTree.get t e0) as [x|] eqn:E; inv Ht; rewrite (H t x E); reflexivity).
  assert (Hrm : forall e0 e' t, sf8f_sub e0 e' -> sf8f_sub (PTree.remove t e0) (PTree.remove t e'))
    by (intros e0 e' t H t0 f Ht0; rewrite PTree.grspec in Ht0 |- *; destruct (PTree.elt_eq t0 t); [discriminate | exact (H t0 f Ht0)]).
  assert (Hst : forall e0 e' t v, sf8f_sub e0 e' -> sf8f_sub (PTree.set t v e0) (PTree.set t v e'))
    by (intros e0 e' t v H t0 f Ht0; rewrite PTree.gsspec in Ht0 |- *; destruct (peq t0 t); [exact Ht0 | exact (H t0 f Ht0)]).
  assert (Hjn : forall a1 a2 b1 b2, sf8f_sub a1 b1 -> sf8f_sub a2 b2 -> sf8f_sub (sf8f_join a1 a2) (sf8f_join b1 b2))
    by (intros a1 a2 b1 b2 H1 H2 t f Ht; unfold sf8f_join in *; rewrite PTree.gcombine in Ht |- * by reflexivity;
        destruct (PTree.get t a1) as [x1|] eqn:E1; destruct (PTree.get t a2) as [x2|] eqn:E2; cbn in Ht; try discriminate;
        rewrite (H1 _ _ E1), (H2 _ _ E2); exact Ht).
  induction s; intros ev0 ev1 Hchk ev' Hsub; cbn [sf8f_check_stmt] in *;
    try solve [inv Hchk; eexists; split; [reflexivity | first [exact Hsub | exact (Hoi _ _ Hsub)]]].
  - destruct (sf8f_is_sfn e); [inv Hchk; eauto | destruct (sf8f_is_shl e || sf8f_is_cshl e); [inv Hchk; eauto | destruct (sf8f_is_cap e); inv Hchk; eauto]].
  - destruct (sf8f_call_ok ev0 e l) eqn:Ec; [| discriminate].
    assert (Ec' : sf8f_call_ok ev' e l = true).
    { unfold sf8f_call_ok in *; destruct e; try exact Ec;
      destruct (Pos.eqb i save_file._save_file_do_save); [destruct t; try discriminate; destruct l as [| ae []]; try discriminate; repeat (match type of Ec with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate end); match type of Ec with context [PTree.get ?tk ev0] => apply andb_prop in Ec as [Ha Hb]; destruct (PTree.get tk ev0) as [[]|] eqn:Eg; try discriminate; rewrite Ha, (Hsub _ _ Eg); reflexivity end |];
      destruct (Pos.eqb i save_file._save_file_set_flags || Pos.eqb i save_file._save_file_clear_flags); [destruct t; try discriminate; destruct l as [| ae []]; try discriminate; apply andb_prop in Ec as [Ha Hb]; rewrite Ha; cbn; apply orb_prop in Hb as [Hb1 | Hb2]; [rewrite Hb1; reflexivity | destruct ae; try discriminate; match type of Hb2 with match PTree.get ?tk ev0 with _ => _ end = true => destruct (PTree.get tk ev0) as [[]|] eqn:Eg; try discriminate; rewrite (Hsub _ _ Eg); cbn [sf8f_is_shl orb]; exact Hb2 || reflexivity end] | exact Ec]. }
    rewrite Ec'; destruct o; [destruct e; try (inv Hchk; eexists; split; [reflexivity | exact (Hrm _ _ _ (Hoi _ _ Hsub))]); destruct t; try (inv Hchk; eexists; split; [reflexivity | exact (Hrm _ _ _ (Hoi _ _ Hsub))]); destruct (Pos.eqb i0 interaction._get_door_save_file_flag); [inv Hchk; eexists; split; [reflexivity | exact (Hst _ _ _ _ (Hoi _ _ Hsub))] | inv Hchk; eexists; split; [reflexivity | exact (Hrm _ _ _ (Hoi _ _ Hsub))]] | inv Hchk; eexists; split; [reflexivity | exact (Hoi _ _ Hsub)]].
  - destruct o; [inv Hchk; eexists; split; [reflexivity | exact (Hrm _ _ _ (Hoi _ _ Hsub))] | inv Hchk; eexists; split; [reflexivity | exact (Hoi _ _ Hsub)]].
  - destruct (sf8f_check_stmt ev0 s1) as [m1|] eqn:E1; [| discriminate]; destruct (IHs1 _ _ E1 _ Hsub) as [m1' [E1' Hs1]]; destruct (IHs2 _ _ Hchk _ Hs1) as [ev2 [E2' Hs2]]; rewrite E1'; eexists; split; [exact E2' | exact Hs2].
  - destruct (sf8f_check_stmt ev0 s1) as [m1|] eqn:E1; [| discriminate]; destruct (sf8f_check_stmt ev0 s2) as [m2|] eqn:E2; [| discriminate]; inv Hchk;
    destruct (IHs1 _ _ E1 _ Hsub) as [m1' [E1' Hs1]]; destruct (IHs2 _ _ E2 _ Hsub) as [m2' [E2' Hs2]]; rewrite E1', E2'; eexists; split; [reflexivity | exact (Hjn _ _ _ _ Hs1 Hs2)].
  - destruct (sf8f_check_stmt (PTree.empty _) s1); [| discriminate]; destruct (sf8f_check_stmt (PTree.empty _) s2); [| discriminate]; inv Hchk; eexists; split; [reflexivity | intros ? ? Hx; rewrite PTree.gempty in Hx; discriminate].
  - destruct (sf8f_check_ls l); inv Hchk; eexists; split; [reflexivity | intros ? ? Hx; rewrite PTree.gempty in Hx; discriminate].
  - exact (IHs _ _ Hchk _ Hsub).
  - discriminate.
Qed.
Local Lemma sf8f_check_ls_sound : forall ls n, sf8f_check_ls ls = true -> exists e1, sf8f_check_stmt (PTree.empty _) (seq_of_labeled_statement (select_switch n ls)) = Some e1.
Proof.
  assert (Hhead : forall l, sf8f_check_ls l = true -> exists e1, sf8f_check_stmt (PTree.empty _) (seq_of_labeled_statement l) = Some e1).
  { induction l as [| oz a r IH]; [intros _; eexists; reflexivity | intro H; cbn [sf8f_check_ls] in H; destruct (sf8f_check_stmt (PTree.empty _) a) as [ea|] eqn:Ea; [| discriminate]].
    destruct (IH H) as [er Her]; destruct (sf8f_check_stmt_mono _ _ _ Her ea ltac:(intros ? ? Hx; rewrite PTree.gempty in Hx; discriminate)) as [er' [Her' _]]; exists er'; cbn [seq_of_labeled_statement sf8f_check_stmt]; rewrite Ea; exact Her'. }
  intros ls n H; apply Hhead; unfold select_switch.
  assert (Hsel : forall l, sf8f_check_ls l = true -> sf8f_check_ls (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => sf8f_check_ls l1 = true | None => True end).
  { induction l as [| oz a r IH]; cbn; [auto | intro H0; destruct (sf8f_check_stmt _ a) eqn:Ea; [| discriminate]].
    destruct (IH H0) as [Hd Hc]; destruct oz as [z|]; [split; [exact Hd | destruct (zeq z n); [cbn; rewrite Ea, H0; reflexivity | exact Hc]] | split; [cbn; rewrite Ea, H0; reflexivity | exact Hc]]. }
  destruct (Hsel ls H); destruct (select_switch_case n ls); assumption.
Qed.

Theorem sf8f_exec_stmt_sites_safe_sound :
  forall lp b_save b_sfn b_crs b_cap b_gdsf b_ds b_set b_clr e,
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) behavior_actions._sCapSaveFlags = Some b_cap ->
    Genv.find_symbol (globalenv lp) interaction._get_door_save_file_flag = Some b_gdsf ->
    Genv.find_funct_ptr (globalenv lp) b_gdsf = Some (Internal interaction.f_get_door_save_file_flag) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_do_save = Some b_ds ->
    Genv.find_funct_ptr (globalenv lp) b_ds = Some (Internal save_file.f_save_file_do_save) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_flags = Some b_set ->
    Genv.find_funct_ptr (globalenv lp) b_set = Some (Internal save_file.f_save_file_set_flags) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_clear_flags = Some b_clr ->
    Genv.find_funct_ptr (globalenv lp) b_clr = Some (Internal save_file.f_save_file_clear_flags) ->
    (forall id0, In id0 (save_file._save_file_set_flags :: save_file._save_file_clear_flags :: save_file._save_file_do_save :: interaction._get_door_save_file_flag :: sf8f_watched_globals) -> PTree.get id0 e = None) ->
    forall le m s t le' m' out, exec_stmt function_entry2 (globalenv lp) e le m s t le' m' out ->
      forall env env', sf8f_check_stmt env s = Some env' -> sf8f_env_ok b_sfn b_cap m env le ->
        sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le m s t le' m' out /\
        (out = Out_normal -> sf8f_env_ok b_sfn b_cap m' env' le').
Proof.
  intros lp b_save b_sfn b_crs b_cap b_gdsf b_ds b_set b_clr e Ssfn Scrs Scap Sgdsf Fgdsf Sds Fds Sst Fst Scl Fcl Heg le m s t le' m' out Hex.
  Ltac sf8f_du h := repeat (match type of h with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate end).
  induction Hex; intros env env' Hchk Henv; cbn [sf8f_check_stmt] in Hchk.
  - inv Hchk; split; [constructor | intros; exact Henv].
  - inv Hchk; split; [econstructor; eassumption | intros; exact (sf8f_env_oi _ _ m _ _ _ Henv)].
  - destruct (sf8f_is_sfn a) eqn:Esfn.
    + inv Hchk; split; [econstructor; eassumption | intros _]; apply sf8f_env_set; [| exact Henv].
      unfold sf8f_is_sfn in Esfn; sf8f_du Esfn; apply Pos.eqb_eq in Esfn; subst.
      inv H; inv H0; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | match goal with E : Genv.find_symbol _ _ = Some _ |- _ => rewrite Ssfn in E; inv E end;
      cbn [typeof] in *; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate; match goal with Ha : By_value _ = By_value _ |- _ => inv Ha end; unfold Mem.loadv in *; rewrite Ptrofs.unsigned_zero in *; eassumption end].
    + destruct (sf8f_is_shl a || sf8f_is_cshl a) eqn:Eshl.
      * inv Hchk; split; [econstructor; eassumption | intros _]; apply sf8f_env_set; [| exact Henv].
        apply orb_prop in Eshl as [H1 | H2];
        [unfold sf8f_is_shl in H1; sf8f_du H1; apply sf8f_shl_int in H; [exact H | exact I]
        | unfold sf8f_is_cshl in H2; sf8f_du H2; inv H; [match goal with He : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) _ |- _ => apply sf8f_shl_int in He as [n9 ->]; [| exact I] end; match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => unfold sem_cast in Hc; cbn [classify_cast] in Hc; sf8f_du Hc; inv Hc; eexists; reflexivity end | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end]].
      * destruct (sf8f_is_cap a) eqn:Ecap.
        -- inv Hchk; split; [econstructor; eassumption | intros _]; apply sf8f_env_set; [| exact Henv]; intros Hc.
           unfold sf8f_is_cap in Ecap; sf8f_du Ecap; apply Pos.eqb_eq in Ecap; subst.
           inv H; match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end;
           match goal with Hx : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => apply cl_eval_binop_inv in Hx; destruct Hx as (? & ? & Ha & _ & Hs); inv Ha end;
           match goal with Hl2 : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl2; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | rewrite Scap in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
           match goal with Hd : deref_loc (typeof (Evar _ _)) _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
           unfold sem_binary_operation, sem_add in *; cbn [typeof] in *;
           match goal with Hs : (match classify_add _ _ with _ => _ end) = Some _ |- _ =>
             destruct (classify_add _ _) eqn:Eca; try discriminate;
             unfold sem_add_ptr_int, sem_add_ptr_long in Hs; cbn in Hs;
             repeat (match type of Hs with context [match ?x with _ => _ end] => is_var x; destruct x; try discriminate end);
             inv Hs; try (match goal with Hx : Some _ = Some _ |- _ => inv Hx end) end;
           match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate; match goal with Ha' : By_value _ = By_value _ |- _ => inv Ha' end; unfold Mem.loadv in *; eauto end.
        -- inv Hchk; split; [econstructor; eassumption | intros _; exact (sf8f_env_rm _ _ _ _ _ _ _ Henv)].
  - destruct (sf8f_call_ok env a al) eqn:Eok; [| discriminate]; split.
    + econstructor; try eassumption; intros fid ty -> Hin Hsf Hcr Hcp; cbn [sf8f_call_ok] in Eok.
      destruct (Pos.eqb fid save_file._save_file_do_save) eqn:Eds.
      * apply Pos.eqb_eq in Eds; subst fid; destruct ty; try discriminate; destruct al as [| ae []]; try discriminate; sf8f_du Eok.
        apply andb_prop in Eok as [Hc Et]; apply Int.same_if_eq in Hc;
        match type of Et with match PTree.get ?tk env with _ => _ end = true => destruct (PTree.get tk env) as [[]|] eqn:Eg; try discriminate; rename tk into ti end.
        inv H0; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | rewrite Sds in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
        match goal with Eff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr, Fds in Eff; inv Eff end;
        match goal with Htf : type_of_fundef _ = _ |- _ => cbn [type_of_fundef save_file.f_save_file_do_save fn_params fn_return type_of_params] in Htf; inv Htf end;
        inv H1; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end;
        match goal with He : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ => apply cl_eval_binop_inv in He; destruct He as (? & ? & Ht & Hk & Hs) end;
        apply cl_eval_temp_inv in Ht; apply cl_eval_const_int_inv in Hk; subst;
        destruct Hsf as (sfn & Lsfn & Hrng); destruct (proj1 (proj2 Henv) ti Eg) as (vs & Evs & Lvs); rewrite Evs in Ht; inv Ht; rewrite Lsfn in Lvs; inv Lvs;
        match goal with Hca : sem_cast _ _ _ _ = Some _ |- _ =>
          unfold sem_binary_operation, sem_sub, sem_binarith, sem_cast in Hs, Hca;
          cbn [typeof classify_binarith classify_cast binarith_type typeconv remove_attributes Archi.ptr64 cast_int_int Ctypesdefs.tint] in Hs, Hca;
          inv Hs; inv Hca end;
        destruct (sf8d_sfn_minus_1_in_range sfn Hrng) as [Esub Hr1];
        rewrite Esub; eapply sf_ext_non_star_calls_safe_of_bounds; [exact Ssfn | exists sfn; exact (conj Lsfn Hrng) | left; split; [reflexivity | exists (Int.signed sfn - 1); split; [reflexivity | exact Hr1]]].
      * destruct (Pos.eqb fid save_file._save_file_set_flags || Pos.eqb fid save_file._save_file_clear_flags) eqn:Efl.
        -- destruct ty; try discriminate; destruct al as [| ae []]; try discriminate; apply andb_prop in Eok as [Hty Hk];
           assert (Hti : match typeof ae with Tint _ _ _ => True | _ => False end) by (destruct (typeof ae); cbn in Hty; auto || discriminate);
           apply orb_prop in Efl as [Es | Ec].
           ++ apply Pos.eqb_eq in Es; subst fid; inv H0; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | rewrite Sst in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
              match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
              match goal with Eff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr, Fst in Eff; inv Eff end;
              match goal with Htf : type_of_fundef _ = _ |- _ => cbn [type_of_fundef save_file.f_save_file_set_flags fn_params fn_return type_of_params] in Htf; inv Htf end;
              inv H1; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
              apply orb_prop in Hk as [Hs | Ht].
              ** unfold sf8f_is_shl in Hs; sf8f_du Hs; match goal with Hv : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) ?vv1, Hc : sem_cast ?vv1 _ _ _ = Some ?vv2 |- _ => apply sf8f_shl_int in Hv; [destruct Hv as [n9 Ev]; rewrite Ev in Hc | exact I] end; eapply (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m true); [exact Ssfn | exact Hsf | | eassumption]; exact I.
              ** destruct ae; try discriminate; match type of Ht with match PTree.get ?tk env with _ => _ end = true => destruct (PTree.get tk env) as [[]|] eqn:Eg; try discriminate end.
                 --- match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) ?vv1, Hc : sem_cast ?vv1 _ _ _ = Some ?vv2 |- _ => apply cl_eval_temp_inv in Hv; destruct (proj1 Henv _ Eg) as [n9 Hn]; rewrite Hn in Hv; inv Hv; eapply (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m true); [exact Ssfn | exact Hsf | | eassumption]; exact Hti end.
                 --- match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) ?vv1, Hc : sem_cast ?vv1 _ _ _ = Some ?vv2 |- _ => apply cl_eval_temp_inv in Hv; destruct (proj2 (proj2 Henv) _ Eg (Hcp eq_refl)) as [n9 Hn]; rewrite Hn in Hv; inv Hv; eapply (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m true); [exact Ssfn | exact Hsf | | eassumption]; exact Hti end.
           ++ apply Pos.eqb_eq in Ec; subst fid; inv H0; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | rewrite Scl in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
              match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [typeof access_mode] in *; try discriminate end;
              match goal with Eff : Genv.find_funct _ _ = Some _ |- _ => rewrite Genv.find_funct_find_funct_ptr, Fcl in Eff; inv Eff end;
              match goal with Htf : type_of_fundef _ = _ |- _ => cbn [type_of_fundef save_file.f_save_file_clear_flags fn_params fn_return type_of_params] in Htf; inv Htf end;
              inv H1; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
              apply orb_prop in Hk as [Hs | Ht].
              ** unfold sf8f_is_shl in Hs; sf8f_du Hs; match goal with Hv : eval_expr _ _ _ _ (Ebinop Oshl _ _ _) ?vv1, Hc : sem_cast ?vv1 _ _ _ = Some ?vv2 |- _ => apply sf8f_shl_int in Hv; [destruct Hv as [n9 Ev]; rewrite Ev in Hc | exact I] end; eapply (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m false); [exact Ssfn | exact Hsf | | eassumption]; exact I.
              ** destruct ae; try discriminate; match type of Ht with match PTree.get ?tk env with _ => _ end = true => destruct (PTree.get tk env) as [[]|] eqn:Eg; try discriminate end;
                 match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) ?vv1, Hc : sem_cast ?vv1 _ _ _ = Some ?vv2 |- _ => apply cl_eval_temp_inv in Hv; destruct (proj1 Henv _ Eg) as [n9 Hn]; rewrite Hn in Hv; inv Hv; eapply (sf8d_set_clear_flags_cast_safe lp b_save b_sfn m false); [exact Ssfn | exact Hsf | | eassumption]; exact Hti end.
        -- destruct (Pos.eqb fid save_file._save_file_set_cap_pos) eqn:Ecp; [apply Pos.eqb_eq in Ecp; subst fid; exact (sf_ext_non_star_calls_safe_of_bounds lp b_save b_sfn m _ _ Ssfn Hsf (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))) |].
           destruct (Pos.eqb fid save_file._save_file_set_cannon_unlocked) eqn:Ecn; [apply Pos.eqb_eq in Ecn; subst fid; exact (sf_set_cannon_unlocked_safe_of_bounds lp b_save b_sfn b_crs m _ Ssfn Scrs Hsf (Hcr eq_refl)) |].
           apply negb_true_iff in Eok; exfalso; assert (Hex0 : existsb (Pos.eqb fid) (map fst save_file_all40_fns) = true) by (apply existsb_exists; exists fid; split; [exact Hin | apply Pos.eqb_refl]); congruence.
    + intros _; destruct optid as [id0|]; cbn [set_opttemp]; [| inv Hchk; exact (sf8f_env_oi _ _ m _ _ _ Henv)].
      destruct a; try solve [inv Hchk; exact (sf8f_env_rm _ _ _ _ _ _ _ (sf8f_env_oi _ _ m _ _ _ Henv))].
      destruct t0; try solve [inv Hchk; exact (sf8f_env_rm _ _ _ _ _ _ _ (sf8f_env_oi _ _ m _ _ _ Henv))].
      destruct (Pos.eqb i interaction._get_door_save_file_flag) eqn:Egd; [| inv Hchk; exact (sf8f_env_rm _ _ _ _ _ _ _ (sf8f_env_oi _ _ m _ _ _ Henv))].
      inv Hchk; apply Pos.eqb_eq in Egd; subst i; apply sf8f_env_set; [| exact (sf8f_env_oi _ _ m _ _ _ Henv)].
      inv H0; match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl; [match goal with Hl_e : PTree.get ?ix e = Some _ |- _ => rewrite (Heg ix ltac:(cbn; tauto)) in Hl_e; discriminate end | rewrite Sgdsf in *; match goal with E : Some _ = Some _ |- _ => inv E end] end;
      cbn [typeof] in *; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn [access_mode] in *; try discriminate end;
      rewrite Genv.find_funct_find_funct_ptr, Fgdsf in *; match goal with Ef : Some _ = Some _ |- _ => inv Ef end;
      match goal with Hfc0 : eval_funcall _ _ _ (Internal interaction.f_get_door_save_file_flag) _ _ _ _ |- _ => exact (sf8f_get_door_save_file_flag_returns_vint _ _ _ _ _ _ Hfc0) end.
  - inv Hchk; split; [econstructor; eassumption | intros _; destruct optid; [exact (sf8f_env_rm _ _ _ _ _ _ _ (sf8f_env_oi _ _ m _ _ _ Henv)) | exact (sf8f_env_oi _ _ m _ _ _ Henv)]].
  - destruct (sf8f_check_stmt env s1) as [e1|] eqn:E1; [| discriminate]; destruct (IHHex1 Heg _ _ E1 Henv) as [Hs1 He1]; destruct (IHHex2 Heg _ _ Hchk (He1 eq_refl)) as [Hs2 He2]; split; [econstructor; eassumption | exact He2].
  - destruct (sf8f_check_stmt env s1) as [e1|] eqn:E1; [| discriminate]; split; [eapply s8_seq_2; [exact (proj1 (IHHex Heg _ _ E1 Henv)) | exact H] | intro; contradiction].
  - destruct (sf8f_check_stmt env s1) as [e1|] eqn:E1; [| discriminate]; destruct (sf8f_check_stmt env s2) as [e2|] eqn:E2; [| discriminate]; inv Hchk;
    destruct b; [destruct (IHHex Heg _ _ E1 Henv) as [Hs He]; split; [eapply s8_ifthenelse; eassumption | intros Hn; apply sf8f_env_join; left; exact (He Hn)]
               | destruct (IHHex Heg _ _ E2 Henv) as [Hs He]; split; [eapply s8_ifthenelse; eassumption | intros Hn; apply sf8f_env_join; right; exact (He Hn)]].
  - inv Hchk; split; [apply s8_ret0 | intro; discriminate].
  - inv Hchk; split; [apply s8_ret1; assumption | intro; discriminate].
  - inv Hchk; split; [apply s8_brk | intro; discriminate].
  - inv Hchk; split; [apply s8_cont | intro; discriminate].
  - destruct (sf8f_check_stmt (PTree.empty _) s1) as [e1|] eqn:E1; [| discriminate]; destruct (sf8f_check_stmt (PTree.empty _) s2) as [e2|] eqn:E2; [| discriminate]; inv Hchk; split; [eapply s8_lp1; [exact (proj1 (IHHex Heg _ _ E1 (sf8f_env_empty _ _ _ _))) | exact H] | intros _; exact (sf8f_env_empty _ _ _ _)].
  - destruct (sf8f_check_stmt (PTree.empty _) s1) as [e1|] eqn:E1; [| discriminate]; destruct (sf8f_check_stmt (PTree.empty _) s2) as [e2|] eqn:E2; [| discriminate]; inv Hchk; split; [eapply s8_lp2; [exact (proj1 (IHHex1 Heg _ _ E1 (sf8f_env_empty _ _ _ _))) | exact H | exact (proj1 (IHHex2 Heg _ _ E2 (sf8f_env_empty _ _ _ _))) | exact H0] | intros _; exact (sf8f_env_empty _ _ _ _)].
  - destruct (sf8f_check_stmt (PTree.empty _) s1) as [e1|] eqn:E1; [| discriminate]; destruct (sf8f_check_stmt (PTree.empty _) s2) as [e2|] eqn:E2; [| discriminate]; inv Hchk; split; [eapply s8_lp3; [exact (proj1 (IHHex1 Heg _ _ E1 (sf8f_env_empty _ _ _ _))) | exact H | exact (proj1 (IHHex2 Heg _ _ E2 (sf8f_env_empty _ _ _ _))) | exact (proj1 (IHHex3 Heg _ _ ltac:(cbn; rewrite E1, E2; reflexivity) (sf8f_env_empty _ _ _ _)))] | intros _; exact (sf8f_env_empty _ _ _ _)].
  - destruct (sf8f_check_ls sl) eqn:Els; [| discriminate]; inv Hchk; destruct (sf8f_check_ls_sound sl n Els) as [e1 He1]; split; [eapply s8_sw; [exact H | exact H0 | exact (proj1 (IHHex Heg _ _ He1 (sf8f_env_empty _ _ _ _)))] | intros _; exact (sf8f_env_empty _ _ _ _)].
Qed.

Local Lemma sf8f_alloc_vars_fresh_ids : forall ge vars e m e' m' id0,
  PTree.get id0 e = None -> ~ In id0 (var_names vars) -> alloc_variables ge e m vars e' m' -> PTree.get id0 e' = None.
Proof.
  intros ge vars; induction vars as [| [v ty] r IH]; intros e m e' m' id0 He Hni Ha; inv Ha; [exact He |].
  eapply IH; [rewrite PTree.gso by (intro E; exact (Hni (or_introl (eq_sym E)))); exact He | intro Hi; exact (Hni (or_intror Hi)) | eassumption].
Qed.

Theorem sf8f_all_13_callers_exec_safe :
  forall lp b_save b_sfn b_crs b_cap b_gdsf b_ds b_set b_clr fid f m vargs t m' vres,
    In (fid, f) sf8f_remaining_13_fns ->
    Genv.find_symbol (globalenv lp) area._gCurrSaveFileNum = Some b_sfn ->
    Genv.find_symbol (globalenv lp) area._gCurrCourseNum = Some b_crs ->
    Genv.find_symbol (globalenv lp) behavior_actions._sCapSaveFlags = Some b_cap ->
    Genv.find_symbol (globalenv lp) interaction._get_door_save_file_flag = Some b_gdsf ->
    Genv.find_funct_ptr (globalenv lp) b_gdsf = Some (Internal interaction.f_get_door_save_file_flag) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_do_save = Some b_ds ->
    Genv.find_funct_ptr (globalenv lp) b_ds = Some (Internal save_file.f_save_file_do_save) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_set_flags = Some b_set ->
    Genv.find_funct_ptr (globalenv lp) b_set = Some (Internal save_file.f_save_file_set_flags) ->
    Genv.find_symbol (globalenv lp) save_file._save_file_clear_flags = Some b_clr ->
    Genv.find_funct_ptr (globalenv lp) b_clr = Some (Internal save_file.f_save_file_clear_flags) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) vargs t m' vres ->
    exists e le1 le2 m1 m2 out,
      function_entry2 (globalenv lp) f vargs m e le1 m1 /\
      sf8f_exec_sites_ok lp b_save b_sfn b_crs b_cap e le1 m1 (fn_body f) t le2 m2 out /\
      outcome_result_value out (fn_return f) vres m2 /\ Mem.free_list m2 (blocks_of_env (globalenv lp) e) = Some m'.
Proof.
  intros lp b_save b_sfn b_crs b_cap b_gdsf b_ds b_set b_clr fid f m vargs t m' vres Hin Ssfn Scrs Scap Sgdsf Fgdsf Sds Fds Sst Fst Scl Fcl Hfc.
  assert (Hno_var : forallb (fun pf => forallb (fun id0 => negb (existsb (Pos.eqb id0) (var_names (fn_vars (snd pf))))) (save_file._save_file_set_flags :: save_file._save_file_clear_flags :: save_file._save_file_do_save :: interaction._get_door_save_file_flag :: sf8f_watched_globals)) sf8f_remaining_13_fns = true)
    by (vm_compute; reflexivity).
  pose proof (proj2 sf8f_all_13_callers_ast_certified_70) as Hall.
  rewrite forallb_forall in Hall, Hno_var; specialize (Hall (fid, f) Hin); specialize (Hno_var (fid, f) Hin).
  destruct (sf8f_check_stmt (PTree.empty _) (fn_body f)) as [env'|] eqn:Echk; [| cbn in Hall; rewrite Echk in Hall; discriminate].
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => pose proof Hfe as Hfe0; inv Hfe0 end.
  assert (Heg : forall id0, In id0 (save_file._save_file_set_flags :: save_file._save_file_clear_flags :: save_file._save_file_do_save :: interaction._get_door_save_file_flag :: sf8f_watched_globals) -> PTree.get id0 e = None).
  { intros id0 Hi0; rewrite forallb_forall in Hno_var; specialize (Hno_var id0 Hi0); apply negb_true_iff in Hno_var.
    eapply sf8f_alloc_vars_fresh_ids; [apply PTree.gempty | intro Hin_v; assert (Hex0 : existsb (Pos.eqb id0) (var_names (fn_vars f)) = true) by (apply existsb_exists; exists id0; split; [exact Hin_v | apply Pos.eqb_refl]); cbn in Hno_var; congruence | eassumption]. }
  exists e, le1, le2, m1, m2, out; repeat split; try eassumption.
  exact (proj1 (sf8f_exec_stmt_sites_safe_sound lp b_save b_sfn b_crs b_cap b_gdsf b_ds b_set b_clr e Ssfn Scrs Scap Sgdsf Fgdsf Sds Fds Sst Fst Scl Fcl Heg
                  le1 m1 (fn_body f) t le2 m2 out H1 _ _ Echk (sf8f_env_empty _ _ _ _))).
Qed.
