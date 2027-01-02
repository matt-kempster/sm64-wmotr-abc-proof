(* OpTopScriptFull70I.v -- 70-TU ClightBigstep `LS70RomStateInv` + write-set
   preservation for setup/area/transition/pool jump-table handlers:
   CLOSED (0 callee hyps, 0 `spec_extcall_abi_ok`, 0 `spec_mem_no_blk`):
     0x15 pop_pool_state, 0x2E set_terrain_data, 0x2F set_rooms,
     0x30 show_dialog, 0x31 set_terrain_type, 0x33 set_transition,
     0x36 set_music, 0x39 set_macro_objects.
   Reuses `OpTopScriptFull70H` defs + `70E` store/sv engine + 1-shot
   `vm_compute` static audit over all 35 setup/area/obj handlers.
   ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require level_script area memory.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpLevelScriptExecLoop OpTopLevelScriptStepA OpTopLevelScriptStepB OpTopScriptFull70A OpTopScriptFull70B OpTopScriptFull70C OpTopScriptFull70E OpTopScriptFull70F OpTopScriptFull70H.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70 pt_ls70_14 ids_to_ptree.

(* 1. Trailing `CMD_NEXT` Splitter & Generic Post *)
Definition i70_cmd_next_stmt (ta tb tc : ident) : statement :=
  Ssequence (Sset ta (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
    (Ssequence (Sset tb (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr))))
      (Ssequence (Sset tc (Efield (Ederef (Etempvar tb (tptr (Tstruct level_script._LevelCommand noattr)))
                                      (Tstruct level_script._LevelCommand noattr)) level_script._size tuchar))
        (Sassign (Evar level_script._sCurrentCmd (tptr (Tstruct level_script._LevelCommand noattr)))
          (Ecast (Ebinop Oadd (Ecast (Etempvar ta (tptr (Tstruct level_script._LevelCommand noattr))) (tptr tuchar))
            (Ebinop Oshl (Etempvar tc tuchar) (Ebinop Oshr (Esizeof (tptr tvoid) tuint) (Econst_int (Int.repr 3) tint) tuint) tint) (tptr tuchar))
            (tptr (Tstruct level_script._LevelCommand noattr)))))).
Definition i70_eq_noattr (a : attr) : bool := match a with {| attr_volatile := false; attr_alignas := None |} => true | _ => false end.
Definition i70_eq_lc_ptr (t : type) : bool := match t with Tpointer (Tstruct s a1) a2 => Pos.eqb s level_script._LevelCommand && i70_eq_noattr a1 && i70_eq_noattr a2 | _ => false end.
Definition i70_eq_u8_ptr (t : type) : bool := match t with Tpointer (Tint I8 Unsigned a1) a2 => i70_eq_noattr a1 && i70_eq_noattr a2 | _ => false end.
Definition i70_eq_u8 (t : type) : bool := match t with Tint I8 Unsigned a => i70_eq_noattr a | _ => false end.
Definition i70_eq_u32 (t : type) : bool := match t with Tint I32 Unsigned a => i70_eq_noattr a | _ => false end.
Definition i70_eq_s32 (t : type) : bool := match t with Tint I32 Signed a => i70_eq_noattr a | _ => false end.
Definition i70_is_cmd_next (s : statement) : option (ident * ident * ident) :=
  match s with
  | Ssequence (Sset ta (Evar c1 t1))
      (Ssequence (Sset tb (Evar c2 t2))
        (Ssequence (Sset tc (Efield (Ederef (Etempvar tb2 t3) (Tstruct s4 a4)) fsz t5))
          (Sassign (Evar c3 t6)
            (Ecast (Ebinop Oadd (Ecast (Etempvar ta2 t7) t8)
              (Ebinop Oshl (Etempvar tc2 t9) (Ebinop Oshr (Esizeof (Tpointer Tvoid av) t10) (Econst_int sh3 t11) t12) t13)
              t14) t15)))) =>
      if Pos.eqb c1 level_script._sCurrentCmd && Pos.eqb c2 level_script._sCurrentCmd && Pos.eqb c3 level_script._sCurrentCmd &&
         Pos.eqb s4 level_script._LevelCommand && i70_eq_noattr a4 && Pos.eqb fsz level_script._size &&
         Pos.eqb ta ta2 && Pos.eqb tb tb2 && Pos.eqb tc tc2 && negb (Pos.eqb ta tb) && negb (Pos.eqb ta tc) &&
         Int.eq sh3 (Int.repr 3) && i70_eq_noattr av &&
         i70_eq_lc_ptr t1 && i70_eq_lc_ptr t2 && i70_eq_lc_ptr t3 && i70_eq_lc_ptr t6 && i70_eq_lc_ptr t7 && i70_eq_lc_ptr t15 &&
         i70_eq_u8 t5 && i70_eq_u8 t9 && i70_eq_u8_ptr t8 && i70_eq_u8_ptr t14 &&
         i70_eq_u32 t10 && i70_eq_u32 t12 && i70_eq_s32 t11 && i70_eq_s32 t13
      then Some (ta, tb, tc) else None
  | _ => None end.
Local Lemma i70_eq_noattr_spec : forall a, i70_eq_noattr a = true -> a = noattr.
Proof. intros [[] [|]]; cbn; auto; discriminate. Qed.
Local Lemma i70_eq_lc_ptr_spec : forall t, i70_eq_lc_ptr t = true -> t = tptr (Tstruct level_script._LevelCommand noattr).
Proof. intros []; unfold i70_eq_lc_ptr; try discriminate; destruct t; try discriminate; intros H; apply andb_prop in H as [H1 H2]; apply andb_prop in H1 as [H3 H4]; apply Pos.eqb_eq in H3; apply i70_eq_noattr_spec in H4; apply i70_eq_noattr_spec in H2; subst; reflexivity. Qed.
Local Lemma i70_eq_u8_ptr_spec : forall t, i70_eq_u8_ptr t = true -> t = tptr tuchar.
Proof. intros []; cbn; try discriminate; destruct t; cbn; try discriminate; destruct i; destruct s; cbn; try discriminate; intros H; apply andb_prop in H as [A B]; apply i70_eq_noattr_spec in A; apply i70_eq_noattr_spec in B; subst; reflexivity. Qed.
Local Lemma i70_eq_u8_spec : forall t, i70_eq_u8 t = true -> t = tuchar.
Proof. intros []; cbn; try discriminate; destruct i; destruct s; cbn; try discriminate; intro H; apply i70_eq_noattr_spec in H; subst; reflexivity. Qed.
Local Lemma i70_eq_u32_spec : forall t, i70_eq_u32 t = true -> t = tuint.
Proof. intros []; cbn; try discriminate; destruct i; destruct s; cbn; try discriminate; intro H; apply i70_eq_noattr_spec in H; subst; reflexivity. Qed.
Local Lemma i70_eq_s32_spec : forall t, i70_eq_s32 t = true -> t = tint.
Proof. intros []; cbn; try discriminate; destruct i; destruct s; cbn; try discriminate; intro H; apply i70_eq_noattr_spec in H; subst; reflexivity. Qed.
Local Lemma i70_is_cmd_next_spec : forall s ta tb tc, i70_is_cmd_next s = Some (ta, tb, tc) -> s = i70_cmd_next_stmt ta tb tc /\ ta <> tb /\ ta <> tc.
Proof.
  intros s ta tb tc H; unfold i70_is_cmd_next in H.
  destruct s as [| | | | | s1 s2 | | | | | | | |]; try discriminate;
  destruct s1 as [| | id1 e1 | | | | | | | | | | |]; try discriminate;
  destruct e1 as [| | | | i1 t1 | | | | | | | | |]; try discriminate;
  destruct s2 as [| | | | | s2a s2b | | | | | | | |]; try discriminate;
  destruct s2a as [| | id2 e2 | | | | | | | | | | |]; try discriminate;
  destruct e2 as [| | | | i2 t2 | | | | | | | | |]; try discriminate;
  destruct s2b as [| | | | | s3a s3b | | | | | | | |]; try discriminate;
  destruct s3a as [| | id3 e3 | | | | | | | | | | |]; try discriminate;
  destruct e3 as [| | | | | | | | | | | ef3 ff3 tf3 | |]; try discriminate;
  destruct ef3 as [| | | | | | ed3 td3 | | | | | | |]; try discriminate;
  destruct ed3 as [| | | | | it3 tt3 | | | | | | | |]; try discriminate;
  destruct td3 as [| | | | | | s4 a4 | |]; try discriminate;
  destruct s3b as [| l4 r4 | | | | | | | | | | | |]; try discriminate;
  destruct l4 as [| | | | il4 tl4 | | | | | | | | |]; try discriminate;
  destruct r4 as [| | | | | | | | | | er4 tr4 | | |]; try discriminate;
  destruct er4 as [| | | | | | | | | b1 e_l e_r tr1 | | | |]; try discriminate;
  destruct b1; try discriminate;
  destruct e_l as [| | | | | | | | | | el0 tl0 | | |]; try discriminate;
  destruct el0 as [| | | | | il0 tl0' | | | | | | | |]; try discriminate;
  destruct e_r as [| | | | | | | | | b2 ec0 es0 tr2 | | | |]; try discriminate;
  destruct b2; try discriminate;
  destruct ec0 as [| | | | | ic0 tc0 | | | | | | | |]; try discriminate;
  destruct es0 as [| | | | | | | | | b3 es1 es2 tr3 | | | |]; try discriminate;
  destruct b3; try discriminate;
  destruct es1 as [| | | | | | | | | | | | ts1 ts1' |]; try discriminate;
  destruct ts1 as [| | | | tv1 av | | | |]; try discriminate;
  destruct tv1; try discriminate;
  destruct es2 as [| sh3 tsh3 | | | | | | | | | | | |]; try discriminate;
  lazymatch type of H with (if ?c then Some _ else None) = Some _ => destruct c eqn:Hc; [| discriminate] end;
  inv H;
  repeat match goal with H0 : _ && _ = true |- _ => apply andb_prop in H0 as [? ?] end;
  repeat match goal with H0 : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H0; subst end;
  repeat match goal with H0 : negb (Pos.eqb _ _) = true |- _ => apply negb_true_iff, Pos.eqb_neq in H0 end;
  repeat match goal with H0 : i70_eq_noattr _ = true |- _ => apply i70_eq_noattr_spec in H0; subst end;
  repeat match goal with H0 : i70_eq_lc_ptr _ = true |- _ => apply i70_eq_lc_ptr_spec in H0; subst end;
  repeat match goal with H0 : i70_eq_u8_ptr _ = true |- _ => apply i70_eq_u8_ptr_spec in H0; subst end;
  repeat match goal with H0 : i70_eq_u8 _ = true |- _ => apply i70_eq_u8_spec in H0; subst end;
  repeat match goal with H0 : i70_eq_u32 _ = true |- _ => apply i70_eq_u32_spec in H0; subst end;
  repeat match goal with H0 : i70_eq_s32 _ = true |- _ => apply i70_eq_s32_spec in H0; subst end;
  match goal with H0 : Int.eq ?x ?y = true |- _ => pose proof (Int.eq_spec x y) as Hie; rewrite H0 in Hie; subst end;
  split; [unfold i70_cmd_next_stmt; reflexivity | split; [assumption | assumption]].
Qed.
Definition i70_split_cmd_next (s : statement) : option (statement * (ident * ident * ident)) :=
  match s with Ssequence p tl => match i70_is_cmd_next tl with Some ids => Some (p, ids) | None => None end | _ => None end.
Definition i70_prefix_of (s : statement) : statement := match i70_split_cmd_next s with Some (p, _) => p | None => s end.
Definition i70_handler_post (ge : genv) (sb : LS70ScriptBlocks) (W : block -> Prop) (m_init m m' : mem) (t : Events.trace) : Prop :=
  t = E0 /\ Mem.unchanged_on (fun b _ => ~ (W b \/ In b (lsb_stack sb :: ls70_priv9_blocks sb))) m m' /\
  Mem.nextblock m' = Mem.nextblock m /\ exists addr', Mem.load Mptr m' (lsb_curcmd sb) 0 = Some addr' /\ LS70RomStateInv ge sb m_init m' addr'.

(* 2. Extended Static Checker (reuses `70H` defs; adds `Efield (Evar _)`, `Scall (Some _) _segmented_to_virtual`, `Sreturn`) *)
Fixpoint i70_lval_root_w (writes proots aroots : list ident) (ts : PTree.t unit) (a : expr) : bool :=
  match a with
  | Evar id _ => h70_in id writes && negb (h70_in id aroots) && negb (h70_in id proots)
  | Ederef x _ => h70_expr_in_W proots aroots ts x
  | Efield x _ _ => i70_lval_root_w writes proots aroots ts x | _ => false end.
Fixpoint i70_check (proots aroots writes callees : list ident) (tb ts : PTree.t unit) (s : statement) : option (PTree.t unit) :=
  match s with
  | Sskip => Some ts
  | Sbreak => if h70_pt_sub tb ts then Some ts else None
  | Sreturn _ => Some ts
  | Sset id e => Some (if h70_expr_in_W proots aroots ts e then PTree.set id tt ts else PTree.remove id ts)
  | Sassign (Evar id ty) rhs =>
      if h70_in id writes && negb (h70_in id aroots) && (negb (h70_in id proots) || (h70_is_ptr_ty ty && h70_expr_in_W proots aroots ts rhs)) then Some ts else None
  | Sassign lhs _ => if i70_lval_root_w writes proots aroots ts lhs then Some ts else None
  | Scall None (Evar id (Tfunction _ _ _)) _ => if h70_in id callees then Some ts else None
  | Scall (Some ret) (Evar id (Tfunction _ _ _)) [arg] =>
      if Pos.eqb id memory._segmented_to_virtual && h70_in memory._segmented_to_virtual callees
      then Some (if h70_expr_in_W proots aroots ts arg then PTree.set ret tt ts else PTree.remove ret ts) else None
  | Ssequence a b => match i70_check proots aroots writes callees tb ts a with Some ts1 => i70_check proots aroots writes callees tb ts1 b | None => None end
  | Sifthenelse _ a b => match i70_check proots aroots writes callees tb ts a, i70_check proots aroots writes callees tb ts b with Some t1, Some t2 => Some (h70_pt_inter t1 t2) | _, _ => None end
  | Sloop a b => match i70_check proots aroots writes callees ts ts a with Some t1 => match i70_check proots aroots writes callees ts t1 b with Some t2 => if h70_pt_sub ts t2 then Some ts else None | None => None end | None => None end
  | _ => None end.
Definition i70_fn_ok (proots aroots writes callees : list ident) (f : function) : bool :=
  match fn_vars f with [] => match i70_check proots aroots writes callees (PTree.empty unit) (PTree.empty unit) (fn_body f) with Some _ => true | None => false end | _ => false end.
Fixpoint i70_gwrites (s : statement) : list ident :=
  match s with Sassign (Evar id _) _ => [id] | Ssequence a b | Sloop a b | Sifthenelse _ a b => i70_gwrites a ++ i70_gwrites b
  | Slabel _ a => i70_gwrites a | Sswitch _ ls => i70_ls_gwrites ls | _ => [] end
with i70_ls_gwrites (ls : labeled_statements) : list ident :=
  match ls with LSnil => [] | LScons _ a r => i70_gwrites a ++ i70_ls_gwrites r end.

(* 3. Soundness Engine *)
Local Lemma i70_in_spec : forall x xs, h70_in x xs = true <-> In x xs.
Proof. intros x xs; unfold h70_in; rewrite existsb_exists; split; [intros (y & Hy & He); apply Pos.eqb_eq in He; subst; exact Hy | intros H; exists x; exact (conj H (Pos.eqb_refl x))]. Qed.
Local Lemma i70_pt_sub_sound : forall Wp sub sup le, h70_pt_sub sub sup = true -> h70_tenv_ok Wp sup le -> h70_tenv_ok Wp sub le.
Proof. intros Wp sub sup le Hsub Hok id v Hid Hv; eapply Hok; [| exact Hv]; pose proof (proj1 (forallb_forall _ _) Hsub (id, tt) (PTree.elements_correct _ _ Hid)) as Hm; cbn in Hm; unfold h70_pt_mem in Hm; destruct (sup ! id) as [[]|]; [reflexivity | discriminate Hm]. Qed.
Local Lemma i70_pt_inter_sound : forall Wp t1 t2 le, (h70_tenv_ok Wp t1 le \/ h70_tenv_ok Wp t2 le) -> h70_tenv_ok Wp (h70_pt_inter t1 t2) le.
Proof. intros Wp t1 t2 le H id v Hid Hv; unfold h70_pt_inter in Hid; rewrite PTree.gcombine in Hid by reflexivity; destruct (t1 ! id) as [[]|] eqn:E1, (t2 ! id) as [[]|] eqn:E2; cbn in Hid; try discriminate; destruct H as [H1 | H2]; [exact (H1 id v E1 Hv) | exact (H2 id v E2 Hv)]. Qed.
Local Lemma i70_expr_in_W_sound : forall ge proots aroots Wp ts le m e v,
  h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le -> eval_expr ge empty_env le m e v -> h70_expr_in_W proots aroots ts e = true -> h70_val_in Wp v.
Proof.
  intros ge proots aroots Wp ts le m e v Hr Ht He; revert v He; induction e; intros v He Hok; cbn [h70_expr_in_W] in Hok; try discriminate.
  - apply orb_prop in Hok as [Hp | Ha]; [apply andb_prop in Hp as [H1 H2] | apply andb_prop in Ha as [H1 H2]]; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
    destruct t; cbn in H2; try discriminate; match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end;
    try solve [inv H; rewrite Ptrofs.unsigned_zero in H3; eapply (proj2 Hr); [exact (proj1 (i70_in_spec _ _) H1) | eassumption | exact H3]];
    try solve [match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; exact I end]; exact (proj1 Hr _ _ (proj1 (i70_in_spec _ _) H1) H9).
  - unfold h70_pt_mem in Hok; destruct (ts ! i) as [[]|] eqn:E; [| discriminate]; inv He; [exact (Ht i v E ltac:(eassumption)) | inv H].
  - assert (Hpi : forall ty si va vb v0, sem_add_ptr_int (genv_cenv ge) ty si va vb = Some v0 -> h70_val_in Wp va -> h70_val_in Wp v0) by (intros ty si va vb v0 Hs Ha; destruct va, vb; cbn in Hs; try discriminate; inv Hs; exact Ha).
    assert (Hpl : forall ty va vb v0, sem_add_ptr_long (genv_cenv ge) ty va vb = Some v0 -> h70_val_in Wp va -> h70_val_in Wp v0) by (intros ty va vb v0 Hs Ha; destruct va, vb; cbn in Hs; try discriminate; inv Hs; exact Ha).
    assert (Hba : forall s1 s2 s3 s4 v1 t1 v2 t2 v0, (forall x y z, h70_val_in Wp (match s1 x y z with Some r => r | None => Vundef end)) ->
      (forall x y z, h70_val_in Wp (match s2 x y z with Some r => r | None => Vundef end)) ->
      (forall x y, h70_val_in Wp (match s3 x y with Some r => r | None => Vundef end)) ->
      (forall x y, h70_val_in Wp (match s4 x y with Some r => r | None => Vundef end)) ->
      sem_binarith s1 s2 s3 s4 v1 t1 v2 t2 m = Some v0 -> h70_val_in Wp v0)
      by (intros s1 s2 s3 s4 v1 t1 v2 t2 v0 H1 H2 H3 H4 Hs; unfold sem_binarith in Hs; destruct (sem_cast _ _ _ _); [| discriminate]; destruct (sem_cast _ _ _ _); [| discriminate];
          destruct (classify_binarith t1 t2); destruct v3; destruct v4; cbn in Hs; try discriminate;
          [pose proof (H1 s i i0) as Q | pose proof (H2 s i i0) as Q | pose proof (H3 f f0) as Q | pose proof (H4 f f0) as Q]; rewrite Hs in Q; exact Q).
    assert (Hnc : forall x y, h70_is_int_ty y = true -> (forall s t0, classify_add x y <> add_case_ip s t0) /\ (forall t0, classify_add x y <> add_case_lp t0) /\ (forall t0, classify_sub x y <> sub_case_pp t0))
      by (intros x y Hb0; destruct y; cbn in Hb0; try discriminate; repeat split; intros; destruct x; unfold classify_add, classify_sub, typeconv, remove_attributes; repeat (match goal with z : intsize |- _ => destruct z end); cbn; discriminate).
    assert (Hnc2 : forall x y, h70_is_int_ty x = true -> (forall s t0, classify_add x y <> add_case_pi t0 s) /\ (forall t0, classify_add x y <> add_case_pl t0))
      by (intros x y Ha0; destruct x; cbn in Ha0; try discriminate; repeat split; intros; destruct y; unfold classify_add, typeconv, remove_attributes; repeat (match goal with z : intsize |- _ => destruct z end); cbn; discriminate).
    destruct b; try discriminate; inv He; try inv H;
      [ apply orb_prop in Hok as [H1 | H2];
        [ apply andb_prop in H1 as [A B]; cbn [sem_binary_operation] in *; unfold sem_add in *;
          destruct (classify_add (typeof e1) (typeof e2)) eqn:Ec;
          [eapply Hpi; [eassumption | exact (IHe1 _ ltac:(eassumption) A)] | eapply Hpl; [eassumption | exact (IHe1 _ ltac:(eassumption) A)]
          | exfalso; exact (proj1 (Hnc _ _ B) _ _ Ec) | exfalso; exact (proj1 (proj2 (Hnc _ _ B)) _ Ec)
          | match goal with Hs : sem_binarith _ _ _ _ _ _ _ _ _ = Some _ |- _ => eapply Hba in Hs; [exact Hs | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I] end]
        | apply andb_prop in H2 as [A B]; cbn [sem_binary_operation] in *; unfold sem_add in *;
          destruct (classify_add (typeof e1) (typeof e2)) eqn:Ec;
          [exfalso; exact (proj1 (Hnc2 _ _ A) _ _ Ec) | exfalso; exact (proj2 (Hnc2 _ _ A) _ Ec)
          | eapply Hpi; [eassumption | exact (IHe2 _ ltac:(eassumption) B)] | eapply Hpl; [eassumption | exact (IHe2 _ ltac:(eassumption) B)]
          | match goal with Hs : sem_binarith _ _ _ _ _ _ _ _ _ = Some _ |- _ => eapply Hba in Hs; [exact Hs | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I] end] ]
      | apply andb_prop in Hok as [H1 H2]; cbn [sem_binary_operation] in *; unfold sem_sub in *;
        destruct (classify_sub (typeof e1) (typeof e2)) eqn:Ec;
        [destruct v1, v2; cbn in *; try discriminate; inv H6; exact (IHe1 _ ltac:(eassumption) H1)
        | exfalso; exact (proj2 (proj2 (Hnc _ _ H2)) _ Ec)
        | destruct v1, v2; cbn in *; try discriminate; inv H6; exact (IHe1 _ ltac:(eassumption) H1)
        | match goal with Hs : sem_binarith _ _ _ _ _ _ _ _ _ = Some _ |- _ => eapply Hba in Hs; [exact Hs | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I | intros; cbn; exact I] end] ].
  - inv He; [| inv H]; lazymatch goal with Hc : sem_cast ?x _ _ _ = Some v |- _ => pose proof (IHe _ ltac:(eassumption) Hok) as Hv0;
      destruct x; unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc;
      repeat match goal with H : match ?y with _ => _ end = Some _ |- _ => destruct y | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; inv Hc; cbn in Hv0 |- *; auto end.
Qed.
Local Lemma i70_lval_root_w_sound : forall ge proots aroots writes Wp ts le m a loc ofs bf,
  h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le ->
  eval_lvalue ge empty_env le m a loc ofs bf -> i70_lval_root_w writes proots aroots ts a = true ->
  Wp loc \/ (exists id_w, In id_w writes /\ ~ In id_w proots /\ Genv.find_symbol ge id_w = Some loc).
Proof.
  intros ge proots aroots writes Wp ts le m a loc ofs bf Hr Ht Hl; revert loc ofs bf Hl; induction a; intros loc ofs bf Hl Hok; cbn [i70_lval_root_w] in Hok; try discriminate.
  - apply andb_prop in Hok as [H1 Hnp]; apply andb_prop in H1 as [Hw0 _]; apply negb_true_iff in Hnp;
    inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate | right; exists i; refine (conj (proj1 (i70_in_spec _ _) Hw0) (conj (fun Hi => ltac:(pose proof (proj2 (i70_in_spec i proots) Hi); congruence)) ltac:(eassumption)))].
  - inv Hl; left; exact (i70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht ltac:(eassumption) Hok).
  - inv Hl; lazymatch goal with He : eval_expr _ _ _ _ a (Vptr loc _), Hty : typeof a = _ |- _ =>
      destruct a; cbn [i70_lval_root_w] in Hok; try discriminate; inv He;
      lazymatch goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; rewrite Hty in *; cbn in *; try discriminate; try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb end); exact (IHa _ _ _ ltac:(eassumption) Hok) end end.
Qed.

Theorem i70_closed_writes_only :
  forall (ge : genv) (proots aroots writes callees : list ident) (fds : list (ident * function)) (Wp Wg : block -> Prop),
    (forall id f, In (id, f) fds -> i70_fn_ok proots aroots writes callees f = true) ->
    (forall id, In id callees -> exists b f, Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = Some (Internal f) /\ In (id, f) fds /\ (id = memory._segmented_to_virtual -> f = memory.f_segmented_to_virtual)) ->
    (forall id b, In id writes -> Genv.find_symbol ge id = Some b -> Wg b) ->
    (forall id b, In id proots -> Genv.find_symbol ge id = Some b -> ~ Wp b) ->
    (forall id_r b_r id_w b_w, In id_r proots -> In id_w writes -> id_r <> id_w -> Genv.find_symbol ge id_r = Some b_r -> Genv.find_symbol ge id_w = Some b_w -> b_r <> b_w) ->
    forall id f m t m' vres, In (id, f) fds -> eval_funcall function_entry2 ge m (Internal f) nil t m' vres ->
      h70_roots_ok ge proots aroots Wp m ->
      t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
      (forall b o k p, Mem.perm m' b o k p -> Mem.perm m b o k p) /\ h70_roots_ok ge proots aroots Wp m'.
Proof.
  intros ge proots aroots writes callees fds Wp Wg Hfds Hcal Hw_in Hpn Hprw.
  set (P_st := fun e le m s t le' m' (out : outcome) => e = empty_env -> forall tb ts ts', i70_check proots aroots writes callees tb ts s = Some ts' ->
    h70_roots_ok ge proots aroots Wp m -> h70_tenv_ok Wp ts le ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
    (forall b o k p, Mem.perm m' b o k p -> Mem.perm m b o k p) /\ h70_roots_ok ge proots aroots Wp m' /\
    (out = Out_normal -> h70_tenv_ok Wp ts' le') /\ (out = Out_break -> h70_tenv_ok Wp tb le') /\
    (out = Out_normal \/ out = Out_break \/ match out with Out_return _ => True | _ => False end)).
  set (P_fc := fun m fd (_ : list val) t m' (_ : val) => (exists id f, fd = Internal f /\ In (id, f) fds) -> h70_roots_ok ge proots aroots Wp m ->
    t = E0 /\ Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\
    (forall b o k p, Mem.perm m' b o k p -> Mem.perm m b o k p) /\ h70_roots_ok ge proots aroots Wp m').
  assert (Hst_loc : forall ty m loc ofs bf v m', Wp loc \/ Wg loc -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' ->
            Mem.unchanged_on (fun b _ => ~ (Wp b \/ Wg b)) m m' /\ Mem.nextblock m' = Mem.nextblock m /\ (forall b o k p, Mem.perm m' b o k p -> Mem.perm m b o k p)).
  { intros ty m loc ofs bf v m' Hl Ha; inv Ha;
    [cbn in *; unfold Mem.storev in *; lazymatch goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => split; [eapply Mem.store_unchanged_on; [exact Hs | intros b _ Hn; exact (Hn Hl)] | split; [exact (Mem.nextblock_store _ _ _ _ _ _ Hs) | intros b o k p Hp; exact (Mem.perm_store_2 _ _ _ _ _ _ Hs b o k p Hp)]] end
    | lazymatch goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ => split; [eapply Mem.storebytes_unchanged_on; [exact Hs | intros b _ Hn; exact (Hn Hl)] | split; [exact (Mem.nextblock_storebytes _ _ _ _ _ Hs) | intros b o k p Hp; exact (Mem.perm_storebytes_2 _ _ _ _ _ Hs b o k p Hp)]] end
    | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; lazymatch goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => split; [eapply Mem.store_unchanged_on; [exact Hs | intros b _ Hn; exact (Hn Hl)] | split; [exact (Mem.nextblock_store _ _ _ _ _ _ Hs) | intros b o k p Hp; exact (Mem.perm_store_2 _ _ _ _ _ _ Hs b o k p Hp)]] end]. }
  assert (Hptr_keep : forall ty m loc ofs bf v m' b_r, b_r <> loc -> assign_loc (genv_cenv ge) ty m loc ofs bf v m' -> forall v0, Mem.load Mptr m' b_r 0 = Some v0 -> Mem.load Mptr m b_r 0 = Some v0).
  { intros ty m loc ofs bf v m' b_r Hne Ha v0 Hl; inv Ha;
    [cbn in *; unfold Mem.storev in *; match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => erewrite Mem.load_store_other in Hl; [exact Hl | exact Hs | left; exact Hne] end
    | match goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ => erewrite Mem.load_storebytes_other in Hl; [exact Hl | exact Hs | left; exact Hne] end
    | match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end; cbn in *; unfold Mem.storev in *; match goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => erewrite Mem.load_store_other in Hl; [exact Hl | exact Hs | left; exact Hne] end]. }
  assert (Hnb : forall {A : Prop}, Out_normal = Out_break -> A) by (intros; discriminate).
  assert (Hbn : forall {A : Prop}, Out_break = Out_normal -> A) by (intros; discriminate).
  assert (Hrn : forall {A : Prop} ov, Out_return ov = Out_normal -> A) by (intros; discriminate).
  assert (Hrb : forall {A : Prop} ov, Out_return ov = Out_break -> A) by (intros; discriminate).
  assert (Hmut : forall m fd va t m' vr, eval_funcall function_entry2 ge m fd va t m' vr -> P_fc m fd va t m' vr).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros e le m -> tb ts ts' Hck Hr Ht; inv Hck; refine (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (fun _ => Ht) (conj (Hnb _) (or_introl eq_refl)))))))).
    - intros e le m a1 a2 loc ofs bf v2 v m' He1 He2 Hca Ha -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck.
      destruct a1; try solve [cbn [i70_check] in Hck; discriminate | cbn [i70_check] in Hck;
        match type of Hck with context [i70_lval_root_w ?w ?p ?a ?t ?x] => destruct (i70_lval_root_w w p a t x) eqn:Hlr; [inv Hck | discriminate] end;
        pose proof (i70_lval_root_w_sound _ _ _ _ _ _ _ _ _ _ _ _ Hr Ht He1 Hlr) as Hwl0;
        assert (Hwl : Wp loc \/ Wg loc) by (destruct Hwl0 as [H1 | (iw & Hiw & _ & Hsw)]; [left; exact H1 | right; exact (Hw_in iw loc Hiw Hsw)]);
        destruct (Hst_loc _ _ _ _ _ _ _ Hwl Ha) as (Hu & Enb & Hpm);
        refine (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj _ (conj (fun _ => Ht) (conj (Hnb _) (or_introl eq_refl))))))));
        split; [exact (proj1 Hr) |]; intros id_r b_r Hir Hsr v0 Hl;
        assert (Hne : b_r <> loc) by (intro E; subst loc; destruct Hwl0 as [Hwp | (iw & Hiw & Hnp & Hsw)]; [exact (Hpn id_r b_r Hir Hsr Hwp) | exact (Hprw id_r b_r iw b_r Hir Hiw ltac:(intro E2; subst; exact (Hnp Hir)) Hsr Hsw eq_refl)]);
        exact (proj2 Hr id_r b_r Hir Hsr v0 (Hptr_keep _ _ _ _ _ _ _ _ Hne Ha v0 Hl))].
      destruct (h70_in i writes && negb (h70_in i aroots) && (negb (h70_in i proots) || h70_is_ptr_ty t && h70_expr_in_W proots aroots ts a2)) eqn:E; [inv Hck | discriminate].
      apply andb_prop in E as [E1 E2]; apply andb_prop in E1 as [Ew _]; apply i70_in_spec in Ew; inv He1; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |].
      destruct (Hst_loc _ _ _ _ _ _ _ (or_intror (Hw_in i loc Ew ltac:(eassumption))) Ha) as (Hu & Enb & Hpm);
      refine (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj _ (conj (fun _ => Ht) (conj (Hnb _) (or_introl eq_refl)))))))).
      split; [exact (proj1 Hr) |]; intros id_r b_r Hir Hsr v0 Hl; destruct (peq id_r i) as [-> | Hne];
        [assert (loc = b_r) by congruence; subst loc; apply orb_prop in E2 as [Enp | Ok]; [apply negb_true_iff in Enp; pose proof (proj2 (i70_in_spec _ _) Hir); congruence |];
         apply andb_prop in Ok as [Hpt Hrw]; destruct t; cbn in Hpt; try discriminate; inv Ha; cbn in *; try discriminate;
         unfold Mem.storev, Mptr in *; change Archi.ptr64 with false in *; cbn in *; match goal with E0 : By_value Mint32 = By_value _ |- _ => inv E0 end;
         lazymatch goal with Hs : Mem.store _ _ _ _ _ = Some _ |- _ => pose proof (Mem.load_store_same _ _ _ _ _ _ Hs) as Hls end; rewrite Ptrofs.unsigned_zero in Hls; rewrite Hl in Hls; inv Hls;
         pose proof (i70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht He2 Hrw) as Hv2; destruct v2; unfold sem_cast, classify_cast in Hca; change Archi.ptr64 with false in Hca;
         repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; inv Hca; cbn in Hv2 |- *; auto
        | exact (proj2 Hr id_r b_r Hir Hsr v0 (Hptr_keep _ _ _ _ _ _ _ _ (Hprw id_r b_r i loc Hir Ew Hne Hsr ltac:(eassumption)) Ha v0 Hl))].
    - intros e le m id a v He -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck; inv Hck.
      refine (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (fun _ => _) (conj (Hnb _) (or_introl eq_refl)))))))).
      intros k v0 Hk Hv0; destruct (h70_expr_in_W proots aroots ts a) eqn:Ea;
        [destruct (peq k id) as [-> | Hne]; [rewrite PTree.gss in Hv0; inv Hv0; exact (i70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht He Ea) | rewrite PTree.gso in Hv0 by exact Hne; rewrite PTree.gso in Hk by exact Hne; exact (Ht k v0 Hk Hv0)]
        | destruct (peq k id) as [-> | Hne]; [rewrite PTree.grs in Hk; discriminate | rewrite PTree.gro in Hk by exact Hne; rewrite PTree.gso in Hv0 by exact Hne; exact (Ht k v0 Hk Hv0)]].
    - intros e le m oid a al ta tr cc vf va f t m' vres _ He Hal Hff Htf Hfc IH -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck.
      destruct oid as [ret|]; [destruct a; try discriminate; destruct t0; try discriminate; destruct al as [| arg [|]]; try discriminate;
        destruct (Pos.eqb i memory._segmented_to_virtual && h70_in memory._segmented_to_virtual callees) eqn:Esv; [| discriminate]; inv Hck;
        apply andb_prop in Esv as [Ei Hic]; apply Pos.eqb_eq in Ei; subst i;
        destruct (Hcal _ (proj1 (i70_in_spec _ _) Hic)) as (bf & fi & Hsf & Hfp & _ & Hfi); specialize (Hfi eq_refl); subst fi;
        inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn in Hff; discriminate end);
        rewrite Hsf in *; match goal with E : Some _ = Some _ |- _ => inv E end; unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]; rewrite Hfp in Hff; inv Hff;
        cbn [type_of_fundef memory.f_segmented_to_virtual] in Htf; inv Htf;
        inv Hal; lazymatch goal with Hl0 : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl0 end;
        lazymatch type of Hfc with eval_funcall _ _ _ _ [?vs] _ _ _ =>
        assert (Hsv_id : t = E0 /\ m' = m /\ vres = vs) by (clear - Hfc; unfold memory.f_segmented_to_virtual in Hfc; inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end; cbn in *;
          match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end; match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
          match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end;
          match goal with Hr0 : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr0 end;
          match goal with He0 : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He0; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end] end;
          match goal with Ht0 : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Ht0; [| match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end]; rewrite PTree.gss in * end;
          match goal with Ho : outcome_result_value _ _ _ _ |- _ => inv Ho end; destruct vs; unfold sem_cast, classify_cast in *; change Archi.ptr64 with false in *; cbn in *; repeat (match goal with H : Some _ = Some _ |- _ => inv H | H : None = Some _ |- _ => discriminate H end); repeat split; reflexivity) end;
        destruct Hsv_id as (-> & -> & ->);
        refine (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (fun _ => _) (conj (Hnb _) (or_introl eq_refl))))))));
        intros k v0 Hk Hv0; destruct (h70_expr_in_W proots aroots ts arg) eqn:Ea;
        [destruct (peq k ret) as [-> | Hne]; [rewrite PTree.gss in Hv0; inv Hv0;
           lazymatch goal with Hva : eval_expr _ _ _ _ arg ?va |- _ => pose proof (i70_expr_in_W_sound _ _ _ _ _ _ _ _ _ Hr Ht Hva Ea) as Hv1;
           lazymatch goal with Hc : sem_cast va _ _ _ = Some _ |- _ => destruct va; unfold sem_cast, classify_cast in Hc; change Archi.ptr64 with false in Hc; repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x | H : (if ?c then _ else _) = Some _ |- _ => destruct c end; inv Hc; cbn in Hv1 |- *; auto end end
         | rewrite PTree.gso in Hv0 by exact Hne; rewrite PTree.gso in Hk by exact Hne; exact (Ht k v0 Hk Hv0)]
        | destruct (peq k ret) as [-> | Hne]; [rewrite PTree.grs in Hk; discriminate | rewrite PTree.gro in Hk by exact Hne; rewrite PTree.gso in Hv0 by exact Hne; exact (Ht k v0 Hk Hv0)]]
      | destruct a; try discriminate; destruct t0; try discriminate; destruct (h70_in i callees) eqn:Ec; [| discriminate]; inv Hck;
        destruct (Hcal i (proj1 (i70_in_spec _ _) Ec)) as (bf & fi & Hsf & Hfp & Hin_f & _);
        inv He; match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [unfold empty_env in *; rewrite PTree.gempty in *; discriminate |] end;
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate end;
        try (match goal with Hb : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hb; cbn in Hff; discriminate end);
        rewrite Hsf in *; match goal with E : Some _ = Some _ |- _ => inv E end; unfold Genv.find_funct in Hff; destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]; rewrite Hfp in Hff; inv Hff;
        destruct (IH (ex_intro _ i (ex_intro _ fi (conj eq_refl Hin_f))) Hr) as (-> & Hu & Enb & Hpm & Hr');
        exact (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj Hr' (conj (fun _ => Ht) (conj (Hnb _) (or_introl eq_refl)))))))) ].
    - intros; cbn in *; discriminate.
    - intros e le m s1 s2 t1 l1 m1 t2 l2 m2 out _ IH1 _ IH2 -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck; destruct (i70_check proots aroots writes callees tb ts s1) as [ts1|] eqn:E1; [| discriminate].
      destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Enb1 & Hpm1 & Hr1 & Ht1 & _); destruct (IH2 eq_refl _ _ _ Hck Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Enb2 & Hpm2 & Hr2 & Ht2 & Htb2 & Hob); rewrite E0_left;
      exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj (eq_trans Enb2 Enb1) (conj (fun b o k p hp => Hpm1 b o k p (Hpm2 b o k p hp)) (conj Hr2 (conj Ht2 (conj Htb2 Hob))))))).
    - intros e le m s1 s2 t1 l1 m1 out _ IH Hne -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck; destruct (i70_check proots aroots writes callees tb ts s1) as [ts1|] eqn:E1; [| discriminate].
      destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Enb1 & Hpm1 & Hr1 & _ & Htb1 & Hob);
      exact (conj eq_refl (conj Hu1 (conj Enb1 (conj Hpm1 (conj Hr1 (conj (fun Ho => False_ind _ (Hne Ho)) (conj Htb1 Hob))))))).
    - intros e le m a s1 s2 v1 b t l1 m1 out _ _ _ IH -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck;
      destruct (i70_check proots aroots writes callees tb ts s1) as [t1|] eqn:E1, (i70_check proots aroots writes callees tb ts s2) as [t2|] eqn:E2; try discriminate; inv Hck;
      destruct b; [destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu & Enb & Hpm & Hr' & Ht' & Htb' & Hob); exact (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj Hr' (conj (fun Ho => i70_pt_inter_sound _ _ _ _ (or_introl (Ht' Ho))) (conj Htb' Hob)))))))
                 | destruct (IH eq_refl _ _ _ E2 Hr Ht) as (-> & Hu & Enb & Hpm & Hr' & Ht' & Htb' & Hob); exact (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj Hr' (conj (fun Ho => i70_pt_inter_sound _ _ _ _ (or_intror (Ht' Ho))) (conj Htb' Hob)))))))].
    - intros e le m -> tb ts ts' Hck Hr Ht; inv Hck; exact (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (Hrn _ None) (conj (Hrb _ None) (or_intror (or_intror I))))))))).
    - intros e le m a v _ -> tb ts ts' Hck Hr Ht; inv Hck; exact (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (Hrn _ _) (conj (Hrb _ _) (or_intror (or_intror I))))))))).
    - intros e le m -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck; destruct (h70_pt_sub tb ts) eqn:Eb; [| discriminate]; inv Hck;
      exact (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj eq_refl (conj (fun _ _ _ _ h => h) (conj Hr (conj (Hbn _) (conj (fun _ => i70_pt_sub_sound _ _ _ _ Eb Ht) (or_intror (or_introl eq_refl))))))))).
    - intros; cbn in *; discriminate.
    - intros e le m s1 s2 t l1 m1 o1 out _ IH Hst -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck;
      destruct (i70_check proots aroots writes callees ts ts s1) as [t1|] eqn:E1; [| discriminate]; destruct (i70_check proots aroots writes callees ts t1 s2) as [t2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts t2) eqn:Es; [| discriminate]; inv Hck; destruct (IH eq_refl _ _ _ E1 Hr Ht) as (-> & Hu & Enb & Hpm & Hr' & _ & Htb & Hob);
      destruct Hob as [-> | [-> | Ho]]; [inv Hst | inv Hst; exact (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj Hr' (conj (fun _ => Htb eq_refl) (conj (Hnb _) (or_introl eq_refl)))))))) | destruct o1; cbn in Ho; try contradiction; inv Hst; exact (conj eq_refl (conj Hu (conj Enb (conj Hpm (conj Hr' (conj (Hrn _ _) (conj (Hrb _ _) (or_intror (or_intror I)))))))))].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 o2 out _ IH1 Ho1 _ IH2 Hst -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck;
      destruct (i70_check proots aroots writes callees ts ts s1) as [u1|] eqn:E1; [| discriminate]; destruct (i70_check proots aroots writes callees ts u1 s2) as [u2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts u2) eqn:Es; [| discriminate]; inv Hck; destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Enb1 & Hpm1 & Hr1 & Ht1 & _ & Hob1);
      destruct Hob1 as [-> | [-> | Ho]]; [| inv Ho1 | destruct o1; cbn in Ho; try contradiction; inv Ho1].
      destruct (IH2 eq_refl _ _ _ E2 Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Enb2 & Hpm2 & Hr2 & _ & Htb2 & Hob2); rewrite E0_left;
      destruct Hob2 as [-> | [-> | Ho]]; [inv Hst | inv Hst; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj (eq_trans Enb2 Enb1) (conj (fun b o k p hp => Hpm1 b o k p (Hpm2 b o k p hp)) (conj Hr2 (conj (fun _ => Htb2 eq_refl) (conj (Hnb _) (or_introl eq_refl)))))))) | destruct o2; cbn in Ho; try contradiction; inv Hst; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 Hu2) (conj (eq_trans Enb2 Enb1) (conj (fun b o k p hp => Hpm1 b o k p (Hpm2 b o k p hp)) (conj Hr2 (conj (Hrn _ _) (conj (Hrb _ _) (or_intror (or_intror I)))))))))].
    - intros e le m s1 s2 t1 l1 m1 o1 t2 l2 m2 t3 l3 m3 out _ IH1 Ho1 _ IH2 _ IH3 -> tb ts ts' Hck Hr Ht; cbn [i70_check] in Hck;
      destruct (i70_check proots aroots writes callees ts ts s1) as [u1|] eqn:E1; [| discriminate]; destruct (i70_check proots aroots writes callees ts u1 s2) as [u2|] eqn:E2; [| discriminate];
      destruct (h70_pt_sub ts u2) eqn:Es; [| discriminate]; inv Hck; destruct (IH1 eq_refl _ _ _ E1 Hr Ht) as (-> & Hu1 & Enb1 & Hpm1 & Hr1 & Ht1 & _ & Hob1);
      destruct Hob1 as [-> | [-> | Ho]]; [| inv Ho1 | destruct o1; cbn in Ho; try contradiction; inv Ho1].
      destruct (IH2 eq_refl _ _ _ E2 Hr1 (Ht1 eq_refl)) as (-> & Hu2 & Enb2 & Hpm2 & Hr2 & Ht2 & _);
      destruct (IH3 eq_refl tb ts' ts' ltac:(cbn; rewrite E1, E2, Es; reflexivity) Hr2 (i70_pt_sub_sound _ _ _ _ Es (Ht2 eq_refl))) as (-> & Hu3 & Enb3 & Hpm3 & Hr3 & Ht3 & Htb3 & Hob3);
      rewrite !E0_left; exact (conj eq_refl (conj (Mem.unchanged_on_trans _ _ _ _ Hu1 (Mem.unchanged_on_trans _ _ _ _ Hu2 Hu3)) (conj (eq_trans Enb3 (eq_trans Enb2 Enb1)) (conj (fun b o k p hp => Hpm1 b o k p (Hpm2 b o k p (Hpm3 b o k p hp))) (conj Hr3 (conj Ht3 (conj Htb3 Hob3))))))).
    - intros; cbn in *; discriminate.
    - intros m f va t e l1 l2 m1 m2 out vres m3 Hfe _ IH _ Hfr (id & fi & Efi & Hin) Hr; inv Efi;
      pose proof (Hfds id fi Hin) as Hfo; unfold i70_fn_ok in Hfo; destruct (fn_vars fi) as [|? ?] eqn:Evars; [| discriminate];
      destruct (i70_check proots aroots writes callees (PTree.empty unit) (PTree.empty unit) (fn_body fi)) as [ts'|] eqn:Eok; [| discriminate];
      inv Hfe; rewrite Evars in *; match goal with Hal : alloc_variables _ _ _ _ _ _ |- _ => inv Hal end;
      unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr;
      destruct (IH eq_refl _ _ _ Eok Hr ltac:(intros ? ? Eg; rewrite PTree.gempty in Eg; discriminate)) as (-> & Hu & Enb & Hpm & Hr' & _); exact (conj eq_refl (conj Hu (conj Enb (conj Hpm Hr')))).
    - intros m ef ta tr cc va t vr m' _ H _; destruct H as (? & ? & ? & _); discriminate. }
  intros id f m t m' vres Hin Hfc Hr; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ id (ex_intro _ f (conj eq_refl Hin))) Hr).
Qed.

(* 4. Prefix-Then-`CMD_NEXT` Lift & Static Audits *)
Local Lemma i70_split_cmd_next_spec : forall s p ta tb tc,
  i70_split_cmd_next s = Some (p, (ta, tb, tc)) -> s = Ssequence p (i70_cmd_next_stmt ta tb tc) /\ ta <> tb /\ ta <> tc.
Proof.
  intros s p ta tb tc H; destruct s as [| | | | | s1 s2 | | | | | | | |]; try discriminate;
  cbn [i70_split_cmd_next] in H; destruct (i70_is_cmd_next s2) as [[[t1 t2] t3]|] eqn:E;
  [inv H; destruct (i70_is_cmd_next_spec _ _ _ _ E) as (-> & A & B); exact (conj eq_refl (conj A B)) | discriminate].
Qed.

Local Lemma i70_exec_cmd_next_handler :
  forall lp sb m_init m t m' vres f p ta tb tc W b_cmd o_cmd op,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init -> LS70ScriptBlocksMatch (globalenv lp) sb ->
    fn_vars f = nil -> fn_params f = nil -> i70_split_cmd_next (fn_body f) = Some (p, (ta, tb, tc)) ->
    LS70RomStateInv (globalenv lp) sb m_init m (Vptr b_cmd o_cmd) ->
    Mem.load Mptr m (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd) ->
    Mem.load Mint8unsigned m b_cmd (Ptrofs.unsigned o_cmd) = Some (Vint op) ->
    (forall b, In b (lsb_stack sb :: ls70_priv9_blocks sb) -> ~ W b) ->
    (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> ~ W b_scr) ->
    (forall m1 t1 vr1, eval_funcall function_entry2 (globalenv lp) m (Internal (mkfunction tvoid cc_default nil nil (fn_temps f) p)) nil t1 m1 vr1 ->
       t1 = E0 /\ Mem.unchanged_on (fun b _ => ~ W b) m m1 /\ Mem.nextblock m1 = Mem.nextblock m /\
       (forall b o k p0, Mem.perm m1 b o k p0 -> Mem.perm m b o k p0) /\ (forall b0, In b0 (ls70_priv9_blocks sb) -> spec_mem_no_blk b0 m1)) ->
    (forall le m0 t0 le1 m1 out, exec_stmt function_entry2 (globalenv lp) empty_env le m0 p t0 le1 m1 out -> out = Out_normal) ->
    eval_funcall function_entry2 (globalenv lp) m (Internal f) nil t m' vres ->
    i70_handler_post (globalenv lp) sb W m_init m m' t.
Proof.
  intros lp sb m_init m t m' vres f p ta tb tc W b_cmd o_cmd op H70 Hinit Hsb Hvs Hps Hsp Hinv Hcc Hop Hnp Hnr Hpre Hnorm Hfc.
  destruct (ls70_cenv_LevelCommand lp H70) as (co & Eco & Hft & Hfs).
  destruct (i70_split_cmd_next_spec _ _ _ _ _ Hsp) as (Ebd & Hab & Hac).
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hfe; subst; clear Hfe end;
  rewrite Hvs, Hps, Ebd in *; match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hbp; inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ => unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
  lazymatch goal with Hseq : exec_stmt _ _ _ _ ?m0 (Ssequence _ _) _ _ _ _ |- _ =>
    rename m0 into m; eapply ls_exec_seq_norm in Hseq; [| intros t0 l1 m1 o1 Hx; exact (Hnorm _ _ _ _ _ _ Hx)]; destruct Hseq as (t1 & t2 & le1 & m1 & Hp & Hnx & ->) end.
  assert (Hfc_p : eval_funcall function_entry2 (globalenv lp) m (Internal (mkfunction tvoid cc_default nil nil (fn_temps f) p)) nil t1 m1 Vundef)
    by (eapply eval_funcall_internal with (e := empty_env) (le1 := create_undef_temps (fn_temps f)) (le2 := le1) (m1 := m) (m2 := m1) (out := Out_normal);
        [econstructor; cbn; try (rewrite Hvs); try (rewrite Hps); try constructor; try (unfold list_disjoint; intros ? ? []); try eassumption; try reflexivity
        | exact Hp | cbn; reflexivity | unfold blocks_of_env, empty_env; cbn; reflexivity]).
  destruct (Hpre _ _ _ Hfc_p) as (-> & Hu1 & Enb1 & Hpm1 & Hnmb1).
  unfold i70_cmd_next_stmt in Hnx;
  eapply ls70c_exec_cmd_next_stmt in Hnx; [| exact Eco | exact Hft | exact Hfs | exact (proj1 Hsb) | exact Hab | exact Hac];
  destruct Hnx as (-> & _ & bc2 & oc2 & sz & Lcc1 & Lsz1 & Hst2); rewrite E0_left.
  pose proof (Mem.unchanged_on_implies (fun b _ => ~ W b) (fun b _ => In b (lsb_stack sb :: ls70_priv9_blocks sb)) m m1 Hu1 (fun bx _ Hin _ => Hnp bx Hin)) as Hu_ls.
  assert (Hu_rom : forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol (globalenv lp) id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m m1)
    by (intros id gv b_scr Hi Hs; exact (Mem.unchanged_on_implies (fun b _ => ~ W b) (fun b _ => b = b_scr) m m1 Hu1 (fun bx _ E _ => eq_ind_r (fun z => ~ W z) (Hnr id gv b_scr Hi Hs) E))).
  assert (Hinv1 : LS70RomStateInv (globalenv lp) sb m_init m1 (Vptr b_cmd o_cmd))
    by (eapply ls70_rom_state_inv_of_unch; [exact Hinv | exact Hu_ls | exact Hu_rom | intros b0 Hb0; split; [unfold Mem.valid_block; rewrite Enb1; exact (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hinv))))))) b0 Hb0)) | exact (Hnmb1 b0 Hb0)] | intros b o Hno k p0 Hp0; exact (Hno k p0 (Hpm1 b (Ptrofs.unsigned o) k p0 Hp0))]).
  assert (Hcc1 : Mem.load Mptr m1 (lsb_curcmd sb) 0 = Some (Vptr b_cmd o_cmd)) by (eapply Mem.load_unchanged_on; [exact Hu_ls | intros; right; left; reflexivity | exact Hcc]).
  rewrite Hcc1 in Lcc1; inv Lcc1.
  assert (Hop1 : Mem.load Mint8unsigned m1 bc2 (Ptrofs.unsigned oc2) = Some (Vint op))
    by (destruct (proj1 Hinv) as [(id & gv & b0 & o0 & _ & _ & Hi & Hs & _ & Ev & _) | (b0 & o0 & Ev & _ & Hnp0)];
        [injection Ev as <- <-; eapply Mem.load_unchanged_on; [exact Hu1 | intros i _; exact (Hnr id gv bc2 Hi Hs) | exact Hop]
        | injection Ev as <- <-; exfalso; eapply Hnp0; exact (proj1 (Mem.load_valid_access _ _ _ _ _ Hop) (Ptrofs.unsigned oc2) ltac:(cbn [size_chunk]; lia))]).
  destruct (ls70e_cmd_next_preserves_rom_inv lp sb m_init m1 m' bc2 oc2 op sz H70 Hinit Hsb Hinv1 Hcc1 Hop1 Lsz1 Hst2) as (Hinv2 & Hu2 & Enb2).
  split; [reflexivity | split; [eapply Mem.unchanged_on_trans; [exact (Mem.unchanged_on_implies (fun b _ => ~ W b) _ m m1 Hu1 (fun bx _ Hn _ => fun Hw => Hn (or_introl Hw))) | exact (Mem.unchanged_on_implies (fun b _ => ~ In b (lsb_stack sb :: ls70_priv9_blocks sb)) _ m1 m' Hu2 (fun bx _ Hn _ => fun Hin => Hn (or_intror Hin)))] | split; [congruence | eexists; split; [exact (Mem.load_store_same _ _ _ _ _ _ Hst2) | exact Hinv2]]]].
Qed.

(* 5. Static Audits for 8 Closed Handlers + All 35 Setup/Area/Obj Handlers *)
Definition i70_h_list : list (Z * ident * function * list ident) :=
  [(0x14, level_script._level_cmd_push_pool_state, level_script.f_level_cmd_push_pool_state, []);
   (0x15, level_script._level_cmd_pop_pool_state, level_script.f_level_cmd_pop_pool_state, []);
   (0x16, level_script._level_cmd_load_to_fixed_address, level_script.f_level_cmd_load_to_fixed_address, []);
   (0x17, level_script._level_cmd_load_raw, level_script.f_level_cmd_load_raw, []);
   (0x18, level_script._level_cmd_load_mio0, level_script.f_level_cmd_load_mio0, []);
   (0x19, level_script._level_cmd_load_mario_head, level_script.f_level_cmd_load_mario_head, []);
   (0x1A, level_script._level_cmd_load_mio0_texture, level_script.f_level_cmd_load_mio0_texture, []);
   (0x1D, level_script._level_cmd_alloc_level_pool, level_script.f_level_cmd_alloc_level_pool, [level_script._sLevelPool]);
   (0x1E, level_script._level_cmd_free_level_pool, level_script.f_level_cmd_free_level_pool, [level_script._sLevelPool]);
   (0x1F, level_script._level_cmd_begin_area, level_script.f_level_cmd_begin_area, [level_script._sCurrAreaIndex]);
   (0x21, level_script._level_cmd_load_model_from_dl, level_script.f_level_cmd_load_model_from_dl, []);
   (0x22, level_script._level_cmd_load_model_from_geo, level_script.f_level_cmd_load_model_from_geo, []);
   (0x23, level_script._level_cmd_23, level_script.f_level_cmd_23, []);
   (0x24, level_script._level_cmd_place_object, level_script.f_level_cmd_place_object, []);
   (0x25, level_script._level_cmd_init_mario, level_script.f_level_cmd_init_mario, []);
   (0x26, level_script._level_cmd_create_warp_node, level_script.f_level_cmd_create_warp_node, []);
   (0x27, level_script._level_cmd_create_painting_warp_node, level_script.f_level_cmd_create_painting_warp_node, []);
   (0x28, level_script._level_cmd_create_instant_warp, level_script.f_level_cmd_create_instant_warp, []);
   (0x29, level_script._level_cmd_load_area, level_script.f_level_cmd_load_area, []);
   (0x2A, level_script._level_cmd_unload_area, level_script.f_level_cmd_unload_area, []);
   (0x2B, level_script._level_cmd_set_mario_start_pos, level_script.f_level_cmd_set_mario_start_pos, []);
   (0x2C, level_script._level_cmd_2C, level_script.f_level_cmd_2C, []);
   (0x2E, level_script._level_cmd_set_terrain_data, level_script.f_level_cmd_set_terrain_data, []);
   (0x2F, level_script._level_cmd_set_rooms, level_script.f_level_cmd_set_rooms, []);
   (0x30, level_script._level_cmd_show_dialog, level_script.f_level_cmd_show_dialog, []);
   (0x31, level_script._level_cmd_set_terrain_type, level_script.f_level_cmd_set_terrain_type, []);
   (0x33, level_script._level_cmd_set_transition, level_script.f_level_cmd_set_transition, []);
   (0x34, level_script._level_cmd_set_blackout, level_script.f_level_cmd_set_blackout, []);
   (0x35, level_script._level_cmd_set_gamma, level_script.f_level_cmd_set_gamma, []);
   (0x36, level_script._level_cmd_set_music, level_script.f_level_cmd_set_music, []);
   (0x37, level_script._level_cmd_set_menu_music, level_script.f_level_cmd_set_menu_music, []);
   (0x38, level_script._level_cmd_38, level_script.f_level_cmd_38, []);
   (0x39, level_script._level_cmd_set_macro_objects, level_script.f_level_cmd_set_macro_objects, []);
   (0x3A, level_script._level_cmd_3A, level_script.f_level_cmd_3A, []);
   (0x3B, level_script._level_cmd_create_whirlpool, level_script.f_level_cmd_create_whirlpool, [])].

Theorem i70_static_audits :
  (* All 35/35 handlers have `fn_vars = []` (only 0x23 has local var) and direct global writes never touch `sStack` or `priv9` outside `[sCurrentCmd] ++ allowed`. *)
  forallb (fun '(op, _, f, allowed) =>
    (match fn_vars f with [] => true | _ => Z.eqb op 0x23 end) &&
    forallb (fun id => h70_in id (level_script._sCurrentCmd :: allowed) || negb (h70_in id (level_script._sStack :: ls70_priv9_ids))) (i70_gwrites (fn_body f))) i70_h_list = true /\
  (* 24/35 handlers match top-level `i70_split_cmd_next` (the other 11 nest `CMD_NEXT` inside a deeper `Ssequence` or `Sifthenelse`). *)
  forallb (fun '(op, _, f, _) =>
    match i70_split_cmd_next (fn_body f) with Some _ => true | None => h70_in (Pos.of_nat (Z.to_nat op)) (map (fun z => Pos.of_nat (Z.to_nat z)) [0x19; 0x1E; 0x1F; 0x21; 0x22; 0x23; 0x24; 0x25; 0x29; 0x2B; 0x3B]) end) i70_h_list = true /\
  (* 7 CLOSED handler prefix checks (0x31/0x36 via `70H.h70_fn_ok` verbatim; 0x2E/0x2F/0x39/0x33/0x15 via `i70_fn_ok`) *)
  h70_fn_ok [area._gAreas] [] [] [] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_terrain_type))) = true /\
  h70_fn_ok [area._gAreas] [] [] [] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_music))) = true /\
  i70_fn_ok [area._gAreas] [] [] [memory._segmented_to_virtual] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_terrain_data))) = true /\
  i70_fn_ok [area._gAreas] [] [] [memory._segmented_to_virtual] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_rooms))) = true /\
  i70_fn_ok [area._gAreas] [] [] [memory._segmented_to_virtual] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_macro_objects))) = true /\
  i70_fn_ok [] [] [area._gWarpTransition; area._gWarpTransRed; area._gWarpTransGreen; area._gWarpTransBlue; area._gWarpTransFBSetColor] [area._play_transition; area._set_warp_transition_rgb] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_set_transition))) = true /\
  i70_fn_ok [] [] [area._gWarpTransition; area._gWarpTransRed; area._gWarpTransGreen; area._gWarpTransBlue; area._gWarpTransFBSetColor] [area._play_transition; area._set_warp_transition_rgb] area.f_play_transition = true /\
  i70_fn_ok [] [] [area._gWarpTransition; area._gWarpTransRed; area._gWarpTransGreen; area._gWarpTransBlue; area._gWarpTransFBSetColor] [area._play_transition; area._set_warp_transition_rgb] area.f_set_warp_transition_rgb = true /\
  i70_fn_ok [] [] [memory._gMainPoolState; memory._sPoolFreeSpace; memory._sPoolListHeadL; memory._sPoolListHeadR] [memory._main_pool_pop_state] (mkfunction tvoid cc_default nil nil nil (i70_prefix_of (fn_body level_script.f_level_cmd_pop_pool_state))) = true /\
  i70_fn_ok [] [] [memory._gMainPoolState; memory._sPoolFreeSpace; memory._sPoolListHeadL; memory._sPoolListHeadR] [memory._main_pool_pop_state] memory.f_main_pool_pop_state = true.
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.
