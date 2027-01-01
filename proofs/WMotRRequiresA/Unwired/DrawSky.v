(* ======================================================================= *)
(* DrawSky.v (unwired: the drawing calls are not in the frame yet,           *)
(* docs/drawing-plan.md step 7) -- the callback geo_skybox_main.              *)
(*   init_skybox_display_list keeps its cursor in a local whose address it    *)
(*   passes on.  tmp_ok turns that local into a pointer temp; the walk then   *)
(*   starts after the local's allocation, so a store through the cursor is    *)
(*   off the cursor's own cell.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require skybox level_geo save_file math_util memory geo_misc libultra_guMtxF2L libultra_guOrthoF libultra_guNormalize.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require PollFlank.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawCbWalk DrawCb.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Section TMP.
  Variable ge : genv.
  Variables (x p : ident) (b : block) (tx : type).
  Fixpoint se (a : expr) : expr :=
    match a with
    | Evar y t => if Pos.eqb y x then Ederef (Etempvar p (tptr t)) t else a
    | Ederef a t => Ederef (se a) t | Eaddrof a t => Eaddrof (se a) t | Eunop o a t => Eunop o (se a) t
    | Ebinop o a1 a2 t => Ebinop o (se a1) (se a2) t | Ecast a t => Ecast (se a) t | Efield a f t => Efield (se a) f t
    | _ => a
    end.
  (* p is fresh *)
  Fixpoint nu (a : expr) : bool :=
    match a with
    | Etempvar y _ => negb (Pos.eqb y p)
    | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ => nu a
    | Ebinop _ a1 a2 _ => nu a1 && nu a2
    | _ => true
    end.
  Fixpoint ss (s : statement) : statement :=
    match s with
    | Sassign a1 a2 => Sassign (se a1) (se a2)
    | Sset id a => Sset id (se a)
    | Scall o a al => Scall o (se a) (map se al)
    | Ssequence s1 s2 => Ssequence (ss s1) (ss s2)
    | Sifthenelse a s1 s2 => Sifthenelse (se a) (ss s1) (ss s2)
    | Sloop s1 s2 => Sloop (ss s1) (ss s2)
    | Sreturn (Some a) => Sreturn (Some (se a))
    | _ => s
    end.
  Fixpoint ns (s : statement) : bool :=
    match s with
    | Sskip | Sbreak | Scontinue | Sreturn None => true
    | Sassign a1 a2 => nu a1 && nu a2
    | Sset id a => negb (Pos.eqb id p) && nu a
    | Scall o a al => match o with Some id => negb (Pos.eqb id p) | None => true end && nu a && forallb nu al
    | Ssequence s1 s2 | Sloop s1 s2 => ns s1 && ns s2
    | Sifthenelse a s1 s2 => nu a && ns s1 && ns s2
    | Sreturn (Some a) => nu a
    | _ => false
    end.
  Lemma se_ty : forall a, typeof (se a) = typeof a.
  Proof. destruct a; try reflexivity. cbn. destruct (Pos.eqb i x); reflexivity. Qed.
  Definition sim (le le2 : temp_env) : Prop := le2 ! p = Some (Vptr b Ptrofs.zero) /\ forall t, t <> p -> le2 ! t = le ! t.
  Lemma sim_set : forall le le2 id v, sim le le2 -> id <> p -> sim (PTree.set id v le) (PTree.set id v le2).
  Proof.
    intros le le2 id v (A & B) N. split; [ rewrite PTree.gso by congruence; exact A | ].
    intros t T. destruct (peq t id) as [ -> | N' ]; [ rewrite !PTree.gss; reflexivity | rewrite !PTree.gso by exact N'; exact (B t T) ].
  Qed.

  Section EX.
    Variables (e : env) (le le2 : temp_env) (m : mem).
    Hypothesis He : e ! x = Some (b, tx).
    Hypothesis Hs : sim le le2.
    Notation er := (PTree.remove x e).
    Lemma tmp_ex : (forall a v, eval_expr ge e le m a v -> nu a = true -> eval_expr ge er le2 m (se a) v)
      /\ (forall a l o bf, eval_lvalue ge e le m a l o bf -> nu a = true -> eval_lvalue ge er le2 m (se a) l o bf).
    Proof.
      apply eval_expr_lvalue_ind; intros; cbn [se nu] in *;
        try match goal with X : _ && _ = true |- _ => apply andb_prop in X as (? & ?) end; try (econstructor; rewrite ?se_ty; eauto; fail).
      - apply negb_true_iff, Pos.eqb_neq in H0. constructor. rewrite (proj2 Hs _ H0). exact H.
      - destruct a; try (cbn in *; econstructor; rewrite ?se_ty; eauto; fail).
        cbn [se] in *. destruct (Pos.eqb i x); eapply eval_Elvalue; eauto.
      - destruct (Pos.eqb_spec id x) as [ -> | N ].
        + rewrite He in H. injection H as <- <-. constructor. constructor. exact (proj1 Hs).
        + apply eval_Evar_local. rewrite PTree.gro by exact N. exact H.
      - destruct (Pos.eqb_spec id x) as [ -> | N ]; [ congruence | ]. apply eval_Evar_global; [ rewrite PTree.gro by exact N; exact H | exact H0 ].
    Qed.
    Lemma tmp_el : forall al tys vl, eval_exprlist ge e le m al tys vl -> forallb nu al = true -> eval_exprlist ge er le2 m (map se al) tys vl.
    Proof.
      intros al tys vl H. induction H; cbn [map forallb]; intros N; [ constructor | ]. apply andb_prop in N as (N1 & N2).
      econstructor; [ exact (proj1 tmp_ex _ _ H N1) | rewrite se_ty; exact H0 | auto ].
    Qed.
  End EX.

  Lemma tmp_ok : forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> e ! x = Some (b, tx) -> ns s = true ->
    forall le2, sim le le2 -> exists le2', sim le' le2' /\ exec_stmt function_entry2 ge (PTree.remove x e) le2 m (ss s) t le2' m' out.
  Proof.
    intros e le m s t le' m' out H. induction H; intros He N le2 Hs; try discriminate N; cbn [ns ss] in *;
      repeat match goal with X : _ && _ = true |- _ => apply andb_prop in X as (? & ?) end.
    - exists le2. split; [ exact Hs | constructor ].
    - exists le2. split; [ exact Hs | ]. econstructor; [ eapply tmp_ex; eassumption | eapply tmp_ex; eassumption | rewrite !se_ty; eassumption | rewrite se_ty; eassumption ].
    - apply negb_true_iff, Pos.eqb_neq in H0. eexists. split; [ exact (sim_set _ _ _ _ Hs H0) | ]. constructor. eapply tmp_ex; eassumption.
    - exists (set_opttemp optid vres le2). split.
      + destruct optid as [ id | ]; [ | exact Hs ]. apply sim_set; [ exact Hs | ]. apply Pos.eqb_neq, negb_true_iff. assumption.
      + econstructor; [ rewrite se_ty; eassumption | eapply tmp_ex; eassumption | eapply tmp_el; eassumption | eassumption | eassumption | eassumption ].
    - destruct (IHexec_stmt1 He ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 He ltac:(assumption) _ S1) as (l2 & S2 & E2).
      exists l2. split; [ exact S2 | eapply exec_Sseq_1; eassumption ].
    - destruct (IHexec_stmt He ltac:(assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | apply exec_Sseq_2; assumption ].
    - destruct (IHexec_stmt He ltac:(destruct b0; assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | ].
      econstructor; [ eapply tmp_ex; eassumption | rewrite se_ty; eassumption | destruct b0; exact E1 ].
    - exists le2. split; [ exact Hs | constructor ].
    - exists le2. split; [ exact Hs | ]. econstructor. eapply tmp_ex; eassumption || (rewrite se_ty; eapply tmp_ex; eassumption).
    - exists le2. split; [ exact Hs | constructor ].
    - exists le2. split; [ exact Hs | constructor ].
    - destruct (IHexec_stmt He ltac:(assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | eapply exec_Sloop_stop1; eassumption ].
    - destruct (IHexec_stmt1 He ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 He ltac:(assumption) _ S1) as (l2 & S2 & E2).
      exists l2. split; [ exact S2 | eapply exec_Sloop_stop2; eassumption ].
    - assert (N3 : ns s1 && ns s2 = true) by (apply andb_true_intro; split; assumption).
      destruct (IHexec_stmt1 He ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 He ltac:(assumption) _ S1) as (l2 & S2 & E2). destruct (IHexec_stmt3 He N3 _ S2) as (l3 & S3 & E3).
      exists l3. split; [ exact S3 | eapply exec_Sloop_loop; eassumption ].
  Qed.
End TMP.

Definition MV : ident * crow := (geo_misc._make_vertex, rw [] [] [] geo_misc.f_make_vertex (KGood :: repeat KAny 10) KAny).
Definition S_W : list (nat * Z * Z) := [(0%nat, 0, 0)].
(* below init_skybox_display_list: base 0 is its cursor *)
Definition S_T : list (ident * crow) := [
  adl; MV;
  (skybox._draw_skybox_tile_grid, rw [] [] [] skybox.f_draw_skybox_tile_grid [CP 0 0; KAny; KAny; KAny] KAny);
  (skybox._make_skybox_rect, rw [] [] [] skybox.f_make_skybox_rect [KAny; KAny] KGood);
  (skybox._create_skybox_ortho_matrix, rw [] [] [] skybox.f_create_skybox_ortho_matrix [KAny] KGood);
  (memory._segmented_to_virtual, rw [] [] [] memory.f_segmented_to_virtual [KAny] KAny);
  (libultra_guOrthoF._guOrtho, rw [] [] [] libultra_guOrthoF.f_guOrtho (KGood :: repeat KAny 7) KAny);
  (libultra_guOrthoF._guOrthoF, rw [] [] [] libultra_guOrthoF.f_guOrthoF (KGood :: repeat KAny 7) KAny);
  (libultra_guMtxF2L._guMtxIdentF, rw [] [] [] libultra_guMtxF2L.f_guMtxIdentF [KGood] KAny);
  (libultra_guMtxF2L._guMtxF2L, rw [] [] [] libultra_guMtxF2L.f_guMtxF2L [KGood; KGood] KAny)].
Definition S_bad : list ident := cb_bad C_WG C_PG C_FO C_UO [] [] S_W [] S_T.
Lemma S_ok : cb_chk C_WG C_PG C_FO C_UO [] [] S_W [] S_T = true.
Proof. vm_compute. reflexivity. Qed.
Definition I_p : ident := 1%positive.
Definition I_b : statement := ss skybox._dlist I_p (fn_body skybox.f_init_skybox_display_list).
Definition I_r : crow := {| c_f := {| fn_return := tptr tvoid; fn_callconv := cc_default; fn_params := (I_p, tptr tvoid) :: fn_params skybox.f_init_skybox_display_list;
    fn_vars := []; fn_temps := fn_temps skybox.f_init_skybox_display_list; fn_body := I_b |}; c_cl := [CP 0 0; KAny; KAny; KAny]; c_rs := KAny; c_nd := [] |}.
Lemma I_ok : crow_chk C_WG C_PG C_FO C_UO [] [] S_W [] S_T I_r = true.
Proof. vm_compute. reflexivity. Qed.
Lemma I_ns : ns I_p (fn_body skybox.f_init_skybox_display_list) = true.
Proof. vm_compute. reflexivity. Qed.

(* the callback itself *)
Definition SKT : list (ident * crow) := [
  (level_geo._geo_skybox_main, rw [] [] [] level_geo.f_geo_skybox_main PAR KAny);
  (skybox._create_skybox_facing_camera, rw [] [] [] skybox.f_create_skybox_facing_camera (repeat KAny 9) KAny);
  (skybox._calculate_skybox_scaled_x, rw [] [] [] skybox.f_calculate_skybox_scaled_x [KAny; KAny] KAny);
  (skybox._calculate_skybox_scaled_y, rw [] [] [] skybox.f_calculate_skybox_scaled_y [KAny; KAny] KAny);
  (skybox._get_top_left_tile_idx, rw [] [] [] skybox.f_get_top_left_tile_idx [KAny] KAny);
  (save_file._save_file_get_star_flags, rw [] [] [] save_file.f_save_file_get_star_flags [KAny; KAny] KAny);
  (geo_misc._round_float, rw [] [] [] geo_misc.f_round_float [KAny] KAny);
  (math_util._atan2s, rw [] [] [] math_util.f_atan2s [KAny; KAny] KAny); (math_util._atan2_lookup, rw [] [] [] math_util.f_atan2_lookup [KAny; KAny] KAny)].
Definition SKP : list (ident * (list ccl * ccl)) := [(skybox._init_skybox_display_list, ([KAny; KAny; KAny], KAny)); (libultra_guNormalize._sqrtf, ([KAny], KAny))].
Lemma SK_ok : cb_chk C_WG C_PG C_FO C_UO [] [] [] SKP SKT = true.
Proof. vm_compute. reflexivity. Qed.
