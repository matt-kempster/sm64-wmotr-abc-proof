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
    forall lz, sim le lz -> exists lz', sim le' lz' /\ exec_stmt function_entry2 ge (PTree.remove x e) lz m (ss s) t lz' m' out.
  Proof.
    intros e le m s t le' m' out H. induction H; intros Hx N lz Hs; try discriminate N; cbn [ns ss] in *;
      repeat match goal with X : _ && _ = true |- _ => apply andb_prop in X as (? & ?) end.
    - exists lz. split; [ exact Hs | constructor ].
    - exists lz. split; [ exact Hs | ]. econstructor; [ eapply tmp_ex; eassumption | eapply tmp_ex; eassumption | rewrite !se_ty; eassumption | rewrite se_ty; eassumption ].
    - apply negb_true_iff, Pos.eqb_neq in H0. eexists. split; [ exact (sim_set _ _ _ _ Hs H0) | ]. constructor. eapply tmp_ex; eassumption.
    - exists (set_opttemp optid vres lz). split.
      + destruct optid as [ id | ]; [ | exact Hs ]. apply sim_set; [ exact Hs | ]. apply Pos.eqb_neq, negb_true_iff. assumption.
      + econstructor; [ rewrite se_ty; eassumption | eapply tmp_ex; eassumption | eapply tmp_el; eassumption | eassumption | eassumption | eassumption ].
    - destruct (IHexec_stmt1 Hx ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 Hx ltac:(assumption) _ S1) as (l2 & S2 & E2).
      exists l2. split; [ exact S2 | eapply exec_Sseq_1; eassumption ].
    - destruct (IHexec_stmt Hx ltac:(assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | apply exec_Sseq_2; assumption ].
    - destruct (IHexec_stmt Hx ltac:(destruct b0; assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | ].
      econstructor; [ eapply tmp_ex; eassumption | rewrite se_ty; eassumption | destruct b0; exact E1 ].
    - exists lz. split; [ exact Hs | constructor ].
    - exists lz. split; [ exact Hs | ]. rewrite <- (se_ty a). constructor. eapply tmp_ex; eassumption.
    - exists lz. split; [ exact Hs | constructor ].
    - exists lz. split; [ exact Hs | constructor ].
    - destruct (IHexec_stmt Hx ltac:(assumption) _ Hs) as (l1 & S1 & E1). exists l1. split; [ exact S1 | eapply exec_Sloop_stop1; eassumption ].
    - destruct (IHexec_stmt1 Hx ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 Hx ltac:(assumption) _ S1) as (l2 & S2 & E2).
      exists l2. split; [ exact S2 | eapply exec_Sloop_stop2; eassumption ].
    - assert (N3 : ns s1 && ns s2 = true) by (apply andb_true_intro; split; assumption).
      destruct (IHexec_stmt1 Hx ltac:(assumption) _ Hs) as (l1 & S1 & E1). destruct (IHexec_stmt2 Hx ltac:(assumption) _ S1) as (l2 & S2 & E2). destruct (IHexec_stmt3 Hx N3 _ S2) as (l3 & S3 & E3).
      exists l3. split; [ exact S3 | eapply exec_Sloop_loop; eassumption ].
  Qed.
  Lemma bind_sim : forall ps vs te te2 le, sim te te2 -> ~ In p (map fst ps) -> bind_parameter_temps ps vs te = Some le ->
    exists le2, bind_parameter_temps ps vs te2 = Some le2 /\ sim le le2.
  Proof.
    induction ps as [ | (y, ty) ps IH ]; intros [ | v vs ] te te2 le S N B; cbn in *; try discriminate B; [ injection B as <-; eauto | ].
    assert (Ny : y <> p) by (intros X; apply N; left; exact X). exact (IH _ _ _ _ (sim_set _ _ y v S Ny) (fun X => N (or_intror X)) B).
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
Lemma no_vc : forall (A : Prop) j d n, In (j, d, n) S_W -> vcb [] j d n = true -> A.
Proof. intros A j d n [ X | [] ] V; injection X as <- <- <-; discriminate V. Qed.
Lemma S_ok : cb_chk C_WG C_PG C_FO C_UO [] [] S_W [] S_T = true.
Proof. vm_compute. reflexivity. Qed.
Definition I_p : ident := 1%positive.
Definition I_b : statement := ss skybox._dlist I_p (fn_body skybox.f_init_skybox_display_list).
Definition I_r : crow := {| c_f := {| fn_return := fn_return skybox.f_init_skybox_display_list; fn_callconv := cc_default; fn_params := (I_p, tptr tvoid) :: fn_params skybox.f_init_skybox_display_list;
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
Lemma nin : forall x l, mem_id x l = false -> ~ In x l.
Proof. intros x l H I. rewrite (in_mem _ _ I) in H. discriminate H. Qed.

Section CALL.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hcs : forall ce id co, In ce C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Huo : forall S f z co d bf, In (S, f, z) C_UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full.
  Hypothesis Hres : forall id f, In (id, f) ((skybox._init_skybox_display_list, skybox.f_init_skybox_display_list) :: map (fun p => (fst p, c_f (snd p))) (S_T ++ SKT)) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.

  Lemma fo_ok : forall S f z co d bf, In (S, f, z) C_FO -> (genv_cenv ge) ! S = Some co -> field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full.
  Proof.
    intros S f d0 co d bf I C D. pose proof C_FO_ok as K. rewrite forallb_forall in K. specialize (K _ I). apply existsb_exists in K as (ce & Ic & K). cbn [fst snd] in K.
    pose proof (WpKit.fo1_lift _ _ _ _ _ _ K (fun id co => Hcs ce id co Ic) C) as X. rewrite X in D. injection D as <- <-. split; reflexivity.
  Qed.
  Lemma tres : forall T, incl T (S_T ++ SKT) -> forall id r, In (id, r) T -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (c_f r)).
  Proof. intros T N id r I. apply Hres. right. exact (in_map (fun p => (fst p, c_f (snd p))) _ _ (N _ I)). Qed.

  Lemma init_ok : forall m0 SR J m vs t m' v, (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) ->
    (forall m m', Mem.unchanged_on (R lp C_WG C_PG m0) m m' -> J m -> J m') -> Inv lp C_WP C_PG [] m0 J m ->
    eval_funcall function_entry2 ge m (Internal skybox.f_init_skybox_display_list) vs t m' v -> Rel lp C_WP C_WG C_PG [] m0 SR J m m'.
  Proof.
    intros m0 SR J m vs t m' v Hg Hj I E. inv E. match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
    match goal with X : alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars skybox.f_init_skybox_display_list] in X; inv X end.
    match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end.
    match goal with X : Mem.alloc _ _ _ = (?mm, ?b) |- _ => rename X into Al; rename b into bd; rename mm into m1 end.
    match goal with X : bind_parameter_temps _ _ _ = Some ?l |- _ => rename X into Bp; rename l into le1 end.
    match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename X into Ex end.
    match type of Ex with exec_stmt _ _ _ _ _ _ _ _ ?mm _ => rename mm into mz end.
    match goal with X : Mem.free_list _ _ = Some _ |- _ => rename X into Fr end.
    pose proof (i_nb _ _ _ _ _ _ _ I) as Nb.
    assert (Nv : ~ Mem.valid_block m bd) by exact (Mem.fresh_block_alloc _ _ _ _ _ Al).
    assert (Nv1 : Mem.valid_block m1 bd) by exact (Mem.valid_new_block _ _ _ _ _ Al).
    assert (V : forall b, Mem.valid_block m0 b -> Mem.valid_block m b) by (intros b; unfold Mem.valid_block; intros X; exact (Plt_Ple_trans _ _ _ X Nb)).
    assert (V1 : forall b, Mem.valid_block m b -> Mem.valid_block m1 b) by exact (Mem.valid_block_alloc _ _ _ _ _ Al).
    assert (Ng : forall g, Genv.find_symbol ge g <> Some bd) by (intros g S; exact (Nv (V _ (Hg _ _ S)))).
    set (bs := fun (j : nat) (b : block) (o : ptrofs) => b = bd /\ o = Ptrofs.zero).
    assert (Hg1 : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m1 b) by (intros g b S; exact (V1 _ (V _ (Hg _ _ S)))).
    assert (Cu : forall j d b o, In (j, d, 0) S_W -> bs j b o -> Mem.valid_block m1 b /\ ~ HB lp C_WG m1 b /\
      forall j' d' n b' o', In (j', d', n) S_W -> bs j' b' o' -> n = 0 /\ b' = b /\ plus o' d' = plus o d).
    { intros j d b o X (-> & ->). split; [ exact Nv1 | split; [ intros [ (g & _ & S) | N ]; [ exact (Ng _ S) | exact (N Nv1) ] | ] ].
      intros j' d' n b' o' X' (-> & ->). destruct X as [ X | [] ]. destruct X' as [ X' | [] ]. injection X as <- <-. injection X' as <- <- <-. auto. }
    assert (Hwc : forall b i, Wc S_W bs b i -> ~ PB lp C_PG b) by (intros b i (j & d & n & o & _ & (-> & _) & _) (g & _ & S); exact (Ng _ S)).
    assert (I1 : Inv lp C_WP C_PG [] m1 (JL lp C_WG [] S_W m1 bs) m1).
    { constructor; [ apply Ple_refl | | intros g b w [] | split; [ split; [ apply Ple_refl | intros s ch c b o [] ] | ] ].
      - intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I g b G S) as (w & L & Sv). exists w. split; [ exact (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ L) | exact Sv ].
      - split; [ | apply JF_refl ]. intros j d b o w X (-> & ->) L. rewrite (Mem.load_alloc_same _ _ _ _ _ Al _ _ _ L). intros b o X0. discriminate X0. }
    destruct (bind_sim I_p bd _ _ _ (PTree.set I_p (Vptr bd Ptrofs.zero) (create_undef_temps (fn_temps skybox.f_init_skybox_display_list))) _
      ltac:(split; [ apply PTree.gss | intros t0 N; apply PTree.gso; exact N ]) (nin I_p (map fst (fn_params skybox.f_init_skybox_display_list)) eq_refl) Bp) as (leq & Bp2 & S2).
    assert (En : function_entry2 ge (c_f I_r) (Vptr bd Ptrofs.zero :: vs) m1 empty_env leq m1).
    { constructor; [ exact (list_norepet_nil _) | refine (list_norepet_cons _ (nin I_p (var_names (fn_params skybox.f_init_skybox_display_list)) eq_refl) _); assumption | | exact (alloc_variables_nil _ _ _) | exact Bp2 ].
      intros x y [ <- | X ] Y; [ intros <-; exact (nin I_p (var_names (fn_temps skybox.f_init_skybox_display_list)) eq_refl Y) | ].
      match goal with K : list_disjoint _ _ |- _ => exact (K x y X Y) end. }
    pose proof I_ok as C. unfold crow_chk in C. apply andb_prop in C as (C & Ck). apply andb_prop in C as (C & _).
    assert (Av : Forall2 (vcl lp C_WG m1 bs) (c_cl I_r) (Vptr bd Ptrofs.zero :: vs)).
    { constructor; [ intros b o X; injection X as <- <-; exists Ptrofs.zero; split; [ split; reflexivity | reflexivity ] | ].
      clear - Bp. cbn in Bp. destruct vs as [ | v1 [ | v2 [ | v3 [ | ] ] ] ]; try discriminate Bp. repeat constructor. }
    destruct (entry_c lp C_WP C_WG C_PG [] S_W m1 bs Hg1 eq_refl (fun s ch c b o i X => match X with end) Hwc Cu (fun j d n b o X V _ => no_vc _ j d n X V) _ _ _ _ _ _ _ _ _ C I1 Av (fun _ _ => Logic.I) En) as (HE & P & _).
    destruct (tmp_ok ge skybox._dlist I_p bd _ _ _ _ _ _ _ _ _ Ex ltac:(apply PTree.gss) I_ns _ S2) as (le3 & _ & Ex2).
    replace (PTree.remove skybox._dlist (PTree.set skybox._dlist (bd, tptr (Tunion skybox.__549 noattr)) empty_env)) with (@empty_env) in Ex2.
    2: { apply PTree.extensionality. intros i. destruct (peq i skybox._dlist) as [ -> | N ]; [ rewrite PTree.grs; apply PTree.gempty | rewrite PTree.gro, PTree.gso by exact N; reflexivity ]. }
    destruct (proj1 (walk_ok lp C_WP C_WG C_PG C_FO C_UO [] [] S_W [] S_T m1 bs Hg1 eq_refl eq_refl fo_ok Huo S_ok (tres S_T (fun _ X => in_or_app _ _ _ (or_introl X)))
      (fun fid cs c b fd m vs t m' v X => match X with end) (fun s ch c b o v X => match X with end) (fun s ch c b o i X => match X with end) Hwc (fun g j b X => match X with end) Cu (fun j d n b o X V _ => no_vc _ j d n X V))
      _ _ _ _ _ _ _ _ Ex2 _ _ _ _ _ HE P Ck I1) as ((I2 & U2) & _).
    (* back to m0's terms *)
    assert (Rb : forall b i, Mem.valid_block m0 b -> R lp C_WG C_PG m0 b i -> Q lp C_WG C_PG m1 (Wc S_W bs) b i).
    { intros b i Vb (A & B). split; [ exact (V1 _ (V _ Vb)) | split; [ split; [ intros [ X | N ]; [ apply A; left; exact X | exact (N (V1 _ (V _ Vb))) ] | exact B ] | ] ].
      intros (j & d & n & o & _ & (-> & _) & _). exact (Nv (V _ Vb)). }
    assert (Vr : forall b i, R lp C_WG C_PG m0 b i -> Mem.valid_block m0 b).
    { intros b i (A & _). destruct (plt b (Mem.nextblock m0)) as [ X | N ]; [ exact X | destruct (A (or_intror N)) ]. }
    assert (Fu : forall X : block -> Z -> Prop, (forall i, ~ X bd i) -> Mem.unchanged_on X mz m').
    { intros X NX. apply (PollFlank.free_env_unch ge _ mz _ X Fr). intros x b ty Hx i Y. destruct (peq x skybox._dlist) as [ -> | N ].
      - rewrite PTree.gss in Hx. injection Hx as <- _. exact (NX _ Y).
      - rewrite PTree.gso in Hx by exact N. unfold empty_env in Hx. rewrite PTree.gempty in Hx. discriminate Hx. }
    assert (U : Mem.unchanged_on (R lp C_WG C_PG m0) m m').
    { apply (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Al)). apply (Mem.unchanged_on_trans _ _ mz _).
      - eapply Mem.unchanged_on_implies; [ exact U2 | ]. intros b i X _. exact (Rb _ _ (Vr _ _ X) X).
      - apply Fu. intros i X. exact (Nv (V _ (Vr _ _ X))). }
    split; [ constructor | exact (unch_RQ _ _ _ _ _ _ _ U) ].
    - exact (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I2 g b G S) as (w & L & Sv). exists w. split; [ | exact Sv ].
      apply (Mem.load_unchanged_on (fun b i => b <> bd) mz); [ apply Fu; intros i X; exact (X eq_refl) | intros i _ ->; exact (Ng _ S) | exact L ].
    - intros g b w [].
    - exact (Hj _ _ U (i_jx _ _ _ _ _ _ _ I)).
  Qed.

  Definition nbs (_ : nat) (_ : block) (_ : ptrofs) : Prop := True.
  Theorem sky_call : forall m nb no mt t m' v b fd,
    (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) ->
    (forall g b, In g C_PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp C_WP v) ->
    Genv.find_symbol ge level_geo._geo_skybox_main = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [Vint Int.one; Vptr nb no; mt] t m' v ->
    Rel lp C_WP C_WG C_PG [] m (Wc [] nbs) (JL lp C_WG [] [] m nbs) m m'.
  Proof.
    intros m nb no mt t m' v b fd Hg Hp Sy Fd E.
    assert (Ir : In (level_geo._geo_skybox_main, rw [] [] [] level_geo.f_geo_skybox_main PAR KAny) SKT) by (left; reflexivity).
    assert (Is : incl SKT (S_T ++ SKT)) by (intros x X; apply in_or_app; right; exact X).
    destruct (tres SKT Is _ _ Ir) as (b' & S' & F'). rewrite Sy in S'. injection S' as <-. rewrite Fd in F'. injection F' as ->.
    assert (Nw : forall b i, ~ Wc [] nbs b i) by (intros b0 i (j & d & n & o & [] & _)).
    refine (proj1 (proj2 (walk_ok lp C_WP C_WG C_PG C_FO C_UO [] [] [] SKP SKT m nbs Hg eq_refl eq_refl fo_ok Huo SK_ok (tres SKT Is)
      _ (fun s ch c b o v X => match X with end) (fun s ch c b o i X => match X with end) (fun b i X _ => Nw b i X) (fun g j b X => match X with end) (fun j d b o X => match X with end) (fun j d n b o X => match X with end))
      _ _ _ _ _ _ E KAny _ _)).
    - intros fid cs c b1 fd1 m1 vs t1 m2 v1 [ X | [ X | [] ] ] S1 F1 I1 V1 E1; injection X as <- <- <-; (split; [ | exact I ]).
      + destruct (Hres _ _ (or_introl eq_refl)) as (b2 & S2 & F2). rewrite S1 in S2. injection S2 as <-. rewrite F1 in F2. injection F2 as ->.
        refine (init_ok _ _ _ _ _ _ _ _ Hg _ I1 E1). intros x x' U (K & Ju). split; [ | split; [ intros j d b0 o w [] | intros j d n b0 o [] ] ].
        split; [ exact (Ple_trans _ _ _ (proj1 K) (Mem.unchanged_on_nextblock _ _ _ U)) | intros s ch c b0 o [] ].
      + rewrite (Hsqrt _ _ _ _ _ _ _ S1 F1 E1). apply Rel_refl. exact I1.
    - exists level_geo._geo_skybox_main, (rw [] [] [] level_geo.f_geo_skybox_main PAR KAny). split; [ exact Ir | split; [ reflexivity | split; [ | reflexivity ] ] ].
      constructor; [ right; reflexivity | constructor; [ | constructor; [ exact I | constructor ] ] ].
      intros b1 o1 X. injection X as <- <-. exists no. split; [ exact I | unfold plus; symmetry; apply Ptrofs.add_zero ].
    - constructor; [ apply Ple_refl | exact Hp | intros g b1 w [] | split; [ split; [ apply Ple_refl | intros s ch c b0 o [] ] | split; [ intros j d b0 o w [] | intros j d n b0 o [] ] ] ].
  Qed.

  (* what DrawGraph asks of a callback: no clause on the node, whatever its background is *)
  Theorem sky_graph : forall WG m0 SR JZ ND m nb no mt t m' v b fd, incl C_WG WG ->
    (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) ->
    (forall b i, Lk m0 ND b i \/ Hd m0 ND b i \/ Th m0 ND b i -> Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp C_PG b) ->
    (Mem.unchanged_on (R lp WG C_PG m0) m m' -> JZ m -> JZ m') ->
    Genv.find_symbol ge level_geo._geo_skybox_main = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Inv lp C_WP C_PG [] m0 (JX m0 JZ ND) m ->
    eval_funcall function_entry2 ge m fd [Vint Int.one; Vptr nb no; mt] t m' v -> RG lp C_WP WG C_PG m0 SR JZ ND m m'.
  Proof.
    intros WG m0 SR JZ ND m nb no mt t m' v b fd Ig Hg Hl Hz Sy Fd I E.
    assert (Nw : forall b i, ~ Wc [] nbs b i) by (intros b0 i (j & d & n & o & [] & _)).
    refine (rel_graph lp WG m0 SR JZ ND _ _ _ _ Ig Hl (fun U => Hz (Mem.unchanged_on_implies _ _ _ _ U (fun b i P _ => conj P (Nw b i)))) (fun b i X => match Nw b i X with end) (or_introl (fun b i X => match Nw b i X with end)) I (sky_call _ _ _ _ _ _ _ _ _ _ (i_pg _ _ _ _ _ _ _ I) Sy Fd E)).
    intros g b0 S. exact (Plt_Ple_trans _ _ _ (Hg g b0 S) (i_nb _ _ _ _ _ _ _ I)).
  Qed.
End CALL.
