(* ====================================================================== *)
(* SpawnNv.v -- a spawn call leaves no pointer to a dead stack block      *)
(* (GOAL 2 objects, 2026-12-24).                                          *)
(*                                                                        *)
(* The objects step's ghost (ObjInv.INVk) is a memory with the entry's    *)
(* blocks only, closed under a flat injection of them.  A spawn runs     *)
(* with stack blocks (vec3f_set takes the address of its parameter), so   *)
(* closedness of the entry's blocks afterwards is a fact about the bytes  *)
(* stored: CV P m0 m: a readable byte of a block of m0 that differs from  *)
(* m0's is no pointer fragment, or a pointer into a P block.             *)
(*   1. np_body: a body whose stores are floats, small ints, int          *)
(*      constants, or go to its own locals (np_chk) names no new block.  *)
(*   2. The spawn tree (spawn_object, spawn_object_at_origin and all they *)
(*      call, the exhausted-pool branch included), on SpawnBodies'        *)
(*      recognizer: with SafeB-if-pointer arguments every stored pointer  *)
(*      is SafeB.  Bodies and callees are the generated ones.             *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require mario memory math_util object_helpers graph_node
  spawn_object surface_collision audio_external behavior_script.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked AGates CensusV2 RestSurface MWFReal SpawnInit MathGeomBodies
  MathGeomGated OutParamSurface MathBodies LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface ObjHelpersBodies.
From SM64.Proofs.WMotRRequiresA Require BhvStep PollKeep UnloadPc ObjDroplet.
Import ListNotations.
Local Open Scope Z_scope.

Module PW := SM64.Proofs.Generic.PermWalk.
Module SO := SM64.Generated.spawn_object.
Module OH := SM64.Generated.object_helpers.
Module BS := SM64.Generated.behavior_script.
Module OD := ObjDroplet.
Module AX := SM64.Generated.audio_external.
Module SC := SM64.Generated.surface_collision.

(* ---------------------------------------------------------------------- *)
(* 1. The byte relation.                                                   *)
(* ---------------------------------------------------------------------- *)
Definition CV (P : block -> Prop) (m0 m : mem) : Prop :=
  Ple (Mem.nextblock m0) (Mem.nextblock m)
  /\ forall b ofs, Plt b (Mem.nextblock m0) -> Mem.perm m b ofs Cur Readable ->
       ZMap.get ofs ((Mem.mem_contents m) !! b) <> ZMap.get ofs ((Mem.mem_contents m0) !! b) ->
       BhvStep.pmvok P (ZMap.get ofs ((Mem.mem_contents m) !! b)).

Lemma CV_refl : forall P m, CV P m m.
Proof. intros P m. split; [ apply Ple_refl | ]. intros b ofs _ _ H. exfalso. apply H. reflexivity. Qed.

(* with the permission frame it is BhvStep's nvB *)
Lemma CV_nvB : forall P m0 m, CV P m0 m -> PW.PK m0 m -> BhvStep.nvB P m0 m.
Proof.
  intros P m0 m (_ & C) (_ & K & _). split.
  - intros b ofs k p Hb. exact (iff_sym (K b ofs k p Hb)).
  - exact C.
Qed.

Lemma CV_store : forall P m0 ch m b ofs v m', Mem.store ch m b ofs v = Some m' ->
  (~ Plt b (Mem.nextblock m0) \/ BhvStep.cvok P ch v) -> CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 ch m b ofs v m' S Hv (L & C). split.
  { rewrite (Mem.nextblock_store _ _ _ _ _ _ S). exact L. }
  intros b0 o0 Hb Hr Hne.
  pose proof (Mem.perm_store_2 _ _ _ _ _ _ S _ _ _ _ Hr) as Hr0.
  pose proof (Mem.store_mem_contents _ _ _ _ _ _ S) as E. rewrite E in Hne |- *.
  rewrite PMap.gsspec in Hne |- *. destruct (peq b0 b) as [ -> | ]; [ | exact (C _ _ Hb Hr0 Hne) ].
  destruct Hv as [N | Hv]; [ contradiction | ].
  destruct (zle ofs o0) as [M | M];
    [ destruct (zlt o0 (ofs + Z.of_nat (List.length (encode_val ch v)))) as [M' | M'] | ].
  - apply (BhvStep.encode_cvok P ch v); [ exact Hv | ]. apply Mem.setN_in. lia.
  - rewrite Mem.setN_outside in Hne |- * by lia. exact (C _ _ Hb Hr0 Hne).
  - rewrite Mem.setN_outside in Hne |- * by lia. exact (C _ _ Hb Hr0 Hne).
Qed.

Local Transparent Mem.alloc Mem.free Mem.unchecked_free.
Lemma CV_alloc : forall P m0 m lo hi m' b, Mem.alloc m lo hi = (m', b) -> CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 m lo hi m' b A (L & C).
  assert (N : forall x, Plt x (Mem.nextblock m0) -> x <> b).
  { intros x Hx ->. apply (Mem.fresh_block_alloc _ _ _ _ _ A). exact (Plt_Ple_trans _ _ _ Hx L). }
  split.
  { rewrite (Mem.nextblock_alloc _ _ _ _ _ A). exact (Ple_trans _ _ _ L (Ple_succ _)). }
  intros b0 o0 Hb Hr. pose proof (Mem.perm_alloc_4 _ _ _ _ _ A _ _ _ _ Hr (N _ Hb)) as Hr0.
  assert (E : (Mem.mem_contents m') !! b0 = (Mem.mem_contents m) !! b0).
  { unfold Mem.alloc in A. injection A as <- <-. cbn [Mem.mem_contents]. apply PMap.gso. exact (N _ Hb). }
  rewrite E. exact (C _ _ Hb Hr0).
Qed.

Lemma CV_free : forall P m0 m b lo hi m', Mem.free m b lo hi = Some m' -> CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 m b lo hi m' F (L & C). split.
  { rewrite (Mem.nextblock_free _ _ _ _ _ F). exact L. }
  intros b0 o0 Hb Hr. pose proof (Mem.perm_free_3 _ _ _ _ _ F _ _ _ _ Hr) as Hr0.
  pose proof (Mem.free_result _ _ _ _ _ F) as E. subst m'. exact (C _ _ Hb Hr0).
Qed.
Local Opaque Mem.alloc Mem.free Mem.unchecked_free.

Lemma CV_free_list : forall P m0 l m m', Mem.free_list m l = Some m' -> CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 l. induction l as [ | [[b lo] hi] l IH ]; intros m m' F C; cbn in F.
  - injection F as <-. exact C.
  - destruct (Mem.free m b lo hi) as [m1 |] eqn:E; [ | discriminate F ].
    exact (IH _ _ F (CV_free _ _ _ _ _ _ _ E C)).
Qed.

Lemma CV_av : forall P m0 ge e0 m vars e m1, alloc_variables ge e0 m vars e m1 -> CV P m0 m -> CV P m0 m1.
Proof.
  intros P m0 ge e0 m vars e m1 H. induction H as [ | e0 m id ty vars0 m1 b1 m2 e2 Ha Hr IH ]; intros C;
    [ exact C | exact (IH (CV_alloc _ _ _ _ _ _ _ Ha C)) ].
Qed.

Definition LV (lv : list ident) (N : block) (e : env) : Prop :=
  (forall x, PW.inl_id x lv = false -> e ! x = None)
  /\ (forall x b ty, e ! x = Some (b, ty) -> ~ Plt b N)
  /\ (forall x, PW.inl_id x lv = true -> e ! x <> None).

Lemma LV_av : forall P m0 ge m vars e m1, alloc_variables ge empty_env m vars e m1 -> CV P m0 m ->
  LV (var_names vars) (Mem.nextblock m0) e.
Proof.
  intros P m0 ge m vars e m1 H (L & _). split; [ | split ].
  - intros x Hx. rewrite (PW.av_unbound ge _ _ _ _ _ H x (PW.inl_id_notin _ _ Hx)). apply PTree.gempty.
  - intros x b ty Hx Hb. destruct (PW.av_fresh ge _ _ _ _ _ H _ _ _ Hx) as [E | N].
    + rewrite PTree.gempty in E. discriminate E.
    + exact (N (Plt_Ple_trans _ _ _ Hb L)).
  - intros x Hx E. destruct (LocalVarsSurface.alloc_variables_in_bound _ _ _ _ _ _ H x (PW.inl_id_In _ _ Hx)) as (b & ty & E').
    rewrite E' in E. discriminate E.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. Bodies without a pointer store.                                      *)
(* ---------------------------------------------------------------------- *)
Definition np_ch (ty : type) : bool :=
  match access_mode ty with
  | By_value Mint32 | By_value Mint64 | By_value Many32 | By_value Many64 => false
  | By_value _ => true
  | _ => false
  end.
Definition is_ar (ty : type) : bool := match ty with Tint _ _ _ | Tfloat _ _ | Tlong _ _ => true | _ => false end.
Fixpoint np_rhs (a : expr) : bool :=
  match a with
  | Econst_int _ _ => true
  | Ebinop (Oadd | Osub) a1 a2 _ => is_ar (typeof a1) && is_ar (typeof a2)
  | Ebinop (Omul | Odiv | Omod) _ _ _ => true
  | Ebinop op _ _ _ => RetSurface.vint_binop op
  | Ecast a1 _ => np_rhs a1
  | _ => false
  end.
Definition np_store (lv : list ident) (l r : expr) : bool :=
  MtxfBody.is_byval (typeof l)
  && (np_ch (typeof l) || np_rhs r
      || match l with Evar x _ => PW.inl_id x lv | _ => false end).

Ltac ba_ := intros until r; intros Hr;
  repeat (match type of Hr with context [ if ?c then _ else _ ] => destruct c end);
  try discriminate Hr; injection Hr as <-; intros bb oo HH; discriminate HH.
Lemma add_ar_np : forall cenv op v1 t1 v2 t2 m v, op = Oadd \/ op = Osub -> is_ar t1 && is_ar t2 = true ->
  sem_binary_operation cenv op v1 t1 v2 t2 m = Some v -> forall b o, v <> Vptr b o.
Proof.
  intros cenv op v1 t1 v2 t2 m v Hop Hc H. apply andb_prop in Hc as [H1 H2].
  assert (E : classify_add t1 t2 = add_default /\ classify_sub t1 t2 = sub_default).
  { destruct t1 as [ | [] [] ? | [] ? | [] ? | | | | | ]; try discriminate H1;
      destruct t2 as [ | [] [] ? | [] ? | [] ? | | | | | ]; try discriminate H2; split; reflexivity. }
  destruct E as (E1 & E2).
  destruct Hop as [-> | ->]; cbn [sem_binary_operation] in H; unfold sem_add, sem_sub in H; rewrite ?E1, ?E2 in H;
    (refine (RetSurface.sem_binarith_not_vptr _ _ _ _ _ _ _ _ _ _ H _ _ _ _); ba_).
Qed.
Lemma mul_np : forall cenv op v1 t1 v2 t2 m v, op = Omul \/ op = Odiv \/ op = Omod ->
  sem_binary_operation cenv op v1 t1 v2 t2 m = Some v -> forall b o, v <> Vptr b o.
Proof.
  intros cenv op v1 t1 v2 t2 m v Hop H.
  destruct Hop as [-> | [-> | ->]]; cbn [sem_binary_operation] in H; unfold sem_mul, sem_div, sem_mod in H;
    (refine (RetSurface.sem_binarith_not_vptr _ _ _ _ _ _ _ _ _ _ H _ _ _ _); ba_).
Qed.

Lemma np_rhs_ok : forall ge e le m a v, eval_expr ge e le m a v -> np_rhs a = true ->
  forall b o, v <> Vptr b o.
Proof.
  intros ge e le m a. induction a; intros v Hv Hc; cbn [np_rhs] in Hc; try discriminate Hc.
  - inv Hv; [ discriminate | match goal with H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H end ].
  - inv Hv; [ | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ].
    intros b1 o1. match goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
      destruct b;
        first [ exact (add_ar_np _ _ _ _ _ _ _ _ (or_introl eq_refl) Hc Hs b1 o1)
              | exact (add_ar_np _ _ _ _ _ _ _ _ (or_intror eq_refl) Hc Hs b1 o1)
              | exact (mul_np _ _ _ _ _ _ _ _ (or_introl eq_refl) Hs b1 o1)
              | exact (mul_np _ _ _ _ _ _ _ _ (or_intror (or_introl eq_refl)) Hs b1 o1)
              | exact (mul_np _ _ _ _ _ _ _ _ (or_intror (or_intror eq_refl)) Hs b1 o1)
              | exact (vint_binop_sound _ _ _ _ _ _ _ _ Hc Hs b1 o1) ] end.
  - inv Hv; [ | match goal with H : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv H end ].
    intros b1 o1 ->. match goal with Hc1 : sem_cast ?v1 _ _ _ = Some _, Hx : eval_expr _ _ _ _ a ?v1 |- _ =>
      exact (IHa _ Hx Hc _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc1)) end.
Qed.

Lemma cvok_np : forall P ch v, (forall b o, v <> Vptr b o) -> BhvStep.cvok P ch v.
Proof.
  intros P ch v H. assert (V : BhvStep.pvok P v) by (destruct v; try exact I; exfalso; exact (H _ _ eq_refl)).
  destruct ch; cbn [BhvStep.cvok]; try exact I; exact V.
Qed.

(* one assignment: the stored value and its block *)
Lemma assign_CV : forall P m0 ge e le m l r t le' m' out,
  exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out ->
  MtxfBody.is_byval (typeof l) = true ->
  (forall loc ofs bf v2 v ch, eval_lvalue ge e le m l loc ofs bf -> eval_expr ge e le m r v2 ->
     sem_cast v2 (typeof r) (typeof l) m = Some v -> access_mode (typeof l) = By_value ch ->
     ~ Plt loc (Mem.nextblock m0) \/ BhvStep.cvok P ch v) ->
  CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 ge e le m l r t le' m' out Hx Hbv Hok C. inv Hx.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
  - match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      unfold Mem.storev in Hst; refine (CV_store _ _ _ _ _ _ _ _ Hst _ C) end.
    eapply Hok; eassumption.
  - unfold MtxfBody.is_byval in Hbv.
    match goal with Hc : access_mode _ = By_copy |- _ => rewrite Hc in Hbv; discriminate Hbv end.
  - match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ =>
      unfold Mem.storev in Hst; refine (CV_store _ _ _ _ _ _ _ _ Hst _ C) end.
    right. apply cvok_np. discriminate.
Qed.

Lemma np_assign : forall P m0 lv ge e le m l r t le' m' out, LV lv (Mem.nextblock m0) e ->
  exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out -> np_store lv l r = true ->
  CV P m0 m -> CV P m0 m'.
Proof.
  intros P m0 lv ge e le m l r t le' m' out (HL1 & HL2 & HL3) Hx Hc C.
  unfold np_store in Hc. apply andb_prop in Hc as [Hb Hc].
  apply (assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx Hb); [ | exact C ].
  intros loc ofs bf v2 v ch Hl Hr Hs Ha.
  apply orb_true_iff in Hc as [Hc | Hc]; [ apply orb_true_iff in Hc as [Hc | Hc] | ].
  - right. unfold np_ch in Hc. rewrite Ha in Hc. destruct ch; try discriminate Hc; exact I.
  - right. apply cvok_np. intros b o ->.
    exact (np_rhs_ok _ _ _ _ _ _ Hr Hc _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hs)).
  - left. destruct l as [ | | | | x xty | | | | | | | | | ]; try discriminate Hc.
    inv Hl; [ match goal with He : e ! x = Some _ |- _ => exact (HL2 _ _ _ He) end | exfalso ].
    match goal with He : e ! x = None |- _ => exact (HL3 _ Hc He) end.
Qed.

Section NP.
  Variable ge : genv.
  (* a function that names no new block, for any allowed set P *)
  Definition NPS (fd : Clight.fundef) : Prop :=
    forall P m0 m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
      CV P m0 m -> CV P m0 m'.
  Definition nps (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> NPS fd.

  Definition np_call (lv ids : list ident) (_ : option ident) (a : expr) (_ : list expr) : bool :=
    match a with
    | Evar fid (Tfunction _ _ _) => negb (PW.inl_id fid lv) && PW.inl_id fid ids
    | _ => false
    end.

  (* the callee of a call by name *)
  Lemma call_inv : forall lv N e fid targs tres tcc optid al le m t le' m' out,
    LV lv N e -> PW.inl_id fid lv = false ->
    exec_stmt function_entry2 ge e le m (Scall optid (Evar fid (Tfunction targs tres tcc)) al) t le' m' out ->
    exists b fd vargs vres, Genv.find_symbol ge fid = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd
      /\ eval_exprlist ge e le m al targs vargs /\ eval_funcall function_entry2 ge m fd vargs t m' vres
      /\ le' = set_opttemp optid vres le.
  Proof.
    intros lv N e fid targs tres tcc optid al le m t le' m' out (HL & _) Hn Hx. inv Hx.
    match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn in Hcf; injection Hcf as <- <- <- end.
    match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end.
    - match goal with He : e ! fid = Some _ |- _ => rewrite (HL fid Hn) in He; discriminate He end.
    - match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
      do 4 eexists. split; [ eassumption | split; [ eassumption | split; [ eassumption | split; [ eassumption | reflexivity ] ] ] ].
  Qed.

  Definition np_chk (ids : list ident) (f : Clight.function) : bool :=
    let lv := var_names (fn_vars f) in
    sw_chk (fun _ _ => true) (np_store lv) (np_call lv ids) (fun _ => true) (fn_body f).

  Theorem np_body : forall ids f, (forall x, PW.inl_id x ids = true -> nps x) ->
    np_chk ids f = true -> NPS (Internal f).
  Proof.
    intros ids f Hids Hc P m0 m vargs t m' vres Hev C. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with
    | Hav : alloc_variables _ _ _ _ ?E ?M1, Hfree : Mem.free_list ?M2 _ = Some _ |- _ =>
        pose proof (LV_av _ _ _ _ _ _ _ Hav C) as HL;
        pose proof (CV_av _ _ _ _ _ _ _ _ Hav C) as C1;
        refine (CV_free_list _ _ _ _ _ Hfree _); clear Hfree Hav
    end.
    match goal with Hb : exec_stmt _ _ ?E _ _ _ _ _ _ _ |- _ =>
      refine (proj1 (sw_walk ge E (CV P m0) (fun _ => True) (fun _ => True) (fun _ _ => true)
                (np_store (var_names (fn_vars f))) (np_call (var_names (fn_vars f)) ids) (fun _ => true)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hc I C1)) end.
    - intros; exact I.
    - intros l r leA mA tA leB mB outA Hs _ Hx C2. exact (np_assign _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hx Hs C2).
    - intros optid a al leA mA tA leB mB outA Hs _ Hx C2. split; [ | exact I ].
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hs.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hs.
      cbn [np_call] in Hs. apply andb_prop in Hs as [Hn Hi]. apply negb_true_iff in Hn.
      destruct (call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hn Hx) as (b & fd & va & vr & S1 & S2 & _ & S3 & _).
      exact (Hids _ Hi b fd S1 S2 _ _ _ _ _ _ _ S3 C2).
    - intros; exact I.
  Qed.

  Lemma nps_nil : forall x, PW.inl_id x [] = true -> nps x.
  Proof. intros x H. discriminate H. Qed.
  Lemma nps_cons : forall x l, nps x -> (forall y, PW.inl_id y l = true -> nps y) ->
    forall y, PW.inl_id y (x :: l) = true -> nps y.
  Proof.
    intros x l Hx Hl y H. unfold PW.inl_id in H. cbn [existsb] in H. apply orb_true_iff in H as [H | H].
    - apply Pos.eqb_eq in H. subst y. exact Hx.
    - exact (Hl _ H).
  Qed.

  (* find_floor(x, y, z, pfloor): *pfloor is the only pointer it stores *)
  Definition ff_set (id : ident) (_ : expr) : bool := negb (Pos.eqb id SC._pfloor).
  Definition ff_store (lv : list ident) (l r : expr) : bool :=
    np_store lv l r
    || match l with Ederef (Etempvar x _) ty => Pos.eqb x SC._pfloor && MtxfBody.is_byval ty | _ => false end.
  Definition ff_call (lv ids : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
    match o with Some id => negb (Pos.eqb id SC._pfloor) | None => true end && np_call lv ids o a al.
  Lemma ff_chk : let lv := var_names (fn_vars SC.f_find_floor) in
    sw_chk ff_set (ff_store lv) (ff_call lv [SC._find_floor_from_list]) (fun _ => true) (fn_body SC.f_find_floor) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma ff_CV : nps SC._find_floor_from_list ->
    forall P m0 m vargs t m' vres b o, eval_funcall function_entry2 ge m (Internal SC.f_find_floor) vargs t m' vres ->
      nth_error vargs 3 = Some (Vptr b o) -> ~ Plt b (Mem.nextblock m0) -> CV P m0 m -> CV P m0 m'.
  Proof.
    intros Hffl P m0 m vargs t m' vres b o Hev Hn Hb0 C. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with
    | Hav : alloc_variables _ _ _ _ ?E ?M1, Hfree : Mem.free_list ?M2 _ = Some _ |- _ =>
        pose proof (LV_av _ _ _ _ _ _ _ Hav C) as HL;
        pose proof (CV_av _ _ _ _ _ _ _ _ Hav C) as C1;
        refine (CV_free_list _ _ _ _ _ Hfree _); clear Hfree Hav
    end.
    match goal with Hbp : bind_parameter_temps _ _ _ = Some ?LE |- _ =>
      assert (HP : LE ! SC._pfloor = Some (Vptr b o)) end.
    { destruct vargs as [| v0 [| v1 [| v2 [| v3 [| v4 vs]]]]]; try discriminate Hn;
        match goal with Hbp : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps fn_params SC.f_find_floor] in Hbp end;
        try (match goal with Hbp : None = Some _ |- _ => discriminate Hbp end).
      cbn in Hn. injection Hn as ->.
      match goal with Hbp : Some _ = Some _ |- _ => injection Hbp as <- end. apply PTree.gss. }
    match goal with Hb : exec_stmt _ _ ?E _ _ _ _ _ _ _ |- _ =>
      refine (proj1 (sw_walk ge E (CV P m0) (fun le => le ! SC._pfloor = Some (Vptr b o)) (fun _ => True) ff_set
                (ff_store (var_names (fn_vars SC.f_find_floor)))
                (ff_call (var_names (fn_vars SC.f_find_floor)) [SC._find_floor_from_list]) (fun _ => true)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl ff_chk HP C1)) end.
    - intros id a leA mA v1 Hs HP1 _ _. unfold ff_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
      rewrite PTree.gso by congruence. exact HP1.
    - intros l r leA mA tA leB mB outA Hs HP1 Hx C2. unfold ff_store in Hs. apply orb_true_iff in Hs as [Hs | Hs].
      + exact (np_assign _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hx Hs C2).
      + destruct l as [ | | | | | | l0 ty | | | | | | | ]; try discriminate Hs.
        destruct l0 as [ | | | | | x xty | | | | | | | | ]; try discriminate Hs.
        apply andb_prop in Hs as [Hs Hbv]. apply Pos.eqb_eq in Hs. subst x.
        apply (assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx Hbv); [ | exact C2 ].
        intros loc ofs bf v2 v ch Hl _ _ _. left. inv Hl.
        match goal with Hy : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Hy end;
          [ | match goal with H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H end ].
        match goal with Hy : leA ! _ = Some _ |- _ => rewrite HP1 in Hy; injection Hy as <- <- end. exact Hb0.
    - intros optid a al leA mA tA leB mB outA Hs HP1 Hx C2. unfold ff_call in Hs. apply andb_prop in Hs as [Ho Hs].
      split.
      + destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hs.
        destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hs.
        cbn [np_call] in Hs. apply andb_prop in Hs as [Hn1 Hi]. apply negb_true_iff in Hn1.
        destruct (call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hn1 Hx) as (b1 & fd & va & vr & S1 & S2 & _ & S3 & _).
        exact (nps_cons _ _ Hffl nps_nil _ Hi b1 fd S1 S2 _ _ _ _ _ _ _ S3 C2).
      + inv Hx. destruct optid as [id |]; cbn [set_opttemp]; [ | exact HP1 ].
        apply negb_true_iff, Pos.eqb_neq in Ho. rewrite PTree.gso by congruence. exact HP1.
    - intros; exact I.
  Qed.
End NP.

(* ---------------------------------------------------------------------- *)
(* 3. The spawn tree keeps every old permission (PermWalk).                 *)
(* ---------------------------------------------------------------------- *)
Section PERM.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Notation nil0 := (PollKeep.psym_nil lp).
  Notation cons0 := (PollKeep.psym_cons lp _ _).
  Let LO_mu := linked12_LO_math lp H12.
  Let LO_so := linked12_LO_spawn_object lp H12.
  Let LO_oh := linked12_LO_object_helpers lp H12.
  Let LO_gn := linked12_LO_graph_node lp H12.
  Let LO_mem := linked12_LO_memory lp H12.
  Let LO_sc := linked12_LO_surf lp H12.
  Tactic Notation "pk" constr(ids) constr(p) := refine (PW.pk_body G ids p _ _); vm_compute; reflexivity.
  Ltac pi LO := refine (PollKeep.ps_int lp _ _ _ LO _ _); [ vm_compute; reflexivity | ].

  Lemma ps_v3fset : PollKeep.ps_id lp math_util._vec3f_set. Proof. pi LO_mu. pk (@nil ident) (nil0). Qed.
  Lemma ps_v3fcopy : PollKeep.ps_id lp math_util._vec3f_copy. Proof. pi LO_mu. pk (@nil ident) (nil0). Qed.
  Lemma ps_v3scopy : PollKeep.ps_id lp math_util._vec3s_copy. Proof. pi LO_mu. pk (@nil ident) (nil0). Qed.
  Lemma ps_mid : PollKeep.ps_id lp SO._mtxf_identity. Proof. pi LO_mu. pk (@nil ident) (nil0). Qed.
  Lemma ps_s2v : PollKeep.ps_id lp OH._segmented_to_virtual. Proof. pi LO_mem. pk (@nil ident) (nil0). Qed.
  Lemma ps_ffl : PollKeep.ps_id lp SC._find_floor_from_list. Proof. pi LO_sc. pk (@nil ident) (nil0). Qed.
  Lemma ps_ff : PollKeep.ps_id lp SC._find_floor. Proof. pi LO_sc. pk [SC._find_floor_from_list] (cons0 ps_ffl nil0). Qed.
  Lemma ps_snap : PollKeep.ps_id lp SO._snap_object_to_floor. Proof. pi LO_so. pk [SC._find_floor] (cons0 ps_ff nil0). Qed.
  Lemma ps_fuo : PollKeep.ps_id lp SO._find_unimportant_object. Proof. pi LO_oh. pk (@nil ident) (nil0). Qed.
  Lemma ps_ocp : PollKeep.ps_id lp OH._obj_copy_pos. Proof. pi LO_oh. pk (@nil ident) (nil0). Qed.
  Lemma ps_oca : PollKeep.ps_id lp OH._obj_copy_angle. Proof. pi LO_oh. pk (@nil ident) (nil0). Qed.
  Lemma ps_ocpa : PollKeep.ps_id lp OH._obj_copy_pos_and_angle.
  Proof. pi LO_oh. pk [OH._obj_copy_pos; OH._obj_copy_angle] (cons0 ps_ocp (cons0 ps_oca nil0)). Qed.
  Lemma ps_goi : PollKeep.ps_id lp OH._geo_obj_init.
  Proof.
    pi LO_gn. pk [math_util._vec3f_set; math_util._vec3f_copy; math_util._vec3s_copy]
      (cons0 ps_v3fset (cons0 ps_v3fcopy (cons0 ps_v3scopy nil0))).
  Qed.
  Lemma ps_tao : PollKeep.ps_id lp SO._try_allocate_object.
  Proof.
    pi LO_so. pk [SO._geo_remove_child; SO._geo_add_child]
      (cons0 (UnloadPc.ps_grc lp H12) (cons0 (UnloadPc.ps_gac lp H12) nil0)).
  Qed.
  Lemma ps_uo : PollKeep.ps_id lp SO._unload_object.
  Proof. pi LO_so. exact (UnloadPc.PS_uo lp H12). Qed.
  Lemma ps_alloc : PollKeep.ps_id lp SO._allocate_object.
  Proof.
    pi LO_so. pk [SO._try_allocate_object; SO._find_unimportant_object; SO._unload_object; SO._mtxf_identity]
      (cons0 ps_tao (cons0 ps_fuo (cons0 ps_uo (cons0 ps_mid nil0)))).
  Qed.
  (* create_object has a switch, which pk_body does not take: sw_walk *)
  Lemma create_chk : fn_vars SO.f_create_object = []
    /\ sw_chk (fun _ _ => true) (fun _ _ => true) (np_call [] [SO._allocate_object; SO._snap_object_to_floor])
         (fun _ => true) (fn_body SO.f_create_object) = true.
  Proof. split; vm_compute; reflexivity. Qed.
  Lemma ps_create : PollKeep.ps_id lp OH._create_object.
  Proof.
    pi LO_so. intros m vargs t m' vres Hev. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Hav : alloc_variables ?a ?b ?c _ ?d ?e |- _ => change (alloc_variables a b c [] d e) in Hav; inversion Hav; subst; clear Hav end.
    match goal with Hfree : Mem.free_list _ _ = Some _ |- _ => cbn in Hfree; injection Hfree as <- end.
    assert (HL : LV [] 1%positive empty_env).
    { split; [ intros x _; apply PTree.gempty | split ]; intros x; [ intros b ty Hx; rewrite PTree.gempty in Hx; discriminate Hx | discriminate ]. }
    pose proof (cons0 ps_alloc (cons0 ps_snap nil0)) as Hids.
    match goal with Hb : exec_stmt _ _ ?E _ ?M _ _ _ _ _ |- _ =>
      refine (proj1 (sw_walk G E (PW.PK M) (fun _ => True) (fun _ => True) (fun _ _ => true)
                (fun _ _ => true) (np_call [] [SO._allocate_object; SO._snap_object_to_floor]) (fun _ => true)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl (proj2 create_chk) I (PW.PK_refl _))) end.
    - intros; exact I.
    - intros l r leA mA tA leB mB outA _ _ Hx C2. inv Hx. refine (PW.PK_trans _ _ _ C2 _).
      eapply PW.PK_assign; eassumption.
    - intros optid a al leA mA tA leB mB outA Hs _ Hx C2. split; [ | exact I ].
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hs.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hs.
      cbn [np_call] in Hs. apply andb_prop in Hs as [Hn Hi]. apply negb_true_iff in Hn.
      destruct (call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hn Hx) as (b & fd & va & vr & S1 & S2 & _ & S3 & _).
      exact (PW.PK_trans _ _ _ C2 (Hids _ b fd Hi S1 S2 _ _ _ _ _ S3)).
    - intros; exact I.
  Qed.
  Lemma ps_soao : PollKeep.ps_id lp OH._spawn_object_at_origin.
  Proof.
    pi LO_oh. pk [OH._segmented_to_virtual; OH._create_object; OH._geo_obj_init]
      (cons0 ps_s2v (cons0 ps_create (cons0 ps_goi nil0))).
  Qed.
  Lemma ps_spawn : PollKeep.ps_id lp OH._spawn_object.
  Proof. pi LO_oh. pk [OH._spawn_object_at_origin; OH._obj_copy_pos_and_angle] (cons0 ps_soao (cons0 ps_ocpa nil0)). Qed.
  (* the droplet's helpers and the two script handlers *)
  Let LO_bs := linked12_LO_behavior_script lp H12.
  Lemma ps_ru16 : PollKeep.ps_id lp BS._random_u16. Proof. pi LO_bs. pk (@nil ident) (nil0). Qed.
  Lemma ps_rf : PollKeep.ps_id lp BS._random_float. Proof. pi LO_bs. pk [BS._random_u16] (cons0 ps_ru16 nil0). Qed.
  Lemma ps_rf32 : PollKeep.ps_id lp OH._random_f32_around_zero.
  Proof. pi LO_oh. pk [BS._random_float] (cons0 ps_rf nil0). Qed.
  Lemma ps_fwl : PollKeep.ps_id lp OH._find_water_level. Proof. pi LO_sc. pk (@nil ident) (nil0). Qed.
  Lemma ps_scale : PollKeep.ps_id lp OH._obj_scale. Proof. pi LO_oh. pk (@nil ident) (nil0). Qed.
  Lemma ps_txz : PollKeep.ps_id lp OH._obj_translate_xz_random.
  Proof. pi LO_oh. pk [BS._random_float] (cons0 ps_rf nil0). Qed.
  Lemma ps_txyz : PollKeep.ps_id lp OH._obj_translate_xyz_random.
  Proof. pi LO_oh. pk [BS._random_float] (cons0 ps_rf nil0). Qed.
  Lemma ps_swd : PollKeep.ps_id lp OH._spawn_water_droplet.
  Proof.
    pi LO_oh. pk [OH._spawn_object; BS._random_u16; BS._random_float; OH._random_f32_around_zero; OH._find_water_level;
                  OH._obj_scale; OH._obj_translate_xz_random; OH._obj_translate_xyz_random]
      (cons0 ps_spawn (cons0 ps_ru16 (cons0 ps_rf (cons0 ps_rf32 (cons0 ps_fwl (cons0 ps_scale
         (cons0 ps_txz (cons0 ps_txyz nil0)))))))).
  Qed.
  Lemma PS_hsc : PW.PS G (Internal BS.f_bhv_cmd_spawn_child).
  Proof. pk [OH._spawn_object_at_origin; OH._obj_copy_pos_and_angle] (cons0 ps_soao (cons0 ps_ocpa nil0)). Qed.
  Lemma PS_hwd : PW.PS G (Internal BS.f_bhv_cmd_spawn_water_droplet).
  Proof. pk [OH._spawn_water_droplet] (cons0 ps_swd nil0). Qed.
End PERM.

(* ---------------------------------------------------------------------- *)
(* 4. The same tree, values: for a set S of blocks closed under loads,     *)
(*    holding the globals the tree reads, S-if-pointer arguments give S    *)
(*    stores only, S stays closed, the result is S-if-pointer.  Two uses:  *)
(*    S := SafeB (MWF's R7) and S := the blocks a closing injection maps.  *)
(* ---------------------------------------------------------------------- *)
Definition R7 (S : block -> Prop) (m : mem) : Prop :=
  (forall b, S b -> Mem.valid_block m b)
  /\ forall b ofs b' o', S b -> Mem.loadv Mint32 m (Vptr b ofs) = Some (Vptr b' o') -> S b'.

(* the walk's relation: values and permissions of m0's blocks *)
Definition NI (S : block -> Prop) (m0 m : mem) : Prop := CV S m0 m /\ BhvStep.pback m0 m.
Lemma NI_refl : forall S m, NI S m m.
Proof. intros S m. split; [ apply CV_refl | exact (proj1 (BhvStep.nvB_refl S m)) ]. Qed.
Lemma NI_nvB : forall S m0 m, NI S m0 m -> BhvStep.nvB S m0 m.
Proof. intros S m0 m ((_ & C) & K). exact (conj K C). Qed.
Lemma NI_R7 : forall S m0 m, NI S m0 m -> R7 S m0 -> R7 S m.
Proof.
  intros S m0 m N (V & R). pose proof (proj1 (proj1 N)) as L. split.
  - intros b Hb. exact (Plt_Ple_trans _ _ _ (V b Hb) L).
  - exact (BhvStep.closed_nvB S S m0 m (NI_nvB _ _ _ N) (fun b H => H) V R).
Qed.
(* a step with the permission frame *)
Lemma NI_PK : forall S m0 m m', NI S m0 m -> CV S m0 m' -> PW.PK m m' -> NI S m0 m'.
Proof.
  intros S m0 m m' ((L & _) & K) C (_ & Q & _). split; [ exact C | ].
  intros b o k p Hb. apply (iff_trans (B := Mem.perm m b o k p)); [ | exact (K b o k p Hb) ].
  apply iff_sym. apply Q. exact (Plt_Ple_trans _ _ _ Hb L).
Qed.
Lemma NI_av : forall S m0 ge m vars e m1, alloc_variables ge empty_env m vars e m1 -> NI S m0 m -> NI S m0 m1.
Proof.
  intros S m0 ge m vars e m1 H (C & K). split; [ exact (CV_av _ _ _ _ _ _ _ _ H C) | ].
  intros b o k p Hb. apply (iff_trans (B := Mem.perm m b o k p)); [ | exact (K b o k p Hb) ].
  apply iff_sym. apply (proj2 (PW.av_old ge _ _ _ _ _ H)). exact (Plt_Ple_trans _ _ _ Hb (proj1 C)).
Qed.
Lemma NI_free : forall S m0 ge lv e m m', LV lv (Mem.nextblock m0) e ->
  Mem.free_list m (blocks_of_env ge e) = Some m' -> NI S m0 m -> NI S m0 m'.
Proof.
  intros S m0 ge lv e m m' (_ & HL & _) F (C & K). split; [ exact (CV_free_list _ _ _ _ _ F C) | ].
  intros b o k p Hb. apply (iff_trans (B := Mem.perm m b o k p)); [ | exact (K b o k p Hb) ].
  split; [ exact (PW.fl_back _ _ _ _ _ _ _ F) | ].
  apply (PW.fl_keep _ _ _ _ _ _ _ F). intros lo hi Hin.
  destruct (PW.boe_inv ge _ _ _ _ Hin) as (id & ty & E). exact (HL _ _ _ E Hb).
Qed.

(* one cell through the walk *)
Lemma NI_cell : forall S m0 m b z v, NI S m0 m -> Plt b (Mem.nextblock m0) ->
  (forall v0, Mem.load Mint32 m0 b z = Some v0 -> safev S v0) -> Mem.load Mint32 m b z = Some v -> safev S v.
Proof.
  intros S m0 m b z v N Hb H0 L b1 o1 ->.
  pose proof (Mem.load_result _ _ _ _ _ L) as D.
  pose proof (Mem.load_valid_access _ _ _ _ _ L) as (Rp & Al).
  destruct (BhvStep.range_eq_or ((Mem.mem_contents m) !! b) ((Mem.mem_contents m0) !! b) (size_chunk_nat Mint32) z)
    as [A | (i & Hi & Ne)].
  - assert (Vg : Mem.valid_access m0 Mint32 b z Readable).
    { split; [ | exact Al ]. intros j Hj. exact (proj1 (proj2 N b j Cur Readable Hb) (Rp j Hj)). }
    destruct (Mem.valid_access_load _ _ _ _ Vg) as (v0 & Lg).
    pose proof (Mem.load_result _ _ _ _ _ Lg) as Dg.
    rewrite (Mem.getN_exten _ _ _ _ A) in D. apply (H0 v0 Lg b1 o1). congruence.
  - assert (Hr : Mem.perm m b i Cur Readable) by (apply Rp; rewrite size_chunk_conv; lia).
    pose proof (proj2 (proj1 N) b i Hb Hr Ne) as Ok.
    assert (Hin : In (ZMap.get i ((Mem.mem_contents m) !! b))
                     (Mem.getN (size_chunk_nat Mint32) z ((Mem.mem_contents m) !! b)))
      by (apply Mem.getN_in; exact Hi).
    destruct (BhvStep.decode_ptr_frag _ _ _ _ _ (eq_sym D) Hin) as (q' & n' & E).
    rewrite E in Ok. exact Ok.
Qed.

Definition CUR : ident := BhvStep.BS._gCurBhvCommand.

Section TREE.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variable S : block -> Prop.
  Notation G := (lp_ge lp).
  Hypothesis HS : forall x b, mem_id x sb_gs = true -> Genv.find_symbol G x = Some b -> S b.

  (* the entry of a run: S closed, the script cursor S-if-pointer *)
  Definition RC (m : mem) : Prop :=
    R7 S m /\ forall b, Genv.find_symbol G CUR = Some b ->
      Plt b (Mem.nextblock m) /\ forall v, Mem.load Mint32 m b 0 = Some v -> safev S v.

  Definition sfun2 (fd : Clight.fundef) : Prop :=
    forall m0 m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
      Forall (safev S) vargs -> RC m0 -> NI S m0 m -> NI S m0 m' /\ safev S vres.
  Definition sres2 (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol G fid = Some b ->
      Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> sfun2 fd.

  (* linked names resolve to the bodies *)
  Lemma pin : forall q fid f b fd, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) ->
    Genv.find_symbol G fid = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof.
    intros q fid f b fd LO Hdm Hsy Hff.
    destruct (linkorder_resolves_funct lp _ _ _ LO Hdm) as (b' & Hs' & Hff').
    pose proof (eq_trans (eq_sym Hsy) Hs') as Eb. injection Eb as <-.
    pose proof (eq_trans (eq_sym Hff) Hff') as Ef. injection Ef as ->. reflexivity.
  Qed.
  Lemma nps_of : forall q fid f, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) ->
    NPS G (Internal f) -> nps G fid.
  Proof. intros q fid f LO Hdm Hs b fd Hsy Hff. rewrite (pin _ _ _ _ _ LO Hdm Hsy Hff). exact Hs. Qed.
  Lemma sres2_of : forall q fid f, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) ->
    sfun2 (Internal f) -> sres2 fid.
  Proof. intros q fid f LO Hdm Hs b fd Hsy Hff. rewrite (pin _ _ _ _ _ LO Hdm Hsy Hff). exact Hs. Qed.

  Let LO_mu := linked12_LO_math lp H12.
  Let LO_ax := linked12_LO_audio_external lp H12.
  Let LO_sc := linked12_LO_surf lp H12.

  Ltac np0 LO := refine (nps_of _ _ _ LO _ (np_body G [] _ (nps_nil G) _)); vm_compute; reflexivity.
  Lemma np_v3fset : nps G math_util._vec3f_set. Proof. np0 LO_mu. Qed.
  Lemma np_v3fcopy : nps G math_util._vec3f_copy. Proof. np0 LO_mu. Qed.
  Lemma np_v3scopy : nps G math_util._vec3s_copy. Proof. np0 LO_mu. Qed.
  Lemma np_ffl : nps G SC._find_floor_from_list. Proof. np0 LO_sc. Qed.
  Lemma np_tv : nps G AX._seq_player_fade_to_target_volume. Proof. np0 LO_ax. Qed.
  Lemma np_nv : nps G AX._seq_player_fade_to_normal_volume. Proof. np0 LO_ax. Qed.
  Lemma np_bbmf : nps G AX._begin_background_music_fade.
  Proof.
    refine (nps_of _ _ _ LO_ax _ (np_body G _ _ (nps_cons G _ _ np_tv (nps_cons G _ _ np_nv (nps_nil G))) _));
      vm_compute; reflexivity.
  Qed.
  Lemma np_ubmas : nps G AX._update_background_music_after_sound.
  Proof.
    refine (nps_of _ _ _ LO_ax _ (np_body G _ _ (nps_cons G _ _ np_bbmf (nps_nil G)) _)); vm_compute; reflexivity.
  Qed.
  Lemma np_sss : nps G spawn_object._stop_sounds_from_source.
  Proof.
    refine (nps_of _ _ _ LO_ax _ (np_body G _ _ (nps_cons G _ _ np_ubmas (nps_nil G)) _)); vm_compute; reflexivity.
  Qed.

  (* a callee without a pointer store or result, by its permission frame *)
  Lemma sres2_np : forall fid, nps G fid -> PollKeep.ps_id lp fid ->
    (forall b fd, Genv.find_symbol G fid = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
       forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> safev S vres) -> sres2 fid.
  Proof.
    intros fid H1 H2 H3 b fd Hs Hf m0 m vargs t m' vres Hev _ _ N.
    split; [ | exact (H3 b fd Hs Hf _ _ _ _ _ Hev) ].
    exact (NI_PK _ _ _ _ N (H1 b fd Hs Hf _ _ _ _ _ _ _ Hev (proj1 N)) (H2 b fd Hs Hf _ _ _ _ _ Hev)).
  Qed.

  (* the recognizer: SpawnBodies.sb_chk's, plus arithmetic values, stores
     to any block, and reads of the script cursor (all vm-checked on the
     generated bodies) *)
  Definition nx (lv : list ident) (a : expr) : bool :=
    sx lv sb_gs a || np_rhs a
    || match a with Evar x (Tpointer _ _) => Pos.eqb x CUR && negb (PW.inl_id x lv) | _ => false end.
  Definition n_store (lv : list ident) (l r : expr) : bool :=
    MtxfBody.is_byval (typeof l) && (np_ch (typeof l) || nx lv r).
  Definition n_call (lv vt : list ident) (optid : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar fid (Tfunction targs _ _) =>
        negb (mem_id fid lv) &&
        ((mem_id fid vt && forallb (nx lv) al)
         || (mem_id fid vec_ids && match optid with None => true | _ => false end)
         || (Pos.eqb fid SC._find_floor && ff_ok lv targs al)
         || Pos.eqb fid SO._stop_sounds_from_source)
    | _ => false
    end.
  Definition nv_chk (vt : list ident) (f : Clight.function) : bool :=
    let lv := map fst (fn_vars f) in
    sw_chk (fun _ a => nx lv a) (n_store lv) (n_call lv vt) (nx lv) (fn_body f).

  (* one statement of a body the recognizer accepts *)
  Section FN2.
    Variables lv vt : list ident.
    Variable e : env.
    Variable m0 : mem.
    Hypothesis HLV : LV lv (Mem.nextblock m0) e.
    Hypothesis Hvt : forall fid, mem_id fid vt = true -> sres2 fid.
    Hypothesis R0 : RC m0.

    Lemma He : forall x b ty, e ! x = Some (b, ty) -> mem_id x lv = true.
    Proof.
      intros x b ty Hx. destruct (mem_id x lv) eqn:E; [ reflexivity | exfalso ].
      rewrite (proj1 HLV x E) in Hx. discriminate Hx.
    Qed.
    Lemma sv : forall a le m v, sx lv sb_gs a = true -> TP S le -> NI S m0 m -> eval_expr G e le m a v -> safev S v.
    Proof. intros a le m v Hok HP N Hev. exact (sx_sound G e le m S lv sb_gs HP He HS (proj2 (NI_R7 _ _ _ N (proj1 R0))) a v Hev Hok). Qed.
    Lemma tp_set : forall le id v, TP S le -> safev S v -> TP S (PTree.set id v le).
    Proof.
      intros le id v HP Hv t v' Hg. destruct (peq t id) as [-> | Hne].
      - rewrite PTree.gss in Hg. injection Hg as <-. exact Hv.
      - rewrite PTree.gso in Hg by exact Hne. exact (HP _ _ Hg).
    Qed.

    Lemma sv2 : forall a le m v, nx lv a = true -> TP S le -> NI S m0 m -> eval_expr G e le m a v -> safev S v.
    Proof.
      intros a le m v Hok HP N Hev. unfold nx in Hok. apply orb_true_iff in Hok as [Hok | Hok];
        [ apply orb_true_iff in Hok as [Hok | Hok] | ].
      - exact (sv _ _ _ _ Hok HP N Hev).
      - intros b o ->. exfalso. exact (np_rhs_ok _ _ _ _ _ _ Hev Hok _ _ eq_refl).
      - destruct a as [ | | | | x ty | | | | | | | | | ]; try discriminate Hok.
        destruct ty; try discriminate Hok. apply andb_prop in Hok as [Hx Hl].
        apply Pos.eqb_eq in Hx. subst x. apply negb_true_iff in Hl.
        inv Hev. match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end.
        + match goal with He0 : e ! _ = Some _ |- _ => rewrite (proj1 HLV _ Hl) in He0; discriminate He0 end.
        + match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
            try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
          match goal with Ha : access_mode _ = By_value _, Hs : Genv.find_symbol _ _ = Some ?b, Hl1 : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn in Ha; injection Ha as <-; destruct (proj2 R0 b Hs) as (Pb & Hc);
            exact (NI_cell _ _ _ _ _ _ N Pb Hc Hl1) end.
    Qed.
    Lemma sv2_list : forall al tyl vl le m, eval_exprlist G e le m al tyl vl -> TP S le -> NI S m0 m ->
      forallb (nx lv) al = true -> Forall (safev S) vl.
    Proof.
      intros al tyl vl le m Hel HP N. induction Hel; intros Hok; [ constructor | ].
      cbn [forallb] in Hok. apply andb_prop in Hok as [H1 H2]. constructor; [ | exact (IHHel H2) ].
      intros bb oo ->.
      match goal with Hc : sem_cast ?v1 _ _ _ = Some (Vptr bb oo), Hx : eval_expr _ _ _ _ ?a ?v1 |- _ =>
        exact (sv2 _ _ _ _ H1 HP N Hx _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)) end.
    Qed.

    Lemma nv_store : forall l r le m t le' m' out,
      n_store lv l r = true -> TP S le ->
      exec_stmt function_entry2 G e le m (Sassign l r) t le' m' out ->
      NI S m0 m -> NI S m0 m'.
    Proof.
      intros l r le m t le' m' out Hok HP Hx N.
      unfold n_store in Hok. apply andb_prop in Hok as [Hbv Hr].
      refine (NI_PK _ _ _ _ N (assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx Hbv _ (proj1 N)) _).
      - intros loc ofs bf v2 v ch _ Hre Hc Ha. right. apply orb_true_iff in Hr as [Hr | Hr].
        { unfold np_ch in Hr. rewrite Ha in Hr. destruct ch; try discriminate Hr; exact I. }
        assert (V : BhvStep.pvok S v).
        { destruct v as [ | | | | | b o ]; try exact I.
          exact (sv2 _ _ _ _ Hr HP N Hre _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)). }
        destruct ch; cbn [BhvStep.cvok]; try exact I; exact V.
      - inv Hx. eapply PW.PK_assign; eassumption.
    Qed.

    Lemma nv_call : forall optid a al le m t le' m' out,
      n_call lv vt optid a al = true -> TP S le ->
      exec_stmt function_entry2 G e le m (Scall optid a al) t le' m' out ->
      NI S m0 m -> NI S m0 m' /\ TP S le'.
    Proof.
      intros optid a al le m t le' m' out Hok HP Hx N. pose proof (proj1 N) as C.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hok.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hok.
      cbn [n_call] in Hok. apply andb_prop in Hok as [Hnl Hok]. apply negb_true_iff in Hnl.
      destruct (call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HLV Hnl Hx) as (b & fd & va & vr & S1 & S2 & Hel & S3 & ->).
      assert (Ht : safev S vr -> TP S (set_opttemp optid vr le))
        by (intros Hv; destruct optid as [i |]; [ exact (tp_set _ _ _ HP Hv) | exact HP ]).
      apply orb_true_iff in Hok as [Hok | Hs].
      apply orb_true_iff in Hok as [Hok | Hffc].
      apply orb_true_iff in Hok as [Hvtc | Hvec].
      - apply andb_prop in Hvtc as [Hm Hal].
        destruct (Hvt fid Hm b fd S1 S2 _ _ _ _ _ _ S3
                 (sv2_list _ _ _ _ _ Hel HP N Hal) R0 N) as (J1 & J2).
        exact (conj J1 (Ht J2)).
      - apply andb_prop in Hvec as [Hm Hv].
        destruct optid as [i |]; [ discriminate Hv | ]. split; [ | exact HP ].
        assert (J : nps G fid /\ PollKeep.ps_id lp fid).
        { unfold vec_ids in Hm. cbn [mem_id existsb] in Hm.
          repeat (apply orb_true_iff in Hm as [Hm | Hm]; [ apply Pos.eqb_eq in Hm; subst fid | ]);
          [ exact (conj np_v3fset (ps_v3fset lp H12)) | exact (conj np_v3fcopy (ps_v3fcopy lp H12))
          | exact (conj np_v3scopy (ps_v3scopy lp H12)) | discriminate Hm ]. }
        destruct J as (J1 & J2).
        exact (NI_PK _ _ _ _ N (J1 b fd S1 S2 _ _ _ _ _ _ _ S3 C) (J2 b fd S1 S2 _ _ _ _ _ S3)).
      - apply andb_prop in Hffc as [Hfid Hfo]. apply Pos.eqb_eq in Hfid. subst fid.
        unfold ff_ok in Hfo.
        destruct (nth_error al 3) as [a3|] eqn:Ha3; [ | discriminate Hfo ].
        destruct a3 as [ | | | | | | | a3' aty | | | | | | ]; try discriminate Hfo.
        destruct a3' as [ | | | | x xty | | | | | | | | | ]; try discriminate Hfo.
        destruct (nth_error targs 3) as [t3|] eqn:Ht3; [ | discriminate Hfo ].
        apply andb_prop in Hfo as [Hxl Hpt].
        destruct (e ! x) as [[bx tx] |] eqn:Hex; [ | exfalso; exact (proj2 (proj2 HLV) x Hxl Hex) ].
        destruct (exprlist_nth _ _ _ _ _ _ _ Hel 3%nat _ _ Ha3 Ht3) as (v1 & v2 & Hx1 & Hc1 & Hn3).
        assert (Ev1 : v1 = Vptr bx Ptrofs.zero).
        { inv Hx1;
            [ | match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end ].
          match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; congruence. }
        subst v1. rewrite (cast_vptr_ptr _ _ _ _ _ _ Hc1 Hpt) in Hn3.
        pose proof (ps_ff lp H12 b fd S1 S2 _ _ _ _ _ S3) as K.
        rewrite (pin _ _ _ _ _ LO_sc MtxfBody.surf_dm_ff2 S1 S2) in S3.
        pose proof (ff_CV G np_ffl S m0 _ _ _ _ _ _ _ S3 Hn3 (proj1 (proj2 HLV) _ _ _ Hex) C) as C'.
        split; [ exact (NI_PK _ _ _ _ N C' K) | apply Ht ].
        intros bb oo E. exfalso. exact (funcall_float_ret _ _ _ _ _ _ _ S3 eq_refl bb oo E).
      - apply Pos.eqb_eq in Hs. subst fid. split.
        + exact (NI_PK _ _ _ _ N (np_sss b fd S1 S2 _ _ _ _ _ _ _ S3 C)
                   (UnloadPc.ps_ssfs lp H12 b fd S1 S2 _ _ _ _ _ S3)).
        + apply Ht. rewrite (pin _ _ _ _ _ LO_ax dm_sss S1 S2) in S3.
          rewrite (sss_void _ _ _ _ _ _ S3). intros bb oo E. discriminate E.
    Qed.
  End FN2.

  Theorem nv_body : forall f vt, nv_chk vt f = true ->
    (forall fid, mem_id fid vt = true -> sres2 fid) -> sfun2 (Internal f).
  Proof.
    intros f vt Hchk Hvt m0 m vargs t m' vres Hevf Hva R0 N. inv Hevf.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => rename Hfl into Hfree end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hor end.
    pose proof (LV_av _ _ _ _ _ _ _ Hav (proj1 N)) as HL.
    pose proof (NI_av _ _ _ _ _ _ _ Hav N) as N1.
    pose proof (bind_tp S _ _ _ _ Hbp Hva) as HP1.
    match goal with Hb : exec_stmt _ _ ?E ?LE ?M1 _ _ ?LE2 ?M2 ?O |- _ =>
      assert (W : NI S m0 M2 /\ TP S LE2 /\ out_ok (safev S) O);
      [ refine (sw_walk G E (NI S m0) (TP S) (safev S)
                (fun _ a => nx (var_names (fn_vars f)) a) (n_store (var_names (fn_vars f)))
                (n_call (var_names (fn_vars f)) vt) (nx (var_names (fn_vars f)))
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hchk HP1 N1) | ] end.
    - intros id a leA mA v Y1 Y2 Y3 Y4. apply tp_set; [ exact Y2 | ]. eapply sv2; eassumption.
    - intros l r leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply nv_store; eassumption.
    - intros optid a al leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply nv_call; eassumption.
    - intros a leA mA v Y1 Y2 Y3 Y4. eapply sv2; eassumption.
    - destruct W as (N2 & _ & Hout). split; [ exact (NI_free _ _ _ _ _ _ _ HL Hfree N2) | ].
      intros bb oo Ev. subst vres.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor.
      + contradiction Hor.
      + contradiction Hor.
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
      + destruct Hor as (_ & Hc). exact (Hout _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)).
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
  Qed.

  (* ---- the tree, bottom-up ---- *)
  Lemma vt2_of : forall l, Forall sres2 l -> forall fid, mem_id fid l = true -> sres2 fid.
  Proof. intros l Hl fid Hm. rewrite Forall_forall in Hl. exact (Hl _ (MtxfBody.mem_id_In _ _ Hm)). Qed.
  Let vn : forall fid, mem_id fid vt0 = true -> sres2 fid := vt2_of [] (Forall_nil _).
  Let LO_so := linked12_LO_spawn_object lp H12.
  Let LO_oh := linked12_LO_object_helpers lp H12.
  Let LO_gn := linked12_LO_graph_node lp H12.
  Let LO_mem := linked12_LO_memory lp H12.

  Lemma s2_s2v : sres2 OH._segmented_to_virtual.
  Proof. refine (sres2_of _ _ _ LO_mem ObjHelpersBodies.mem_dm_s2v (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_gac : sres2 SO._geo_add_child.
  Proof. refine (sres2_of _ _ _ LO_gn dm_gac (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_grc : sres2 SO._geo_remove_child.
  Proof. refine (sres2_of _ _ _ LO_gn dm_grc (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_goi : sres2 OH._geo_obj_init.
  Proof. refine (sres2_of _ _ _ LO_gn dm_goi (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_dealloc : sres2 SO._deallocate_object.
  Proof. refine (sres2_of _ _ _ LO_so dm_dealloc (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_snap : sres2 SO._snap_object_to_floor.
  Proof. refine (sres2_of _ _ _ LO_so dm_snap (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_fuo : sres2 SO._find_unimportant_object.
  Proof. refine (sres2_of _ _ _ LO_oh dm_fuo (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_ocp : sres2 OH._obj_copy_pos.
  Proof. refine (sres2_of _ _ _ LO_oh dm_ocp (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_oca : sres2 OH._obj_copy_angle.
  Proof. refine (sres2_of _ _ _ LO_oh dm_oca (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_mid : sres2 SO._mtxf_identity.
  Proof. refine (sres2_of _ _ _ LO_mu dm_mid (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_ocpa : sres2 OH._obj_copy_pos_and_angle.
  Proof.
    refine (sres2_of _ _ _ LO_oh dm_ocpa (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_ocp (Forall_cons _ s2_oca (Forall_nil _)))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_tao : sres2 SO._try_allocate_object.
  Proof.
    refine (sres2_of _ _ _ LO_so dm_tao (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_grc (Forall_cons _ s2_gac (Forall_nil _)))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_unload : sres2 SO._unload_object.
  Proof.
    refine (sres2_of _ _ _ LO_so dm_unload (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_grc (Forall_cons _ s2_gac (Forall_cons _ s2_dealloc (Forall_nil _))))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_alloc : sres2 SO._allocate_object.
  Proof.
    refine (sres2_of _ _ _ LO_so dm_alloc (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_tao (Forall_cons _ s2_fuo (Forall_cons _ s2_unload
                (Forall_cons _ s2_mid (Forall_nil _)))))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_create : sres2 OH._create_object.
  Proof.
    refine (sres2_of _ _ _ LO_so dm_create (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_alloc (Forall_cons _ s2_snap (Forall_nil _)))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_soao : sres2 OH._spawn_object_at_origin.
  Proof.
    refine (sres2_of _ _ _ LO_oh dm_soao (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_s2v (Forall_cons _ s2_create (Forall_cons _ s2_goi (Forall_nil _))))))); vm_compute; reflexivity.
  Qed.
  Lemma s2_spawn : sres2 OH._spawn_object.
  Proof.
    refine (sres2_of _ _ _ LO_oh dm_spawn (nv_body _ _ _
             (vt2_of _ (Forall_cons _ s2_soao (Forall_cons _ s2_ocpa (Forall_nil _)))))); vm_compute; reflexivity.
  Qed.

  Let LO_bs := linked12_LO_behavior_script lp H12.
  Lemma s2_ru16 : sres2 BS._random_u16.
  Proof. refine (sres2_of _ _ _ LO_bs OD.dm_ru16 (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_rf : sres2 BS._random_float.
  Proof.
    refine (sres2_of _ _ _ LO_bs OD.dm_rf (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_ru16 (Forall_nil _)))));
      vm_compute; reflexivity.
  Qed.
  Lemma s2_rf32 : sres2 OH._random_f32_around_zero.
  Proof.
    refine (sres2_of _ _ _ LO_oh OD.dm_rf32 (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_rf (Forall_nil _)))));
      vm_compute; reflexivity.
  Qed.
  Lemma s2_fwl : sres2 OH._find_water_level.
  Proof.
    refine (sres2_np _ _ (ps_fwl lp H12) _); [ np0 LO_sc | ].
    intros b fd Hs Hf m vargs t m' vres Hev. rewrite (pin _ _ _ _ _ LO_sc OD.dm_fwl Hs Hf) in Hev.
    intros bb oo E. exfalso. exact (funcall_float_ret _ _ _ _ _ _ _ Hev eq_refl bb oo E).
  Qed.
  Lemma s2_scale : sres2 OH._obj_scale.
  Proof. refine (sres2_of _ _ _ LO_oh OD.dm_scale (nv_body _ _ _ vn)); vm_compute; reflexivity. Qed.
  Lemma s2_txz : sres2 OH._obj_translate_xz_random.
  Proof.
    refine (sres2_of _ _ _ LO_oh OD.dm_txz (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_rf (Forall_nil _)))));
      vm_compute; reflexivity.
  Qed.
  Lemma s2_txyz : sres2 OH._obj_translate_xyz_random.
  Proof.
    refine (sres2_of _ _ _ LO_oh OD.dm_txyz (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_rf (Forall_nil _)))));
      vm_compute; reflexivity.
  Qed.
  Lemma s2_swd : sres2 OH._spawn_water_droplet.
  Proof.
    refine (sres2_of _ _ _ LO_oh OD.dm_swd (nv_body _ _ _ (vt2_of _
      (Forall_cons _ s2_spawn (Forall_cons _ s2_ru16 (Forall_cons _ s2_rf (Forall_cons _ s2_rf32 (Forall_cons _ s2_fwl
        (Forall_cons _ s2_scale (Forall_cons _ s2_txz (Forall_cons _ s2_txyz (Forall_nil _))))))))))));
      vm_compute; reflexivity.
  Qed.

  (* SPAWN_CHILD's and SPAWN_WATER_DROPLET's handlers *)
  Lemma s2_hsc : sfun2 (Internal BS.f_bhv_cmd_spawn_child).
  Proof.
    refine (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_soao (Forall_cons _ s2_ocpa (Forall_nil _)))));
      vm_compute; reflexivity.
  Qed.
  Lemma s2_hwd : sfun2 (Internal BS.f_bhv_cmd_spawn_water_droplet).
  Proof. refine (nv_body _ _ _ (vt2_of _ (Forall_cons _ s2_swd (Forall_nil _)))); vm_compute; reflexivity. Qed.
End TREE.

