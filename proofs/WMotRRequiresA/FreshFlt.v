(* FreshFlt.v -- a cell of a spawned object that reads 0 as an int reads 0.0 as a float.                                       *)
(* A load of Vint 0 does not say so by itself: the cell could hold fragments of the int, and then its float load has no value.   *)
(* GB: no byte of the range is such a fragment.  Every store of the C code keeps it (gd_body), and allocate_object's zeroing     *)
(* loop makes it true, whatever the slot held before (al_fresh); FRS passes it up to spawn_object by the returned pointer.       *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Memdata
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require mario memory math_util object_helpers graph_node spawn_object surface_collision.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked AGates CensusV2 RestSurface MWFReal SpawnInit MathGeomBodies
  MathGeomGated OutParamSurface MathBodies LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface ObjHelpersBodies.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjWorld ObjCreate ObjChild ObjDroplet SpawnNv RenderAnim.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OC := ObjCreate.
Module RA := RenderAnim.
Module NV := SpawnNv.
Module PW := SM64.Proofs.Generic.PermWalk.
Module SO := SM64.Generated.spawn_object.
Module OH := SM64.Generated.object_helpers.
Module SC := SM64.Generated.surface_collision.

Definition bok (mv : memval) : Prop := match mv with Fragment (Vptr _ _) _ _ => True | Fragment _ _ _ => False | _ => True end.
Definition nomany (ch : memory_chunk) : Prop := match ch with Many32 | Many64 => False | _ => True end.
Definition GB (b : block) (lo hi : Z) (m : mem) : Prop := Mem.valid_block m b /\ forall o, lo <= o < hi -> bok (ZMap.get o ((Mem.mem_contents m) !! b)).

Lemma enc_bok : forall ch v mv, nomany ch -> In mv (encode_val ch v) -> bok mv.
Proof.
  intros ch v mv N H.
  assert (Hb : forall l, In mv (inj_bytes l) -> bok mv) by (intros l Hl; unfold inj_bytes in Hl; apply in_map_iff in Hl as (x & <- & _); exact I).
  assert (Hu : forall n, In mv (List.repeat Undef n) -> bok mv) by (intros n Hn; apply repeat_spec in Hn; subst mv; exact I).
  destruct v; destruct ch; try destruct N; cbn [encode_val] in H; try (exact (Hb _ H)); try (exact (Hu _ H));
    (cbn in H; repeat (destruct H as [<- | H]; [ exact I | ]); destruct H).
Qed.
Lemma am_nomany : forall ty ch, access_mode ty = By_value ch -> nomany ch.
Proof. intros ty ch H. destruct ty as [| [] [] ? | ? | [] ? | | | | |]; cbn in H; try discriminate H; injection H as <-; exact I. Qed.
Lemma gb_store : forall b lo hi ch m b1 z v m', nomany ch -> Mem.store ch m b1 z v = Some m' -> GB b lo hi m -> GB b lo hi m'.
Proof.
  intros b lo hi ch m b1 z v m' N S (V & G). split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V) | ]. intros o Ho.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), PMap.gsspec. destruct (peq b b1) as [-> | Nb]; [ | exact (G o Ho) ].
  destruct (zlt o z) as [L | L]; [ rewrite Mem.setN_outside by (left; lia); exact (G o Ho) | ].
  destruct (zlt o (z + Z.of_nat (List.length (encode_val ch v)))) as [L1 | L1]; [ | rewrite Mem.setN_outside by (right; lia); exact (G o Ho) ].
  apply (enc_bok ch v _ N). apply Mem.setN_in. lia.
Qed.
(* the bytes a store writes *)
Lemma gb_new : forall b z v m m', Mem.store Mint32 m b z (Vint v) = Some m' -> GB b z (z + 4) m'.
Proof.
  intros b z v m m' S. split; [ exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ (Mem.perm_valid_block _ _ _ _ _ (proj1 (Mem.store_valid_access_3 _ _ _ _ _ _ S) z ltac:(cbn; lia)))) | ].
  intros o Ho. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), PMap.gss. apply (enc_bok Mint32 (Vint v) _ I). apply Mem.setN_in. rewrite encode_val_length. cbn. lia.
Qed.
Lemma gb_alloc : forall b lo hi m l h m' b1, Mem.alloc m l h = (m', b1) -> GB b lo hi m -> GB b lo hi m'.
Proof.
  intros b lo hi m l h m' b1 A (V & G). split; [ exact (Mem.valid_block_alloc _ _ _ _ _ A _ V) | ]. intros o Ho.
  assert (Ne : b <> b1) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ A V)).
  Local Transparent Mem.alloc. unfold Mem.alloc in A. injection A as <- <-. cbn [Mem.mem_contents]. rewrite PMap.gso by exact Ne. exact (G o Ho).
Qed.
Lemma gb_free : forall b lo hi m b1 l h m', Mem.free m b1 l h = Some m' -> GB b lo hi m -> GB b lo hi m'.
Proof.
  intros b lo hi m b1 l h m' A (V & G). split; [ exact (Mem.valid_block_free_1 _ _ _ _ _ A _ V) | ]. intros o Ho.
  rewrite (Mem.free_result _ _ _ _ _ A). exact (G o Ho).
Qed.
Lemma gb_frees : forall b lo hi l m m', Mem.free_list m l = Some m' -> GB b lo hi m -> GB b lo hi m'.
Proof.
  induction l as [| [[b1 l1] h1] l IH]; intros m m' H G; cbn [Mem.free_list] in H; [ injection H as <-; exact G | ].
  destruct (Mem.free m b1 l1 h1) as [mf |] eqn:E; [ | discriminate H ]. exact (IH mf m' H (gb_free _ _ _ _ _ _ _ _ E G)).
Qed.
Lemma gb_av : forall b lo hi ge e0 m vars e m1, alloc_variables ge e0 m vars e m1 -> GB b lo hi m -> GB b lo hi m1.
Proof. intros b lo hi ge e0 m vars e m1 H. induction H; intros G; [ exact G | ]. exact (IHalloc_variables (gb_alloc _ _ _ _ _ _ _ _ H G)). Qed.
Lemma gb_assign : forall b lo hi ge e le m l r t le' m' out, exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out ->
  MtxfBody.is_byval (typeof l) = true -> GB b lo hi m -> GB b lo hi m'.
Proof.
  intros b lo hi ge e le m l r t le' m' out Hx Hbv G. inv Hx.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
  - match goal with Hc : access_mode _ = By_value _, Hst : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hst; exact (gb_store _ _ _ _ _ _ _ _ _ (am_nomany _ _ Hc) Hst G) end.
  - unfold MtxfBody.is_byval in Hbv. match goal with Hc : access_mode _ = By_copy |- _ => rewrite Hc in Hbv; discriminate Hbv end.
  - match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end.
    match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hst; refine (gb_store _ _ _ _ _ _ _ _ _ _ Hst G) end.
    destruct sz; exact I.
Qed.
(* zero bytes read 0.0 *)
Lemma gb_zero : forall b z m, GB b z (z + 4) m -> Mem.load Mint32 m b z = Some (Vint Int.zero) -> Mem.load Mfloat32 m b z = Some (Vsingle Float32.zero).
Proof.
  intros b z m (_ & G) L. pose proof (Mem.load_result _ _ _ _ _ L) as R. destruct (Mem.load_valid_access _ _ _ _ _ L) as (P & A).
  destruct (Mem.valid_access_load m Mfloat32 b z (conj P A)) as (v & L1). rewrite L1. f_equal.
  rewrite (Mem.load_result _ _ _ _ _ L1). clear L1 L. change (size_chunk_nat Mfloat32) with 4%nat. change (size_chunk_nat Mint32) with 4%nat in R.
  cbn [Mem.getN] in *.
  assert (B : forall i, 0 <= i < 4 -> bok (ZMap.get (z + i) ((Mem.mem_contents m) !! b))) by (intros i Hi; apply G; lia).
  pose proof (B 0 ltac:(lia)) as B0. pose proof (B 1 ltac:(lia)) as B1. pose proof (B 2 ltac:(lia)) as B2. pose proof (B 3 ltac:(lia)) as B3. clear B G P A.
  rewrite Z.add_0_r in B0. replace (z + 2) with (z + 1 + 1) in B2 by lia. replace (z + 3) with (z + 1 + 1 + 1) in B3 by lia.
  generalize dependent (ZMap.get z ((Mem.mem_contents m) !! b)). generalize dependent (ZMap.get (z + 1) ((Mem.mem_contents m) !! b)).
  generalize dependent (ZMap.get (z + 1 + 1) ((Mem.mem_contents m) !! b)). generalize dependent (ZMap.get (z + 1 + 1 + 1) ((Mem.mem_contents m) !! b)).
  intros d Bd c Bc y By x R Bx.
  assert (P : proj_bytes [x; y; c; d] <> None).
  { intros P. unfold decode_val in R. rewrite P in R. cbn [Val.load_result] in R. unfold proj_value in R.
    destruct x as [| bx | v0 q n]; try discriminate R.
    destruct (check_value (size_quantity_nat Q32) v0 Q32 [Fragment v0 q n; y; c; d]); [ | discriminate R ].
    destruct v0; try discriminate R. exact Bx. }
  unfold decode_val in *. destruct (proj_bytes [x; y; c; d]) as [l |] eqn:E; [ | destruct (P eq_refl) ].
  apply (f_equal (fun v => match v with Vint i => i | _ => Int.zero end)) in R. rewrite <- R. reflexivity.
Qed.

Section GD.
  Variable ge : genv.
  Definition GDS (fd : Clight.fundef) : Prop := forall b lo hi m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> GB b lo hi m -> GB b lo hi m'.
  Definition gds (fid : ident) : Prop := forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> GDS fd.
  Definition st_ok (l _ : expr) : bool := MtxfBody.is_byval (typeof l).
  Definition gd_chk (ids : list ident) (f : Clight.function) : bool :=
    let lv := var_names (fn_vars f) in sw_chk (fun _ _ => true) st_ok (NV.np_call lv ids) (fun _ => true) (fn_body f).
  Lemma gd_call : forall ids lv N e, (forall x, PW.inl_id x ids = true -> gds x) -> NV.LV lv N e ->
    forall optid a al le m t le' m' out, NV.np_call lv ids optid a al = true -> exec_stmt function_entry2 ge e le m (Scall optid a al) t le' m' out ->
    forall b lo hi, GB b lo hi m -> GB b lo hi m'.
  Proof.
    intros ids lv N e Hids HL optid a al le m t le' m' out Hs Hx b lo hi G.
    destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hs. destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hs.
    cbn [NV.np_call] in Hs. apply andb_prop in Hs as [Hn Hi]. apply negb_true_iff in Hn.
    destruct (NV.call_inv ge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL Hn Hx) as (b0 & fd & va & vr & S1 & S2 & _ & S3 & _).
    exact (Hids _ Hi b0 fd S1 S2 _ _ _ _ _ _ _ _ S3 G).
  Qed.
  Theorem gd_body : forall ids f, (forall x, PW.inl_id x ids = true -> gds x) -> gd_chk ids f = true -> GDS (Internal f).
  Proof.
    intros ids f Hids Hc b lo hi m vargs t m' vres Hev G. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Hav : alloc_variables _ _ _ _ ?E ?M1, Hfree : Mem.free_list ?M2 _ = Some _ |- _ =>
      pose proof (NV.LV_av (fun _ => True) _ _ _ _ _ _ Hav (NV.CV_refl _ m)) as HL; pose proof (gb_av _ _ _ _ _ _ _ _ _ Hav G) as G1;
      refine (gb_frees _ _ _ _ _ _ Hfree _); clear Hfree Hav end.
    match goal with Hb : exec_stmt _ _ ?E _ _ _ _ _ _ _ |- _ =>
      refine (proj1 (sw_walk ge E (GB b lo hi) (fun _ => True) (fun _ => True) (fun _ _ => true) st_ok (NV.np_call (var_names (fn_vars f)) ids) (fun _ => true)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hc I G1)) end.
    - intros; exact I.
    - intros l r leA mA tA leB mB outA Hs _ Hx G2. exact (gb_assign _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hs G2).
    - intros optid a al leA mA tA leB mB outA Hs _ Hx G2. split; [ exact (gd_call _ _ _ _ Hids HL _ _ _ _ _ _ _ _ _ Hs Hx _ _ _ G2) | exact I ].
    - intros; exact I.
  Qed.
  Lemma gds_nil : forall x, PW.inl_id x [] = true -> gds x.
  Proof. intros x H. discriminate H. Qed.
  Lemma gds_cons : forall x l, gds x -> (forall y, PW.inl_id y l = true -> gds y) -> forall y, PW.inl_id y (x :: l) = true -> gds y.
  Proof.
    intros x l Hx Hl y H. unfold PW.inl_id in H. cbn [existsb] in H. apply orb_true_iff in H as [H | H]; [ apply Pos.eqb_eq in H; subst y; exact Hx | exact (Hl _ H) ].
  Qed.

  (* ---- the returned object ---- *)
  Variable pool : block.
  Notation FG k m := (GB pool (k * OW.OSZ + 136) (k * OW.OSZ + 456) m).
  Definition FRS (fd : Clight.fundef) : Prop := forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
    forall k, 0 <= k < OW.NSLOT -> vres = OW.slot_v pool k -> FG k m'.
  Definition frs (fid : ident) : Prop := forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> FRS fd.

  (* a prefix without return is run to its end *)
  Definition any_call (_ : option ident) (_ : expr) (_ : list expr) : bool := true.
  Definition noret (s : statement) : bool := sw_chk (fun _ _ => true) (fun _ _ => true) any_call (fun _ => false) s.
  Lemma drop1 : forall e a b le m t le' m' v, exec_stmt function_entry2 ge e le m (Ssequence a b) t le' m' (Out_return (Some v)) -> noret a = true ->
    exists le1 m1 t1, exec_stmt function_entry2 ge e le1 m1 b t1 le' m' (Out_return (Some v)).
  Proof.
    intros e a b le m t le' m' (w & ty) H N. inv H; [ do 3 eexists; eassumption | exfalso ].
    match goal with Hb : exec_stmt _ _ _ _ _ a _ _ _ _ |- _ =>
      pose proof (proj2 (proj2 (sw_walk ge e (fun _ => True) (fun _ => True) (fun _ => False) (fun _ _ => true) (fun _ _ => true) any_call (fun _ => false)
        ltac:(intros; exact I) ltac:(intros; exact I) ltac:(intros; split; exact I) ltac:(intros; discriminate) _ _ _ _ _ _ _ _ Hb eq_refl N I I))) as Q end.
    exact Q.
  Qed.
  Fixpoint drops (n : nat) (s : statement) : bool := match n, s with O, _ => true | S n', Ssequence a b => noret a && drops n' b | S _, _ => false end.
  Lemma drop_n : forall n s e le m t le' m' v, drops n s = true -> exec_stmt function_entry2 ge e le m s t le' m' (Out_return (Some v)) ->
    exists le1 m1 t1, exec_stmt function_entry2 ge e le1 m1 (OC.sdrop n s) t1 le' m' (Out_return (Some v)).
  Proof.
    induction n as [| n IH]; intros s e le m t le' m' v D H; cbn [OC.sdrop]; [ do 3 eexists; exact H | ].
    destruct s; try discriminate D. cbn [drops] in D. apply andb_prop in D as (D1 & D2).
    destruct (drop1 _ _ _ _ _ _ _ _ _ H D1) as (le1 & m1 & t1 & H1). exact (IH _ _ _ _ _ _ _ _ D2 H1).
  Qed.

  (* from the point where the object is known: it is what is returned *)
  Definition is_o (obj : ident) (a : expr) : bool := match a with Etempvar x _ => Pos.eqb x obj | _ => false end.
  Definition no_o (obj : ident) (ids : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
    match o with Some x => negb (Pos.eqb x obj) | None => true end && NV.np_call [] ids o a al.
  Definition tl_chk (obj : ident) (ids : list ident) (s : statement) : bool := sw_chk (fun x _ => negb (Pos.eqb x obj)) st_ok (no_o obj ids) (is_o obj) s.
  Lemma lv0 : forall N, NV.LV [] N empty_env.
  Proof.
    intros N. split; [ intros x _; apply PTree.gempty | split ].
    - intros x b ty H. rewrite PTree.gempty in H. discriminate H.
    - intros x H. discriminate H.
  Qed.
  Lemma tail_ok : forall obj ids s le m t le' m' w ty v, (forall x, PW.inl_id x ids = true -> gds x) -> tl_chk obj ids s = true ->
    exec_stmt function_entry2 ge empty_env le m s t le' m' (Out_return (Some (w, ty))) -> le ! obj = Some v ->
    w = v /\ forall b lo hi, GB b lo hi m -> GB b lo hi m'.
  Proof.
    intros obj ids s le m t le' m' w ty v Hids C H Lv.
    assert (K : forall (IV : mem -> Prop), (forall m1 m2, (forall b lo hi, GB b lo hi m1 -> GB b lo hi m2) -> IV m1 -> IV m2) -> IV m -> IV m' /\ w = v).
    { intros IV Hiv I0.
      destruct (sw_walk ge empty_env IV (fun le => le ! obj = Some v) (fun x => x = v) (fun x _ => negb (Pos.eqb x obj)) st_ok (no_o obj ids) (is_o obj)
        ltac:(intros id a leA mA u Hs HP _ _; apply negb_true_iff, Pos.eqb_neq in Hs; cbv beta in HP |- *; rewrite PTree.gso by congruence; exact HP)
        ltac:(intros l r leA mA tA leB mB outA Hs _ Hx; apply Hiv; intros b lo hi; exact (gb_assign _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hs))
        ltac:(intros optid a al leA mA tA leB mB outA Hs HP Hx G2; unfold no_o in Hs; apply andb_prop in Hs as (Hs1 & Hs2); split;
              [ refine (Hiv _ _ _ G2); intros b lo hi; exact (gd_call _ _ 1%positive _ Hids (lv0 _) _ _ _ _ _ _ _ _ _ Hs2 Hx b lo hi)
              | inv Hx; destruct optid as [x |]; cbn [set_opttemp]; [ apply negb_true_iff, Pos.eqb_neq in Hs1; rewrite PTree.gso by congruence; exact HP | exact HP ] ])
        ltac:(intros a leA mA u Hs HP _ He; unfold is_o in Hs; destruct a; try discriminate Hs; apply Pos.eqb_eq in Hs; subst; apply RA.ev_temp in He; congruence)
        _ _ _ _ _ _ _ _ H eq_refl C Lv I0) as (I1 & _ & O).
      exact (conj I1 O). }
    split; [ exact (proj2 (K (fun _ => True) (fun _ _ _ _ => I) I)) | ].
    intros b lo hi G. exact (proj1 (K (GB b lo hi) (fun m1 m2 S => S b lo hi) G)).
  Qed.

  (* a body whose object comes from a call that gives a fresh one *)
  Definition hd_call (x t f : ident) (s : statement) : bool := match s with
    | Ssequence (Ssequence (Scall (Some t1) (Evar f1 (Tfunction _ _ _)) _) (Sset x1 (Etempvar t2 _))) _ => Pos.eqb t1 t && Pos.eqb t2 t && Pos.eqb f1 f && Pos.eqb x1 x
    | _ => false end.
  Lemma ptr_cast : forall v t1 t2 m b o, sem_cast v t1 t2 m = Some (Vptr b o) -> v = Vptr b o.
  Proof. intros v t1 t2 m b o H. exact (sem_cast_vptr_inv _ _ _ _ _ _ H). Qed.
  Theorem fr_body : forall f n x t g ids, fn_vars f = [] -> drops n (fn_body f) = true -> hd_call x t g (OC.sdrop n (fn_body f)) = true ->
    tl_chk x ids (OC.sdrop (S n) (fn_body f)) = true -> (forall y, PW.inl_id y ids = true -> gds y) -> frs g -> FRS (Internal f).
  Proof.
    intros f n x t g ids Vf Dn Hd Tl Hids Hg m vargs t0 m' vres Hev k Hk Ev. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite Vf in Ha; inv Ha end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match goal with Ho : outcome_result_value ?o _ _ _ |- _ => rename Ho into Hor; destruct o as [ | | | [[w ty]|] ]; cbn in Hor; try contradiction Hor;
      try (destruct (fn_return f); try contradiction Hor; discriminate Hor) end.
    destruct Hor as (_ & Hc). unfold OW.slot_v in Hc. apply ptr_cast in Hc.
    match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (drop_n _ _ _ _ _ _ _ _ _ Dn Hb) as (lq & mq & tq & HR); clear Hb end.
    assert (Es : exists a, OC.sdrop n (fn_body f) = Ssequence a (OC.sdrop (S n) (fn_body f)) /\ hd_call x t g (Ssequence a Sskip) = true).
    { clear - Hd. revert Hd. generalize (fn_body f). induction n as [| n IH]; intros s Hd.
      - cbn [OC.sdrop] in *. destruct s; try discriminate Hd. exists s1. split; [ reflexivity | exact Hd ].
      - destruct s; try (exfalso; cbn in Hd; discriminate Hd). cbn [OC.sdrop] in Hd. exact (IH _ Hd). }
    destruct Es as (a & Es & Ha). rewrite Es in HR. unfold hd_call in Ha.
    destruct a as [| | | | | a1 a2 | | | | | | | |]; try discriminate Ha. destruct a1 as [| | | [t1'|] c al | | | | | | | | | |]; try discriminate Ha.
    destruct c as [ | | | | fid fty | | | | | | | | | ]; try discriminate Ha. destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Ha.
    destruct a2 as [| | x1 r | | | | | | | | | | |]; try discriminate Ha. destruct r as [ | | | | | t2 ty2 | | | | | | | | ]; try discriminate Ha.
    rewrite !andb_true_iff in Ha. destruct Ha as (((E1 & E2) & E3) & E4). apply Pos.eqb_eq in E1, E2, E3, E4. subst t1' t2 fid x1.
    apply RA.seq_inv in HR as [(ta & lea & ma & tb & HA & HB) | (HA & _)].
    2: { apply RA.seq_inv in HA as [(? & ? & ? & ? & _ & HA) | (HA & _)]; inv HA. }
    apply RA.seq_inv in HA as [(tc & lec & mc & td & HC & HD) | (_ & N)]; [ | destruct (N eq_refl) ].
    destruct (NV.call_inv ge [] 1%positive _ _ _ _ _ _ _ _ _ _ _ _ _ (lv0 _) eq_refl HC) as (bf & fd & va & v & S1 & S2 & _ & S3 & ->).
    apply RA.set_inv in HD as (v1 & Hv1 & -> & -> & _). apply RA.ev_temp in Hv1. cbn [set_opttemp] in Hv1. rewrite PTree.gss in Hv1. injection Hv1 as <-.
    destruct (tail_ok x ids _ _ _ _ _ _ _ _ v Hids Tl HB ltac:(apply PTree.gss)) as (E & K).
    apply K. apply (Hg bf fd S1 S2 _ _ _ _ _ S3 k Hk). unfold OW.slot_v. congruence.
  Qed.

  (* ---- allocate_object: the zeroing loop ---- *)
  Section AL.
  Variable gB : block.
  Hypothesis Hpool : Genv.find_symbol ge ObjSelf.POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol ge ObjSelf.GCO = Some gB.
  Hypothesis Hce : ObjSelf.cext ge OC.CE.
  Variable k : Z.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Notation ov := (OW.slot_v pool k).
  Notation ZB := (OC.ZB SO._i OC.RAW_ARR).
  Notation ZI := (OC.ZI SO._i).
  Lemma n_ix : SO._i <> SO._obj. Proof. RA.neq. Qed.
  Lemma zl : forall le m t le' m' out, exec_stmt function_entry2 ge empty_env le m (Sloop ZB ZI) t le' m' out ->
    forall n, le ! SO._i = Some (Vint (Int.repr n)) -> 0 <= n <= 80 -> le ! SO._obj = Some ov ->
    (n = 0 \/ GB pool (k * OW.OSZ + 136) (k * OW.OSZ + 136 + 4 * n) m) ->
    out = Out_normal /\ le' ! SO._obj = Some ov /\ FG k m'.
  Proof.
    intros le m t le' m' out H. remember (Sloop ZB ZI) as s eqn:Es. remember empty_env as e0 eqn:Ee.
    pose proof (OC.zbody ge pool gB Hpool HgB OC.CE Hce SO._obj k Hk SO._i n_ix OC.RAW_ARR OC.RAW_D ltac:(vm_compute; reflexivity) eq_refl ltac:(vm_compute; reflexivity)) as ZBD.
    pose proof (OC.zinc ge SO._obj SO._i n_ix) as ZIN.
    induction H; try discriminate Es; injection Es as E1 E2; subst; intros n Hi Hn Hx HG.
    - destruct (ZBD _ _ _ _ _ _ n H Hi Hn Hx) as [(_ & -> & _) | (-> & -> & -> & ->)]; [ inv H0 | ].
      inv H0. split; [ reflexivity | split; [ exact Hx | ] ]. destruct HG as [HG | HG]; [ discriminate HG | ]. replace (k * OW.OSZ + 456) with (k * OW.OSZ + 136 + 4 * 80) by lia. exact HG.
    - destruct (ZBD _ _ _ _ _ _ n H Hi Hn Hx) as [(Hn' & -> & -> & _) | (_ & -> & _)]; [ | inv H0 ].
      destruct (ZIN _ _ _ _ _ _ n H1 Hi ltac:(lia)) as (_ & _ & ->). inv H2.
    - destruct (ZBD _ _ _ _ _ _ n H Hi Hn Hx) as [(Hn' & -> & -> & Hs) | (_ & -> & _)]; [ | inv H0 ].
      destruct (ZIN _ _ _ _ _ _ n H1 Hi ltac:(lia)) as (-> & -> & _).
      apply (IHexec_stmt3 eq_refl eq_refl (n + 1)).
      + apply PTree.gss.
      + lia.
      + rewrite PTree.gso by (apply not_eq_sym; exact n_ix). exact Hx.
      + right. pose proof (gb_new _ _ _ _ _ Hs) as (V1 & N1). split; [ exact V1 | ]. intros o Ho. unfold OC.RAW_D in *.
        destruct (Z_lt_le_dec o (k * OW.OSZ + 136 + 4 * n)) as [L | L]; [ | apply N1; lia ].
        destruct HG as [-> | HG]; [ lia | ]. exact (proj2 (gb_store _ _ _ _ _ _ _ _ _ (I : nomany Mint32) Hs HG) o ltac:(lia)).
  Qed.
  End AL.
  (* the body up to the loop, the loop, the rest *)
  Lemma al_split : OC.sdrop 7 (fn_body SO.f_allocate_object) = Ssequence OC.ZLOOP OC.AR2.
  Proof. vm_compute. reflexivity. Qed.
  Theorem al_fresh : forall gB, Genv.find_symbol ge ObjSelf.POOL = Some pool -> Genv.find_symbol ge ObjSelf.GCO = Some gB -> ObjSelf.cext ge OC.CE ->
    gds SO._mtxf_identity -> FRS (Internal SO.f_allocate_object).
  Proof.
    intros gB Hpool HgB Hce Hmid m vargs t0 m' vres Hev k Hk Ev. assert (D7 : drops 7 (fn_body SO.f_allocate_object) = true) by (vm_compute; reflexivity). inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => change (fn_vars SO.f_allocate_object) with (@nil (ident * type)) in Ha; inv Ha end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    match goal with Ho : outcome_result_value ?o _ _ _ |- _ => rename Ho into Hor; destruct o as [ | | | [[w ty]|] ]; cbn in Hor; try contradiction Hor; try discriminate Hor end.
    destruct Hor as (_ & Hc). unfold OW.slot_v in Hc. apply ptr_cast in Hc. subst w.
    match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (drop_n 7 _ _ _ _ _ _ _ _ D7 Hb) as (lq & mq & tq & HR); clear Hb end.
    rewrite al_split in HR.
    apply RA.seq_inv in HR as [(ta & lea & ma & tb & HA & HB) | (HA & _)].
    2: { exfalso. revert HA. intros HA.
      refine (proj2 (proj2 (sw_walk ge empty_env (fun _ => True) (fun _ => True) (fun _ => False) (fun _ _ => true) (fun _ _ => true) any_call (fun _ => false)
        ltac:(intros; exact I) ltac:(intros; exact I) ltac:(intros; split; exact I) ltac:(intros; discriminate) _ _ _ _ _ _ _ _ HA eq_refl _ I I))). vm_compute. reflexivity. }
    (* the object at the loop's start *)
    assert (T2 : tl_chk SO._obj [SO._mtxf_identity] OC.AR2 = true) by (vm_compute; reflexivity).
    pose proof (gds_cons _ _ Hmid gds_nil) as Hids.
    assert (Ox : lea ! SO._obj = lq ! SO._obj).
    { exact (proj1 (proj2 (sw_walk ge empty_env (fun _ => True) (fun le => le ! SO._obj = lq ! SO._obj) (fun _ => True) (fun x _ => negb (Pos.eqb x SO._obj)) (fun _ _ => true) (fun _ _ _ => false) (fun _ => true)
        ltac:(intros id a leA mA u Hs HP _ _; apply negb_true_iff, Pos.eqb_neq in Hs; cbv beta in HP |- *; rewrite PTree.gso by congruence; exact HP)
        ltac:(intros; exact I) ltac:(intros; discriminate) ltac:(intros; exact I) _ _ _ _ _ _ _ _ HA eq_refl ltac:(vm_compute; reflexivity) eq_refl I))). }
    destruct (lq ! SO._obj) as [v |] eqn:Lv.
    2: { exfalso. (* an unset object cannot be returned *)
      refine (proj2 (proj2 (sw_walk ge empty_env (fun _ => True) (fun le => le ! SO._obj = None) (fun _ => False) (fun x _ => negb (Pos.eqb x SO._obj)) (fun _ _ => true) (fun o _ _ => match o with Some _ => false | None => true end) (is_o SO._obj)
        ltac:(intros id a leA mA u Hs HP _ _; apply negb_true_iff, Pos.eqb_neq in Hs; cbv beta in HP |- *; rewrite PTree.gso by congruence; exact HP)
        ltac:(intros; exact I)
        ltac:(intros optid a al leA mA tA leB mB outA Hs HP Hx _; destruct optid; [ discriminate Hs | ]; inv Hx; split; [ exact I | exact HP ])
        ltac:(intros a leA mA u Hs HP _ He; unfold is_o in Hs; destruct a; try discriminate Hs; apply Pos.eqb_eq in Hs; subst; apply RA.ev_temp in He; congruence)
        _ _ _ _ _ _ _ _ HB eq_refl _ Ox I))). vm_compute. reflexivity. }
    destruct (tail_ok SO._obj [SO._mtxf_identity] OC.AR2 lea ma tb _ _ _ _ v Hids T2 HB Ox) as (Ew & K). subst v. apply K.
    unfold OC.ZLOOP in HA. apply RA.seq_inv in HA as [(tc & lec & mc & td & HC & HD) | (HA & N)]; [ | apply RA.set_inv in HA as (? & _ & _ & _ & E); destruct (N E) ].
    apply RA.set_inv in HC as (vi & Hvi & -> & -> & _). apply RA.ev_const in Hvi. subst vi.
    refine (proj2 (proj2 (zl gB Hpool HgB Hce k Hk _ _ _ _ _ _ HD 0 _ _ _ (or_introl eq_refl)))); [ apply PTree.gss | lia | rewrite PTree.gso by (apply not_eq_sym; exact n_ix); exact Lv ].
  Qed.
End GD.

(* ---- the spawn tree ---- *)
Section TREE.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Lemma gds_of : forall q fid f, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) -> GDS G (Internal f) -> gds G fid.
  Proof. intros q fid f LO Hdm Hs b fd Hsy Hff. rewrite (NV.pin lp _ _ _ _ _ LO Hdm Hsy Hff). exact Hs. Qed.
  Lemma frs_of : forall pool q fid f, linkorder q lp -> (prog_defmap q) ! fid = Some (Gfun (Internal f)) -> FRS G pool (Internal f) -> frs G pool fid.
  Proof. intros pool q fid f LO Hdm Hs b fd Hsy Hff. rewrite (NV.pin lp _ _ _ _ _ LO Hdm Hsy Hff). exact Hs. Qed.
  Let LO_mu := linked12_LO_math lp H12.
  Let LO_sc := linked12_LO_surf lp H12.
  Let LO_so := linked12_LO_spawn_object lp H12.
  Let LO_oh := linked12_LO_object_helpers lp H12.
  Let LO_gn := linked12_LO_graph_node lp H12.
  Let LO_mem := linked12_LO_memory lp H12.
  Notation c0 := (gds_cons G _ _).
  Notation n0 := (gds_nil G).
  Ltac gd LO l := refine (gds_of _ _ _ LO _ (gd_body G _ _ l _)); vm_compute; reflexivity.
  Lemma g_v3fset : gds G math_util._vec3f_set. Proof. gd LO_mu (gds_nil G). Qed.
  Lemma g_v3fcopy : gds G math_util._vec3f_copy. Proof. gd LO_mu (gds_nil G). Qed.
  Lemma g_v3scopy : gds G math_util._vec3s_copy. Proof. gd LO_mu (gds_nil G). Qed.
  Lemma g_mid : gds G SO._mtxf_identity. Proof. gd LO_mu (gds_nil G). Qed.
  Lemma g_s2v : gds G OH._segmented_to_virtual. Proof. gd LO_mem (gds_nil G). Qed.
  Lemma g_ffl : gds G SC._find_floor_from_list. Proof. gd LO_sc (gds_nil G). Qed.
  Lemma g_ff : gds G SC._find_floor. Proof. gd LO_sc (c0 g_ffl n0). Qed.
  Lemma g_snap : gds G SO._snap_object_to_floor. Proof. gd LO_so (c0 g_ff n0). Qed.
  Lemma g_ocp : gds G OH._obj_copy_pos. Proof. gd LO_oh (gds_nil G). Qed.
  Lemma g_oca : gds G OH._obj_copy_angle. Proof. gd LO_oh (gds_nil G). Qed.
  Lemma g_ocpa : gds G OH._obj_copy_pos_and_angle. Proof. gd LO_oh (c0 g_ocp (c0 g_oca n0)). Qed.
  Lemma g_goi : gds G OH._geo_obj_init. Proof. gd LO_gn (c0 g_v3fset (c0 g_v3fcopy (c0 g_v3scopy n0))). Qed.

  Variable pool : block.
  Hypothesis Hp : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Lemma f_alloc : frs G pool SO._allocate_object.
  Proof using H12 Hp.
    refine (frs_of pool _ _ _ LO_so _ _); [ vm_compute; reflexivity | ].
    destruct OC.dm_gco as (gd & Hdm). destruct (linkorder_resolves_symbol lp SO.prog _ gd LO_so Hdm) as (gB & HgB).
    exact (al_fresh G pool gB Hp HgB (ObjAlloc.cenv_of lp _ LO_so) g_mid).
  Qed.
  Lemma f_create : frs G pool OH._create_object.
  Proof using H12 Hp.
    refine (frs_of pool _ _ _ LO_so _ (fr_body G pool SO.f_create_object 3 SO._obj SO._t'1 SO._allocate_object [SO._snap_object_to_floor] eq_refl _ _ _ (c0 g_snap n0) f_alloc)); vm_compute; reflexivity.
  Qed.
  Lemma f_soao : frs G pool OH._spawn_object_at_origin.
  Proof using H12 Hp.
    refine (frs_of pool _ _ _ LO_oh _ (fr_body G pool OH.f_spawn_object_at_origin 1 OH._obj OH._t'2 OH._create_object [OH._geo_obj_init] eq_refl _ _ _ (c0 g_goi n0) f_create)); vm_compute; reflexivity.
  Qed.
  Theorem f_spawn : FRS G pool (Internal OH.f_spawn_object).
  Proof using H12 Hp.
    refine (fr_body G pool OH.f_spawn_object 0 OH._obj OH._t'1 OH._spawn_object_at_origin [OH._obj_copy_pos_and_angle] eq_refl _ _ _ (c0 g_ocpa n0) f_soao); vm_compute; reflexivity.
  Qed.
End TREE.
