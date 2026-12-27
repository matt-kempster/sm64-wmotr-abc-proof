(* ======================================================================= *)
(* WallStay.v -- Mario's wall tests give his x and z back when every wall    *)
(* in the point's cell is passed by (WallOff.smiss).                        *)
(*   near_cell, entry_cell   the strip and the entry point lie in the cells  *)
(*                 HoldMore's walls_off names                               *)
(*   clean         no wall of the point's cell pushes it                     *)
(*   strip_clean, entry_clean    clean, from HoldMore.walls_off              *)
(*   f32_stay      f32_find_wall_collision returns 0, pos is unchanged       *)
(*   f32_stay3     the same, x, y and z in three blocks                      *)
(*   res_stay      resolve_and_return_wall_collisions returns NULL, same     *)
(*   grid          the point is inside the partition (strip and entry are)   *)
(*   fwc           find_wall_collisions itself, from WallMiss.walls_miss     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario.
From SM64.Proofs Require Import MarioModel.MathGeomGated.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight WallList.
From SM64.Proofs.WMotRRequiresA Require GeoVals.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat WallOff HoldMore.
From SM64.Proofs.WMotRRequiresA.Unwired Require WallMiss.
Import ListNotations.
Module SC := surface_collision.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. the cell of a point ---- *)
Definition cell_of (x z : float32) : option Z :=
  match ycast (Vsingle x), ycast (Vsingle z) with
  | Vint X, Vint Z => Some (wcell ((Int.signed Z + 8192) / 1024) ((Int.signed X + 8192) / 1024))
  | _, _ => None end.
Lemma div_is : forall a q, q * 1024 <= a < (q + 1) * 1024 -> a / 1024 = q.
Proof. intros a q H. symmetry. apply (Z.div_unique a 1024 q (a - q * 1024)); lia. Qed.
Lemma near_cell : forall x z, near x z = true -> cell_of x z = Some C_STRIP.
Proof.
  intros x z H. unfold near in H. apply andb_prop in H as (A & B).
  destruct (btw_cast 3500 3870 x ltac:(lia) ltac:(lia) A) as (X & EX & RX). destruct (btw_cast 4480 4840 z ltac:(lia) ltac:(lia) B) as (Z & EZ & RZ).
  unfold cell_of. rewrite EX, EZ, (div_is _ 12), (div_is _ 11) by lia. reflexivity.
Qed.
Lemma entry_cell : forall x z, at_entry x z = true -> cell_of x z = Some C_ENTRY.
Proof.
  intros x z H. unfold at_entry in H. apply andb_prop in H as (A & B). apply feq_btw in A, B.
  destruct (btw_cast (-67) (-67) x ltac:(lia) ltac:(lia) A) as (X & EX & RX). destruct (btw_cast (-16) (-16) z ltac:(lia) ltac:(lia) B) as (Z & EZ & RZ).
  unfold cell_of. rewrite EX, EZ, (div_is _ 7), (div_is _ 7) by lia. reflexivity.
Qed.

(* the point is inside the partition's square *)
Definition grid (x z : float32) : Prop := exists X Z, ycast (Vsingle x) = Vint X /\ ycast (Vsingle z) = Vint Z
  /\ -8192 < Int.signed X < 8192 /\ -8192 < Int.signed Z < 8192.
Lemma near_grid : forall x z, near x z = true -> grid x z.
Proof.
  intros x z H. unfold near in H. apply andb_prop in H as (A & B).
  destruct (btw_cast 3500 3870 x ltac:(lia) ltac:(lia) A) as (X & EX & RX). destruct (btw_cast 4480 4840 z ltac:(lia) ltac:(lia) B) as (Z & EZ & RZ).
  exists X, Z. repeat (split; [ assumption | ]). lia.
Qed.
Lemma entry_grid : forall x z, at_entry x z = true -> grid x z.
Proof.
  intros x z H. unfold at_entry in H. apply andb_prop in H as (A & B). apply feq_btw in A, B.
  destruct (btw_cast (-67) (-67) x ltac:(lia) ltac:(lia) A) as (X & EX & RX). destruct (btw_cast (-16) (-16) z ltac:(lia) ltac:(lia) B) as (Z & EZ & RZ).
  exists X, Z. repeat (split; [ assumption | ]). lia.
Qed.
Lemma ycast_sem : forall x X m v, ycast (Vsingle x) = Vint X -> sem_cast (Vsingle x) tfloat tshort m = Some v -> v = Vint (Int.repr (Int.signed X)).
Proof.
  intros x X m v H C. unfold ycast in H. change (match Float32.to_int x with Some i => Some (Vint (Int.sign_ext 16 i)) | None => None end = Some v) in C. destruct (Float32.to_int x) as [i|]; [ | discriminate C ]. injection H as <-. injection C as <-.
  rewrite Int.repr_signed, Int.sign_ext_idem by lia. reflexivity.
Qed.

(* ---- 2. no wall pushes the point ---- *)
Definition clean (ge : genv) (m : mem) (x y z r : float32) : Prop :=
  forall c hd s, cell_of x z = Some c -> wall_hd ge m c hd -> on_list m hd s -> smiss m s x y z r.
Lemma strip_clean : forall ge m v x y z r, walls_off ge m v -> near x z = true -> F32 y = true -> F32 r = true ->
  Float32.cmp Cle r f50 = true -> clean ge m x y z r.
Proof.
  intros ge m v x y z r (W & _) N Fy Fr Hr c hd s C H O. rewrite (near_cell _ _ N) in C. injection C as <-.
  exact (W hd s x y z r H O N Fy Fr Hr).
Qed.
Lemma entry_clean : forall ge m v x y z r, walls_off ge m v -> v_unl v = true -> v_lids v <> [] -> entry v = true ->
  at_entry x z = true -> Float32.cmp Cge y (fi 2500) = true -> F32 y = true -> F32 r = true -> Float32.cmp Cle r f50 = true -> clean ge m x y z r.
Proof.
  intros ge m v x y z r (_ & W & _) U L En N Hy Fy Fr Hr c hd s C H O. rewrite (entry_cell _ _ N) in C. injection C as <-.
  exact (W U L En hd s x y z r H O (andb_true_intro (conj N Hy)) Fy Fr Hr).
Qed.

(* floats: a finite one is not over itself, nor over itself plus 0..60 *)
Lemma cle_refl : forall y, F32 y = true -> Float32.cmp Cle y y = true.
Proof. intros y F. apply (WallOff.cmp_R Cle); [ exact F | exact F | right; reflexivity ]. Qed.
Lemma add_up : forall lo hi y o, Z.abs lo <= 20000 -> Z.abs hi <= 20000 -> btw lo hi y = true -> btw 0 60 o = true -> Float32.cmp Cle y (Float32.add y o) = true.
Proof.
  intros lo hi y o A B Hy Ho. destruct (WallOff.btw_iin _ _ _ A B Hy) as (_ & _ & By & _). destruct (WallOff.btw_iin 0 60 o ltac:(lia) ltac:(lia) Ho) as (_ & _ & Bo & _).
  destruct (WallOff.btw_v 0 60 o ltac:(lia) ltac:(lia) Ho) as (_ & Ro & _).
  destruct (WallOff.add_v 15 y o ltac:(unfold WallOff.kr; lia) ltac:(unfold WallOff.kr; lia) By Bo) as ((Fs & _) & V).
  apply (WallOff.cmp_R Cle); [ exact (proj1 By) | exact Fs | ]. rewrite V.
  eapply Rle_trans; [ | apply (WallOff.rnd_mono (Binary.B2R 24 128 y)); lra ].
  right. symmetry. apply Generic_fmt.round_generic; [ apply Generic_fmt.valid_rnd_N | apply Binary.generic_format_B2R ].
Qed.

(* the partition arrays are old blocks, and the wall lists are made of them *)
Definition lists_ok (ge : genv) (m : mem) : Prop :=
  (forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp -> Mem.valid_block m bp)
  /\ (forall c hd, 0 <= c <= Ptrofs.max_unsigned -> wall_hd ge m c hd -> wf_list m (fun _ => False) hd).
Definition none : reg := fun _ _ => False.
Lemma none_ld : forall m m' ch b z, fr none m m' -> Mem.valid_block m b -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros m m' ch b z H V. apply (fr_load none _ _ _ _ _ H V). intros i _ []. Qed.
Lemma rd_wf_valid : forall m b o w, rd_wf m b o = Some w -> Mem.valid_block m b.
Proof.
  intros m b o w H. unfold rd_wf in H. rewrite CM.load_eq in H. destruct (Mem.load Mint16signed m b (o + 6)) as [v|] eqn:L; [ | discriminate H ].
  apply Mem.load_valid_access in L. destruct L as (P & _). eapply Mem.perm_valid_block. apply (P (o + 6)). cbn [size_chunk]. lia.
Qed.
Lemma smiss_new : forall m m' s x y z r, fr none m m' -> smiss m s x y z r -> smiss m' s x y z r.
Proof.
  intros m m' s x y z r H S b o E. destruct (S b o E) as (R & w & W & J). split; [ exact R | ]. exists w. split; [ | exact J ].
  pose proof (rd_wf_valid _ _ _ _ W) as V. unfold rd_wf in *. rewrite !CM.load_eq in *. rewrite !(none_ld _ _ _ _ _ H V). exact W.
Qed.
Lemma cell_rg : forall x z c, grid x z -> cell_of x z = Some c -> 0 <= c <= Ptrofs.max_unsigned.
Proof.
  intros x z c (X & Z & EX & EZ & RX & RZ) E. unfold cell_of in E. rewrite EX, EZ in E. injection E as <-. unfold wcell.
  assert (A : 0 <= (Int.signed X + 8192) / 1024 < 16) by (split; [ apply Z.div_pos | apply Z.div_lt_upper_bound ]; lia).
  assert (B : 0 <= (Int.signed Z + 8192) / 1024 < 16) by (split; [ apply Z.div_pos | apply Z.div_lt_upper_bound ]; lia).
  change Ptrofs.max_unsigned with 4294967295. lia.
Qed.
Lemma clean_new : forall ge m m' x y z r, grid x z -> fr none m m' -> lists_ok ge m -> clean ge m x y z r -> clean ge m' x y z r.
Proof.
  intros ge m m' x y z r Gr H (V & WL) C c hd s Ec (id & bp & I & Hs & L) O.
  rewrite (none_ld _ _ _ _ _ H (V _ _ I Hs)) in L. assert (Wh : wall_hd ge m c hd) by (exists id, bp; auto).
  apply (smiss_new _ _ _ _ _ _ _ H). apply (C c hd s Ec Wh). refine (on_list_back m _ hd (WL _ _ (cell_rg _ _ _ Gr Ec) Wh) m' s _ O).
  eapply Mem.unchanged_on_implies; [ exact (proj2 H) | ]. intros b i (Vb & _) _. split; [ exact Vb | intros [] ].
Qed.

(* ---- 3. the two callers of find_wall_collisions ---- *)
Definition wcd : type := Tstruct SC._WallCollisionData noattr.
Section STAY.
Variable ge : genv.
Hypothesis HC : cenv_has ge.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Definition numcalls : reg := fun b _ => Genv.find_symbol ge SC._gNumCalls = Some b.

Hypothesis Rfl : resolves_to ge SC._find_wall_collisions_from_list SC.f_find_wall_collisions_from_list.
Hypothesis Hnc : exists bn, Genv.find_symbol ge SC._gNumCalls = Some bn.
Lemma r200 : forall r, Float32.cmp Cle r f50 = true -> Float32.cmp Cgt r WallMiss.c200 = false.
Proof.
  intros r H. destruct (Binary.is_finite 24 128 r) eqn:F.
  - destruct (Float32.cmp Cgt r WallMiss.c200) eqn:G; [ | reflexivity ]. exfalso.
    assert (A : Float32.cmp Cle f50 WallMiss.c200 = true) by (vm_compute; reflexivity).
    apply (cmp_R Cle) in H; [ | exact F | reflexivity ]. apply (cmp_R Cgt) in G; [ | exact F | reflexivity ]. apply (cmp_R Cle) in A; [ | reflexivity | reflexivity ]. lra.
  - destruct r as [ s | [] | s pl e | s mm e B ]; first [ discriminate F | discriminate H | reflexivity ].
Qed.
Lemma bsh : forall a b c d x g e1 e2 h f1 f2 : bool, a || b || c || d || negb x && g && e1 || negb x && negb g && e2
    || negb (negb x) && h && f1 || negb (negb x) && negb h && f2 = true ->
  a || b || c || d || negb x && (if g then e1 else e2) || x && (if h then f1 else f2) = true.
Proof. intros [] [] [] [] [] [] [] [] [] [] []; cbn; intro H; first [ reflexivity | exact H ]. Qed.
Lemma smiss_wmiss : forall m b o x y z r, smiss m (Vptr b o) x y z r -> WallMiss.wmiss m b o x y z r /\ Mem.valid_block m b.
Proof.
  intros m b o x y z r S. destruct (S b o eq_refl) as (R & w & W & J). split; [ | exact (rd_wf_valid _ _ _ _ W) ]. constructor; [ exact R | ].
  unfold rd_wf in W. rewrite !CM.load_eq in W.
  repeat match type of W with match ?f ?A with Some _ => _ | None => None end = Some _ => destruct A as [[]|] eqn:?; try discriminate W; cbn [vi fs] in W end.
  injection W as <-. unfold rej, xproj, some_edge, some_xedge in J. cbn [w_lo w_hi w_fl w_nx w_ny w_nz w_oo w_y1 w_z1 w_y2 w_z2 w_y3 w_z3 w_x1 w_x2 w_x3] in J.
  do 16 eexists. repeat (split; [ first [ reflexivity | eassumption ] | ]).
  apply bsh in J. exact J.
Qed.
Lemma wf_new : forall m m' bd hd, fr none m m' -> ~ Mem.valid_block m bd -> wf_list m (fun _ => False) hd -> wf_list m' (eq bd) hd.
Proof.
  intros m m' bd hd H N W. induction W as [ | bn on nx V _ L W IH ]; [ constructor | ].
  apply wf_cons with (nx := nx); [ exact (fr_valid _ _ _ _ H V) | intros ->; exact (N V) | | exact IH ].
  cbn [Mem.loadv] in L |- *. rewrite (none_ld _ _ _ _ _ H V). exact L.
Qed.
(* a search that hits nothing: 0, and only numWalls and gNumCalls change.
   mm is m plus the caller's fresh record bd *)
Lemma fwc : forall m mm bd x y0 z oy r t m' vr, fr none m mm -> ~ Mem.valid_block m bd -> lists_ok ge m -> grid x z -> clean ge m x (Float32.add y0 oy) z r ->
  Mem.load Mfloat32 mm bd 0 = Some (Vsingle x) -> Mem.load Mfloat32 mm bd 4 = Some (Vsingle y0) ->
  Mem.load Mfloat32 mm bd 8 = Some (Vsingle z) -> Mem.load Mfloat32 mm bd 12 = Some (Vsingle oy) ->
  Mem.load Mfloat32 mm bd 16 = Some (Vsingle r) -> Float32.cmp Cgt r WallMiss.c200 = false ->
  eval_funcall function_entry2 ge mm (Internal SC.f_find_wall_collisions) [Vptr bd (Ptrofs.repr 0)] t m' vr ->
  vr = Vint (Int.repr 0) /\ fr (fun b i => b = bd /\ 22 <= i < 24 \/ numcalls b i) mm m'.
Proof using All.
  intros m mm bd x y0 z oy r t m' vr F0 NF LO Gr CL L0 L4 L8 L12 L16 Hr EV. destruct Hnc as (bn & Sn).
  pose proof (clean_new _ _ _ _ _ _ _ Gr F0 LO CL) as CL'. pose proof (fun c => cell_rg x z c Gr) as Rg. destruct Gr as (X & Z & EX & EZ & RX & RZ).
  edestruct (WallMiss.walls_miss ge HC Hcenv) with (bnc := bn) (bd := bd) (od := Ptrofs.repr 0) (m := mm) (x := x) (y0 := y0) (z := z) (oy := oy) (r := r)
    (vx := Int.signed X) (vz := Int.signed Z) (t := t) (m' := m') (vr := vr) as (-> & m1 & v & S1 & S2);
    try (change (u (Ptrofs.repr 0)) with 0; cbn [Z.add]); try eassumption.
  all: try (intros mx w C; first [ exact (ycast_sem _ _ _ _ EX C) | exact (ycast_sem _ _ _ _ EZ C) ]).
  all: try (unfold Ptrofs.max_unsigned; change Ptrofs.modulus with 4294967296; lia).
  - intros id bp hd I Sp L. destruct LO as (V & WL). pose proof (V id bp I Sp) as Vp. split; [ intros ->; exact (NF Vp) | ].
    replace (384 * WallMiss.cell (Int.signed Z) + 24 * WallMiss.cell (Int.signed X) + 16)
      with (wcell ((Int.signed Z + 8192) / 1024) ((Int.signed X + 8192) / 1024)) in L by (unfold wcell, WallMiss.cell; lia).
    assert (Ec : cell_of x z = Some (wcell ((Int.signed Z + 8192) / 1024) ((Int.signed X + 8192) / 1024))) by (unfold cell_of; rewrite EX, EZ; reflexivity).
    assert (Wm : wall_hd ge mm (wcell ((Int.signed Z + 8192) / 1024) ((Int.signed X + 8192) / 1024)) hd) by (exists id, bp; auto).
    assert (W0 : wall_hd ge m (wcell ((Int.signed Z + 8192) / 1024) ((Int.signed X + 8192) / 1024)) hd).
    { exists id, bp. split; [ exact I | split; [ exact Sp | ] ]. rewrite <- (none_ld _ _ _ _ _ F0 Vp). exact L. }
    pose proof (Rg _ Ec) as Rc. split; [ exact (wf_new _ _ _ _ F0 NF (WL _ _ Rc W0)) | split ].
    + intros b o O ->. assert (O0 : on_list m hd (Vptr bd o)).
      { refine (on_list_back m _ hd (WL _ _ Rc W0) mm _ _ O). eapply Mem.unchanged_on_implies; [ exact (proj2 F0) | ]. intros b i (Vb & _) _. split; [ exact Vb | intros [] ]. }
      exact (NF (proj2 (smiss_wmiss _ _ _ _ _ _ _ (CL _ _ _ Ec W0 O0)))).
    + intros s O b o ->. exact (proj1 (smiss_wmiss _ _ _ _ _ _ _ (CL' _ _ _ Ec Wm O))).
  - split; [ reflexivity | ]. eapply fr_trans.
    + eapply fr_store; [ exact S1 | ]. intros i Hi. left. split; [ reflexivity | ]. cbn [size_chunk] in Hi. change (u (Ptrofs.repr 0)) with 0 in Hi. lia.
    + eapply fr_store; [ exact S2 | ]. intros i _. right. exact Sn.
Qed.
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Lemma Rfw' : forall b fd, Genv.find_symbol ge SC._find_wall_collisions = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  fd = Internal SC.f_find_wall_collisions.
Proof. intros b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (Rfw _ _ S F). Qed.

Section COL.
Variables (C : ident) (e : env) (bF : block).
Hypothesis He : e ! C = Some (bF, wcd).
Lemma col_lv : forall le m f ty b o bf d, field_offset ge f wcd_members = OK (d, Full) ->
  eval_lvalue ge e le m (Efield (Evar C wcd) f ty) b o bf -> b = bF /\ o = Ptrofs.repr d /\ bf = Full.
Proof.
  intros le m f ty b o bf d F H. unfold wcd in *.
  destruct (GeoVals.loc_fld_lv ge _ _ _ _ _ _ _ _ _ _ _ _ _ d He (fun co Hc => wcd_ofs ge co f d HC Hc F) H) as (-> & -> & ->).
  rewrite Ptrofs.add_zero_l. auto.
Qed.
Lemma col_set : forall x f ty ch d (Q : post) L m, field_offset ge f wcd_members = OK (d, Full) -> 0 <= d < 40 -> access_mode ty = By_value ch ->
  (forall v, Mem.load ch m bF d = Some v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x (Efield (Evar C wcd) f ty)) Q L m.
Proof.
  intros x f ty ch d Q L m F Rd AM H le t le' m' out A X. inv X. exists (up x v L). split; [ apply agree_up; exact A | ].
  match goal with K : eval_expr _ _ _ _ _ _ |- _ => inv K end.
  match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (col_lv _ _ _ _ _ _ _ _ F K) as (-> & -> & ->) end.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end;
    match goal with K : access_mode _ = _ |- _ => cbn [typeof] in K; rewrite AM in K; try discriminate K; injection K as <- end.
  apply H. match goal with K : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in K; rewrite Ptrofs.unsigned_repr in K by num; exact K end.
Qed.
Lemma col_asg : forall f ty a2 ch d (Q : post) L m, field_offset ge f wcd_members = OK (d, Full) -> 0 <= d < 40 -> access_mode ty = By_value ch ->
  evP ge e m L a2 (fun v2 => cst m v2 (typeof a2) ty (fun v => forall m', Mem.store ch m bF d v = Some m' -> Q Out_normal L m')) ->
  wp ge e (Sassign (Efield (Evar C wcd) f ty) a2) Q L m.
Proof.
  intros f ty a2 ch d Q L m F Rd AM H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (col_lv _ _ _ _ _ _ _ _ F E1) as (-> & -> & ->) end.
  lazymatch goal with E2 : eval_expr _ _ _ _ _ _, K : sem_cast _ _ _ _ = Some _ |- _ =>
    pose proof (proj1 (ev_ok ge Hcenv e _ L _ A) _ _ E2 _ H) as K2; cbv beta in K2; cbn [typeof] in K; pose proof (cst_ok _ _ _ _ _ _ K K2) as K3 end.
  cbv beta in K3. match goal with K : assign_loc _ _ _ _ _ _ _ _ |- _ => inv K end;
    match goal with K : access_mode _ = _ |- _ => cbn [typeof] in K; rewrite AM in K; try discriminate K; injection K as <- end.
  apply K3. match goal with K : Mem.storev _ _ _ _ = _ |- _ => cbn [Mem.storev] in K; rewrite Ptrofs.unsigned_repr in K by num; exact K end.
Qed.
End COL.

Ltac fcast := let v := fresh "v" in let E := fresh "E" in intros v E;
  lazymatch type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-; evs.
Ltac keepst S := match type of S with Mem.store Mfloat32 _ ?b ?z (Vsingle ?f) = Some ?m' =>
    assert (Mem.load Mfloat32 m' b z = Some (Vsingle f)) by exact (Mem.load_store_same _ _ _ _ _ _ S) | _ => idtac end; carry S.
(* collision.f = a *)
Ltac casg He d := eapply (col_asg _ _ _ He _ _ _ _ d); [ reflexivity | lia | reflexivity | evs ];
  try fcast; let m1 := fresh "mc" in let S := fresh "S" in intros m1 S; keepst S.
Ltac cset He d := eapply (col_set _ _ _ He _ _ _ _ d); [ reflexivity | lia | reflexivity | ];
  let v := fresh "v" in let E := fresh "E" in intros v E;
  match goal with K : Mem.load _ ?m ?b ?z = Some _ |- _ => match type of E with Mem.load _ m b z = _ => rewrite K in E; injection E as <- end end; evs.

Variables (m : mem) (b : block) (o : Z) (x y z oy r : float32).
Hypothesis Ho : 0 <= o <= 1000000.
Hypothesis Lx : Mem.load Mfloat32 m b o = Some (Vsingle x).
Hypothesis Ly : Mem.load Mfloat32 m b (o + 4) = Some (Vsingle y).
Hypothesis Lz : Mem.load Mfloat32 m b (o + 8) = Some (Vsingle z).
Hypothesis Hr : Float32.cmp Cle r f50 = true.
Hypothesis LO : lists_ok ge m.
Hypothesis Gn : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> Mem.valid_block m bn /\ bn <> b.
Hypothesis Gr : grid x z.
Hypothesis CL : clean ge m x (Float32.add y oy) z r.

(* pos keeps its three values; besides it only gNumCalls may change *)
Definition stays (m' : mem) : Prop :=
  fr (fun b' i => b' = b /\ o <= i < o + 12 \/ numcalls b' i) m m'
  /\ Mem.load Mfloat32 m' b o = Some (Vsingle x) /\ Mem.load Mfloat32 m' b (o + 4) = Some (Vsingle y)
  /\ Mem.load Mfloat32 m' b (o + 8) = Some (Vsingle z).

Lemma vb : Mem.valid_block m b.
Proof using Lx. apply Mem.load_valid_access in Lx. destruct Lx as (P & _). eapply Mem.perm_valid_block. apply (P o). cbn [size_chunk]. lia. Qed.

(* the call, from a memory that differs from m in the local only *)
Lemma the_call : forall mA mm bF t m1 vr, Mem.alloc m 0 (sizeof ge wcd) = (mA, bF) -> fr (fun b' _ => ~ Mem.valid_block m b') mA mm ->
  Mem.load Mfloat32 mm bF 0 = Some (Vsingle x) -> Mem.load Mfloat32 mm bF 4 = Some (Vsingle y) -> Mem.load Mfloat32 mm bF 8 = Some (Vsingle z) ->
  Mem.load Mfloat32 mm bF 12 = Some (Vsingle oy) -> Mem.load Mfloat32 mm bF 16 = Some (Vsingle r) ->
  eval_funcall function_entry2 ge mm (Internal SC.f_find_wall_collisions) [Vptr bF (Ptrofs.repr 0)] t m1 vr ->
  vr = Vint (Int.repr 0) /\ fr (fun b' i => numcalls b' i \/ ~ Mem.valid_block m b') m m1
  /\ Mem.load Mfloat32 m1 bF 0 = Some (Vsingle x) /\ Mem.load Mfloat32 m1 bF 4 = Some (Vsingle y) /\ Mem.load Mfloat32 m1 bF 8 = Some (Vsingle z).
Proof using HC Hcenv Rfl Hnc Hr LO Gn Gr CL.
  intros mA mm bF t m1 vr Al Fm L0 L4 L8 L12 L16 EV.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (F0 : fr none m mm).
  { apply fr_new. eapply fr_trans; [ eapply fr_alloc; exact Al | ]. eapply fr_impl; [ | exact Fm ]. intros b' i _ N. right. exact N. }
  destruct (fwc _ _ _ _ _ _ _ _ _ _ _ F0 NF LO Gr CL L0 L4 L8 L12 L16 (r200 _ Hr) EV) as (-> & F1).
  split; [ reflexivity | ]. split.
  { eapply fr_trans; [ eapply fr_impl; [ | exact F0 ]; intros ? ? _ [] | ]. eapply fr_impl; [ | exact F1 ].
    intros b' i _ [(-> & _) | N]; [ right; exact NF | left; exact N ]. }
  assert (K : forall d v, 0 <= d <= 8 -> Mem.load Mfloat32 mm bF d = Some v -> Mem.load Mfloat32 m1 bF d = Some v).
  { intros d v Rd L. apply (fr_keep _ _ _ _ _ _ _ F1 L). cbn [size_chunk]. intros i Hi [(_ & Q) | N]; [ lia | ]. exact (NF (proj1 (Gn _ N))). }
  split; [ apply K; [ lia | exact L0 ] | split; apply K; first [ lia | assumption ] ].
Qed.

Lemma the_end : forall mA bF m1 m4 mf, Mem.alloc m 0 (sizeof ge wcd) = (mA, bF) -> fr (fun b' i => numcalls b' i \/ ~ Mem.valid_block m b') m m1 ->
  fr (fun b' i => b' = b /\ o <= i < o + 12) m1 m4 -> Mem.free_list m4 [(bF, 0, sizeof ge wcd)] = Some mf ->
  Mem.load Mfloat32 m4 b o = Some (Vsingle x) -> Mem.load Mfloat32 m4 b (o + 4) = Some (Vsingle y) -> Mem.load Mfloat32 m4 b (o + 8) = Some (Vsingle z) ->
  stays mf.
Proof using Lx.
  intros mA bF m1 m4 mf Al F1 F2 Hf A B D. assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (Nb : bF <> b) by (intros ->; exact (NF vb)). apply fr_frees in Hf. cbn [map fst] in Hf. split.
  - apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F1 ] | eapply fr_trans; [ eapply fr_impl; [ | exact F2 ] | eapply fr_impl; [ | exact Hf ] ] ].
    + intros b' i _ [N | N]; [ left; right; exact N | right; exact N ].
    + intros b' i _ N. left. left. exact N.
    + intros b' i _ [<- | []]. right. exact NF.
  - split; [ | split ]; (eapply fr_keep; [ exact Hf | eassumption | intros i _ [E | []]; exact (Nb E) ]).
Qed.

Ltac prep bF mA Al NF Vb Nb Nb' Ax Ay Az := match goal with A1 : Mem.alloc m 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end;
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al); pose proof vb as Vb;
  assert (Nb : bF <> b) by (intros ->; exact (NF Vb)); assert (Nb' : b <> bF) by congruence;
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Lx) as Ax; pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Ly) as Ay;
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ Lz) as Az.
Ltac pst := let m1 := fresh "mp" in let S := fresh "S" in split; [ reflexivity | ]; evs; try fcast; intros m1 S; ofs S; keepst S.

Theorem f32_stay : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
    [Vptr b (Ptrofs.repr o); Vptr b (Ptrofs.repr (o + 4)); Vptr b (Ptrofs.repr (o + 8)); Vsingle oy; Vsingle r] t m' vr ->
  vr = Vint (Int.repr 0) /\ stays m'.
Proof using All.
  intros t m' vr H. fstartv SC.f_f32_find_wall_collision. prep bF mA Al NF Vb Nb Nb' Ax Ay Az.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (He : e ! SC._collision = Some (bF, wcd)) by apply PTree.gss. assert (Hg : e ! SC._find_wall_collisions = None) by reflexivity.
  stp. stp. stp. casg He 12. stp. casg He 16.
  stp. stp. stp. ldk. evs. casg He 0. stp. stp. stp. ldk. evs. casg He 4. stp. stp. stp. ldk. evs. casg He 8.
  stp. casg He 22.
  stp. stp. stp. try rewrite He. evs. callee Rfw' m1 EV. evs. stp.
  eapply the_call in EV as (-> & F1 & B0 & B4 & B8); [ | exact Al | | eassumption .. ].
  2: { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; assumption. }
  repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m1 => fail | m => fail | _ => clear K end end.
  repeat match goal with K : Mem.store _ _ _ _ _ = _ |- _ => clear K end.
  stp. stp. cset He 0. stp. pst. stp. stp. cset He 4. stp. pst. stp. stp. cset He 8. stp. pst.
  stp. unfold Post. evs. intros mf Hf. split; [ reflexivity | ].
  eapply the_end; [ exact Al | exact F1 | | exact Hf | eassumption .. ].
  repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]).
Qed.

(* x, y and z in three blocks (push_mario_out_of_object: two locals and
   pos[1]) *)
Section P3.
Variables (bX bY bZ : block) (oX oY oZ : Z).
Hypothesis RX : 0 <= oX <= 1000000.
Hypothesis RY : 0 <= oY <= 1000000.
Hypothesis RZ : 0 <= oZ <= 1000000.
Hypothesis LX : Mem.load Mfloat32 m bX oX = Some (Vsingle x).
Hypothesis LY : Mem.load Mfloat32 m bY oY = Some (Vsingle y).
Hypothesis LZ : Mem.load Mfloat32 m bZ oZ = Some (Vsingle z).
Hypothesis DXY : bX <> bY.
Hypothesis DXZ : bX <> bZ.
Hypothesis DYZ : bY <> bZ.
Hypothesis GN : forall bn, Genv.find_symbol ge SC._gNumCalls = Some bn -> bn <> bX /\ bn <> bY /\ bn <> bZ.
Definition three : reg := fun b' i => b' = bX /\ oX <= i < oX + 4 \/ b' = bY /\ oY <= i < oY + 4 \/ b' = bZ /\ oZ <= i < oZ + 4.
Theorem f32_stay3 : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
    [Vptr bX (Ptrofs.repr oX); Vptr bY (Ptrofs.repr oY); Vptr bZ (Ptrofs.repr oZ); Vsingle oy; Vsingle r] t m' vr ->
  vr = Vint (Int.repr 0) /\ fr (fun b' i => three b' i \/ numcalls b' i) m m'
  /\ Mem.load Mfloat32 m' bX oX = Some (Vsingle x) /\ Mem.load Mfloat32 m' bY oY = Some (Vsingle y) /\ Mem.load Mfloat32 m' bZ oZ = Some (Vsingle z).
Proof using HC Hcenv Rfl Hnc Rfw Hr LO Gn Gr CL RX RY RZ LX LY LZ DXY DXZ DYZ GN.
  intros t m' vr H. fstartv SC.f_f32_find_wall_collision.
  match goal with A1 : Mem.alloc m 0 _ = (?M, ?bb) |- _ => rename bb into bF; rename A1 into Al; rename M into mA end.
  assert (NF : ~ Mem.valid_block m bF) by (eapply Mem.fresh_block_alloc; exact Al).
  assert (VV : forall b0 o0 w, Mem.load Mfloat32 m b0 o0 = Some w -> bF <> b0).
  { intros b0 o0 w L ->. apply NF. apply Mem.load_valid_access in L. destruct L as (P & _). eapply Mem.perm_valid_block. apply (P o0). cbn [size_chunk]. lia. }
  pose proof (VV _ _ _ LX) as N1. pose proof (VV _ _ _ LY) as N2. pose proof (VV _ _ _ LZ) as N3. clear VV.
  assert (bX <> bF /\ bY <> bF /\ bZ <> bF /\ bY <> bX /\ bZ <> bX /\ bZ <> bY) as (N4 & N5 & N6 & N7 & N8 & N9) by (repeat split; congruence).
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ LX) as Ax. pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ LY) as Ay.
  pose proof (Mem.load_alloc_other _ _ _ _ _ Al _ _ _ _ LZ) as Az.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (He : e ! SC._collision = Some (bF, wcd)) by apply PTree.gss. assert (Hg : e ! SC._find_wall_collisions = None) by reflexivity.
  stp. stp. stp. casg He 12. stp. casg He 16.
  stp. stp. stp. ldk. evs. casg He 0. stp. stp. stp. ldk. evs. casg He 4. stp. stp. stp. ldk. evs. casg He 8.
  stp. casg He 22.
  stp. stp. stp. try rewrite He. evs. callee Rfw' m1 EV. evs. stp.
  eapply the_call in EV as (-> & F1 & B0 & B4 & B8); [ | exact Al | | eassumption .. ].
  2: { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; assumption. }
  repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m1 => fail | m => fail | _ => clear K end end.
  repeat match goal with K : Mem.store _ _ _ _ _ = _ |- _ => clear K end.
  stp. stp. cset He 0. stp. pst. stp. stp. cset He 4. stp. pst. stp. stp. cset He 8. stp. pst.
  stp. unfold Post. evs. intros mf Hf. split; [ reflexivity | ].
  apply fr_frees in Hf. cbn [map fst] in Hf.
  match type of Hf with fr _ ?M4 _ => assert (F2 : fr three m1 M4) end.
  { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. unfold three. frs.
    all: first [ left; split; [ reflexivity | cbn [size_chunk] in *; lia ] | right; left; split; [ reflexivity | cbn [size_chunk] in *; lia ]
               | right; right; split; [ reflexivity | cbn [size_chunk] in *; lia ] ]. }
  split; [ | split; [ | split ]; (eapply fr_keep; [ exact Hf | eassumption | intros i _ [E | []]; first [ exact (N1 E) | exact (N2 E) | exact (N3 E) ] ]) ].
  apply fr_new. eapply fr_trans; [ eapply fr_impl; [ | exact F1 ] | eapply fr_trans; [ eapply fr_impl; [ | exact F2 ] | eapply fr_impl; [ | exact Hf ] ] ].
  - intros b' i _ [N | N]; [ left; right; exact N | right; exact N ].
  - intros b' i _ N. left. left. exact N.
  - intros b' i _ [<- | []]. right. exact NF.
Qed.
End P3.

Theorem res_stay : forall t m' vr,
  eval_funcall function_entry2 ge m (Internal mario.f_resolve_and_return_wall_collisions)
    [Vptr b (Ptrofs.repr o); Vsingle oy; Vsingle r] t m' vr ->
  vr = Vint (Int.repr 0) /\ stays m'.
Proof using All.
  intros t m' vr H. fstartv mario.f_resolve_and_return_wall_collisions. prep bF mA Al NF Vb Nb Nb' Ax Ay Az.
  match goal with |- wp _ ?E _ _ _ _ => set (e := E) end.
  assert (He : e ! mario._collisionData = Some (bF, wcd)) by apply PTree.gss. assert (Hg : e ! mario._find_wall_collisions = None) by reflexivity.
  stp. stp. stp. stp. stp. ofsg. ldk. evs. casg He 0. stp. stp. stp. ldk. evs. casg He 4. stp. stp. stp. ldk. evs. casg He 8.
  stp. casg He 16. stp. casg He 12.
  stp. stp. stp. try rewrite He. evs. callee Rfw' m1 EV. evs.
  eapply the_call in EV as (-> & F1 & B0 & B4 & B8); [ | exact Al | | eassumption .. ].
  2: { repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; assumption. }
  repeat match goal with K : Mem.load _ ?mm _ _ = _ |- _ => lazymatch mm with m1 => fail | m => fail | _ => clear K end end.
  repeat match goal with K : Mem.store _ _ _ _ _ = _ |- _ => clear K end.
  stp. stp.
  stp. stp. cset He 0. stp. pst. stp. stp. cset He 4. stp. pst. stp. stp. cset He 8. stp. pst.
  stp. unfold Post. evs. intros mf Hf. split; [ reflexivity | ].
  eapply the_end; [ exact Al | exact F1 | | exact Hf | .. ].
  2-4: match goal with K : Mem.load _ ?M ?bb ?z1 = Some ?w |- Mem.load _ ?M ?bb ?z2 = Some ?w => replace z2 with z1 by lia; exact K end.
  repeat match goal with K : Mem.load _ _ _ _ = _ |- _ => clear K end. frs; (split; [ reflexivity | lia ]).
Qed.
End STAY.
