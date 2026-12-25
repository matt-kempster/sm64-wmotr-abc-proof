(* ======================================================================= *)
(* GeoVals (GOAL 2, 2026-12-24): the VALUES update_mario_geometry_inputs'  *)
(* callees leave, beside GeoCalls' footprints; for UmiRow (the whole       *)
(* update_mario_inputs row).  Each is read off the generated body:         *)
(*   ff_val    find_floor's result is in HPi (at most yPos + 80, or        *)
(*             -11000), and m->floor is NULL or a listed surface           *)
(*   wall_y    f32_find_wall_collision writes pos[1] back unchanged        *)
(*   cp_y      vec3f_copy(m->pos, src): pos[1] is kept or is src[1]        *)
(*   wat_val, gas_val   with gEnvironmentRegions NULL both levels are      *)
(*             -11000                                                      *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Ctypesdefs Errors.
From SM64.Generated Require mario math_util surface_collision.
From SM64.Proofs Require Import MarioModel.AudioBodies MarioModel.MathGeomGated
  MarioModel.RealFrameValue WMotRRequiresA.FloorList WMotRRequiresA.FloorHeight
  WMotRRequiresA.CeilFind WMotRRequiresA.WallList WMotRRequiresA.WallFind WMotRRequiresA.FloorExec
  WMotRRequiresA.FpWalk WMotRRequiresA.BodyFrame WMotRRequiresA.UmiFoot WMotRRequiresA.TerrainSound
  WMotRRequiresA.GeoCalls.
From SM64.Proofs Require MarioModel.MathGeomBodies.
From SM64.Proofs.WMotRRequiresA Require FfWorld RenderAnim ProRows.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module SC := SM64.Generated.surface_collision.
Module RA := RenderAnim.
Module MU := SM64.Generated.math_util.

Section GV.
Variable ge : genv.
Variable bm : block.
Variable gp : meminj.
Variable rl : list (option val).
Hypothesis Hsr : forall b, is_static ge b -> rblk rl b.
Hypothesis Hbr : rblk rl bm.
Hypothesis Nbm : ~ is_static ge bm.
Hypothesis HC : cenv_has ge.
Hypothesis Hffl : ffl_pinned ge.

Local Notation WF := (fun m => Wff ge m gp FfWorld.SZ_SURFACE rl).

(* ---------------------------------------------------------------------- *)
(* 1. find_floor.                                                         *)
(* ---------------------------------------------------------------------- *)
Theorem ff_val : forall m xv yv zv d t m' vres, WF m -> Mem.valid_block m bm ->
  0 <= d <= 4096 ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor)
    [xv; yv; zv; Vptr bm (Ptrofs.repr d)] t m' vres ->
  (forall h, vres = Vsingle h -> HPi (Hit_at ge m) (ycast yv) h)
  /\ exists f, Mem.load Mint32 m' bm d = Some f /\ FL ge m f.
Proof.
  intros m xv yv zv d t m' vres W V Hd H.
  assert (Ed : Ptrofs.unsigned (Ptrofs.repr d) = d)
    by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  assert (Hst : forall b, is_static ge b -> rblk rl b /\ b <> bm)
    by (intros b S; split; [exact (Hsr b S) | intros ->; exact (Nbm S)]).
  split.
  - destruct (ff_pair ge HC Hffl m xv yv zv bm (Ptrofs.repr d) t m' vres V
                (fun id b Hi Hs => w_static ge gp rl m b W (ex_intro _ id (conj Hi Hs)))
                (fun id bp Hi Hs => let W2 := w_part ge gp rl m id bp W Hi Hs in
                   conj (proj1 W2) (conj (fun S => proj2 W2 (Hsr bp S))
                                         (fun E => proj2 W2 (eq_ind_r (rblk rl) Hbr E))))
                ltac:(intros hd Hh; apply (wf_weaken m _ _ hd (w_wf ge gp rl m hd W Hh));
                      intros b _ N [S | ->]; [exact (N (Hsr b S)) | exact (N Hbr)])
                ltac:(intros hd s Hh Ho; destruct (w_on ge gp rl m hd s W Hh Ho) as (b & o & E & Vb & Nb);
                      exists b, o; split; [exact E |]; split; [exact Vb |];
                      split; [intros S; exact (Nb (Hsr b S)) | intros ->; exact (Nb Hbr)])
                (fun id b Hi Hs E => Nbm (eq_ind b (is_static ge) (ex_intro _ id (conj Hi Hs)) bm E))
                H) as (h & E & P & _).
    intros h' E'. rewrite E in E'. injection E' as <-. exact P.
  - destruct (ff_value_contract ge (rblk rl) HC Hffl m xv yv zv bm (Ptrofs.repr d) t m' vres
                Hbr V Hst (fun id bp Hi Hs => w_part ge gp rl m id bp W Hi Hs)
                (fun hd Hh => w_wf ge gp rl m hd W Hh) H) as (fl & Hfl & L & _).
    cbn [Mem.loadv] in L. rewrite Ed in L. exists fl. split; [| exact Hfl].
    destruct Hfl as [-> | (hd & Hh & Ho)]; [exact L |].
    destruct (w_on ge gp rl m hd fl W Hh Ho) as (b & o & -> & _). exact L.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. A local struct's field.                                             *)
(* ---------------------------------------------------------------------- *)
Lemma loc_fld_lv : forall e le m x b s a a2 f ty loc ofs bf d,
  e ! x = Some (b, Tstruct s a) ->
  (forall co, (genv_cenv ge) ! s = Some co -> field_offset ge f (co_members co) = OK (d, Full)) ->
  eval_lvalue ge e le m (Efield (Evar x (Tstruct s a2)) f ty) loc ofs bf ->
  loc = b /\ ofs = Ptrofs.add Ptrofs.zero (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros e le m x b s a a2 f ty loc ofs bf d He Hfo H.
  inv H; cbn [typeof] in *; [| discriminate].
  match goal with Ht : Tstruct _ _ = Tstruct _ _ |- _ => injection Ht as <- _ end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [| congruence].
  match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
  match goal with Hc : (genv_cenv ge) ! _ = Some ?co, Hf : field_offset _ _ _ = OK _ |- _ =>
    rewrite (Hfo _ Hc) in Hf; injection Hf as <- <- end.
  auto.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. f32_find_wall_collision keeps pos[1].                               *)
(* ---------------------------------------------------------------------- *)
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Hypothesis Rwl : wfl_pinned ge.

Local Notation wcd := (Tstruct SC._WallCollisionData noattr).

(* the fields written besides y, with their offsets *)
Definition wfo (f : ident) : option Z :=
  if Pos.eqb f SC._x then Some 0 else if Pos.eqb f SC._z then Some 8
  else if Pos.eqb f SC._offsetY then Some 12 else if Pos.eqb f SC._radius then Some 16
  else if Pos.eqb f SC._numWalls then Some 22 else None.
Lemma wfo_ok : forall f d, wfo f = Some d -> field_offset ge f wcd_members = OK (d, Full) /\ 0 <= d <= 100.
Proof.
  intros f d H. unfold wfo in H.
  repeat match type of H with (if Pos.eqb f ?x then _ else _) = _ =>
    destruct (Pos.eqb_spec f x) as [-> | _]; [injection H as <-; split; [reflexivity | lia] |] end.
  discriminate H.
Qed.
Lemma wfo_y : field_offset ge SC._y wcd_members = OK (4, Full).
Proof. reflexivity. Qed.

Definition YT (x : ident) : bool := Pos.eqb x SC._t'3 || Pos.eqb x SC._t'6.
Definition yset (id : ident) (a : expr) : bool :=
  negb (existsb (Pos.eqb id) XT)
  && (negb (YT id)
      || match a with
         | Ederef (Etempvar x _) (Tfloat F32 (mk_attr false None)) => Pos.eqb x SC._yPtr
         | Efield (Evar x (Tstruct s (mk_attr false None))) f (Tfloat F32 (mk_attr false None)) =>
             Pos.eqb x SC._collision && Pos.eqb s SC._WallCollisionData && Pos.eqb f SC._y
         | _ => false
         end).
Definition yrhs (rhs : expr) : bool :=
  match rhs with Etempvar t (Tfloat F32 (mk_attr false None)) => YT t | _ => false end.
Definition ysto (lv rhs : expr) : bool :=
  match lv with
  | Efield (Evar x (Tstruct s _)) f ty =>
      Pos.eqb x SC._collision && Pos.eqb s SC._WallCollisionData
      && (if Pos.eqb f SC._y
          then match ty with Tfloat F32 (mk_attr false None) => yrhs rhs | _ => false end
          else match wfo f, access_mode ty with
               | Some d, By_value ch => (d + size_chunk ch <=? 4) || (8 <=? d)
               | _, _ => false
               end)
  | Ederef (Etempvar x _) (Tfloat F32 (mk_attr false None)) =>
      Pos.eqb x SC._xPtr || Pos.eqb x SC._zPtr || (Pos.eqb x SC._yPtr && yrhs rhs)
  | _ => false
  end.
Definition ycal (o : option ident) (a : expr) (al : list expr) : bool :=
  wcal o a al && match o with Some t => negb (YT t) | None => false end.
Lemma ywall_chk : lw_chk yset ysto ycal (fn_body SC.f_f32_find_wall_collision) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cast_fu : forall v w m, sem_cast v tfloat tfloat m = Some w -> w = v /\ v <> Vundef.
Proof. intros v w m H. destruct v; cbn in H; try discriminate H; injection H as <-; split; [reflexivity | discriminate]. Qed.

Lemma by_val : forall ty m b o v m' ch,
  assign_loc ge ty m b o Full v m' -> access_mode ty = By_value ch -> Mem.store ch m b (Ptrofs.unsigned o) v = Some m'.
Proof. intros. eapply RA.store_by_value; eauto. Qed.

Lemma od : forall d, 0 <= d <= 100 -> Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr d)) = d.
Proof.
  intros d Hd. rewrite Ptrofs.add_zero_l. apply Ptrofs.unsigned_repr.
  change Ptrofs.max_unsigned with 4294967295. lia.
Qed.

Theorem wall_y : forall m o r t m' vr y, WF m -> Mem.valid_block m bm ->
  Mem.load Mfloat32 m bm 64 = Some (Vsingle y) ->
  eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
    [Vptr bm (Ptrofs.repr 60); Vptr bm (Ptrofs.repr 64); Vptr bm (Ptrofs.repr 68); o; r] t m' vr ->
  Mem.load Mfloat32 m' bm 64 = Some (Vsingle y).
Proof.
  intros m o r t m' vr y W V Ly H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_f32_find_wall_collision fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_f32_find_wall_collision fn_params] in Hb; injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
    rename Hx into X0; set (e := E) in *; set (le0 := L) in * end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
  assert (He : e ! SC._collision = Some (bF, wcd)) by apply PTree.gss.
  assert (NbF : bF <> bm) by (intros ->; exact (NF V)).
  assert (Hco : forall f d, field_offset ge f wcd_members = OK (d, Full) ->
            forall co, (genv_cenv ge) ! SC._WallCollisionData = Some co ->
              field_offset ge f (co_members co) = OK (d, Full))
    by (intros f d F co Hc; exact (wcd_ofs ge co f d HC Hc F)).
  set (yu := fun v => v = Vsingle y \/ v = Vundef).
  set (P := fun le : temp_env =>
         le ! SC._xPtr = Some (Vptr bm (Ptrofs.repr 60)) /\ le ! SC._yPtr = Some (Vptr bm (Ptrofs.repr 64))
         /\ le ! SC._zPtr = Some (Vptr bm (Ptrofs.repr 68))
         /\ forall x v, YT x = true -> le ! x = Some v -> yu v).
  set (Q := fun mm => Stp ge bm [(60, 12)] m mm /\ Mem.valid_block mm bF
         /\ Mem.load Mfloat32 mm bm 64 = Some (Vsingle y)
         /\ forall v, Mem.load Mfloat32 mm bF 4 = Some v -> yu v).
  assert (P0 : P le0).
  { subst le0. split; [| split; [| split]];
      try (repeat first [rewrite PTree.gss; reflexivity | rewrite PTree.gso by (intros HH; discriminate HH)]).
    intros x v Hx L. right. unfold YT in Hx. apply orb_true_iff in Hx as [Hx | Hx]; apply Pos.eqb_eq in Hx; subst x;
      cbn in L; injection L as <-; reflexivity. }
  assert (Q0 : Q mA).
  { split; [exact (alloc_stp ge bm _ _ _ _ _ _ HA) |]. split; [exact (Mem.valid_new_block _ _ _ _ _ HA) |].
    split; [exact (Mem.load_alloc_other _ _ _ _ _ HA _ _ _ _ Ly) |].
    intros v L. right. exact (Mem.load_alloc_same _ _ _ _ _ HA _ _ _ L). }
  assert (KY : forall mm ch ofs v mm', Mem.store ch mm bF ofs v = Some mm' ->
             ofs + size_chunk ch <= 4 \/ 8 <= ofs -> Q mm -> Q mm').
  { intros mm ch ofs v mm' St Hr (S & Vf & L1 & L2). split; [| split; [| split]].
    - apply (stp_ext ge bm _ _ _ _ S).
      + eapply Mem.store_unchanged_on; [exact St |]. intros i _ (Vi & _). exact (NF Vi).
      + intros b i k p _. destruct (st_gen _ _ _ _ _ _ St) as (_ & Pm). exact (iff_sym (Pm b i k p)).
    - exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Vf).
    - rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L1 | left; congruence].
    - intros w Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ St) in Lw; [exact (L2 w Lw) |].
      right. cbn [size_chunk]. lia. }
  assert (R : Q m2).
  { refine (proj1 (lw_walk ge e Q P yset ysto ycal _ _ _
              _ _ _ _ _ _ _ _ X0 eq_refl ywall_chk P0 Q0)).
    - (* set *)
      intros id a le mm v Hs (P1 & P2 & P3 & P4) (_ & _ & L1 & L2) Ev.
      unfold yset in Hs. apply andb_true_iff in Hs as (Hx & Hy). apply negb_true_iff in Hx.
      assert (NX : forall x, In x XT -> x <> id).
      { intros x Hin ->. assert (T : existsb (Pos.eqb id) XT = true)
          by (apply existsb_exists; exists id; split; [exact Hin | apply Pos.eqb_refl]). congruence. }
      split; [rewrite PTree.gso; [exact P1 | apply NX; left; reflexivity] |].
      split; [rewrite PTree.gso; [exact P2 | apply NX; right; left; reflexivity] |].
      split; [rewrite PTree.gso; [exact P3 | apply NX; right; right; left; reflexivity] |].
      intros x w Yx Lx. destruct (peq x id) as [-> | Nx]; [| rewrite PTree.gso in Lx by exact Nx; exact (P4 x w Yx Lx)].
      rewrite PTree.gss in Lx. injection Lx as <-. rewrite Yx in Hy. cbn [negb orb] in Hy.
      destruct a as [| | | | | | lb lty | | | | | lb lf lty | |]; try discriminate Hy.
      + destruct lb as [| | | | | x' tx | | | | | | | |]; try discriminate Hy.
        destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
        apply Pos.eqb_eq in Hy. subst x'.
        inv Ev. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end.
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          apply eval_expr_Etempvar_val in Ht; rewrite P2 in Ht; injection Ht as <- <- end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
          match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl;
          change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64 in Hl; rewrite L1 in Hl; injection Hl as <- end.
        left. reflexivity.
      + destruct lb as [| | | | x' tx | | | | | | | | |]; try discriminate Hy.
        destruct tx as [| | | | | | | sid [[] [|]] |]; try discriminate Hy.
        destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
        apply andb_true_iff in Hy as (Hy & E3). apply andb_true_iff in Hy as (E1 & E2).
        apply Pos.eqb_eq in E1, E2, E3. subst x' sid lf.
        inv Ev. match goal with Hl : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ =>
          destruct (loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ wfo_y) Hl) as (-> & -> & ->) end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
          match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl;
          rewrite od in Hl by lia; exact (L2 _ Hl) end.
    - (* store *)
      intros lv rhs le mm t0 le' mm' out0 Hs (P1 & P2 & P3 & P4) X HQ.
      apply RA.assign_inv in X as (b & ofs & bf & v2 & v & L & Er & Cs & A & _ & _).
      assert (YR : yrhs rhs = true -> typeof rhs = tfloat /\ yu v2).
      { intros Hy. unfold yrhs in Hy. destruct rhs as [| | | | | t1 ty1 | | | | | | | |]; try discriminate Hy.
        destruct ty1 as [| | | [] [[] [|]] | | | | |]; try discriminate Hy.
        apply eval_expr_Etempvar_val in Er. exact (conj eq_refl (P4 _ _ Hy Er)). }
      unfold ysto in Hs.
      destruct lv as [| | | | | | lb lty | | | | | lb lf lty | |]; try discriminate Hs.
      + destruct lb as [| | | | | x tx | | | | | | | |]; try discriminate Hs.
        destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hs.
        inv L. match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          apply eval_expr_Etempvar_val in Ht; rename Ht into Lx end.
        pose proof (by_val _ _ _ _ _ _ Mfloat32 A eq_refl) as St.
        destruct HQ as (S & Vf & L1 & L2).
        assert (G : forall d, (d = 60 \/ d = 64 \/ d = 68) -> Mem.store Mfloat32 mm bm d v = Some mm' ->
                  (d = 64 -> v = Vsingle y) -> Q mm').
        { intros d Hd St' Hy. split; [| split; [| split]].
          - refine (st_stp ge bm _ _ _ _ _ _ _ S _ St'). destruct Hd as [-> | [-> | ->]]; reflexivity.
          - exact (Mem.store_valid_block_1 _ _ _ _ _ _ St' _ Vf).
          - destruct (Z.eq_dec d 64) as [-> | Nd].
            + rewrite (Mem.load_store_same _ _ _ _ _ _ St'), (Hy eq_refl). reflexivity.
            + rewrite (Mem.load_store_other _ _ _ _ _ _ St'); [exact L1 | right; cbn [size_chunk]; lia].
          - intros w Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ St') in Lw by (left; exact NbF). exact (L2 w Lw). }
        apply orb_true_iff in Hs as [Hs | Hs]; [apply orb_true_iff in Hs as [Hs | Hs] |].
        * apply Pos.eqb_eq in Hs. subst x. rewrite P1 in Lx. injection Lx as <- <-.
          exact (G 60 (or_introl eq_refl) St ltac:(discriminate)).
        * apply Pos.eqb_eq in Hs. subst x. rewrite P3 in Lx. injection Lx as <- <-.
          exact (G 68 (or_intror (or_intror eq_refl)) St ltac:(discriminate)).
        * apply andb_true_iff in Hs as (Hs & Hy). apply Pos.eqb_eq in Hs. subst x.
          rewrite P2 in Lx. injection Lx as <- <-. destruct (YR Hy) as (Tr & Yv).
          rewrite Tr in Cs. cbn [typeof] in Cs. apply cast_fu in Cs as (-> & Nu).
          refine (G 64 (or_intror (or_introl eq_refl)) St (fun _ => _)). destruct Yv as [Yv | Yv]; [exact Yv | contradiction].
      + destruct lb as [| | | | x tx | | | | | | | | |]; try discriminate Hs.
        destruct tx as [| | | | | | | sid sa |]; try discriminate Hs.
        apply andb_true_iff in Hs as (Hs & Hf). apply andb_true_iff in Hs as (E1 & E2).
        apply Pos.eqb_eq in E1, E2. subst x sid.
        destruct (Pos.eqb_spec lf SC._y) as [-> | _].
        * destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hf.
          destruct (loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ wfo_y) L) as (-> & -> & ->).
          pose proof (by_val _ _ _ _ _ _ Mfloat32 A eq_refl) as St. rewrite od in St by lia.
          destruct (YR Hf) as (Tr & Yv). rewrite Tr in Cs. cbn [typeof] in Cs. apply cast_fu in Cs as (-> & Nu).
          destruct Yv as [-> | Yv]; [| contradiction].
          destruct HQ as (S & Vf & L1 & L2). split; [| split; [| split]].
          -- apply (stp_ext ge bm _ _ _ _ S).
             ++ eapply Mem.store_unchanged_on; [exact St |]. intros i _ (Vi & _). exact (NF Vi).
             ++ intros b i k p _. destruct (st_gen _ _ _ _ _ _ St) as (_ & Pm). exact (iff_sym (Pm b i k p)).
          -- exact (Mem.store_valid_block_1 _ _ _ _ _ _ St _ Vf).
          -- rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L1 | left; congruence].
          -- intros w Lw. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in Lw. injection Lw as <-. left. reflexivity.
        * destruct (wfo lf) as [d |] eqn:Fo; [| discriminate Hf].
          destruct (access_mode lty) as [ch | | |] eqn:Am; try discriminate Hf.
          destruct (wfo_ok _ _ Fo) as (Fd & Rd).
          destruct (loc_fld_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ He (Hco _ _ Fd) L) as (-> & -> & ->).
          pose proof (by_val _ _ _ _ _ _ ch A Am) as St. rewrite od in St by lia.
          refine (KY _ _ _ _ _ St _ HQ).
          apply orb_true_iff in Hf as [Hf | Hf]; apply Z.leb_le in Hf; lia.
    - (* the call *)
      intros optid a al le mm t0 le' mm' out0 Hs P1 X (S & Vf & L1 & L2).
      unfold ycal in Hs. apply andb_true_iff in Hs as (Hs & Ho).
      unfold wcal in Hs.
      repeat match type of Hs with
        | match ?x with _ => _ end = true => destruct x; try discriminate Hs
        end.
      apply andb_true_iff in Hs as (Hs & E3). apply andb_true_iff in Hs as (E1 & E2).
      apply Pos.eqb_eq in E2, E3. subst. apply negb_true_iff in E1, Ho.
      apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      apply RA.ev_fun in Evf as (bf & Hsf & ->);
        [| subst e; rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty | reflexivity].
      rewrite (find_funct_res _ _ _ _ _ Rfw Hsf Hff) in Hcall.
      split.
      2: { cbn [set_opttemp]. destruct P1 as (P1 & P2 & P3 & P4).
           assert (NX : forall x, In x XT -> x <> i).
           { intros x Hin ->. assert (T : existsb (Pos.eqb i) XT = true)
               by (apply existsb_exists; exists i; split; [exact Hin | apply Pos.eqb_refl]). congruence. }
           split; [rewrite PTree.gso; [exact P1 | apply NX; left; reflexivity] |].
           split; [rewrite PTree.gso; [exact P2 | apply NX; right; left; reflexivity] |].
           split; [rewrite PTree.gso; [exact P3 | apply NX; right; right; left; reflexivity] |].
           intros x w Yx Lx. rewrite PTree.gso in Lx by (intros ->; congruence). exact (P4 x w Yx Lx). }
      inv Eal. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
      match goal with Ea : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Ea end;
        [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
        [| rewrite He in *; discriminate].
      match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
      match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
      pose proof (stp_wff ge bm gp rl Hsr Hbr _ _ _ S W) as Wm.
      pose proof (stp_valid ge bm _ _ _ _ S V) as Vbm.
      assert (Pt : forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp ->
                Mem.valid_block mm bp /\ ~ (rblk rl bp \/ bp = bF)).
      { intros id bp Hi Hs. destruct (w_part ge gp rl m id bp W Hi Hs) as (Vb & Nb).
        split; [exact (stp_valid ge bm _ _ _ _ S Vb) |]. intros [R | ->]; [exact (Nb R) | exact (NF Vb)]. }
      destruct (fwc_contract ge (fun b => rblk rl b \/ b = bF) mm bF Ptrofs.zero HC Rwl
                  (or_intror eq_refl) ltac:(vm_compute; discriminate)
                  ltac:(intros b Hs;
                        assert (Sb : is_static ge b) by (apply stc_st; exists SC._gNumCalls; split; [left; reflexivity | exact Hs]);
                        split; [left; exact (Hsr b Sb) | intros ->; exact (NF (w_static ge gp rl m bF W Sb))])
                  Pt
                  ltac:(intros hd (id & bp & o0 & Hi & Hs & Hl);
                        destruct (w_part ge gp rl m id bp W Hi Hs) as (Vb & Nb);
                        assert (Hp : part_head ge m hd)
                          by (exists id, bp, o0; split; [exact Hi |]; split; [exact Hs |];
                              cbn [Mem.loadv] in Hl |- *;
                              rewrite <- (stp_nr ge bm rl Hsr Hbr _ _ _ _ _ _ S Vb Nb); exact Hl);
                        assert (Wm0 : wf_list m (fun b => rblk rl b \/ b = bF) hd)
                          by (apply (wf_weaken m _ _ hd (w_wf ge gp rl m hd W Hp)); intros b Hv N [R | ->];
                              [exact (N R) | exact (NF Hv)]);
                        refine (FfWorld.wf_fwd2 m mm rl (stp_nb ge bm _ _ _ S)
                                  (fun ch b z Hv N => stp_nr ge bm rl Hsr Hbr _ _ _ ch b z S Hv N) _ hd _ Wm0);
                        intros b N R; exact (N (or_introl R)))
                  _ _ _ Hcall) as (_ & _ & _ & (U & Pm) & _).
      assert (NSF : forall b, Genv.find_symbol ge SC._gNumCalls = Some b -> is_static ge b)
        by (intros b Hs; apply stc_st; exists SC._gNumCalls; split; [left; reflexivity | exact Hs]).
      split; [| split; [| split]].
      + apply (stp_ext ge bm _ _ _ _ S).
        * eapply Mem.unchanged_on_implies; [exact U |].
          intros b z (Vb & (Ns & _)) Vb'. split; [exact Vb' |].
          intros [(-> & _) | (Hs & _)]; [exact (NF Vb) | exact (Ns (NSF _ Hs))].
        * intros b9 i9 k9 p9 Vb. exact (Pm b9 i9 k9 p9 (stp_valid ge bm _ _ _ _ S Vb)).
      + exact (Mem.valid_block_unchanged_on _ _ _ _ U Vf).
      + rewrite <- L1. eapply Mem.load_unchanged_on_1; [exact U | exact Vbm |].
        intros z _. split; [exact Vbm |]. intros [(E & _) | (Hs & _)]; [congruence | exact (Nbm (NSF _ Hs))].
      + intros w Lw. apply L2. rewrite <- Lw. symmetry.
        eapply Mem.load_unchanged_on_1; [exact U | exact Vf |].
        intros z Hz. cbn [size_chunk] in Hz. split; [exact Vf |].
        change (Ptrofs.unsigned Ptrofs.zero) with 0.
        intros [(_ & Rz) | (Hs & _)]; [change (Ptrofs.unsigned Ptrofs.zero) with 0 in Rz; lia | exact (NF (w_static ge gp rl m bF W (NSF _ Hs)))]. }
  change (blocks_of_env ge e) with [(bF, 0, sizeof ge wcd)] in HF.
  cbn [Mem.free_list] in HF.
  match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
    destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
  injection HF as <-.
  rewrite (Mem.load_free _ _ _ _ _ F1); [exact (proj1 (proj2 (proj2 R))) | left; congruence].
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. vec3f_copy(m->pos, src).                                            *)
(* ---------------------------------------------------------------------- *)
Definition cset (id : ident) (a : expr) : bool :=
  negb (Pos.eqb id MU._src) && negb (Pos.eqb id MU._dest)
  && (negb (existsb (Pos.eqb id) V3T)
      || match a with Evar x (Tpointer _ _) => Pos.eqb x MU._dest | _ => false end)
  && (negb (Pos.eqb id MU._t'4)
      || match a with
         | Ederef (Ebinop Oadd (Etempvar x (Tpointer (Tfloat F32 _) _)) (Econst_int i (Tint I32 Signed _)) _)
                  (Tfloat F32 (mk_attr false None)) => Pos.eqb x MU._src && Int.eq i Int.one
         | _ => false
         end).
Definition csto (lv rhs : expr) : bool :=
  match lv with
  | Evar x (Tpointer _ _) =>
      Pos.eqb x MU._dest
      && match rhs with Etempvar y (Tpointer _ _) => Pos.eqb y MU._dest | _ => false end
  | Ederef (Ebinop Oadd (Etempvar x (Tpointer (Tfloat F32 _) _)) (Econst_int i (Tint I32 Signed _)) _)
           (Tfloat F32 (mk_attr false None)) =>
      existsb (Pos.eqb x) V3T
      && (Int.eq i Int.zero || Int.eq i (Int.repr 2)
          || (Int.eq i Int.one
              && match rhs with Etempvar y (Tfloat F32 (mk_attr false None)) => Pos.eqb y MU._t'4 | _ => false end))
  | _ => false
  end.
Lemma cp_chk : lw_chk cset csto (fun _ _ _ => false) (fn_body MU.f_vec3f_copy) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sadd_f : forall (ce : composite_env) b o a1 a2 i a3 m,
  sem_binary_operation ce Oadd (Vptr b o) (Tpointer (Tfloat F32 a1) a2) (Vint i) (Tint I32 Signed a3) m
  = Some (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints i)))).
Proof. reflexivity. Qed.

Theorem cp_y : forall m sb so g y t m' vr, Mem.valid_block m bm -> Mem.valid_block m sb -> sb <> bm ->
  Mem.load Mfloat32 m bm 64 = Some (Vsingle y) ->
  Mem.loadv Mfloat32 m (Vptr sb (Ptrofs.add so (Ptrofs.repr 4))) = Some (Vsingle g) ->
  eval_funcall function_entry2 ge m (Internal MU.f_vec3f_copy)
    [Vptr bm (Ptrofs.repr 60); Vptr sb so] t m' vr ->
  Mem.load Mfloat32 m' bm 64 = Some (Vsingle y) \/ Mem.load Mfloat32 m' bm 64 = Some (Vsingle g).
Proof.
  intros m sb so g y t m' vr V Vs Nsb Ly Lg H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [MU.f_vec3f_copy fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps MU.f_vec3f_copy fn_params] in Hb; injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
    rename Hx into X0; set (e := E) in *; set (le0 := L) in * end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
  assert (He : e ! MU._dest = Some (bF, tptr tfloat)) by apply PTree.gss.
  assert (NbF : bF <> bm) by (intros ->; exact (NF V)).
  assert (NsF : bF <> sb) by (intros ->; exact (NF Vs)).
  set (pu := fun v => v = Vptr bm (Ptrofs.repr 60) \/ v = Vundef).
  set (gu := fun v => v = Vsingle g \/ v = Vundef).
  set (P := fun le : temp_env =>
         le ! MU._dest = Some (Vptr bm (Ptrofs.repr 60)) /\ le ! MU._src = Some (Vptr sb so)
         /\ (forall x v, existsb (Pos.eqb x) V3T = true -> le ! x = Some v -> pu v)
         /\ (forall v, le ! MU._t'4 = Some v -> gu v)).
  set (Q := fun mm => (Mem.load Mfloat32 mm bm 64 = Some (Vsingle y) \/ Mem.load Mfloat32 mm bm 64 = Some (Vsingle g))
         /\ Mem.loadv Mfloat32 mm (Vptr sb (Ptrofs.add so (Ptrofs.repr 4))) = Some (Vsingle g)
         /\ forall v, Mem.load Mint32 mm bF 0 = Some v -> pu v).
  assert (P0 : P le0).
  { subst le0. split; [| split; [| split]];
      try (repeat first [rewrite PTree.gss; reflexivity | rewrite PTree.gso by (intros HH; discriminate HH)]).
    - intros x v Hx L. right. apply existsb_exists in Hx as (x' & Hin & E). apply Pos.eqb_eq in E. subst x'.
      destruct Hin as [<- | [<- | [<- | []]]]; cbn in L; injection L as <-; reflexivity.
    - intros v L. right. cbn in L. injection L as <-. reflexivity. }
  assert (Q0 : Q mA).
  { split; [left; exact (Mem.load_alloc_other _ _ _ _ _ HA _ _ _ _ Ly) |].
    split; [exact (Mem.load_alloc_other _ _ _ _ _ HA _ _ _ _ Lg) |].
    intros v L. right. exact (Mem.load_alloc_same _ _ _ _ _ HA _ _ _ L). }
  assert (R : Q m2).
  { refine (proj1 (lw_walk ge e Q P cset csto (fun _ _ _ => false) _ _ (fun _ _ _ _ _ _ _ _ _ E => False_ind _ (diff_false_true E))
              _ _ _ _ _ _ _ _ X0 eq_refl cp_chk P0 Q0)).
    - (* set *)
      intros id a le mm v Hs (P1 & P2 & P3 & P4) (_ & L2 & L3) Ev.
      unfold cset in Hs. apply andb_true_iff in Hs as (Hs & Hr4). apply andb_true_iff in Hs as (Hs & Hr3).
      apply andb_true_iff in Hs as (Hr1 & Hr2). apply negb_true_iff, Pos.eqb_neq in Hr1, Hr2.
      split; [rewrite PTree.gso by congruence; exact P1 |].
      split; [rewrite PTree.gso by congruence; exact P2 |]. split.
      + intros x w Yx Lx. destruct (peq x id) as [-> | Nx]; [| rewrite PTree.gso in Lx by exact Nx; exact (P3 x w Yx Lx)].
        rewrite PTree.gss in Lx. injection Lx as <-. rewrite Yx in Hr3. cbn [negb orb] in Hr3.
        destruct a as [| | | | x' tx | | | | | | | | |]; try discriminate Hr3.
        destruct tx; try discriminate Hr3. apply Pos.eqb_eq in Hr3. subst x'.
        exact (L3 _ (ev_evar_ptr ge _ _ _ _ _ _ _ _ _ He Ev)).
      + intros w Lx. destruct (peq MU._t'4 id) as [<- | Nx]; [| rewrite PTree.gso in Lx by exact Nx; exact (P4 w Lx)].
        rewrite PTree.gss in Lx. injection Lx as <-. rewrite Pos.eqb_refl in Hr4. cbn [negb orb] in Hr4.
        repeat match type of Hr4 with match ?x with _ => _ end = true => destruct x; try discriminate Hr4 end.
        apply andb_true_iff in Hr4 as (E1 & E2). apply Pos.eqb_eq in E1. apply Int.same_if_eq in E2. subst.
        inv Ev. match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
          assert (Ebf : bf = Full) by (inv Hl; reflexivity); subst bf; apply eval_lvalue_Ederef_base in Hl;
          apply RA.ev_binop in Hl as (w1 & w2 & E1 & E2 & Sb) end.
        apply eval_expr_Etempvar_val in E1. rewrite P2 in E1. injection E1 as <-.
        apply eval_expr_Econst_int_val in E2. subst w2. cbn [typeof] in Sb. rewrite sadd_f in Sb.
        injection Sb as <- <-.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
          match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end.
        match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ =>
          change (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints Int.one)) with (Ptrofs.repr 4) in Hl;
          rewrite L2 in Hl; injection Hl as <- end.
        left. reflexivity.
    - (* store *)
      intros lv rhs le mm t0 le' mm' out0 Hs (P1 & P2 & P3 & P4) X (L1 & L2 & L3).
      apply RA.assign_inv in X as (b & ofs & bf & v2 & v & L & Er & Cs & A & _ & _).
      unfold csto in Hs.
      destruct lv as [| | | | x tx | | lb lty | | | | | | |]; try discriminate Hs.
      + destruct tx as [| | | | ta aa | | | |]; try discriminate Hs.
        apply andb_true_iff in Hs as (E1 & Hr). apply Pos.eqb_eq in E1. subst x.
        destruct rhs as [| | | | | y' ty' | | | | | | | |]; try discriminate Hr.
        destruct ty' as [| | | | ta' aa' | | | |]; try discriminate Hr. apply Pos.eqb_eq in Hr. subst y'.
        inv L; [| congruence].
        match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ _ end.
        apply eval_expr_Etempvar_val in Er. rewrite P1 in Er. injection Er as <-.
        cbn in Cs. injection Cs as <-.
        pose proof (by_val _ _ _ _ _ _ Mint32 A eq_refl) as St.
        change (Ptrofs.unsigned Ptrofs.zero) with 0 in St.
        split; [| split].
        * destruct L1 as [L1 | L1]; [left | right]; (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L1 | left; congruence]).
        * cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L2 | left; congruence].
        * intros w Lw. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in Lw. injection Lw as <-. left. reflexivity.
      + repeat match type of Hs with match ?x with _ => _ end = true => destruct x; try discriminate Hs end.
        apply andb_true_iff in Hs as (Hx & Hi).
        assert (Ebf : bf = Full) by (inv L; reflexivity). subst bf.
        apply eval_lvalue_Ederef_base in L. apply RA.ev_binop in L as (w1 & w2 & E1 & E2 & Sb).
        apply eval_expr_Etempvar_val in E1. apply eval_expr_Econst_int_val in E2. subst w2. cbn [typeof] in Sb.
        destruct (P3 _ _ Hx E1) as [-> | ->]; [| cbn in Sb; discriminate Sb].
        rewrite sadd_f in Sb. injection Sb as <- <-.
        pose proof (by_val _ _ _ _ _ _ Mfloat32 A eq_refl) as St.
        split; [| split].
        2: { cbn [Mem.loadv]. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L2 | left; exact Nsb]. }
        2: { intros w Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ St) in Lw by (left; exact NbF). exact (L3 w Lw). }
        apply orb_true_iff in Hi as [Hi | Hi]; [apply orb_true_iff in Hi as [Hi | Hi] |].
        * apply Int.same_if_eq in Hi. subst.
          destruct L1 as [L1 | L1]; [left | right];
            (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L1 | right; right; vm_compute; discriminate]).
        * apply Int.same_if_eq in Hi. subst.
          destruct L1 as [L1 | L1]; [left | right];
            (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [exact L1 | right; left; vm_compute; discriminate]).
        * apply andb_true_iff in Hi as (Hi & Hr). apply Int.same_if_eq in Hi. subst.
          destruct rhs as [| | | | | y' ty' | | | | | | | |]; try discriminate Hr.
          destruct ty' as [| | | [] [[] [|]] | | | | |]; try discriminate Hr. apply Pos.eqb_eq in Hr. subst y'.
          apply eval_expr_Etempvar_val in Er. cbn [typeof] in Cs. apply cast_fu in Cs as (-> & Nu).
          destruct (P4 _ Er) as [-> | E]; [| contradiction].
          right. change 64 with (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints Int.one)))).
          rewrite (Mem.load_store_same _ _ _ _ _ _ St). reflexivity. }
  change (blocks_of_env ge e) with [(bF, 0, sizeof ge (tptr tfloat))] in HF.
  cbn [Mem.free_list] in HF.
  match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
    destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
  injection HF as <-.
  destruct (proj1 R) as [L1 | L1]; [left | right];
    (rewrite (Mem.load_free _ _ _ _ _ F1); [exact L1 | left; congruence]).
Qed.

(* ---------------------------------------------------------------------- *)
(* 5. The two levels, with no environment region.                         *)
(* ---------------------------------------------------------------------- *)
Definition env_null (m : mem) : Prop :=
  forall b, Genv.find_symbol ge SC._gEnvironmentRegions = Some b -> Mem.load Mint32 m b 0 = Some (Vint Int.zero).

(* `lvl = -11000; p = gEnvironmentRegions; if (p != NULL) ..; return lvl` *)
Lemma lvl_run : forall e le m L p st t le' m' out,
  Pos.eqb L p = false -> e ! SC._gEnvironmentRegions = None -> env_null m ->
  exec_stmt function_entry2 ge e le m
    (Ssequence (Sset L (Ecast (Eunop Oneg (Econst_int (Int.repr 11000) tint) tint) tfloat))
      (Ssequence (Sset p (Evar SC._gEnvironmentRegions (tptr tshort)))
        (Ssequence
          (Sifthenelse (Ebinop One (Etempvar p (tptr tshort)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
             st Sskip)
          (Sreturn (Some (Etempvar L tfloat)))))) t le' m' out ->
  out = Out_return (Some (Vsingle c11000, tfloat)).
Proof.
  intros e le m L p st t le' m' out Np He Hn X. apply Pos.eqb_neq in Np.
  apply RA.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X) | (X1 & Nn)];
    [| exfalso; apply RA.set_inv in X1 as (? & _ & _ & _ & E); exact (Nn E)].
  apply RA.set_inv in X1 as (v1 & E1 & -> & -> & _).
  apply RA.ev_cast in E1 as (w1 & E1 & C1). inv E1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_expr_Econst_int_val in Hc; subst end.
  match goal with Hu : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in Hu; injection Hu as <- end.
  cbn [typeof] in C1. change (Some (Vsingle c11000) = Some v1) in C1. injection C1 as <-.
  apply RA.seq_inv in X as [(t3 & le3 & m3 & t4 & X3 & X) | (X3 & Nn)];
    [| exfalso; apply RA.set_inv in X3 as (? & _ & _ & _ & E); exact (Nn E)].
  apply RA.set_inv in X3 as (v3 & E3 & -> & -> & _).
  apply (RA.ev_gvar ge e m _ _ (tptr tshort) _ Mint32 He eq_refl) in E3 as (b & Hs & Lb).
  cbn [Mem.loadv] in Lb. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Lb.
  rewrite (Hn b Hs) in Lb. injection Lb as <-.
  apply RA.seq_inv in X as [(t5 & le5 & m5 & t6 & X5 & X) | (X5 & Nn)].
  - apply RA.if_inv in X5 as (vc & bc & Ec & Bc & X5).
    apply RA.ev_binop in Ec as (a1 & a2 & Ea & Eb & Sb). apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea.
    injection Ea as <-. apply RA.ev_cast in Eb as (w2 & Eb & C2). apply eval_expr_Econst_int_val in Eb. subst w2.
    cbn in C2. injection C2 as <-. cbn in Sb. injection Sb as <-. cbn in Bc. injection Bc as <-.
    apply RA.skip_inv in X5 as (-> & -> & _).
    apply RA.ret_inv in X as (_ & v & Ev & ->). apply eval_expr_Etempvar_val in Ev.
    rewrite PTree.gso in Ev by congruence. rewrite PTree.gss in Ev. injection Ev as <-. reflexivity.
  - exfalso. apply RA.if_inv in X5 as (vc & bc & Ec & Bc & X5).
    apply RA.ev_binop in Ec as (a1 & a2 & Ea & Eb & Sb). apply eval_expr_Etempvar_val in Ea. rewrite PTree.gss in Ea.
    injection Ea as <-. apply RA.ev_cast in Eb as (w2 & Eb & C2). apply eval_expr_Econst_int_val in Eb. subst w2.
    cbn in C2. injection C2 as <-. cbn in Sb. injection Sb as <-. cbn in Bc. injection Bc as <-.
    apply RA.skip_inv in X5 as (_ & _ & E). exact (Nn E).
Qed.

Theorem wat_val : forall m vargs t m' vr, env_null m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_water_level) vargs t m' vr -> vr = Vsingle c11000.
Proof.
  intros m vargs t m' vr Hn H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_water_level fn_vars] in Ha; inv Ha end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    apply (lvl_run _ _ _ SC._waterLevel SC._p) in Hx; [subst out | reflexivity | apply PTree.gempty | exact Hn] end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ => destruct Ho as (_ & Hc); cbn in Hc; injection Hc as <- end.
  reflexivity.
Qed.

Theorem gas_val : forall m vargs t m' vr, env_null m ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_poison_gas_level) vargs t m' vr -> vr = Vsingle c11000.
Proof.
  intros m vargs t m' vr Hn H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn [SC.f_find_poison_gas_level fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename A1 into HA end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    apply (lvl_run _ _ _ SC._gasLevel SC._p) in Hx;
      [subst out | reflexivity | rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty
      | intros b Hs; exact (Mem.load_alloc_other _ _ _ _ _ HA _ _ _ _ (Hn b Hs))] end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ => destruct Ho as (_ & Hc); cbn in Hc; injection Hc as <- end.
  reflexivity.
Qed.
End GV.
