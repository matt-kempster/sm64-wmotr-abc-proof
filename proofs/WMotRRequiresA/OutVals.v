(* OutVals.v -- find_floor and find_wall_collisions write no pointer into an old block other than their out-parameter's
   (SpawnNv.ff_CV asks for a fresh out-parameter; object_step passes &sObjFloor). *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2 MathGeomGated LinkedTwelve LocalVarsSurface SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require BhvStep PollKeep SpawnNv.
Import ListNotations.
Local Open Scope Z_scope.
Module PW := SM64.Proofs.Generic.PermWalk.
Module SC := SM64.Generated.surface_collision.
Import SpawnNv.
Section REL.
Variables (b0 : block) (P : block -> Prop).
Definition CX (m0 m : mem) : Prop := forall b ofs, b <> b0 -> Plt b (Mem.nextblock m0) -> Mem.perm m b ofs Cur Readable ->
  ZMap.get ofs ((Mem.mem_contents m) !! b) <> ZMap.get ofs ((Mem.mem_contents m0) !! b) -> BhvStep.pmvok P (ZMap.get ofs ((Mem.mem_contents m) !! b)).
Definition OK2 (m0 m : mem) : Prop := Ple (Mem.nextblock m0) (Mem.nextblock m) /\ forall b o, Plt b (Mem.nextblock m0) -> Mem.perm m b o Cur Readable -> Mem.perm m0 b o Cur Readable.
Definition ST (m0 m : mem) : Prop := OK2 m0 m /\ CX m0 m.
Lemma PK_ok : forall m m1, PW.PK m m1 -> OK2 m m1.
Proof. intros m m1 (N & K & _). split; [ exact N | ]. intros b o V. exact (proj2 (K b o Cur Readable V)). Qed.
Lemma ST_trans : forall m0 m m1, ST m0 m -> ST m m1 -> ST m0 m1.
Proof.
  intros m0 m m1 ((N1 & K1) & C1) ((N2 & K2) & C2).
  assert (V' : forall b, Plt b (Mem.nextblock m0) -> Plt b (Mem.nextblock m)) by (intros b V; exact (Plt_Ple_trans _ _ _ V N1)).
  split; [ split; [ exact (Ple_trans _ _ _ N1 N2) | intros b o V R; exact (K1 b o V (K2 b o (V' b V) R)) ] | ]. intros b o N V R D.
  assert (Dc : forall x y : memval, {x = y} + {x <> y}) by exact BhvStep.memval_eq_dec.
  destruct (Dc (ZMap.get o ((Mem.mem_contents m1) !! b)) (ZMap.get o ((Mem.mem_contents m) !! b))) as [E | E]; [ | exact (C2 b o N (V' b V) R E) ].
  rewrite E in D |- *. exact (C1 b o N V (K2 b o (V' b V) R) D).
Qed.
Lemma ST_cv : forall m m1, OK2 m m1 -> CV P m m1 -> ST m m1.
Proof. intros m m1 K (_ & C). split; [ exact K | ]. intros b o _ V R D. exact (C b o V R D). Qed.
Lemma ST_store : forall ch m b ofs v m', Mem.store ch m b ofs v = Some m' -> b = b0 \/ BhvStep.cvok P ch v -> ST m m'.
Proof.
  intros ch m b ofs v m' S [-> | V]; [ | exact (ST_cv _ _ (PK_ok _ _ (PW.PK_store _ _ _ _ _ _ S)) (CV_store _ _ _ _ _ _ _ _ S (or_intror V) (CV_refl _ _))) ].
  split; [ exact (PK_ok _ _ (PW.PK_store _ _ _ _ _ _ S)) | ]. intros b o N _ _ D. destruct D. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), PMap.gso by exact N. reflexivity.
Qed.
End REL.

Definition t_set (pt : ident) (id : ident) (_ : expr) : bool := negb (Pos.eqb id pt).
Definition t_store (pt : ident) (l r : expr) : bool := MtxfBody.is_byval (typeof l)
  && (np_ch (typeof l) || np_rhs r || match chain_root_l l with Some t => Pos.eqb t pt | None => false end).
(* a listed callee, given pt at place n when the list says so *)
Definition t_call (pt : ident) (ids : list (ident * option nat)) (o : option ident) (a : expr) (al : list expr) : bool :=
  match o with Some id => negb (Pos.eqb id pt) | None => true end
  && match a with
     | Evar f (Tfunction tys _ _) => existsb (fun e => Pos.eqb (fst e) f && match snd e with
         | None => true
         | Some n => match nth_error al n, nth_error tys n with Some (Etempvar x _), Some t => Pos.eqb x pt && ptr_ty t | _, _ => false end end) ids
     | _ => false end.
Definition t_chk (pt : ident) (ids : list (ident * option nat)) (f : function) : bool :=
  sw_chk (t_set pt) (t_store pt) (t_call pt ids) (fun _ => true) (fn_body f).
Lemma c_ffl : t_chk SC._pheight [] SC.f_find_floor_from_list = true. Proof. vm_compute. reflexivity. Qed.
Lemma c_ff : t_chk SC._pfloor [(SC._find_floor_from_list, None)] SC.f_find_floor = true. Proof. vm_compute. reflexivity. Qed.
Lemma c_fwl : t_chk SC._data [] SC.f_find_wall_collisions_from_list = true. Proof. vm_compute. reflexivity. Qed.
Lemma c_fwc : t_chk SC._colData [(SC._find_wall_collisions_from_list, Some 1%nat)] SC.f_find_wall_collisions = true. Proof. vm_compute. reflexivity. Qed.

Section BODY.
Variables (ge : genv) (b0 : block) (P : block -> Prop).
Notation evf := (eval_funcall function_entry2 ge).
Notation st := (ST b0 P).
Definition good (e : ident * option nat) : Prop := forall b fd, Genv.find_symbol ge (fst e) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
  forall m va t m' vr, evf m fd va t m' vr -> (forall n, snd e = Some n -> exists o, nth_error va n = Some (Vptr b0 o)) -> st m m'.
Theorem t_walk : forall pt ids f m va t m' vr, t_chk pt ids f = true -> Forall good ids -> (forall x, In x ids -> PW.inl_id (fst x) (var_names (fn_vars f)) = false) ->
  (forall le, bind_parameter_temps (fn_params f) va (create_undef_temps (fn_temps f)) = Some le -> exists o, le ! pt = Some (Vptr b0 o)) -> evf m (Internal f) va t m' vr -> st m m'.
Proof.
  intros pt ids f m va t m' vr Hc Hi Hv Lp Hev. inv Hev.
  match goal with E1 : function_entry2 _ _ _ _ _ _ _ |- _ => inv E1 end.
  match goal with B1 : bind_parameter_temps _ _ _ = Some _ |- _ => destruct (Lp _ B1) as (o & Lp1) end.
  match goal with Hav : alloc_variables ge empty_env m _ ?E ?M1, Hfree : Mem.free_list ?M2 _ = Some m' |- _ =>
    pose proof (LV_av _ _ _ _ _ _ _ Hav (CV_refl P m)) as (HL & _);
    assert (S1 : st m M1) by exact (ST_cv _ _ _ _ (conj (proj1 (PW.av_old _ _ _ _ _ _ Hav)) (fun b o V => proj2 (proj2 (PW.av_old _ _ _ _ _ _ Hav) b o Cur Readable V))) (CV_av _ _ _ _ _ _ _ _ Hav (CV_refl P m)));
    set (e0 := E) in *; set (ma2 := M1) in *; set (ma3 := M2) in * end.
  assert (S2 : st m ma3).
  { match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      refine (proj1 (sw_walk ge e0 (st m) (fun le0 => le0 ! pt = Some (Vptr b0 o)) (fun _ => True) (t_set pt) (t_store pt) (t_call pt ids) (fun _ => true)
        _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hc Lp1 S1)) end.
    - intros id a leA mA v1 Hs HP1 _ _. unfold t_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs. rewrite PTree.gso by congruence. exact HP1.
    - intros l r leA mA tA leB mB outA Hs HP1 Hx C2. refine (ST_trans _ _ _ _ _ C2 _). unfold t_store in Hs. apply andb_prop in Hs as (Hbv & Hs). inv Hx.
      match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end.
      + match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hst; apply (ST_store _ _ _ _ _ _ _ _ Hst) end.
        apply orb_true_iff in Hs as [Hs | Hs]; [ apply orb_true_iff in Hs as [Hs | Hs] | ].
        * right. unfold np_ch in Hs. match goal with Ha : access_mode _ = By_value ?ch |- _ => rewrite Ha in Hs; destruct ch; try discriminate Hs; exact I end.
        * right. apply cvok_np. intros b1 o1 ->. match goal with Hr : eval_expr _ _ _ _ r _, Hsc : sem_cast _ _ _ _ = Some _ |- _ =>
            exact (np_rhs_ok _ _ _ _ _ _ Hr Hs _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hsc)) end.
        * left. destruct (chain_root_l l) as [t0 |] eqn:Er; [ | discriminate Hs ]. apply Pos.eqb_eq in Hs. subst t0.
          match goal with Hl : eval_lvalue _ _ _ _ l _ _ _ |- _ => destruct (chain_root_l_block _ _ _ _ _ _ _ _ _ Er Hl) as (o1 & L1) end. congruence.
      + unfold MtxfBody.is_byval in Hbv. match goal with Hc1 : access_mode _ = By_copy |- _ => rewrite Hc1 in Hbv; discriminate Hbv end.
      + match goal with Hb1 : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb1 end.
        match goal with Hst : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hst; apply (ST_store _ _ _ _ _ _ _ _ Hst) end. right. apply cvok_np. discriminate.
    - intros optid a al leA mA tA leB mB outA Hs HP1 Hx C2. unfold t_call in Hs. apply andb_prop in Hs as (Ho & Hs).
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hs. destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hs.
      apply existsb_exists in Hs as ((xi & xn) & Ix & Hs). cbn [fst snd] in Hs. apply andb_prop in Hs as (Ex & Hs). apply Pos.eqb_eq in Ex. subst xi. pose proof (Hv _ Ix) as Nv. cbn [fst] in Nv.
      inv Hx. match goal with Hcf : classify_fun _ = fun_case_f _ _ _ |- _ => cbn in Hcf; injection Hcf as <- <- <- end.
      match goal with Hev : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hev end.
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end.
      { match goal with He : e0 ! fid = Some _ |- _ => rewrite (HL fid Nv) in He; discriminate He end. }
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
      split.
      + refine (ST_trans _ _ _ _ _ C2 _). pose proof (proj1 (Forall_forall _ _) Hi _ Ix) as Gx. unfold good in Gx. cbn [fst snd] in Gx. eapply Gx; [ eassumption .. | ].
        intros n En. rewrite En in Hs. destruct (nth_error al n) as [ax |] eqn:Ea; [ | discriminate Hs ].
        destruct ax as [ | | | | | y yt | | | | | | | | ]; try discriminate Hs. destruct (nth_error targs n) as [tn |] eqn:Et; [ | discriminate Hs ].
        apply andb_prop in Hs as (Ey & Pt). apply Pos.eqb_eq in Ey. subst y.
        match goal with Hel : eval_exprlist _ _ _ _ _ _ _ |- _ => destruct (exprlist_nth _ _ _ _ _ _ _ Hel n _ _ Ea Et) as (w1 & w2 & W1 & W2 & W3) end.
        assert (w1 = Vptr b0 o) as -> by (inv W1; [ congruence | match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end ]).
        rewrite (cast_vptr_ptr _ _ _ _ _ _ W2 Pt) in W3. exists o. exact W3.
      + destruct optid as [id |]; cbn [set_opttemp]; [ | exact HP1 ]. apply negb_true_iff, Pos.eqb_neq in Ho. rewrite PTree.gso by congruence. exact HP1.
    - intros; exact I. }
  assert (FC : forall l mx my, Mem.free_list mx l = Some my -> forall b, (Mem.mem_contents my) !! b = (Mem.mem_contents mx) !! b /\ forall o1, Mem.perm my b o1 Cur Readable -> Mem.perm mx b o1 Cur Readable).
  { induction l as [| ((bb & lo) & hi) l IH]; intros mx my F b; cbn in F; [ injection F as <-; auto | ].
    destruct (Mem.free mx bb lo hi) as [mz |] eqn:Ef; [ | discriminate F ]. destruct (IH _ _ F b) as (I1 & I2). split.
    - rewrite I1. pose proof (Mem.free_result _ _ _ _ _ Ef) as ->. reflexivity.
    - intros o1 R. exact (Mem.perm_free_3 _ _ _ _ _ Ef _ _ _ _ (I2 o1 R)). }
  destruct S2 as ((N2 & K2) & C2).
  match goal with Hfree : Mem.free_list ma3 _ = Some m' |- _ => split; [ split; [ rewrite (PW.fl_next _ _ _ Hfree); exact N2 | intros b z V R; exact (K2 b z V (proj2 (FC _ _ _ Hfree b) z R)) ] | ];
    intros b z N V R D; destruct (FC _ _ _ Hfree b) as (I1 & I2) end.
  rewrite I1 in D |- *. exact (C2 b z N V (I2 z R) D).
Qed.
End BODY.

Section LINK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let LS := linked12_LO_surf lp H12.
Lemma d_ffl : (prog_defmap SC.prog) ! SC._find_floor_from_list = Some (Gfun (Internal SC.f_find_floor_from_list)). Proof. vm_compute. reflexivity. Qed.
Lemma d_fwl : (prog_defmap SC.prog) ! SC._find_wall_collisions_from_list = Some (Gfun (Internal SC.f_find_wall_collisions_from_list)). Proof. vm_compute. reflexivity. Qed.
Theorem ff_out : forall P b0 o m x y z t m' vr, eval_funcall function_entry2 G m (Internal SC.f_find_floor) [x; y; z; Vptr b0 o] t m' vr -> ST b0 P m m'.
Proof.
  intros P b0 o m x y z t m' vr Hev. refine (t_walk G b0 P _ _ _ _ _ _ _ _ c_ff _ _ _ Hev).
  - constructor; [ | constructor ]. intros b fd S F ma va ta mb vb E _. cbn [fst] in S.
    exact (ST_cv _ _ _ _ (PK_ok _ _ (ps_ffl lp H12 b fd S F _ _ _ _ _ E)) (np_ffl lp H12 b fd S F P ma ma va ta mb vb E (CV_refl _ _))).
  - intros e [<- | []]. reflexivity.
  - intros le B. exists o. cbn [bind_parameter_temps fn_params SC.f_find_floor] in B. injection B as <-. apply PTree.gss.
Qed.
Theorem fwc_out : forall P b0 o m t m' vr, eval_funcall function_entry2 G m (Internal SC.f_find_wall_collisions) [Vptr b0 o] t m' vr -> ST b0 P m m'.
Proof.
  intros P b0 o m t m' vr Hev. refine (t_walk G b0 P _ _ _ _ _ _ _ _ c_fwc _ _ _ Hev).
  - constructor; [ | constructor ]. intros b fd S F ma va ta mb vb E A. cbn [fst] in S. destruct (A 1%nat eq_refl) as (o1 & N1).
    rewrite (pin lp _ _ _ _ _ LS d_fwl S F) in E.
    refine (t_walk G b0 P _ _ _ _ _ _ _ _ c_fwl (Forall_nil _) _ _ E); [ intros e [] | ]. intros le B. exists o1.
    destruct va as [| v0 [| v1 [| v2 vs]]]; try discriminate N1; cbn [bind_parameter_temps fn_params SC.f_find_wall_collisions_from_list] in B; try discriminate B.
    injection B as <-. cbn in N1. injection N1 as ->. apply PTree.gss.
  - intros e [<- | []]. reflexivity.
  - intros le B. exists o. cbn [bind_parameter_temps fn_params SC.f_find_wall_collisions] in B. injection B as <-. apply PTree.gss.
Qed.
End LINK.
