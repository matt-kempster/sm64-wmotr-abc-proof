(* ======================================================================= *)
(* FloorTop.v -- which floor find_floor reports, when the first surface of   *)
(* the static list that it accepts is known.                                *)
(*   topl      going down the list, every surface up to one that passes at   *)
(*             (X, Y, Z), each Y of Ys, is hit at height f only, type not 18 *)
(*   topl_keep, topl_off   a step that keeps the nodes and the surfaces keeps topl       *)
(*   ffl_top   find_floor_from_list then returns one of those surfaces       *)
(*   ff_top    and find_floor returns f, if no surface of a floor list is    *)
(*             hit above f there                                             *)
(*   ff_low    without that: f or higher, and a floor is found (EntryFloor)  *)
(* For the buddy (BuddyGeo.top): his floor is -2738, not the death plane,    *)
(* which is under him too.                                                   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorComplete FfComplete.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Module OW := ObjWorld.
Import ListNotations.

(* ---- 1. the clause ---- *)
Notation SCP := surface_collision._gStaticSurfacePartition.
Definition only (X Z : int) (f : float32) (m : mem) (s : val) : Prop :=
  (forall h, ffl_hit m s (Vint X) (Vint Z) h -> h = f)
  /\ exists ty, Mem.loadv Mint16signed m s = Some (Vint ty) /\ Int.signed ty <> 18%Z.
Inductive topl (X Z : int) (f : float32) (Ys : list int) (m : mem) : val -> Prop :=
  | tl_here : forall bn on s, Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_SURF))) = Some s ->
      only X Z f m s -> (forall Y, In Y Ys -> pass m s X Y Z) -> topl X Z f Ys m (Vptr bn on)
  | tl_next : forall bn on s nx, Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_SURF))) = Some s ->
      Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx ->
      only X Z f m s -> topl X Z f Ys m nx -> topl X Z f Ys m (Vptr bn on).

Definition same_s (P : block) (m m' : mem) (s : val) : Prop := exists o, s = Vptr P o /\ (forall ch d, 0 <= d -> d + size_chunk ch <= 48 ->
    Mem.loadv ch m' (Vptr P (Ptrofs.add o (Ptrofs.repr d))) = Mem.loadv ch m (Vptr P (Ptrofs.add o (Ptrofs.repr d)))).
Lemma only_keep : forall P X Z f m m' s, same_s P m m' s -> only X Z f m s -> only X Z f m' s.
Proof.
  intros P X Z f m m' s (o & -> & L) (H & ty & T & N). split.
  - intros h Hh. apply H. unfold ffl_hit in *. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
    destruct Hh as (Eh & Hh). injection Eh as <- <-. rewrite !L in Hh by (cbn [size_chunk]; lia).
    repeat (match goal with |- exists _, _ => eexists end). split; [ reflexivity | exact Hh ].
  - exists ty. split; [ | exact N ]. pose proof (L Mint16signed 0 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as E. rewrite !Ptrofs.add_zero in E. rewrite E. exact T.
Qed.
Lemma pass_keep : forall P X Y Z m m' s, same_s P m m' s -> pass m s X Y Z -> pass m' s X Y Z.
Proof.
  intros P X Y Z m m' s (o & -> & L) H. unfold pass in *. repeat (match type of H with exists _, _ => destruct H as [? H] end).
  destruct H as (Eh & H). injection Eh as <- <-. rewrite <- !L in H by (cbn [size_chunk]; lia).
  repeat (match goal with |- exists _, _ => eexists end). split; [ reflexivity | exact H ].
Qed.
Theorem topl_keepr : forall X Z f Ys m m' P no, (forall ch z, Ptrofs.unsigned no <= z -> z + size_chunk ch <= Ptrofs.unsigned no + OW.NP_SPAN -> Mem.load ch m' P z = Mem.load ch m P z) ->
  forall hd, topl X Z f Ys m hd -> forall n l, OW.swalk P no m n hd = Some l -> Forall (same_s P m m') l -> topl X Z f Ys m' hd.
Proof.
  intros X Z f Ys m m' P no K hd T. induction T as [bn on s Ls O Ps | bn on s nx Ls Ln O T IH]; intros n l W Fa;
    (destruct n as [| n]; [ discriminate W | ]); cbn [OW.swalk] in W;
    (destruct (Pos.eqb bn P && OW.in_np no (Ptrofs.unsigned on)) eqn:E; [ | discriminate W ]);
    apply andb_prop in E as [E N]; apply Pos.eqb_eq in E; subst bn; rewrite !OW.CM.load_eq in W; cbn [Mem.loadv] in Ls;
    destruct (OW.in_np_spec _ _ N) as (N1 & _); pose proof (OW.in_np_lim _ _ N) as Sm; pose proof (Ptrofs.unsigned_range on) as R;
    destruct (OW.in_np_spec _ _ N) as (_ & N2);
    assert (Ao : forall d, 0 <= d <= 4 -> Ptrofs.unsigned no <= Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d)))
      by (intros d Hd; rewrite OW.uadd_small by (unfold OW.SNODE_SZ in *; lia); lia);
    assert (Au : forall d, 0 <= d <= 4 -> Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d)) + size_chunk Mint32 <= Ptrofs.unsigned no + OW.NP_SPAN)
      by (intros d Hd; rewrite OW.uadd_small by (unfold OW.SNODE_SZ in *; lia); unfold OW.SNODE_SZ in *; cbn [size_chunk]; lia);
    rewrite Ls in W; destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_NEXT)))) as [nx0|] eqn:Ln0; try discriminate W;
    destruct (OW.swalk P no m n nx0) as [l'|] eqn:W'; [ | discriminate W | | discriminate W ]; cbn in W; injection W as <-; inversion Fa as [| ? ? Fs Fr]; subst.
  - apply tl_here with s; [ cbn [Mem.loadv]; rewrite K by (first [ apply Ao | apply Au ]; unfold SN_SURF; lia); exact Ls | exact (only_keep _ _ _ _ _ _ _ Fs O) | intros Y I; exact (pass_keep _ _ _ _ _ _ _ Fs (Ps Y I)) ].
  - cbn [Mem.loadv] in Ln. assert (nx0 = nx) by congruence. subst nx0.
    apply tl_next with s nx; [ cbn [Mem.loadv]; rewrite K by (first [ apply Ao | apply Au ]; unfold SN_SURF; lia); exact Ls | cbn [Mem.loadv]; rewrite K by (first [ apply Ao | apply Au ]; unfold SN_NEXT; lia); exact Ln
      | exact (only_keep _ _ _ _ _ _ _ Fs O) | exact (IH n l' W' Fr) ].
Qed.
Theorem topl_keep : forall X Z f Ys m m' P no, (forall ch z, Ptrofs.unsigned no <= z -> Mem.load ch m' P z = Mem.load ch m P z) ->
  forall hd, topl X Z f Ys m hd -> forall n l, OW.swalk P no m n hd = Some l -> Forall (same_s P m m') l -> topl X Z f Ys m' hd.
Proof. intros X Z f Ys m m' P no K. apply topl_keepr. auto. Qed.
(* the same, from a list whose nodes and surfaces are off a set of blocks *)
Lemma topl_off : forall X Z f Ys m m' (A : block -> Prop), (forall ch b z, Mem.valid_block m b -> ~ A b -> Mem.load ch m' b z = Mem.load ch m b z) ->
  forall hd, topl X Z f Ys m hd -> wf_list m A hd -> (forall b o, on_list m hd (Vptr b o) -> Mem.valid_block m b /\ ~ A b) -> topl X Z f Ys m' hd.
Proof.
  intros X Z f Ys m m' A K hd T.
  assert (Kl : forall ch b z v, ~ A b -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v).
  { intros ch b z v N L. rewrite K; [ exact L | | exact N ]. eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact L | constructor ]. }
  assert (Ss : forall s, only X Z f m s -> (forall b o, s = Vptr b o -> Mem.valid_block m b /\ ~ A b) -> exists P, same_s P m m' s).
  { intros s (_ & ty & L & _) H. destruct s as [| | | | | b o]; try discriminate L. destruct (H b o eq_refl) as (V & N). exists b, o. split; [ reflexivity | ].
    intros ch d _ _. cbn [Mem.loadv]. exact (K _ _ _ V N). }
  induction T as [bn on s Ls O Ps | bn on s nx Ls Ln O T IH]; intros W H; inversion W; subst.
  - destruct (Ss s O (fun b o E => H b o (ol_here _ _ _ _ (eq_trans Ls (f_equal Some E))))) as (P & Sm).
    apply tl_here with s; [ cbn [Mem.loadv] in *; apply Kl; assumption | exact (only_keep _ _ _ _ _ _ _ Sm O) | intros Y I; exact (pass_keep _ _ _ _ _ _ _ Sm (Ps Y I)) ].
  - destruct (Ss s O (fun b o E => H b o (ol_here _ _ _ _ (eq_trans Ls (f_equal Some E))))) as (P & Sm).
    apply tl_next with s nx; [ cbn [Mem.loadv] in *; apply Kl; assumption | cbn [Mem.loadv] in *; apply Kl; assumption | exact (only_keep _ _ _ _ _ _ _ Sm O) | ].
    apply IH; [ match goal with Q : Mem.loadv _ _ _ = Some ?n1, Qw : wf_list _ _ ?n1 |- _ => rewrite Ln in Q; injection Q as <-; exact Qw end
              | intros b o Ol; exact (H b o (ol_next _ _ _ _ _ Ln Ol)) ].
Qed.
(* the static cell z of the partition *)
Definition ctop (X Z : int) (f : float32) (Ys : list int) (z : BinNums.Z) (ge : genv) (m : mem) : Prop :=
  exists bp hd, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp /\ Mem.load Mint32 m bp z = Some hd /\ topl X Z f Ys m hd.

Lemma ffl_iter_cur : forall ge e m le t le1 m1 out1 node0 ph xv yv zv bn on s,
    cenv_has ge ->
    exec_stmt function_entry2 ge e le m ffl_s1 t le1 m1 out1 ->
    Inv m node0 ph xv yv zv le ->
    le ! surface_collision._surfaceNode = Some (Vptr bn on) ->
    Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_SURF))) = Some s ->
    (out1 = Out_break /\ le1 ! surface_collision._floor = Some s) \/ out1 = Out_continue.
Proof.
  intros ge e m le t le1 m1 out1 node0 ph xv yv zv bn on nx HC H
    (nd & Hnd & Hreach & Hfl & Hph & Hy & Hxx & Hzz) Hcur Hn0.
  rewrite Hcur in Hnd. injection Hnd as <-.
  cbv [ffl_s1 ffl_loop surface_collision.f_find_floor_from_list fn_body Swhile] in H.
  xinv.
  all: try (exfalso;
            match goal with
            | Hg : eval_expr _ _ _ _ (Ebinop One (Etempvar surface_collision._surfaceNode _) _ _) ?v,
              Hb : bool_val ?v _ _ = Some false |- _ => exact (guard_ptr _ _ _ _ _ _ _ Hcur Hg Hb)
            end).
  all: match goal with
       Hn : eval_expr _ _ ?L _ (Efield (Ederef (Etempvar surface_collision._surfaceNode _) _)
                                 surface_collision._surface _) _ |- _ =>
         assert (Hle2 : L ! surface_collision._surfaceNode = Some (Vptr bn on)) by (ptg; exact Hcur);
         let Eb := fresh in let Ln := fresh in
         destruct (sn_surf _ _ _ _ _ _ HC Hle2 Hn) as (? & ? & Eb & Ln);
         injection Eb as <- <-; rewrite Hn0 in Ln; injection Ln as Ln; subst; clear Hle2
       end.
  all: try (right; reflexivity).
  (* the floor: floor := surf, a pointer (its vertices were read) *)
  all: left; split; [reflexivity |].
  all: repeat match goal with Ht : eval_expr _ _ _ _ (Etempvar surface_collision._surf _) _ |- _ =>
         inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
       end.
  all: repeat match goal with Hx : (PTree.set _ _ _) ! _ = Some _ |- _ =>
         progress (repeat first [ rewrite PTree.gss in Hx
                                | rewrite PTree.gso in Hx by (let HH := fresh in intro HH; cbv in HH; discriminate HH) ])
       end.
  all: repeat match goal with Hx : Some _ = Some _ |- _ => inv Hx end.
  all: ptg; congruence.
Qed.

Lemma ffl_loop_top : forall ge e m le t le' m' out node0 ph X Y Z f Ys, cenv_has ge ->
    exec_stmt function_entry2 ge e le m ffl_loop t le' m' out -> In Y Ys ->
    forall nd, Inv m node0 ph (Vint X) (Vint Y) (Vint Z) le -> le ! surface_collision._surfaceNode = Some nd -> topl X Z f Ys m nd ->
    exists s', le' ! surface_collision._floor = Some s' /\ s' <> Vint Int.zero /\ only X Z f m s'.
Proof.
  intros ge e m le t le' m' out node0 ph X Y Z f Ys HC H IY.
  rewrite ffl_loop_shape in H. remember (Sloop ffl_s1 Sskip) as S eqn:ES. revert ES.
  induction H; intros ES nd HI Hnd T; try discriminate ES.
  - injection ES as -> ->. match goal with Hx : exec_stmt _ _ _ _ _ ffl_s1 _ _ _ _, Hb : out_break_or_return _ _ |- _ => rename Hx into X1; rename Hb into X2 end.
    inversion T as [bn on s Ls O Ps E | bn on s nx Ls Ln O T' E]; subst nd.
    + destruct (pass_ptr _ _ _ _ _ (Ps Y IY)) as (bs & os & ->).
      destruct (ffl_iter_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC X1 HI Hnd Ls) as [(_ & R) | ->]; [ | inversion X2 ].
      exists (Vptr bs os). split; [ exact R | split; [ discriminate | exact O ] ].
    + destruct (ffl_iter_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC X1 HI Hnd Ls) as [(_ & R) | ->]; [ | inversion X2 ].
      destruct (ffl_iter_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC X1 HI Hnd Ln) as [(_ & s' & R' & N) | (-> & _)]; [ | inversion X2 ].
      exists s. split; [ exact R | split; [ congruence | exact O ] ].
  - injection ES as -> ->.
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _, Hb : out_break_or_return _ _ |- _ => inv Hs; inv Hb end.
  - injection ES as -> ->. match goal with Hx : exec_stmt _ _ _ _ _ ffl_s1 _ _ _ _, Hb : out_normal_or_continue _ |- _ => rename Hx into X1; rename Hb into X2 end.
    inversion T as [bn on s Ls O Ps E | bn on s nx Ls Ln O T' E]; subst nd.
    + exfalso. pose proof (Ps Y IY) as P. destruct (pass_ptr _ _ _ _ _ P) as (bs & os & ->).
      destruct (ffl_iter_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC X1 HI Hnd Ls P) as (-> & _). inversion X2.
    + destruct (ffl_iter_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC X1 HI Hnd Ln) as [(-> & _) | (-> & -> & Hnx & HI')]; [ inversion X2 | ].
      match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
      match goal with IH : Sloop _ _ = Sloop _ _ -> _ |- _ => exact (IH eq_refl _ HI' Hnx T') end.
Qed.

Theorem ffl_top : forall (ge : genv),
    cenv_has ge ->
    forall m node X Y Z f Ys ph t m' vres,
      eval_funcall function_entry2 ge m
        (Internal surface_collision.f_find_floor_from_list) [node; Vint X; Vint Y; Vint Z; ph] t m' vres ->
      In Y Ys -> topl X Z f Ys m node ->
      vres <> Vint Int.zero /\ only X Z f m vres.
Proof.
  intros ge HC m node X Y Z f Ys ph t m' vres H IY T.
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps surface_collision.f_find_floor_from_list fn_params] in Hb;
    injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rewrite ffl_body_shape in Hx; inv Hx end;
    [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
       congruence].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : sem_cast _ _ _ ?mm = Some _ |- _ =>
    change (sem_cast (Vint (Int.repr 0)) (typeof (Econst_int (Int.repr 0) tint)) (tptr tvoid) mm)
      with (Some (Vint (Int.repr 0))) in Hc; injection Hc as <- end.
  match goal with Hx : exec_stmt _ _ _ ?L ?mm (Ssequence ffl_loop _) _ _ _ _ |- _ =>
    assert (HI : Inv mm node ph (Vint X) (Vint Y) (Vint Z) L)
      by (exists node; split; [ptg; reflexivity |]; split; [auto |];
          repeat (split; [ptg; reflexivity |]); ptg; reflexivity);
    assert (Hn : L ! surface_collision._surfaceNode = Some node) by (ptg; reflexivity)
  end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx end.
  - match goal with Hl : exec_stmt _ _ _ _ _ ffl_loop _ _ _ _ |- _ =>
      destruct (ffl_loop_top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hl IY _ HI Hn T) as (s' & Hf & Nz & On) end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hs end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => destruct Ho as (_ & Hc) end.
    apply cast_surf_ptr in Hc. subst vres. match goal with |- ?v <> _ /\ _ => assert (v = s') as -> by congruence end. split; assumption.
  - match goal with Hl : exec_stmt _ _ _ _ _ ffl_loop _ _ _ _ |- _ =>
      destruct (ffl_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hl HI) as (-> & _) end.
    congruence.
Qed.

Lemma ffl_call_t : forall (ge : genv) e le m tid args targs tres cc t le' m' out,
    cenv_has ge -> ffl_pinned ge -> e ! surface_collision._find_floor_from_list = None ->
    exec_stmt function_entry2 ge e le m
      (Scall (Some tid) (Evar surface_collision._find_floor_from_list (Tfunction targs tres cc)) args)
      t le' m' out ->
    exists node x y z ph fl,
      eval_exprlist ge e le m args targs [node; x; y; z; ph]
      /\ out = Out_normal /\ le' = PTree.set tid fl le
      /\ ((m' = m /\ fl = Vint Int.zero)
          \/ (on_list m node fl /\ exists h, Mem.storev Mfloat32 m ph (Vsingle h) = Some m' /\ hok y h
                /\ ffl_hit m fl x z h))
      /\ (forall X Y Z f Ys, x = Vint X -> y = Vint Y -> z = Vint Z -> In Y Ys -> topl X Z f Ys m node ->
            fl <> Vint Int.zero /\ only X Z f m fl).
Proof.
  intros ge e le m tid args targs tres cc t le' m' out HC Hpin He H.
  inv H.
  cbn [typeof classify_fun] in *.
  match goal with Hc : fun_case_f _ _ _ = fun_case_f _ _ _ |- _ => inv Hc end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [congruence |].
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  match goal with Hf : Genv.find_funct _ (Vptr _ _) = Some _ |- _ =>
    cbn [Genv.find_funct] in Hf; rewrite pred_dec_true in Hf by reflexivity;
    rewrite (Hpin _ _ ltac:(eassumption) Hf) in * end.
  match goal with Hx : eval_funcall _ _ _ _ _ _ _ _ |- _ => rename Hx into Hev end.
  destruct (ffl_args5 _ _ _ _ _ _ Hev) as (node & x & y & z & ph & ->).
    assert (Cp : forall X Y Z f Ys, x = Vint X -> y = Vint Y -> z = Vint Z -> In Y Ys -> topl X Z f Ys m node -> vres <> Vint Int.zero /\ only X Z f m vres)
      by (intros X Y Z ff Ys -> -> -> IY T; exact (ffl_top _ HC _ _ _ _ _ _ _ _ _ _ _ Hev IY T)).
  destruct (ffl_value_contract _ HC _ _ _ _ _ _ _ _ _ Hev) as [(-> & ->) | (Ho & h & Hst & Hk & Hh)].
  - do 6 eexists. split; [eassumption |]. split; [reflexivity |]. split; [reflexivity |].
    split; [left; auto | exact Cp].
  - do 6 eexists. split; [eassumption |]. split; [reflexivity |]. split; [reflexivity |].
    split; [right; eauto | exact Cp].
Qed.

(* the cell of a known point *)
Lemma cell_v : forall (ge : genv) e le m t X v k, le ! t = Some (Vint X) -> eval_expr ge e le m (cell_e t) v ->
  Int.sign_ext 16 (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = k -> v = Vint k.
Proof.
  intros ge e le m t X v k Ht H <-. unfold cell_e in H.
  inv H; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end].
  match goal with Ha : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  match goal with Hc : eval_expr _ _ _ _ c15_e _ |- _ => apply ev_c15 in Hc; subst end.
  repeat match goal with Ha : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv Ha; [| match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end] end.
  repeat match goal with Hc : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply ev_ci in Hc; subst end.
  match goal with Hc : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tv in Hc; rewrite Ht in Hc; injection Hc as <- end.
  assert (D : forall (g : composite_env) M, sem_binary_operation g Odiv (Vint (Int.add X (Int.repr 8192))) tint (Vint (Int.shl (Int.repr 1) (Int.repr 10))) tint M
    = Some (Vint (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))))).
  { intros g M. change (sem_binary_operation g Odiv (Vint (Int.add X (Int.repr 8192))) tint (Vint (Int.shl (Int.repr 1) (Int.repr 10))) tint M) with
        (if Int.eq (Int.shl (Int.repr 1) (Int.repr 10)) Int.zero || Int.eq (Int.add X (Int.repr 8192)) (Int.repr Int.min_signed) && Int.eq (Int.shl (Int.repr 1) (Int.repr 10)) Int.mone then None
         else Some (Vint (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))))).
    replace (Int.eq (Int.shl (Int.repr 1) (Int.repr 10)) Int.zero) with false by (vm_compute; reflexivity).
    replace (Int.eq (Int.shl (Int.repr 1) (Int.repr 10)) Int.mone) with false by (vm_compute; reflexivity). rewrite andb_false_r. reflexivity. }
  match goal with Hb : sem_binary_operation _ Oadd _ _ _ _ _ = Some ?w |- _ => assert (Ew : Some w = Some (Vint (Int.add X (Int.repr 8192)))) by (rewrite <- Hb; reflexivity); injection Ew as ->; clear Hb end.
  match goal with Hb : sem_binary_operation _ Oshl _ _ _ _ _ = Some ?w |- _ => assert (Ew : Some w = Some (Vint (Int.shl (Int.repr 1) (Int.repr 10)))) by (rewrite <- Hb; reflexivity); injection Ew as ->; clear Hb end.
  match goal with Hb : sem_binary_operation _ Odiv _ _ _ _ _ = Some _ |- _ => pose proof (eq_trans (eq_sym Hb) (D _ _)) as Ew; injection Ew as ->; clear Hb end.
  match goal with Hb : sem_binary_operation _ Oand _ _ _ _ _ = Some ?w |- _ =>
    assert (Ew : Some w = Some (Vint (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)))) by (rewrite <- Hb; reflexivity); injection Ew as ->; clear Hb end.
  match goal with Hs : sem_cast _ _ _ _ = Some ?z |- _ => assert (Ew : Some z = Some (Vint (Int.sign_ext 16 (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15))))) by (rewrite <- Hs; reflexivity); injection Ew as -> end.
  reflexivity.
Qed.

Section FT.
Variables (f : float32) (Ys : list int) (kz kx : Z).
Variable ge : genv.
Variable m : mem.
Variables bpf bH bD : block.
Variable opf : ptrofs.
Variables xv yv zv : val.
Variables X Y Z : int.
Hypothesis HC : cenv_has ge.
Hypothesis Hpin : ffl_pinned ge.
Hypothesis HnvH : ~ Mem.valid_block m bH.
Hypothesis HnvD : ~ Mem.valid_block m bD.
Hypothesis HHD : bH <> bD.
Hypothesis Hpv : Mem.valid_block m bpf.
Hypothesis HyX : ycast xv = Vint X.
Hypothesis HyY : ycast yv = Vint Y.
Hypothesis HyZ : ycast zv = Vint Z.
Hypothesis HbX : (-8192 < Int.signed X < 8192)%Z.
Hypothesis HbZ : (-8192 < Int.signed Z < 8192)%Z.
Hypothesis Hst : forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b ->
  Mem.valid_block m b /\ b <> bpf.
Hypothesis HYs : In Y Ys.
Hypothesis Hcx : Int.sign_ext 16 (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kx.
Hypothesis Hcz : Int.sign_ext 16 (Int.and (Int.divs (Int.add Z (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kz.
Hypothesis Rkx : (0 <= kx < 16)%Z.
Hypothesis Rkz : (0 <= kz < 16)%Z.
Hypothesis Htp : exists bp hd, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp
  /\ Mem.load Mint32 m bp (384 * kz + 24 * kx) = Some hd /\ topl X Z f Ys m hd.
Hypothesis Hsp : forall bp, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp ->
  bp <> bpf.
Hypothesis Hwfs : forall hd, floor_head ge m hd -> wf_list m (fun b => b = bpf) hd.
Hypothesis Hdv : forall bp, Genv.find_symbol ge surface_collision._gDynamicSurfacePartition = Some bp -> Mem.valid_block m bp /\ bp <> bpf.
Hypothesis Tfwd : forall M hd, Mem.unchanged_on (keep m (fun b => b = bpf)) m M -> floor_head ge m hd -> topl X Z f Ys m hd -> topl X Z f Ys M hd.
Hypothesis Hsf : forall hd b o, floor_head ge m hd -> on_list m hd (Vptr b o) -> Mem.valid_block m b /\ b <> bpf.
Hypothesis Hf11 : Float32.cmp Cgt c11000 f = false.

Local Notation e := (ffe bH bD).
Local Notation KP := (keep m (fun b => b = bpf)).

Lemma bH_v : bH <> bpf.
Proof. intros ->. contradiction. Qed.
Lemma bD_v : bD <> bpf.
Proof. intros ->. contradiction. Qed.

Lemma U_new : forall M M' ch b z v, Mem.unchanged_on KP m M -> ~ Mem.valid_block m b ->
    Mem.store ch M b z v = Some M' -> Mem.unchanged_on KP m M'.
Proof.
  intros M M' ch b z v U Hb Hs. eapply Mem.unchanged_on_trans; [exact U |].
  eapply Mem.store_unchanged_on; [exact Hs |]. intros i _ (Hv & _). exact (Hb Hv).
Qed.

Lemma U_pf : forall M M' ch z v, Mem.unchanged_on KP m M ->
    Mem.store ch M bpf z v = Some M' -> Mem.unchanged_on KP m M'.
Proof.
  intros M M' ch z v U Hs. eapply Mem.unchanged_on_trans; [exact U |].
  eapply Mem.store_unchanged_on; [exact Hs |]. intros i _ (_ & Hn). exact (Hn eq_refl).
Qed.

Lemma ld_fwd : forall M ch b z w, Mem.unchanged_on KP m M -> b <> bpf ->
    Mem.load ch m b z = Some w -> Mem.load ch M b z = Some w.
Proof.
  intros M ch b z w U Hne Hl. eapply Mem.load_unchanged_on; [exact U | | exact Hl].
  intros i _. split; [| exact Hne].
  eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact Hl | constructor].
Qed.

Lemma ol_fwd : forall M hd s, Mem.unchanged_on KP m M -> wf_list m (fun b => b = bpf) hd ->
    on_list m hd s -> on_list M hd s.
Proof.
  intros M hd s U W OL. revert W.
  induction OL as [bn on s Hl | bn on nx s Hl OL IH]; intros W; inv W.
  - apply ol_here. cbn [Mem.loadv] in *. eapply ld_fwd; eassumption.
  - apply ol_next with nx; [cbn [Mem.loadv] in *; eapply ld_fwd; eassumption |].
    apply IH.
    match goal with Hn : Mem.loadv _ _ _ = Some ?nx', Hw : wf_list _ _ ?nx' |- _ =>
      rewrite Hl in Hn; injection Hn as <-; exact Hw end.
Qed.

Lemma pass_fwd : forall M bs os, Mem.unchanged_on KP m M -> bs <> bpf ->
    pass m (Vptr bs os) X Y Z -> pass M (Vptr bs os) X Y Z.
Proof.
  intros M bs os U Hne
    (bs' & os' & ty & fl & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & Es & L1 & L2 & L3 & L4
     & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & R).
  injection Es as <- <-.
  exists bs, os, ty, fl, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo.
  cbn [Mem.loadv] in *. split; [reflexivity |].
  repeat (split; [eapply ld_fwd; eassumption |]). exact R.
Qed.

Lemma ld_back : forall M ch b z, Mem.unchanged_on KP m M -> Mem.valid_block m b -> b <> bpf ->
    Mem.load ch M b z = Mem.load ch m b z.
Proof.
  intros M ch b z U Hv Hne. eapply Mem.load_unchanged_on_1; [exact U | exact Hv |].
  intros i _. split; assumption.
Qed.


Tactic Notation "sq" ident(S) ident(L) ident(M) :=
  try clear S;
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    let Hn := fresh "Hn" in
    apply x_seq in Hx as [(? & L & M & ? & S & Hx) | (S & Hn)]; [| noab S Hn]
  end.

Ltac lk H := ptg; exact H.

(* the result: f, or the height of a surface hit above it *)
Definition over (r : float32) : Prop := r = f \/ Float32.cmp Cgt r f = true
  /\ exists hd s, floor_head ge m hd /\ on_list m hd s /\ ffl_hit m s (Vint X) (Vint Z) r.

(* THE WALK: every execution of find_floor's body, from the entry state,
   stores a non-NULL floor into *pfloor *)
Lemma body_c : forall le0 M0 t le' M' out,
    le0 ! surface_collision._xPos = Some xv -> le0 ! surface_collision._yPos = Some yv ->
    le0 ! surface_collision._zPos = Some zv ->
    le0 ! surface_collision._pfloor = Some (Vptr bpf opf) ->
    Mem.unchanged_on KP m M0 ->
    exec_stmt function_entry2 ge e le0 M0 (fn_body surface_collision.f_find_floor) t le' M' out ->
    exists r, out = Out_return (Some (Vsingle r, tfloat)) /\ over r
      /\ exists b o, Mem.load Mint32 M' bpf (Ptrofs.unsigned opf) = Some (Vptr b o).
Proof using All.
  intros le0 M0 t le' M' out Lx Ly Lz Lp U0 Hx.
  cbn [fn_body surface_collision.f_find_floor] in Hx.
  (* height := -11000 *)
  sq S le1 M1.
  destruct (x_asg_lvar _ _ _ _ _ _ _ _ _ _ _ (ffe_H bH bD) S) as (v1 & v1' & _ & _ & St1 & -> & _).
  pose proof (U_new _ _ _ _ _ _ U0 HnvH St1) as U1.
  (* dynamicHeight := -11000 *)
  sq S le2 M2.
  destruct (x_asg_lvar _ _ _ _ _ _ _ _ _ _ _ (ffe_D bH bD) S) as (v2 & v2' & Ev2 & Ec2 & St2 & -> & _).
  pose proof (ev_m11000 _ _ _ _ _ _ Ev2 Ec2) as ->.
  pose proof (U_new _ _ _ _ _ _ U1 HnvD St2) as U2.
  assert (LD2 : Mem.load Mfloat32 M2 bD 0 = Some (Vsingle c11000))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ St2); reflexivity).
  (* x, y, z := the s16 casts *)
  sq S le3 M3. apply x_set in S as (vx & Evx & -> & -> & _).
  eapply ev_s16 in Evx; [| exact Lx]. rewrite HyX in Evx. subst vx.
  sq S le4 M4. apply x_set in S as (vy & Evy & -> & -> & _).
  eapply ev_s16 in Evy; [| lk Ly]. rewrite HyY in Evy. subst vy.
  sq S le5 M5. apply x_set in S as (vz & Evz & -> & -> & _).
  eapply ev_s16 in Evz; [| lk Lz]. rewrite HyZ in Evz. subst vz.
  (* *pfloor := NULL *)
  sq S le6 M6.
  apply x_asg in S as (b6 & o6 & bf6 & v6 & v6' & Hl6 & _ & _ & Ha6 & -> & _).
  eapply lv_deref_tv in Hl6 as (E6a & E6b & E6c); [| lk Lp]. subst b6 o6 bf6.
  cbn [typeof] in Ha6.
  pose proof Ha6 as St6. eapply (asg_store _ _ _ _ _ _ _ Mint32) in St6; [| reflexivity].
  pose proof (U_pf _ _ _ _ _ U2 St6) as U6.
  assert (LD6 : Mem.load Mfloat32 M6 bD 0 = Some (Vsingle c11000))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ St6) by (left; exact bD_v); exact LD2).
  clear St1 St2 St6 Ha6 U0 U1 U2 LD2.
  (* the x bounds test *)
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    apply x_seq in Hx as [(? & le7 & M7 & ? & S & Hx) | (S & Hn)] end.
  2:{ eapply bnd_ok in S as (-> & _); [congruence | ptg; reflexivity | exact HbX]. }
  eapply bnd_ok in S as (_ & -> & (v7 & ->)); [| ptg; reflexivity | exact HbX].
  (* the z bounds test *)
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
    apply x_seq in Hx as [(? & le8 & M8 & ? & S & Hx) | (S & Hn)] end.
  2:{ eapply bnd_ok in S as (-> & _); [congruence | ptg; reflexivity | exact HbZ]. }
  eapply bnd_ok in S as (_ & -> & (v8 & ->)); [| ptg; reflexivity | exact HbZ].
  (* cellX, cellZ *)
  sq S le9 M9. apply x_set in S as (vcx & Ecx & -> & -> & _).
  pose proof (fun Q => cell_v _ _ _ _ _ X _ _ Q Ecx Hcx) as Qv. specialize (Qv ltac:(ptg; reflexivity)). subst.
  sq S le10 M10. apply x_set in S as (vcz & Ecz & -> & -> & _).
  pose proof (fun Q => cell_v _ _ _ _ _ Z _ _ Q Ecz Hcz) as Qv. specialize (Qv ltac:(ptg; reflexivity)). subst.
  (* the dynamic list and its call *)
  assert (Sz : Int.signed (Int.repr kz) = kz) by (apply Int.signed_repr; change Int.min_signed with (-2147483648)%Z; change Int.max_signed with 2147483647%Z; lia).
  assert (Sx : Int.signed (Int.repr kx) = kx) by (apply Int.signed_repr; change Int.min_signed with (-2147483648)%Z; change Int.max_signed with 2147483647%Z; lia).
  assert (Ou : Ptrofs.unsigned (Ptrofs.repr (384 * kz + 24 * kx)) = (384 * kz + 24 * kx)%Z) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295%Z; lia).
  sq S le11 M11. apply x_set in S as (vdl & Ehd & -> & -> & _).
  destruct (deref_field ge e _ _ (part_e surface_collision._gDynamicSurfacePartition)
              surface_collision._SurfaceNode surface_collision._next
              (tptr (Tstruct surface_collision._SurfaceNode noattr)) vdl SN_NEXT
              (fun co Hc => proj1 (sn_offsets_ge ge co HC Hc)) eq_refl Ehd) as (l & ofs & HA & Hld).
  destruct (ev_part ge e _ _ _ l ofs HC
              (ffe_other bH bD surface_collision._gDynamicSurfacePartition ltac:(idne) ltac:(idne)) HA)
    as (iz' & ix' & Hz & Hx' & Hs & ->).
  assert (iz' = Int.repr kz) by (revert Hz; ptg; intros E; congruence). subst iz'.
  assert (ix' = Int.repr kx) by (revert Hx'; ptg; intros E; congruence). subst ix'.
  rewrite (part_ofs (Int.repr kz) (Int.repr kx)) in Hld by (rewrite ?Sz, ?Sx; assumption). unfold SN_NEXT in Hld. rewrite Ptrofs.add_zero in Hld.
  rewrite Sz, Sx in Hld. cbn [Mem.loadv] in Hld. rewrite Ou in Hld.
  destruct (Hdv _ Hs) as (Vdp & Ndp).
  rewrite (ld_back _ _ _ _ U6 Vdp Ndp) in Hld.
  assert (FD : floor_head ge m vdl).
  { exists surface_collision._gDynamicSurfacePartition, l, kz, kx. split; [right; left; reflexivity | split; [exact Hs | split; [lia | split; [lia | cbn [Mem.loadv]; rewrite Ou; exact Hld]]]]. }
  clear Hz Hx' HA Hld Hs Ehd Vdp Ndp l.
  sq S le12 M12.
  apply x_seq in S as [(? & leA & MA & ? & Sc & Ss) | (Sc & Hn)]; [| noab Sc Hn].
  destruct (ffl_call _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hpin
              (ffe_other bH bD surface_collision._find_floor_from_list ltac:(idne) ltac:(idne)) Sc)
    as (nd & ax & ay & az & aph & dF & Hargs & _ & -> & Hdc).
  eapply ev_args in Hargs;
    [| exact (ffe_D bH bD) | ptg; reflexivity | ptg; reflexivity | ptg; reflexivity].
  destruct Hargs as (Lnd1 & -> & -> & -> & ->).
  assert (nd = vdl) by (revert Lnd1; ptg; intros E; congruence). subst nd.
  assert (DC : Mem.unchanged_on KP m MA /\ exists dh, Mem.load Mfloat32 MA bD 0 = Some (Vsingle dh)
    /\ (Float32.cmp Cgt dh f = true -> over dh /\ exists b o, dF = Vptr b o)).
  { destruct Hdc as [(-> & ->) | (OLd & h' & Hst' & _ & Hh')].
    - split; [exact U6 | exists c11000; split; [exact LD6 | intros K; rewrite Hf11 in K; discriminate K]].
    - cbn [Mem.storev] in Hst'. rewrite Ptrofs.unsigned_zero in Hst'.
      split; [exact (U_new _ _ _ _ _ _ U6 HnvD Hst') |].
      exists h'. split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Hst'); reflexivity |].
      pose proof Hh' as Hq. destruct Hq as (bq & oq & X' & Z' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eq & _ & _ & _). subst dF.
      pose proof (on_list_back _ _ _ (Hwfs _ FD) _ _ U6 OLd) as OLm. destruct (Hsf _ _ _ FD OLm) as (Vq & Nq).
      intros K. split; [| eauto]. right. split; [exact K |]. exists vdl, (Vptr bq oq). split; [exact FD | split; [exact OLm |]].
      exact (hit_transfer _ _ _ _ _ _ _ (fun ch z => ld_back _ ch bq z U6 Vq Nq) Hh'). }
  clear Hdc Sc. destruct DC as (UA & dh & LDA & Bdh).
  apply x_set in Ss as (vdf & Evdf & -> & -> & _).
  apply ev_tv in Evdf. rewrite PTree.gss in Evdf. injection Evdf as <-.
  (* the static list *)
  sq S le13 M13. apply x_set in S as (hd & Ehd & -> & -> & _).
  destruct (deref_field ge e _ _ (part_e surface_collision._gStaticSurfacePartition)
              surface_collision._SurfaceNode surface_collision._next
              (tptr (Tstruct surface_collision._SurfaceNode noattr)) hd SN_NEXT
              (fun co Hc => proj1 (sn_offsets_ge ge co HC Hc)) eq_refl Ehd) as (l & ofs & HA & Hld).
  destruct (ev_part ge e _ _ _ l ofs HC
              (ffe_other bH bD surface_collision._gStaticSurfacePartition ltac:(idne) ltac:(idne)) HA)
    as (iz' & ix' & Hz & Hx' & Hs & ->).
  assert (iz' = Int.repr kz) by (revert Hz; ptg; intros E; congruence). subst iz'.
  assert (ix' = Int.repr kx) by (revert Hx'; ptg; intros E; congruence). subst ix'.
  rewrite (part_ofs (Int.repr kz) (Int.repr kx)) in Hld by (rewrite ?Sz, ?Sx; assumption). unfold SN_NEXT in Hld. rewrite Ptrofs.add_zero in Hld.
  rewrite Sz, Sx in Hld. cbn [Mem.loadv] in Hld. rewrite Ou in Hld.
  destruct Htp as (bp & hd0 & Hbp & Lhd0 & T0).
  assert (l = bp) by congruence. subst l.
  rewrite (ld_fwd _ _ _ _ _ UA (Hsp _ Hbp) Lhd0) in Hld. injection Hld as <-.
  assert (FH : floor_head ge m hd0).
  { exists surface_collision._gStaticSurfacePartition, bp, kz, kx.
    split; [left; reflexivity | split; [exact Hbp | split; [lia | split; [lia | cbn [Mem.loadv]; rewrite Ou; exact Lhd0]]]]. }
  (* the static call: never NULL *)
  sq S le14 M14.
  apply x_seq in S as [(? & leS & MS & ? & Sc & Ss) | (Sc & Hn)]; [| noab Sc Hn].
  destruct (ffl_call_t _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hpin
              (ffe_other bH bD surface_collision._find_floor_from_list ltac:(idne) ltac:(idne)) Sc)
    as (nd2 & ax2 & ay2 & az2 & aph2 & fl & Hargs2 & _ & -> & Hsc & Cp).
  eapply ev_args in Hargs2;
    [| exact (ffe_H bH bD) | ptg; reflexivity | ptg; reflexivity | ptg; reflexivity].
  destruct Hargs2 as (Lnd & -> & -> & -> & ->).
  assert (nd2 = hd0) by (revert Lnd; ptg; intros E; congruence). subst nd2.
  destruct (Cp X Y Z f Ys eq_refl eq_refl eq_refl HYs (Tfwd _ _ UA FH T0)) as (Nfl & Onl).
  destruct Hsc as [(_ & ->) | (OLf & h & Sth & _ & Hhit)]; [congruence |].
  assert (h = f) by exact (proj1 Onl h Hhit). subst h.
  clear Cp Sc.
  pose proof Hhit as Hhit'.
  destruct Hhit' as (bf & ofl & X' & Z' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ef & EX' & EZ' & _).
  subst fl. injection EX' as <-. injection EZ' as <-.
  pose proof (on_list_back _ _ _ (Hwfs _ FH) _ _ UA OLf) as OLm.
  destruct (Hsf _ _ _ FH OLm) as (Vbf & Nbf). destruct Onl as (_ & ty & Lty & Nty). cbn [Mem.loadv] in Lty.
  cbn [Mem.storev] in Sth. rewrite Ptrofs.unsigned_zero in Sth.
  pose proof (U_new _ _ _ _ _ _ UA HnvH Sth) as US.
  assert (LH : Mem.load Mfloat32 MS bH 0 = Some (Vsingle f))
    by (rewrite (Mem.load_store_same _ _ _ _ _ _ Sth); reflexivity).
  assert (DS : Mem.load Mfloat32 MS bD 0 = Some (Vsingle dh))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Sth) by (left; exact (not_eq_sym HHD)); exact LDA).
  assert (LtyS : Mem.load Mint16signed MS bf (Ptrofs.unsigned ofl) = Some (Vint ty))
    by (rewrite (Mem.load_store_other _ _ _ _ _ _ Sth) by (left; intros ->; exact (HnvH Vbf)); exact Lty).
  clear UA.
  apply x_set in Ss as (vfl & Evfl & -> & -> & _).
  apply ev_tv in Evfl. rewrite PTree.gss in Evfl. injection Evfl as <-.
  (* the SURFACE_INTANGIBLE test: never re-searches *)
  sq S le15 M15.
  assert (IG : (le15 ! surface_collision._floor = Some (Vptr bf ofl) /\ le15 ! surface_collision._dynamicFloor = Some dF)
               /\ le15 ! surface_collision._pfloor = Some (Vptr bpf opf)
               /\ forall ch b z w, (b = bH \/ b = bD) ->
                    Mem.load ch MS b z = Some w -> Mem.load ch M15 b z = Some w).
  { apply x_seq in S as [(? & leJ & MJ & ? & S1 & S2) | (S1 & Hn)]; [| noab S1 Hn].
    apply x_set in S1 as (v13 & _ & -> & -> & _).
    apply x_ite in S2 as (v13' & b13 & _ & _ & S2).
    destruct b13; cbv beta iota in S2.
    - apply x_seq in S2 as [(? & leK & MK & ? & S3 & S4) | (S3 & Hn)]; [| noab S3 Hn].
      apply x_ite in S3 as (vg & bg & Evg & Hbg & S3).
      eapply gp_true in Evg; [| ptg; reflexivity | exact Hbg]. rewrite Evg in S3.
      cbv beta iota in S3.
      apply x_seq in S3 as [(? & leL & ML & ? & S5 & S6) | (S5 & Hn)]; [| noab S5 Hn].
      apply x_set in S5 as (v15 & Ev15 & -> & -> & _).
      eapply ev_field in Ev15; [| reflexivity | exact (fo_type _ HC) | reflexivity].
      destruct Ev15 as (l5 & o5 & Hb5 & L5).
      apply ev_deref_s in Hb5. revert Hb5; ptg; intros Hb5. injection Hb5 as <- <-.
      cbn [Mem.loadv] in L5. rewrite Ptrofs.add_zero in L5.
      rewrite LtyS in L5. injection L5 as <-.
      apply x_set in S6 as (w6 & Ew6 & -> & -> & _).
      eapply ev_eq18 in Ew6; [| ptg; reflexivity | exact Nty]. subst w6.
      apply x_ite in S4 as (v4 & b4 & Ev4 & Hb4 & S4).
      apply ev_tv in Ev4. revert Ev4; ptg; intros Ev4. injection Ev4 as <-.
      cbn in Hb4. injection Hb4 as <-. cbv beta iota in S4. inv S4.
      split; [split; ptg; reflexivity | split; [ptg; exact Lp | auto]].
    - apply x_asg in S2 as (bg & og & bfg & vg & vg' & Hlg & _ & _ & Hag & -> & _).
      eapply (lv_static ge bH bD) in Hlg as (Hsg & -> & ->); [| left; reflexivity].
      destruct (Hst _ _ ltac:(left; reflexivity) Hsg) as (Vg & _).
      split; [split; ptg; reflexivity | split; [ptg; exact Lp |]].
      intros ch b z w Hb Lw. eapply ld_keep_asg; [exact Hag | | exact Lw].
      intros ->. destruct Hb as [-> | ->]; contradiction. }
  clear S. destruct IG as ((IGf & Df14) & IGp & IGl).
  (* the miss counter: floor is not NULL *)
  sq S le16 M16.
  apply x_ite in S as (vm & bm & Evm & Hbm & S).
  eapply eqn_false in Evm; [| exact IGf | exact Hbm]. rewrite Evm in S. cbv beta iota in S. inv S.
  (* dynamicHeight > height ? *)
  sq S le17 M17.
  assert (DY : le17 ! surface_collision._pfloor = Some (Vptr bpf opf) /\ exists r, Mem.load Mfloat32 M17 bH 0 = Some (Vsingle r) /\ over r
    /\ exists b o, le17 ! surface_collision._floor = Some (Vptr b o)).
  { apply x_seq in S as [(? & ? & ? & ? & S1 & S2) | (S1 & Hn)]; [| noab S1 Hn].
    apply x_set in S1 as (v9 & Ev9 & -> & -> & _).
    pose proof (ev_lvar _ _ _ _ _ _ _ (ffe_D bH bD) Ev9) as L9.
    apply x_seq in S2 as [(? & ? & ? & ? & S3 & S4) | (S3 & Hn)]; [| noab S3 Hn].
    apply x_set in S3 as (v10 & Ev10 & -> & -> & _).
    pose proof (ev_lvar _ _ _ _ _ _ _ (ffe_H bH bD) Ev10) as L10.
    rewrite (IGl _ _ _ _ (or_introl eq_refl) LH) in L10. injection L10 as <-.
    apply x_ite in S4 as (vc & bc & Evc & Hbc & S4).
    rewrite (IGl _ _ _ _ (or_intror eq_refl) DS) in L9. injection L9 as <-.
    eapply ev_fgt in Evc; [| ptg; reflexivity | ptg; reflexivity]. rewrite Evc in Hbc.
    destruct (Float32.cmp Cgt dh f) eqn:Cd; cbn in Hbc; injection Hbc as <-; cbv beta iota in S4.
    - destruct (Bdh eq_refl) as (Ov & bd & od & Ed). subst dF.
      apply x_seq in S4 as [(? & ? & ? & ? & S5 & S6) | (S5 & Hn)]; [| noab S5 Hn].
      apply x_set in S5 as (v11 & Ev11 & -> & -> & _). apply ev_tv in Ev11. revert Ev11; ptg; intros Ev11. rewrite Df14 in Ev11. injection Ev11 as <-.
      apply x_seq in S6 as [(? & ? & ? & ? & S7 & S8) | (S7 & Hn)]; [| noab S7 Hn].
      apply x_set in S7 as (v12 & Ev12 & -> & -> & _). pose proof (ev_lvar _ _ _ _ _ _ _ (ffe_D bH bD) Ev12) as L12.
      rewrite (IGl _ _ _ _ (or_intror eq_refl) DS) in L12. injection L12 as <-.
      destruct (x_asg_lvar _ _ _ _ _ _ _ _ _ _ _ (ffe_H bH bD) S8) as (w1 & w1' & Ew1 & Cw1 & Sw & -> & _).
      apply ev_tv in Ew1. rewrite PTree.gss in Ew1. injection Ew1 as <-. cbn in Cw1. injection Cw1 as <-.
      split; [ptg; exact IGp |]. exists dh. split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Sw); reflexivity | split; [exact Ov |]].
      exists bd, od. ptg. reflexivity.
    - inv S4. split; [ptg; exact IGp |]. exists f. split; [exact (IGl _ _ _ _ (or_introl eq_refl) LH) | split; [left; reflexivity |]].
      exists bf, ofl. ptg. exact IGf. }
  clear S. destruct DY as (LP & r & LH17 & Ovr & bfr & ofr & Lfr).
  (* *pfloor := floor *)
  sq S le18 M18.
  apply x_asg in S as (b18 & o18 & bf18 & v18 & v18' & Hl18 & Ev18 & Ec18 & Ha18 & -> & _).
  eapply lv_deref_tv in Hl18 as (E18a & E18b & E18c); [| exact LP]. subst b18 o18 bf18.
  match goal with K : eval_expr _ _ _ _ (Etempvar surface_collision._floor _) v18 |- _ => apply ev_tv in K; rewrite Lfr in K; injection K as <- end.
  match goal with K : sem_cast (Vptr bfr ofr) _ _ _ = Some v18' |- _ => change (Some (Vptr bfr ofr) = Some v18') in K; injection K as <- end.
  assert (PF18 : Mem.load Mint32 M18 bpf (Ptrofs.unsigned opf) = Some (Vptr bfr ofr)).
  { pose proof Ha18 as St18. cbn [typeof] in St18. eapply (asg_store _ _ _ _ _ _ _ Mint32) in St18; [| reflexivity].
    rewrite (Mem.load_store_same _ _ _ _ _ _ St18). reflexivity. }
  pose proof (ld_keep_asg _ _ _ _ _ _ _ _ _ _ _ _ Ha18 bH_v LH17) as L18.
  (* gNumCalls.floor++ *)
  sq S le19 M19.
  apply x_seq in S as [(? & ? & ? & ? & S1 & S2) | (S1 & Hn)]; [| noab S1 Hn].
  apply x_set in S1 as (? & _ & -> & -> & _).
  apply x_asg in S2 as (bc & oc & bfc & vc & vc' & Hlc & _ & _ & Hac & -> & _).
  destruct (lv_calls_floor ge bH bD HC _ _ _ _ _ Hlc) as (Hsc & -> & ->).
  destruct (Hst _ _ ltac:(right; right; left; reflexivity) Hsc) as (Vnc & Npf).
  assert (Nnc : bH <> bc) by (intros ->; exact (HnvH Vnc)).
  pose proof (ld_keep_asg _ _ _ _ _ _ _ _ _ _ _ _ Hac Nnc L18) as L19.
  pose proof (ld_keep_asg _ _ _ _ _ _ _ _ _ _ _ _ Hac (not_eq_sym Npf) PF18) as PF19.
  (* return height *)
  apply x_seq in Hx as [(? & ? & ? & ? & S1 & S2) | (S1 & Hn)]; [| noab S1 Hn].
  apply x_set in S1 as (v20 & Ev20 & -> & -> & _).
  pose proof (ev_lvar _ _ _ _ _ _ _ (ffe_H bH bD) Ev20) as L20. rewrite L19 in L20. injection L20 as <-.
  inv S2. match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply ev_tv in Ht; rewrite PTree.gss in Ht; injection Ht as <- end.
  exists r. split; [reflexivity | split; [exact Ovr | eauto]].
Qed.

End FT.

Lemma fr_two : forall ge bH bD (M m' : mem), Mem.free_list M (blocks_of_env ge (ffe bH bD)) = Some m' ->
  forall b, b <> bH -> b <> bD -> forall ch z, Mem.load ch m' b z = Mem.load ch M b z.
Proof.
  intros ge bH bD M m' H b N1 N2 ch z.
  assert (G : forall l, (forall x, In x l -> fst (fst x) <> b) -> forall M0, Mem.free_list M0 l = Some m' -> Mem.load ch m' b z = Mem.load ch M0 b z).
  { induction l as [| [[b0 lo] hi] l IH]; intros A M0 E; cbn [Mem.free_list] in E; [injection E as ->; reflexivity |].
    destruct (Mem.free M0 b0 lo hi) as [M1 |] eqn:F; [| discriminate E]. rewrite (IH (fun x I => A x (or_intror I)) M1 E).
    eapply Mem.load_free; [exact F |]. left. intros <-. exact (A (b, lo, hi) (or_introl eq_refl) eq_refl). }
  apply (G _) with (2 := H). intros x I. unfold blocks_of_env in I. apply in_map_iff in I as ((id & (b0 & ty)) & <- & I).
  apply PTree.elements_complete in I. unfold ffe in I. rewrite !PTree.gsspec in I. cbn.
  destruct (peq _ _) in I; [injection I as <- _; congruence |]. destruct (peq _ _) in I; [injection I as <- _; congruence |].
  rewrite PTree.gempty in I. discriminate I.
Qed.
(* THE THEOREMS: f or higher, and a floor is found *)
Theorem ff_low : forall (ge : genv), cenv_has ge -> ffl_pinned ge ->
    forall m xv yv zv bpf opf t m' vres X Y Z f Ys kz kx,
      ycast xv = Vint X -> ycast yv = Vint Y -> ycast zv = Vint Z ->
      (-8192 < Int.signed X < 8192)%Z -> (-8192 < Int.signed Z < 8192)%Z -> In Y Ys ->
      Int.sign_ext 16 (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kx ->
      Int.sign_ext 16 (Int.and (Int.divs (Int.add Z (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kz ->
      (0 <= kx < 16)%Z -> (0 <= kz < 16)%Z ->
      Mem.valid_block m bpf ->
      (forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b ->
         Mem.valid_block m b /\ b <> bpf) ->
      ctop X Z f Ys (384 * kz + 24 * kx) ge m ->
      (forall bp, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp ->
         bp <> bpf) ->
      (forall hd, floor_head ge m hd -> wf_list m (fun b => b = bpf) hd) ->
      (forall bp, Genv.find_symbol ge surface_collision._gDynamicSurfacePartition = Some bp -> Mem.valid_block m bp /\ bp <> bpf) ->
      (forall hd b o, floor_head ge m hd -> on_list m hd (Vptr b o) -> Mem.valid_block m b /\ b <> bpf) ->
      Float32.cmp Cgt c11000 f = false ->
      eval_funcall function_entry2 ge m (Internal surface_collision.f_find_floor)
        [xv; yv; zv; Vptr bpf opf] t m' vres ->
      exists r, vres = Vsingle r /\ over f ge m X Z r /\ exists b o, Mem.load Mint32 m' bpf (Ptrofs.unsigned opf) = Some (Vptr b o).
Proof.
  intros ge HC Hpin m xv yv zv bpf opf t m' vres X Y Z f Ys kz kx HyX HyY HyZ HbX HbZ HYs Hcx Hcz Rkx Rkz Hpv Hst Htp Hsp
    Hwfs Hdv Hsf Hf11 H.
  assert (Tfwd : forall M hd, Mem.unchanged_on (keep m (fun b => b = bpf)) m M -> floor_head ge m hd -> topl X Z f Ys m hd -> topl X Z f Ys M hd).
  { intros M hd U Fh T. refine (topl_off _ _ _ _ m M (fun b => b = bpf) _ hd T (Hwfs hd Fh) (fun b o => Hsf hd b o Fh)).
    intros ch b z V N. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. split; assumption. }
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [surface_collision.f_find_floor fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with
  | A1 : Mem.alloc m 0 _ = (?M1, ?b1), A2 : Mem.alloc ?M1 0 _ = (?M2, ?b2) |- _ =>
      rename b1 into bH, b2 into bD, A1 into HA1, A2 into HA2, M1 into mA, M2 into mB
  end.
  assert (HnvH : ~ Mem.valid_block m bH) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA1).
  assert (HnvD : ~ Mem.valid_block m bD)
    by (intro HH; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_block_alloc _ _ _ _ _ HA1 _ HH))).
  assert (HHD : bH <> bD)
    by (intros E; subst; exact (Mem.fresh_block_alloc _ _ _ _ _ HA2 (Mem.valid_new_block _ _ _ _ _ HA1))).
  assert (U0 : Mem.unchanged_on (keep m (fun b => b = bpf)) m mB)
    by (eapply Mem.unchanged_on_trans; eapply Mem.alloc_unchanged_on; eassumption).
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps surface_collision.f_find_floor fn_params] in Hb; injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    rename Hx into HBD end.
    eapply (body_c f Ys kz kx ge m bpf bH bD opf xv yv zv X Y Z HC Hpin HnvH HnvD HHD Hpv HyX HyY HyZ
              HbX HbZ Hst HYs Hcx Hcz Rkx Rkz Htp Hsp Hwfs Hdv Tfwd Hsf Hf11) in HBD;
      [| ptg; reflexivity | ptg; reflexivity | ptg; reflexivity | ptg; reflexivity | exact U0].
  destruct HBD as (r & -> & Ov & bb & oo & Lb). match goal with Ho : outcome_result_value _ _ _ _ |- _ => destruct Ho as (_ & Hc) end.
  change (Some (Vsingle r) = Some vres) in Hc. injection Hc as <-. exists r. split; [reflexivity | split; [exact Ov |]]. exists bb, oo.
  match goal with K : Mem.free_list _ _ = Some m' |- _ => rename K into Hfr end.
  rewrite (fr_two ge bH bD _ _ Hfr); [exact Lb | intros ->; contradiction | intros ->; contradiction].
Qed.
Theorem ff_top : forall (ge : genv), cenv_has ge -> ffl_pinned ge ->
    forall m xv yv zv bpf opf t m' vres X Y Z f Ys kz kx,
      ycast xv = Vint X -> ycast yv = Vint Y -> ycast zv = Vint Z ->
      (-8192 < Int.signed X < 8192)%Z -> (-8192 < Int.signed Z < 8192)%Z -> In Y Ys ->
      Int.sign_ext 16 (Int.and (Int.divs (Int.add X (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kx ->
      Int.sign_ext 16 (Int.and (Int.divs (Int.add Z (Int.repr 8192)) (Int.shl (Int.repr 1) (Int.repr 10))) (Int.repr 15)) = Int.repr kz ->
      (0 <= kx < 16)%Z -> (0 <= kz < 16)%Z ->
      Mem.valid_block m bpf ->
      (forall id b, In id ff_statics -> Genv.find_symbol ge id = Some b ->
         Mem.valid_block m b /\ b <> bpf) ->
      ctop X Z f Ys (384 * kz + 24 * kx) ge m ->
      (forall bp, Genv.find_symbol ge surface_collision._gStaticSurfacePartition = Some bp ->
         bp <> bpf) ->
      (forall hd, floor_head ge m hd -> wf_list m (fun b => b = bpf) hd) ->
      (forall bp, Genv.find_symbol ge surface_collision._gDynamicSurfacePartition = Some bp -> Mem.valid_block m bp /\ bp <> bpf) ->
      (forall hd b o, floor_head ge m hd -> on_list m hd (Vptr b o) -> Mem.valid_block m b /\ b <> bpf) ->
      (forall hd s h, floor_head ge m hd -> on_list m hd s -> ffl_hit m s (Vint X) (Vint Z) h -> Float32.cmp Cgt h f = false) -> Float32.cmp Cgt c11000 f = false ->
      eval_funcall function_entry2 ge m (Internal surface_collision.f_find_floor)
        [xv; yv; zv; Vptr bpf opf] t m' vres ->
      vres = Vsingle f.
Proof.
  intros ge HC Hpin m xv yv zv bpf opf t m' vres X Y Z f Ys kz kx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 HB Hf11 H.
  destruct (ff_low ge HC Hpin m xv yv zv bpf opf t m' vres X Y Z f Ys kz kx H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 Hf11 H)
    as (r & -> & [-> | (G & hd & s & A & B & C)] & _); [reflexivity |].
  rewrite (HB hd s r A B C) in G. discriminate G.
Qed.
