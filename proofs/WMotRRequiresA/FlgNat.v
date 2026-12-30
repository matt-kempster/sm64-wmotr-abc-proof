(* ======================================================================= *)
(* FlgNat.v -- UNWIRED: the special natives and obj_w's FLG (GOAL 2       *)
(* objects, 2026-12-25).                                                    *)
(*   flg_tab    ObjSelf's own-slot table with the running slot's links,     *)
(*              oFlags and curBhvCommand protected: bhv_pole_init,          *)
(*              bhv_pole_base_loop, bhv_init_room, the seven cannon actions *)
(*              and the box's actions 0, 3 and 5 never write field 1;       *)
(*   NR         what a call that may set oFlags bits keeps: every other     *)
(*              slot, the own links and command, and the clear mask;        *)
(*   hitbox_nr / red_init_nr   obj_set_hitbox ORs bit 30 only, and          *)
(*              bhv_red_coin_init writes field 1 through it alone;          *)
(*   cannon_nr  bhv_cannon_base_loop, given that the entries of             *)
(*              sOpenedCannonActions are its seven actions (TabDef.TABS);   *)
(*   flg_nr     NR keeps FLG.                                               *)
(* The two debug natives do nothing here (NativeDone.tpl_id, sp_af); the    *)
(* jumping box's native runs at no live slot (NativeSweep.dead_sites).      *)
(* NOT here:                                                                *)
(*   allocators: bhv_hidden_red_coin_star_init / _loop,                     *)
(*   bhv_cannon_closed_init / _loop, the box's actions 1 and 4.  The only   *)
(*   callee that could write the running slot's oFlags is                   *)
(*   spawn_object_at_origin (a census of the walk, not kept here).  Needed: *)
(*   ObjOrigin.origin_real at every spawn, so rings, the free list, gfx_ok  *)
(*   and the audio facts carried between the spawns of one call; the new    *)
(*   slot runs none of the scripts (OW.flg_other).  Action 4 also ORs bit 14 (a star): *)
(*   d_fun knows that store;                                                *)
(*   bhv_red_coin_loop: the same, and its parentObj must be a whole slot    *)
(*   (it stores field 27 through it);                                       *)
(*   load_object_collision_model (and the box's action 2): the surface      *)
(*   loader stores through loaded surface pointers, so the surface pools    *)
(*   must be off gObjectPool, and transform[] needs a KMat leaf.            *)
(*   bhv_mario_update: a separate site.                                     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Errors.
From SM64.Generated Require object_helpers object_list_processor behavior_actions obj_behaviors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody ObjHelpersBodies PrintBodies MathGeomGated CensusV2 SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvKeep.
From SM64.Proofs.WMotRRequiresA Require ObjAct CollWalk RenderAnim.
From SM64.Proofs.WMotRRequiresA Require ObjFlags.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OF := ObjFlags.
Module OA := ObjAct.
Module OH := object_helpers.
Module BA := behavior_actions.

(* ---------------------------------------------------------------------- *)
(* 1. The table.                                                           *)
(* ---------------------------------------------------------------------- *)
(* the running slot's links, oFlags and curBhvCommand *)
Definition XF : list (Z * Z) := [(96, 104); (140, 144); (460, 464)].
Definition XL : list (Z * Z) := [(96, 104); (460, 464)].

Definition ba_ix : nat :=
  match find (fun e => let '(f, _, _) := e in Pos.eqb f BA._bhv_cannon_base_loop) xotab with
  | Some (_, i, _) => i | None => O end.
Definition can_acts : list ident :=
  [BA._opened_cannon_act_0; BA._opened_cannon_act_1; BA._opened_cannon_act_2; BA._opened_cannon_act_3;
   BA._opened_cannon_act_4; BA._opened_cannon_act_5; BA._opened_cannon_act_6].
Definition box_acts : list ident :=
  [BA._exclamation_box_act_0; BA._exclamation_box_act_3; BA._exclamation_box_act_5].
Definition f_start : list s_cand := s_start ++ map (fun f => (f, ba_ix, [])) (can_acts ++ box_acts).
Definition flg_tab : list s_cand := s_rounds None XF 14 f_start.
Lemma flg_walk_ok : forallb (s_ent_ok None XF (s_tab_of flg_tab)) flg_tab = true.
Proof. vm_compute. reflexivity. Qed.
(* nullary entries of a table (stated over any list: the kernel must never
   unfold flg_tab) *)
Definition f_nul (l : list s_cand) (f : ident) : bool :=
  existsb (fun c => let '(g, _, ks) := c in Pos.eqb g f && match ks with [] => true | _ => false end) l.
Lemma f_nul_in : forall l f, f_nul l f = true -> exists i, In (f, i, []) l.
Proof.
  intros l f H. unfold f_nul in H. apply existsb_exists in H as (((g & i) & ks) & Hin & E).
  apply andb_prop in E as [E1 E2]. apply Pos.eqb_eq in E1. subst g. destruct ks; [ | discriminate E2 ]. exists i. exact Hin.
Qed.
Lemma flg_null_ok : forallb (f_nul flg_tab)
  ([BA._bhv_pole_init; BA._bhv_pole_base_loop; OH._bhv_init_room] ++ can_acts ++ box_acts) = true.
Proof. vm_compute. reflexivity. Qed.
(* ---------------------------------------------------------------------- *)
(* 2. The walk with one more store: own oFlags |= c, c off the mask.       *)
(* ---------------------------------------------------------------------- *)
Definition int32 (ty : type) : bool := match ty with Tint I32 _ _ => true | _ => false end.
(* an int32 lvalue at the running slot's oFlags *)
Definition fl_lv (ce : composite_env) (ss : list ident) (a : expr) : bool :=
  int32 (typeof a) && match lad ce ss a with Some d => d =? 140 | None => false end.
Definition kint (c : expr) : option int :=
  match c with
  | Econst_int n (Tint I32 _ _) => Some n
  | Ebinop Oshl (Econst_int a (Tint I32 Signed _)) (Econst_int b (Tint I32 Signed _)) (Tint I32 _ _) =>
      if Int.ltu b Int.iwordsize then Some (Int.shl a b) else None
  | _ => None
  end.
Definition or_rhs (sk : list ident) (r : expr) : bool :=
  match r with
  | Ebinop Oor (Etempvar t ty) c tyr =>
      mem_i t sk && int32 ty && int32 (typeof c) && int32 tyr
      && match kint c with Some n => Int.eq (Int.and n OW.MOVES0) Int.zero | None => false end
  | _ => false
  end.
Definition d_set ce ss sn sf lv sk (id : ident) (a : expr) : bool :=
  st_set None ss sn sf lv id a && (negb (mem_i id sk) || fl_lv ce ss a).
Definition d_store ce ss sn sf lv sk (l r : expr) : bool :=
  st_store None XF ce lv ss sn sf OSZ l r || (fl_lv ce ss l && or_rhs sk r).
Definition d_call ce ss sn sf lv sk tab dtab (optid : option ident) (a : expr) (al : list expr) : bool :=
  (st_call None XF ce OSZ ss sn sf lv tab [] optid a al || st_call None XF ce OSZ ss sn sf lv dtab [] optid a al)
  && match optid with Some t => negb (mem_i t sk) | None => true end.
Definition fl_temps (ce : composite_env) (ss : list ident) (f : Clight.function) : list ident :=
  let ds := t_defs (fn_body f) in
  filter (fun t => forallb (fun d => negb (Pos.eqb (fst d) t) ||
                     match snd d with Some a => fl_lv ce ss a | None => false end) ds) (map fst (fn_temps f)).
Definition d_fun (ce : composite_env) (tab dtab : stab) (ks : list skind) (f : Clight.function) : bool :=
  let '(ss, sn) := sets_of None ks f in
  let sf := (fresh_of [] ss ks f, kind_params KCel (map fst (fn_params f)) ks) in
  let sk := fl_temps ce ss f in
  let lv := map fst (fn_vars f) in
  SpawnBodies.sw_chk (d_set ce ss sn sf lv sk) (d_store ce ss sn sf lv sk) (d_call ce ss sn sf lv sk tab dtab)
    (fun _ => true) (fn_body f)
  && params_ok ss sn sf (map fst (fn_params f)) ks
  && forallb (fun p => negb (mem_i p sk)) (map fst (fn_params f)).

Definition htab : stab := [(OH._obj_set_hitbox, [KSelf; KAny])].
Definition d_ent_ok (dtab : stab) (fid : ident) (i : nat) (ks : list skind) : bool :=
  match s_body fid i with Some (ce, f) => d_fun ce (s_tab_of flg_tab) dtab ks f | None => false end.
Lemma hitbox_ok : d_ent_ok [] OH._obj_set_hitbox 21%nat [KSelf; KAny] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma red_init_ok : d_ent_ok htab obj_behaviors._bhv_red_coin_init 43%nat [] = true.
Proof. vm_compute. reflexivity. Qed.

(* bhv_cannon_base_loop: the action call, then a walked rest *)
Definition can_call : statement := match fn_body BA.f_bhv_cannon_base_loop with Ssequence c _ => c | _ => Sskip end.
Definition can_rest : statement := match fn_body BA.f_bhv_cannon_base_loop with Ssequence _ r => r | _ => Sskip end.
Lemma can_split : fn_body BA.f_bhv_cannon_base_loop = Ssequence can_call can_rest.
Proof. reflexivity. Qed.
Definition rest_ok : bool :=
  let '(ss, sn) := sets_of None [] BA.f_bhv_cannon_base_loop in
  let ce := prog_comp_env BA.prog in
  SpawnBodies.sw_chk (d_set ce ss sn ([], []) [] []) (d_store ce ss sn ([], []) [] []) (d_call ce ss sn ([], []) [] [] (s_tab_of flg_tab) [])
    (fun _ => true) can_rest.
Lemma can_rest_ok : rest_ok = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dm_can : (prog_defmap BA.prog) ! BA._bhv_cannon_base_loop = Some (Gfun (Internal BA.f_bhv_cannon_base_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma can_live : In BA._sOpenedCannonActions OA.live_tables.
Proof. vm_compute; tauto. Qed.
Lemma can_ents : forallb (f_nul flg_tab) (OA.tentries BA._sOpenedCannonActions) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. Soundness.                                                           *)
(* ---------------------------------------------------------------------- *)
Section WALK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation ge := (lp_ge lp).
  Variables pool gB : block.
  Variable oc : ptrofs.
  Hypothesis Hpool : Genv.find_symbol ge POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol ge GCO = Some gB.
  Hypothesis Hoc : Ptrofs.unsigned oc + OSZ <= Ptrofs.max_unsigned.
  Variable k : int.
  Hypothesis Hk : k = OW.MOVES \/ k = OW.MOVES0.
  Notation u := Ptrofs.unsigned.
  Notation SI' := (SI pool gB oc).
  Notation GV' := (GV None ge xH pool gB).
  Notation TI' := (TI None ge xH pool gB oc).
  Notation TIF' := (TIF None XF ge xH pool gB oc OSZ (fun _ => True)).
  Notation EI' := (EI None ge xH pool gB).
  Notation SFR' XB := (SFR None XB ge xH pool gB oc OSZ).

  Definition clr (v : val) : Prop := exists f, v = Vint f /\ Int.and f k = Int.zero.
  Definition Mk (m : mem) : Prop := exists v, Mem.load Mint32 m pool (u oc + 140) = Some v /\ clr v.
  Definition NR (m m' : mem) : Prop := Mk m -> SFR' XL m m' /\ Mk m'.
  Definition TK (sk : list ident) (le : temp_env) : Prop :=
    forall t v, le ! t = Some v -> mem_i t sk = true -> v = Vundef \/ clr v.
  Definition DG (fd : Clight.fundef) (ks : list skind) : Prop := forall m vargs t m' vres,
    eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (karg None XF ge xH pool gB oc OSZ) ks vargs -> SI' m -> GV' m -> NR m m'.
  Definition HD (dtab : stab) : Prop := forall f ks, st_find f dtab = Some ks -> forall b fd,
    Genv.find_symbol ge f = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> DG fd ks.

  Lemma fr_XL : forall m m', SFR' XF m m' -> SFR' XL m m'.
  Proof.
    intros m m' H. apply (Mem.unchanged_on_implies _ _ _ _ H).
    intros b ofs [(E & [Hn | (r & Hr & Hb)]) | E] _; [ left; exact (conj E (or_introl Hn)) | | right; exact E ].
    left. split; [ exact E | right; exists r; split; [ | exact Hb ] ].
    unfold XL in Hr. unfold XF. cbn [In] in Hr |- *. tauto.
  Qed.
  Lemma Mk_fr : forall m m', GV' m -> SFR' XF m m' -> Mk m -> Mk m'.
  Proof.
    intros m m' G H (v & L & C). exists v. split; [ | exact C ].
    rewrite <- L. refine (Mem.load_unchanged_on_1 _ _ _ Mint32 pool _ H (proj1 G) _).
    intros i Hi. cbn [size_chunk] in Hi. left. split; [ reflexivity | right ].
    exists (140, 144). split; [ unfold XF; cbn [In]; tauto | cbn [fst snd]; lia ].
  Qed.
  Lemma NR_fr : forall m m', GV' m -> SFR' XF m m' -> NR m m'.
  Proof. intros m m' G H Hm. exact (conj (fr_XL m m' H) (Mk_fr m m' G H Hm)). Qed.
  Lemma NR_trans : forall m1 m2 m3, NR m1 m2 -> NR m2 m3 -> NR m1 m3.
  Proof.
    intros m1 m2 m3 A B M. destruct (A M) as (F1 & M2). destruct (B M2) as (F2 & M3).
    exact (conj (SFR_trans _ _ _ _ _ _ _ _ _ _ _ F1 F2) M3).
  Qed.

  Lemma tab_dg : HD (s_tab_of flg_tab).
  Proof.
    intros f ks Hf b fd Hs Hff m vargs t m' vres Hev Hva Hsi Hgv.
    apply (NR_fr m m' Hgv).
    exact (s_fun_frame None XF ge xH pool gB oc OSZ Hpool HgB Hoc (s_tab_of flg_tab) (sLeafS lp)
      (s_leaf_ok lp H12 Hsq pool gB oc None XF xH)
      (s_tab_good lp H12 None XF flg_tab flg_walk_ok)
      ks fd m vargs t m' vres (s_tab_good lp H12 None XF flg_tab flg_walk_ok f ks Hf b fd Hs Hff) Hev Hva Hsi Hgv).
  Qed.

  Section BODY.
    Variable ce : composite_env.
    Hypothesis Hce : cext ge ce.
    Variable dtab : stab.
    Hypothesis Hdt : HD dtab.
    Variables (ss sn : list ident) (sf : list ident * list ident) (sk lv : list ident).
    Variable e : env.
    Hypothesis HE : EI' lv e.
    Notation P := (fun le => TI' ss sn le /\ TIF' sf le /\ TK sk le).

    Lemma i32_mode : forall ty, int32 ty = true -> access_mode ty = By_value Mint32.
    Proof. intros ty H. destruct ty as [ | i s a | | | | | | | ]; try discriminate H. destruct i; try discriminate H. reflexivity. Qed.
    Lemma fl_loc : forall le m a b o bf, TI' ss sn le -> fl_lv ce ss a = true -> eval_lvalue ge e le m a b o bf ->
      b = pool /\ u o = u oc + 140 /\ bf = Full /\ access_mode (typeof a) = By_value Mint32.
    Proof.
      intros le m a b o bf HT H Hl. unfold fl_lv in H. apply andb_prop in H as [Hi H].
      destruct (lad ce ss a) as [d |] eqn:Ed; [ | discriminate H ]. apply Z.eqb_eq in H. subst d.
      destruct (proj2 (s_eval None ge xH pool gB oc Hpool HgB ce Hce ss sn e le m HT lv HE) _ _ _ _ Hl) as (_ & Hp & _).
      destruct (Hp 140 Ed) as (-> & -> & ->).
      split; [ reflexivity | split; [ apply (own_off oc OSZ Hoc); unfold OSZ; lia | split; [ reflexivity | exact (i32_mode _ Hi) ] ] ].
    Qed.
    Lemma fl_read : forall le m a v, TI' ss sn le -> Mk m -> fl_lv ce ss a = true -> eval_expr ge e le m a v -> clr v.
    Proof.
      intros le m a v HT (v0 & L & C) H Hev.
      assert (Hs : lad ce ss a <> None).
      { unfold fl_lv in H. apply andb_prop in H as [_ H]. intros E. rewrite E in H. discriminate H. }
      inversion Hev; subst; try (exfalso; exact (Hs eq_refl)).
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (fl_loc _ _ _ _ _ _ HT H Hl) as (-> & Eo & -> & Am) end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; [ | congruence | congruence ].
      match goal with Ha : access_mode _ = By_value _ |- _ => rewrite Am in Ha; injection Ha as <- end.
      match goal with Hl : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in Hl; rewrite Eo, L in Hl; injection Hl as <- end.
      exact C.
    Qed.

    Lemma kint_eval : forall le m c n v, kint c = Some n -> eval_expr ge e le m c v -> v = Vint n.
    Proof.
      intros le m c n v H Hev. destruct c; try discriminate H.
      - cbn in H. destruct t as [ | i0 s a | | | | | | | ]; try discriminate H. destruct i0; try discriminate H. injection H as <-.
        inv Hev; [ reflexivity | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ].
      - cbn in H. destruct b; try discriminate H. destruct c1; try discriminate H. destruct t0 as [ | i0 s a | | | | | | | ]; try discriminate H.
        destruct i0; try discriminate H. destruct s; try discriminate H. destruct c2; try discriminate H.
        destruct t0 as [ | i1 s a1 | | | | | | | ]; try discriminate H. destruct i1; try discriminate H. destruct s; try discriminate H.
        destruct t as [ | i2 s a2 | | | | | | | ]; try discriminate H. destruct i2; try discriminate H.
        match type of H with context [Int.ltu ?x ?y] => destruct (Int.ltu x y) eqn:Lt; [ | discriminate H ] end. injection H as <-.
        inv Hev; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ].
        repeat match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
          inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
        match goal with Hs : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
          cbn in Hs; unfold sem_shl, sem_shift in Hs; cbn in Hs; rewrite Lt in Hs; injection Hs as <- end. reflexivity.
    Qed.
    Lemma or_read : forall le m r ty v v', TK sk le -> or_rhs sk r = true -> int32 ty = true ->
      eval_expr ge e le m r v -> sem_cast v (typeof r) ty m = Some v' -> clr v'.
    Proof.
      intros le m r ty v v' HK H Hty Hev Hc. destruct r; try discriminate H. cbn in H.
      destruct b; try discriminate H. destruct r1; try discriminate H.
      apply andb_prop in H as [H Hn]. apply andb_prop in H as [H T3]. apply andb_prop in H as [H T2].
      apply andb_prop in H as [Hin T1]. destruct (kint r2) as [n |] eqn:Kn; [ | discriminate Hn ]. apply Int.same_if_eq in Hn.
      inv Hev; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ].
      match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
        inv He; [ | match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end ] end.
      match goal with He : eval_expr _ _ _ _ r2 _ |- _ => pose proof (kint_eval _ _ _ _ _ Kn He) as -> end.
      match goal with Hg : le ! _ = Some ?w |- _ => destruct (HK _ _ Hg Hin) as [-> | (f & -> & Cf)] end;
      cbn [typeof] in *;
      match goal with Hs : sem_binary_operation _ _ _ ?ta _ ?tb _ = Some _ |- _ =>
        destruct ta as [ | ia sa aa | | | | | | | ]; try discriminate T1; destruct ia; try discriminate T1;
        destruct tb as [ | ib sb ab | | | | | | | ]; try discriminate T2; destruct ib; try discriminate T2;
        destruct sa, sb; cbn in Hs; unfold sem_or, sem_binarith in Hs; cbn in Hs; try discriminate Hs; injection Hs as <- end;
      destruct ty as [ | ic sc ac | | | | | | | ]; try discriminate Hty; destruct ic; try discriminate Hty;
      match type of T3 with int32 ?tt = true => destruct tt as [ | id sd ad | | | | | | | ]; try discriminate T3; destruct id; try discriminate T3 end;
      cbn in Hc; injection Hc as <-; exists (Int.or f n); (split; [ reflexivity | ]);
      apply (OF.flg_or _ _ _ Cf); destruct Hk as [-> | ->]; [ | exact Hn | | exact Hn | | exact Hn | | exact Hn ];
      change OW.MOVES with (Int.and OW.MOVES0 OW.MOVES); rewrite <- Int.and_assoc, Hn; apply Int.and_zero_l.
    Qed.

    Lemma d_walk : forall le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
      SpawnBodies.sw_chk (d_set ce ss sn sf lv sk) (d_store ce ss sn sf lv sk) (d_call ce ss sn sf lv sk (s_tab_of flg_tab) dtab)
        (fun _ => true) s = true ->
      P le -> SI' m -> GV' m -> Mk m -> SFR' XL m m' /\ Mk m'.
    Proof.
      intros le m s t le' m' out Hx Hc HP Hsi Hgv HM.
      assert (K : (SFR' XL m m' /\ SI' m' /\ GV' m' /\ Mk m') /\ P le' /\ SpawnBodies.out_ok (fun _ => True) out);
        [ | exact (conj (proj1 (proj1 K)) (proj2 (proj2 (proj2 (proj1 K))))) ].
      refine (SpawnBodies.sw_walk ge e (fun m1 => SFR' XL m m1 /\ SI' m1 /\ GV' m1 /\ Mk m1) P (fun _ => True) _ _ _ _
        _ _ _ (fun _ _ _ _ _ _ _ _ => I) e le m s t le' m' out Hx eq_refl Hc HP
        (conj (SFR_refl _ _ _ _ _ _ _ _ _) (conj Hsi (conj Hgv HM)))).
      - (* set *)
        intros id a le1 m1 v Ho (HT & HF & HK) (_ & S1 & G1 & M1) Hev. unfold d_set in Ho. apply andb_prop in Ho as [Ho Hf].
        assert (Hc1 : s_chk3 None XF ce OSZ [] [] false ss sn sf lv (Sset id a) = true) by exact Ho.
        assert (NL : forall fd ks rf, (fun (_ : Clight.fundef) (_ : list skind) (_ : bool) => False) fd ks rf ->
          forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
          Forall2 (karg3 None XF ge xH pool gB oc OSZ (fun _ => True)) ks vargs -> SI' m -> GV' m ->
          PFR None XF ge xH pool gB oc OSZ (fun _ => True) m m' /\ (rf = true -> FVv XF pool oc OSZ (fun _ => True) vres))
          by (intros ? ? ? []).
        assert (NT : forall f ks, st_find f [] = Some ks -> forall b fd, Genv.find_symbol ge f = Some b ->
          Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
          sGood3 None XF ge OSZ [] [] (fun (_ : Clight.fundef) (_ : list skind) (_ : bool) => False) fd ks (mem_i f []))
          by (intros ? ? E; discriminate E).
        destruct (proj2 (proj1 (s_mutual3 None XF ge xH pool gB oc OSZ Hpool HgB Hoc [] (fun _ => True) [] _ NL NT)
          _ _ _ _ _ _ _ _ (exec_Sset function_entry2 ge e le1 m1 id a v Hev)) ce ss sn sf lv false Hce Hc1 HT HF HE S1 G1)
          as (_ & HT' & HF' & _).
        split; [ exact HT' | split; [ exact HF' | ] ].
        intros t1 v1 Hg Hm. destruct (peq t1 id) as [-> | N].
        + rewrite PTree.gss in Hg. injection Hg as <-. rewrite Hm in Hf. cbn [negb orb] in Hf.
          right. exact (fl_read _ _ _ _ HT M1 Hf Hev).
        + rewrite PTree.gso in Hg by exact N. exact (HK t1 v1 Hg Hm).
      - (* store *)
        intros l r le1 m1 t1 le2 m2 o2 Ho (HT & HF & HK) Hex (F1 & S1 & G1 & M1).
        assert (N : NR m1 m2).
        { unfold d_store in Ho. apply orb_prop in Ho as [Ho | Ho].
          - pose proof (s_store3 None XF ge xH pool gB oc OSZ Hpool HgB Hoc (fun _ => True) ce ss sn sf lv e _ _ _ _ _ _ _ _
              Hce HT HF HE Ho Hex) as HP1.
            apply (NR_fr m1 m2 G1). apply (Mem.unchanged_on_implies _ _ _ _ HP1).
            intros b ofs [(E & [Hn | Hb]) | E] _;
              [ right; left; exact (conj E (conj Hn I)) | right; right; exact (conj E Hb) | left; exact E ].
          - apply andb_prop in Ho as [Hl Hr]. intros _. inv Hex.
            match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (fl_loc _ _ _ _ _ _ HT Hl H) as (-> & Eo & -> & Am) end.
            assert (Ht : int32 (typeof l) = true) by (unfold fl_lv in Hl; exact (proj1 (andb_prop _ _ Hl))).
            match goal with H1 : eval_expr _ _ _ _ r _, H2 : sem_cast _ _ _ _ = Some _ |- _ =>
              pose proof (or_read _ _ _ _ _ _ HK Hr Ht H1 H2) as Cv end.
            match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end; [ | congruence ].
            match goal with Ha : access_mode _ = By_value _ |- _ => rewrite Am in Ha; injection Ha as <- end.
            match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in Hs; rename Hs into St end.
            split.
            + eapply Mem.store_unchanged_on; [ exact St | ]. rewrite Eo. cbn [size_chunk].
              intros i Hi [(_ & [Hno | (q & Hq & Hb)]) | E].
              * apply Hno. unfold own, OSZ. lia.
              * unfold XL in Hq. cbn [In] in Hq. destruct Hq as [<- | [<- | []]]; cbn [fst snd] in Hb; lia.
              * exact (pool_not_PB None ge xH pool gB Hpool HgB E).
            + pose proof (Mem.load_store_same _ _ _ _ _ _ St) as L. rewrite Eo in L.
              destruct Cv as (f & -> & Cf). eexists. split; [ exact L | exists f; exact (conj eq_refl Cf) ]. }
        destruct (N M1) as (F2 & M2).
        exact (conj (SFR_trans _ _ _ _ _ _ _ _ _ _ _ F1 F2)
          (conj (SI_SFR _ _ _ _ _ _ _ _ _ _ S1 G1 F2) (conj (GV_SFR _ _ _ _ _ _ _ _ _ _ G1 F2) M2))).
      - (* call *)
        intros optid a al le1 m1 t1 le2 m2 o2 Ho (HT & HF & HK) Hex (F1 & S1 & G1 & M1).
        unfold d_call in Ho. apply andb_prop in Ho as [Ho Hok].
        assert (W : forall T, HD T -> st_call None XF ce OSZ ss sn sf lv T [] optid a al = true ->
          NR m1 m2 /\ exists vr, le2 = set_opttemp optid vr le1
            /\ match optid with Some t => mem_i t ss = false /\ mem_i t sn = false /\ mem_i t (fst sf) = false /\ mem_i t (snd sf) = false
               | None => True end).
        { intros T HT0 Hs. unfold st_call in Hs. apply andb_prop in Hs as [Hs Hs2].
          destruct a; try discriminate Hs.
          match type of Hs with context [match ?ty with Tfunction _ _ _ => _ | _ => _ end] => destruct ty; try discriminate Hs end.
          apply andb_prop in Hs as [Hs Hof]. apply andb_prop in Hs as [Hlv Hkk]. apply negb_true_iff in Hlv.
          destruct (st_find i T) as [ks |] eqn:Ef; [ | discriminate Hkk ].
          assert (Hn : e ! i = None).
          { destruct (e ! i) as [[b0 tq] |] eqn:E; [ | reflexivity ]. destruct (proj1 HE _ _ _ E) as (_ & _ & H). congruence. }
          inv Hex.
          match goal with H : classify_fun _ = _ |- _ => cbn in H; inv H end.
          match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ H Hn) as (b & Hsy & ->) end.
          match goal with H : eval_exprlist _ _ _ _ _ _ ?va |- _ =>
            assert (Hva : Forall2 (karg None XF ge xH pool gB oc OSZ) ks va)
              by exact (args_sound3 None XF ge xH pool gB oc OSZ Hpool HgB (fun _ => True) ce e _ _ ss sn sf lv al _ _ ks Hce HT HF HE H Hkk) end.
          split.
          - match goal with H1 : Genv.find_funct _ _ = Some _, H2 : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
              exact (HT0 i ks Ef b _ Hsy H1 _ _ _ _ _ H2 Hva S1 G1) end.
          - eexists. split; [ reflexivity | ]. destruct optid as [tt |]; [ | exact I ].
            apply andb_prop in Hs2 as [A1 A2]. apply andb_prop in Hof as [A3 A4]. cbn [mem_i existsb] in A3. rewrite orb_false_r in A3.
            apply negb_true_iff in A1, A2, A3, A4. auto. }
        assert (W2 : NR m1 m2 /\ exists vr, le2 = set_opttemp optid vr le1
            /\ match optid with Some t => mem_i t ss = false /\ mem_i t sn = false /\ mem_i t (fst sf) = false /\ mem_i t (snd sf) = false
               | None => True end)
          by (apply orb_prop in Ho as [Ho | Ho]; [ exact (W _ tab_dg Ho) | exact (W _ Hdt Ho) ]).
        destruct W2 as (N & vr & -> & Ht). destruct (N M1) as (F2 & M2). split.
        { exact (conj (SFR_trans _ _ _ _ _ _ _ _ _ _ _ F1 F2)
            (conj (SI_SFR _ _ _ _ _ _ _ _ _ _ S1 G1 F2) (conj (GV_SFR _ _ _ _ _ _ _ _ _ _ G1 F2) M2))). }
        destruct optid as [tt |]; [ | exact (conj HT (conj HF HK)) ]. destruct Ht as (A1 & A2 & A3 & A4). apply negb_true_iff in Hok.
        cbn [set_opttemp]. split; [ exact (TI_set_out _ _ _ _ _ _ _ _ _ _ _ A1 A2 HT) | split ].
        + intros t2 v2 Hg. destruct (peq t2 tt) as [-> | Ne]; [ split; intros; congruence | ].
          rewrite PTree.gso in Hg by exact Ne. exact (HF t2 v2 Hg).
        + intros t2 v2 Hg Hm. destruct (peq t2 tt) as [-> | Ne]; [ congruence | ].
          rewrite PTree.gso in Hg by exact Ne. exact (HK t2 v2 Hg Hm).
    Qed.
  End BODY.

  (* the temps at entry *)
  Lemma entry_P : forall ss sn sf sk ps ks tms vargs le, params_ok ss sn sf (map fst ps) ks = true ->
    forallb (fun p => negb (mem_i p sk)) (map fst ps) = true ->
    Forall2 (karg None XF ge xH pool gB oc OSZ) ks vargs ->
    bind_parameter_temps ps vargs (create_undef_temps tms) = Some le ->
    TI' ss sn le /\ TIF' sf le /\ TK sk le.
  Proof.
    intros ss sn sf sk ps ks tms vargs le Hpar Hsk Hva Hbp.
    assert (Hpt : forall t0 v, le ! t0 = Some v ->
              (mem_i t0 ss = true -> SVv pool oc v) /\ (mem_i t0 sn = true -> NPv None ge xH pool gB v)
              /\ (mem_i t0 (fst sf) = true -> FVv XF pool oc OSZ (fun _ => True) v)
              /\ (mem_i t0 (snd sf) = true -> CVv None XF ge xH pool gB oc OSZ v)
              /\ (mem_i t0 sk = true -> v = Vundef \/ clr v)).
    { intros t0 v Hgt.
      destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hgt) as [Hu | (i & Hi & Hvi)].
      - apply MtxfBody.create_undef_temps_get in Hu. subst v.
        split; [ | split; [ | split; [ | split ] ] ]; intros _; try (intros b o E; discriminate E). left; reflexivity.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (kk & Hkk).
        pose proof (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hkk Hvi) as Hkv.
        clear -Hpar Hsk Hi Hkk Hkv.
        revert i ks Hpar Hi Hkk.
        induction (map fst ps) as [| p qs IH]; intros i ks Hpar Hi Hkk; [ destruct i; discriminate Hi | ].
        cbn [forallb] in Hsk. apply andb_prop in Hsk as [Hs0 Hsk].
        destruct ks as [| k0 ks]; cbn in Hpar; [ discriminate Hpar | ].
        apply andb_prop in Hpar as [Hpk Hr]. apply andb_prop in Hpk as [Hpk Hp4].
        apply andb_prop in Hpk as [Hpk Hp3]. apply andb_prop in Hpk as [Hp1 Hp2].
        destruct i as [| i]; cbn in Hi, Hkk.
        + injection Hi as <-. injection Hkk as <-.
          split; [ | split; [ | split; [ | split ] ] ]; intros Hm.
          * rewrite Hm in Hp1. destruct k0; try discriminate Hp1. exact Hkv.
          * rewrite Hm in Hp2. destruct k0; try discriminate Hp2. exact Hkv.
          * rewrite Hm in Hp3. destruct k0; try discriminate Hp3. exact Hkv.
          * rewrite Hm in Hp4. destruct k0; try discriminate Hp4. exact Hkv.
          * rewrite Hm in Hs0. discriminate Hs0.
        + exact (IH Hsk i ks Hr Hi Hkk). }
    split; [ | split ].
    - intros t0 v Hgt. destruct (Hpt t0 v Hgt) as (Hq1 & Hq2 & _). exact (conj Hq1 Hq2).
    - intros t0 v Hgt. destruct (Hpt t0 v Hgt) as (_ & _ & Hq3 & Hq4 & _). exact (conj Hq3 Hq4).
    - intros t0 v Hgt. exact (proj2 (proj2 (proj2 (proj2 (Hpt t0 v Hgt))))).
  Qed.

  Theorem d_fun_dg : forall ce dtab ks f, cext ge ce -> HD dtab -> d_fun ce (s_tab_of flg_tab) dtab ks f = true ->
    DG (Internal f) ks.
  Proof.
    intros ce dtab ks f Hce Hdt Hc m vargs t m' vres Hev Hva Hsi Hgv HM.
    unfold d_fun in Hc. destruct (sets_of None ks f) as [ss sn].
    set (sf := (fresh_of [] ss ks f, kind_params KCel (map fst (fn_params f)) ks)) in Hc. clearbody sf.
    set (sk := fl_temps ce ss f) in Hc. clearbody sk. cbv beta zeta in Hc.
    apply andb_prop in Hc as [Hc Hsk]. apply andb_prop in Hc as [Hb Hpar].
    inv Hev.
    match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => rename H into Hav end.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => rename H into Hbp end.
    match goal with H : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename H into Hx end.
    match goal with H : Mem.free_list _ _ = Some _ |- _ => rename H into Hfree end.
    match type of Hav with alloc_variables _ _ _ _ _ ?mm => assert (HF1 : SFR' XF m mm) by exact (ObjWalk.av_unch _ _ _ _ _ _ _ Hav) end.
    assert (HE : EI' (map fst (fn_vars f)) e).
    { split; [ | intros x Hxx; exact (alloc_vars_has _ _ _ _ _ _ Hav x (mem_i_true _ _ Hxx)) ].
      intros x b ty Hxx.
      destruct (alloc_vars_fresh _ _ _ _ _ _ Hav x b ty Hxx) as [Hq0 | (Hp & Hin)];
        [ rewrite PTree.gempty in Hq0; discriminate Hq0 | ].
      destruct Hgv as (G1 & G2).
      split; [ intros E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ G1 Hp)) | ].
      split; [ intros Hpb; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (G2 b Hpb) Hp)) | ].
      exact (mem_i_in _ _ Hin). }
    pose proof (entry_P _ _ _ _ _ _ _ _ _ Hpar Hsk Hva Hbp) as HP.
    destruct (d_walk ce Hce dtab Hdt ss sn sf sk (map fst (fn_vars f)) e HE _ _ _ _ _ _ _ Hx Hb HP
      (SI_SFR _ _ _ _ _ _ _ _ _ _ Hsi Hgv HF1) (GV_SFR _ _ _ _ _ _ _ _ _ _ Hgv HF1) (Mk_fr _ _ Hgv HF1 HM)) as (F2 & M2).
    assert (HF3 : SFR' XF m2 m').
    { apply (ObjWalk.fl_unch _ _ _ _ Hfree). intros b lo hi Hin i _ Hp.
      destruct (ObjWalk.boe_in _ _ _ _ _ Hin) as (x & ty & Hxx).
      destruct (proj1 HE _ _ _ Hxx) as (Hq1 & Hq2 & _).
      destruct Hp as [(E & _) | E]; [ congruence | exact (Hq2 E) ]. }
    pose proof (SFR_trans _ _ _ _ _ _ _ _ _ _ _ (fr_XL _ _ HF1) F2) as F12.
    exact (conj (SFR_trans _ _ _ _ _ _ _ _ _ _ _ F12 (fr_XL _ _ HF3)) (Mk_fr _ _ (GV_SFR _ _ _ _ _ _ _ _ _ _ Hgv F12) HF3 M2)).
  Qed.

  Lemma ent_dg : forall dtab fid i ks, HD dtab -> d_ent_ok dtab fid i ks = true ->
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> DG fd ks.
  Proof.
    intros dtab fid i ks Hdt Hc b fd Hs Hff. unfold d_ent_ok, s_body in Hc.
    destruct (nth_error lprogs i) as [p |] eqn:Hn; [ | discriminate Hc ].
    destruct ((prog_defmap p) ! fid) as [[[fn | ef] | v] |] eqn:Edm; try discriminate Hc.
    destruct (linkorder_resolves_funct lp _ _ _ (oLO lp H12 i p Hn) Edm) as (b' & Hs' & Hff').
    unfold lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-. rewrite Hff' in Hff. injection Hff as <-.
    refine (d_fun_dg (prog_comp_env p) dtab ks fn _ Hdt Hc).
    intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
  Qed.

  Lemma hd_nil : HD [].
  Proof. intros f ks E. discriminate E. Qed.
  (* obj_set_hitbox(o, h) *)
  Theorem hitbox_nr : HD htab.
  Proof.
    intros f ks Hf b fd Hs Hff. unfold htab, st_find in Hf. cbn [find fst] in Hf.
    destruct (Pos.eqb OH._obj_set_hitbox f) eqn:E; [ | discriminate Hf ]. apply Pos.eqb_eq in E. subst f.
    cbn in Hf. injection Hf as <-. exact (ent_dg [] _ _ _ hd_nil hitbox_ok b fd Hs Hff).
  Qed.
  (* bhvRedCoin@7 *)
  Theorem red_init_nr : forall b fd m t m' vres, Genv.find_symbol ge obj_behaviors._bhv_red_coin_init = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m fd [] t m' vres ->
    SI' m -> GV' m -> NR m m'.
  Proof.
    intros b fd m t m' vres Hs Hff Hev Hsi Hgv.
    exact (ent_dg htab _ _ _ hitbox_nr red_init_ok b fd Hs Hff m [] t m' vres Hev (Forall2_nil _) Hsi Hgv).
  Qed.
  (* bhvPoleGrabbing@5 and @9, bhvRedCoin@5, and the action bodies *)
  Theorem null_nr : forall f, f_nul flg_tab f = true -> forall b fd m t m' vres, Genv.find_symbol ge f = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m fd [] t m' vres ->
    SI' m -> GV' m -> NR m m'.
  Proof.
    intros f Hf b fd m t m' vres Hs Hff Hev Hsi Hgv. destruct (f_nul_in flg_tab f Hf) as (i & Hin).
    apply (NR_fr m m' Hgv).
    exact (obj_body_frame_x lp H12 Hsq pool gB oc Hpool HgB Hoc None XF xH flg_tab flg_walk_ok f i [] b fd m [] t m' vres
      Hin Hs Hff Hev (Forall2_nil _) Hsi Hgv).
  Qed.

  (* cur_obj_call_action_function(table): one entry of the table is called *)
  Lemma caf_inv : forall bt bf fd m t0 m' vres,
    Genv.find_symbol ge OA.CAF = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [Vptr bt Ptrofs.zero] t0 m' vres ->
    exists b3 z f3 t1 vr, Mem.load Mint32 m bt z = Some (Vptr b3 Ptrofs.zero)
      /\ Genv.find_funct ge (Vptr b3 Ptrofs.zero) = Some f3 /\ eval_funcall function_entry2 ge m f3 [] t1 m' vr.
  Proof.
    intros bt bf fd m t0 m' vres Hbf Hff Hev.
    destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) OA.dm_caf) as (b' & Hs' & Hff').
    unfold lp_ge in Hbf, Hff. rewrite Hbf in Hs'. injection Hs' as <-. rewrite Hff' in Hff. injection Hff as <-.
    inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => cbn in Ha; inv Ha end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in Hb; injection Hb as Hle end.
    match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => cbn in Hfl; injection Hfl as Hm' end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      cbn [fn_body object_helpers.f_cur_obj_call_action_function] in Hx; inv Hx end.
    2: { match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _, Hn : _ <> Out_normal |- _ =>
           destruct (OA.sets3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1) as (_ & E & _); exact (False_ind _ (Hn E)) end. }
    match goal with H1 : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      destruct (OA.sets3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1) as (-> & _ & v1 & v2 & v3 & Hv3 & ->) end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H2 end.
    match goal with Hc : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Hc; [ | match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end ] end.
    match goal with Hg : (PTree.set ?x _ _) ! ?x = Some _ |- _ => rewrite PTree.gss in Hg; injection Hg as <- end.
    inv Hv3.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
    match goal with Hb : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ =>
      inv Hb; [ | match goal with Hl : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Hl end ] end.
    match goal with Ha : eval_expr _ _ _ _ (Etempvar object_helpers._actionFunctions _) _ |- _ =>
      inv Ha; [ | match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end ] end.
    match goal with Hg : (PTree.set _ _ (PTree.set _ _ _)) ! object_helpers._actionFunctions = Some _ |- _ =>
      rewrite PTree.gso in Hg by discriminate; rewrite PTree.gso in Hg by discriminate;
      rewrite PTree.gss in Hg; injection Hg as <- end.
    match goal with Hs : sem_binary_operation _ Oadd (Vptr bt _) _ _ _ _ = Some (Vptr ?l ?o) |- _ =>
      assert (El : l = bt)
        by (cbn in Hs; unfold sem_add in Hs; cbn in Hs;
            match type of Hs with context [match ?v with _ => _ end] => destruct v end;
            try discriminate Hs; injection Hs as <- _; reflexivity); subst l end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
      try (match goal with Ha : access_mode _ = By_reference |- _ => cbn in Ha; discriminate Ha end);
      try (match goal with Ha : access_mode _ = By_copy |- _ => cbn in Ha; discriminate Ha end).
    match goal with Ha : access_mode _ = By_value _ |- _ => cbn in Ha; injection Ha as <- end.
    match goal with Hl : Mem.loadv _ _ _ = Some v3 |- _ => cbn in Hl; rename Hl into Hld end.
    match goal with Hf : Genv.find_funct _ v3 = Some _ |- _ => rename Hf into Hf3 end.
    destruct v3 as [| | | | | b3 o3]; try discriminate Hf3.
    assert (Eo3 : o3 = Ptrofs.zero)
      by (unfold Genv.find_funct in Hf3; destruct (Ptrofs.eq_dec o3 Ptrofs.zero); [ assumption | discriminate Hf3 ]).
    subst o3.
    match goal with Hx : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hx end.
    match goal with Hc : eval_funcall _ _ _ _ [] _ _ _ |- _ =>
      exact (ex_intro _ b3 (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ (conj Hld (conj Hf3 Hc))))))) end.
  Qed.

  (* bhvCannon@12: RO_tab, the live action tables' entries (ObjAct), is what
     TabDef.TABS (branch objw-split) carries *)
  Theorem cannon_nr : forall b fd m t m' vres, Genv.find_symbol ge BA._bhv_cannon_base_loop = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> eval_funcall function_entry2 ge m fd [] t m' vres ->
    OA.RO_tab ge m -> SI' m -> GV' m -> NR m m'.
  Proof.
    intros b fd m t m' vres Hs Hff Hev Hro Hsi Hgv.
    destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_beh lp H12) dm_can) as (b' & Hs' & Hff').
    unfold lp_ge in Hs, Hff. rewrite Hs in Hs'. injection Hs' as <-. rewrite Hff' in Hff. injection Hff as <-.
    assert (Hce : cext ge (prog_comp_env BA.prog))
      by (intros id co Hco; exact (linkorder_comp_env_extends lp BA.prog id co (linked12_LO_beh lp H12) Hco)).
    destruct (CollWalk.fentry _ _ _ _ _ _ _ Hev eq_refl) as (le & le' & out & Hb & Hx).
    rewrite can_split in Hx.
    assert (N1 : forall t1 le1 m1 o1, exec_stmt function_entry2 ge empty_env le m can_call t1 le1 m1 o1 -> le1 = le /\ o1 = Out_normal /\ NR m m1).
    { intros t1 le1 m1 o1 Hc. unfold can_call in Hc. inv Hc.
      match goal with H : classify_fun _ = _ |- _ => cbn in H; inv H end.
      match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ =>
        destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ H (PTree.gempty _ _)) as (bf & Hsy & ->) end.
      split; [ reflexivity | split; [ reflexivity | ] ].
      match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
      match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end.
      match goal with H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H end;
        [ match goal with H : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in H; discriminate H end | ].
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end;
        try (match goal with H : access_mode _ = _ |- _ => cbn in H; discriminate H end).
      match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
      match goal with H1 : Genv.find_funct _ (Vptr bf _) = Some _, H2 : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
        destruct (caf_inv _ _ _ _ _ _ _ Hsy H1 H2) as (b3 & z & f3 & t3 & vr3 & Ld & F3 & Ev3) end.
      match goal with H : Genv.find_symbol _ BA._sOpenedCannonActions = Some _ |- _ =>
        destruct (Hro _ _ _ _ _ can_live H Ld) as (g & Hin & Hg) end.
      pose proof (proj1 (forallb_forall _ _) can_ents g (OA.tentries_in _ _ _ Hin)) as Hn. cbv beta in Hn.
      exact (null_nr g Hn b3 f3 _ _ _ _ Hg F3 Ev3 Hsi Hgv). }
    apply RenderAnim.seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Ho)];
      [ | destruct (N1 _ _ _ _ H1) as (_ & E & _); exact (False_ind _ (Ho E)) ].
    destruct (N1 _ _ _ _ H1) as (-> & _ & N). intros HM. destruct (N HM) as (F1 & M1).
    pose proof can_rest_ok as CK. unfold rest_ok in CK. destruct (sets_of None [] BA.f_bhv_cannon_base_loop) as [ss sn].
    destruct (entry_P ss sn ([], []) [] [] [] _ [] le eq_refl eq_refl (Forall2_nil _) Hb) as (P1 & P2 & P3).
    assert (E0' : EI' [] empty_env)
      by (split; [ intros x b0 ty E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]).
    destruct (d_walk (prog_comp_env BA.prog) Hce [] hd_nil ss sn ([], []) [] [] empty_env E0'
      _ _ _ _ _ _ _ H2 CK (conj P1 (conj P2 P3)) (SI_SFR _ _ _ _ _ _ _ _ _ _ Hsi Hgv F1) (GV_SFR _ _ _ _ _ _ _ _ _ _ Hgv F1) M1) as (F2 & M2).
    exact (conj (SFR_trans _ _ _ _ _ _ _ _ _ _ _ F1 F2) M2).
  Qed.
End WALK.

(* ---------------------------------------------------------------------- *)
(* 4. NR keeps FLG.                                                        *)
(* ---------------------------------------------------------------------- *)
(* the running slot k0 runs a pinned script: ObjWorld.ow_flg's clause at
   every slot *)
Theorem flg_nr : forall lp pool gB k0 s0 m m', Genv.find_symbol (lp_ge lp) POOL = Some pool ->
  0 <= k0 < OW.NSLOT -> In s0 OW.flg_ids -> OW.runs (lp_ge lp) pool m k0 s0 = true -> OW.flg_at (lp_ge lp) pool m k0 ->
  (forall s, In s OW.vel_ids -> OW.runs (lp_ge lp) pool m k0 s = false) -> Plt pool (Mem.nextblock m) ->
  (forall k, k = OW.MOVES \/ k = OW.MOVES0 -> NR lp pool gB (Ptrofs.repr (k0 * OW.OSZ)) k m m') ->
  forall j, OW.flg_at (lp_ge lp) pool m j -> OW.flg_at (lp_ge lp) pool m' j.
Proof.
  intros lp pool gB k0 s0 m m' Hpool Hk0 Hs0 R0 F0 NV0 Vp N.
  assert (Uo : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) = k0 * OW.OSZ).
  { apply Ptrofs.unsigned_repr. unfold OW.NSLOT in Hk0. unfold OW.OSZ. change Ptrofs.max_unsigned with 4294967295. lia. }
  assert (K : forall s, In s OW.flg_ids -> OW.runs (lp_ge lp) pool m k0 s = true ->
    Mk pool (Ptrofs.repr (k0 * OW.OSZ)) (OW.msk s) m).
  { intros s Hs Rs. destruct (F0 s Hs Rs) as ((f & L & C) & _). exists (Vint f). rewrite Uo. split; [ exact L | exists f; exact (conj eq_refl C) ]. }
  destruct (N _ (OF.msk_or s0) (K s0 Hs0 R0)) as (U & _).
  assert (LD : forall j off, 0 <= off -> off + 4 <= 608 -> j <> k0 \/ off = OW.O_CMD ->
    Mem.load Mint32 m' pool (j * OW.OSZ + off) = Mem.load Mint32 m pool (j * OW.OSZ + off)).
  { intros j off O1 O2 C. refine (Mem.load_unchanged_on_1 _ _ _ Mint32 pool _ U Vp _).
    intros i Hi. cbn [size_chunk] in Hi. left. split; [ reflexivity | ]. destruct C as [C | ->].
    - left. unfold own. rewrite Uo. unfold OSZ, OW.OSZ in *. lia.
    - destruct (Z.eq_dec j k0) as [-> | Nj]; [ right | left; unfold own; rewrite Uo; unfold OSZ, OW.OSZ, OW.O_CMD in *; lia ].
      exists (460, 464). split; [ unfold XL; cbn [In]; tauto | cbn [fst snd]; rewrite Uo; unfold OW.O_CMD in Hi; lia ]. }
  assert (Cmd : forall j, OW.ld32 m' pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 m pool (j * OW.OSZ + OW.O_CMD)).
  { intros j. rewrite !BhvKeep.ld32_load. apply LD; [ unfold OW.O_CMD; lia | unfold OW.O_CMD; lia | right; reflexivity ]. }
  intros j Fj. destruct (Z.eq_dec j k0) as [-> | Nj].
  2: { apply (OW.flg_at_ext (lp_ge lp) pool m m' j); [ | apply LD; [ unfold OW.O_OFLAGS; lia | unfold OW.O_OFLAGS; lia | left; exact Nj ] | intros s _ _; split; (refine (Mem.load_unchanged_on_1 _ _ _ Mfloat32 pool _ U Vp _); intros i Hi; cbn [size_chunk] in Hi; left; split; [ reflexivity | left; unfold own; rewrite Uo; unfold OSZ, OW.OSZ in *; lia ]) | exact Fj ].
       intros s _ Rs. rewrite (OF.runs_eq (lp_ge lp) pool m m' j s (Cmd j)) in Rs. exact Rs. }
  intros s Hs Rs. rewrite (OF.runs_eq (lp_ge lp) pool m m' k0 s (Cmd k0)) in Rs.
  split; [ | intros Iv; rewrite (NV0 s Iv) in Rs; discriminate Rs ].
  destruct (N _ (OF.msk_or s) (K s Hs Rs)) as (_ & (v & L & f & -> & C)). rewrite Uo in L. exists f. exact (conj L C).
Qed.
