(* ======================================================================= *)
(* ObjFamily.v -- the script family of a slot during one cur_obj_update    *)
(* (GOAL 2 objects, W2, 2026-11-07).                                       *)
(*                                                                         *)
(* FOUND (BhvStep, 2b3aca2b): the per-row keeps took the VM state from     *)
(* anywhere in vm_tab, so a field store of one script was applied to a     *)
(* slot running any other (bhvPoleGrabbing's SET_INT(oInteractType, POLE)  *)
(* on a generic slot breaks ow_cls).  The repair ties the state to the     *)
(* slot's script by a CLASS that every VM step keeps.                      *)
(*                                                                         *)
(* cls s: the facts obj_w reads off the script a slot runs -- special      *)
(* (ObjWorld.sp_scripts: the pole, cannon, boxes, red-coin star, Mario),   *)
(* a list-12 script (ObjCensus.live12, ow_dry12), live (ObjWorld.live_bhvs, *)
(* ow_script), a PARENT_BIT_CLEAR script (pbc_ids, ow_par), and the box /  *)
(* lid / coin-formation scripts (ow_ter's runs).  fam_chk_ok (vm): from a  *)
(* live script every VM step lands in a script of the same class.  The    *)
(* vm probe (2026-11-07) found 6 cross-script edges among 95 scripts; the  *)
(* two that change class start in cut scripts (bhvSpawnedStar,             *)
(* bhvObjectWaveTrail), which no slot runs (ow_script).                    *)
(* ======================================================================= *)

From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus.
From SM64.Generated Require behavior_data.
Import ListNotations.
Local Open Scope Z_scope.

Module OW := ObjWorld.

Definition memi (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.

Lemma memi_in : forall x l, memi x l = true <-> In x l.
Proof.
  intros x l. unfold memi. rewrite existsb_exists. split.
  - intros (y & Hy & E). apply Pos.eqb_eq in E. subst y. exact Hy.
  - intros H. exists x. split; [ exact H | apply Pos.eqb_refl ].
Qed.

(* the computed lists come in as arguments, so a vm check evaluates each
   once (a constant inside the per-state function is re-run per call) *)
Definition MISTS : ident := behavior_data._bhvMistParticleSpawner.
Definition clsw (sp l12 lv pbc : list ident) (s : ident) : list bool :=
  [memi s sp; memi s l12; memi s lv; memi s pbc;
   Pos.eqb s OW.BOXS; Pos.eqb s OW.LIDS; Pos.eqb s OW.COINF;
   (* 2026-11-09: the pole and the cannon base (ObjWorld.pin_ok reads them) *)
   Pos.eqb s OW.POLES; Pos.eqb s OW.CANS; Pos.eqb s OW.TEXTS]
  (* 2026-11-13: the slot table's scripts (ObjWorld.slot_tab); the mist
     spawner too: one of the two scripts with a SPAWN_CHILD (ObjStep.NX) *)
  (* 2026-12-28: the coin formation's coins (ObjWorld.fix_ok) *)
  (* and the scripts whose height it pins (sink_ids) *)
  ++ map (Pos.eqb s) (MISTS :: OW.tab_scripts ++ OW.COINFS :: OW.sink_ids).

Definition cls (s : ident) : list bool :=
  clsw OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids s.

Fixpoint bl_eqb (a b : list bool) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Bool.eqb x y && bl_eqb a' b'
  | _, _ => false
  end.

Lemma bl_eqb_eq : forall a b, bl_eqb a b = true -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] H; cbn in H; try discriminate; [ reflexivity | ].
  apply andb_prop in H as [H1 H2]. apply Bool.eqb_prop in H1. rewrite H1, (IH _ H2). reflexivity.
Qed.

(* THE CHECK: from a live script, every step keeps the class *)
Definition fam_chk (tab : list vst) (sp l12 lv pbc : list ident) : bool :=
  forallb (fun st => negb (memi (v_s st) lv)
                     || match succs st with
                        | Some l => forallb (fun x => bl_eqb (clsw sp l12 lv pbc (v_s x))
                                                             (clsw sp l12 lv pbc (v_s st))) l
                        | None => true
                        end) tab.

Lemma fam_chk_ok : fam_chk vm_tab OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* generic in the lists, so no conversion meets a computed one *)
Lemma fam_chk_step : forall tab sp l12 lv pbc, fam_chk tab sp l12 lv pbc = true ->
  forall st l st', In st tab -> In (v_s st) lv -> succs st = Some l -> In st' l ->
  clsw sp l12 lv pbc (v_s st') = clsw sp l12 lv pbc (v_s st).
Proof.
  intros tab sp l12 lv pbc F st l st' Hst Hl Hs Hin. unfold fam_chk in F.
  rewrite forallb_forall in F. specialize (F st Hst). cbv beta in F.
  assert (Hm : memi (v_s st) lv = true) by (apply memi_in; exact Hl).
  rewrite Hm, Hs in F. cbn [negb orb] in F. rewrite forallb_forall in F.
  exact (bl_eqb_eq _ _ (F st' Hin)).
Qed.

Theorem fam_step : forall st l st', In st vm_tab -> In (v_s st) OW.live_bhvs ->
  succs st = Some l -> In st' l -> cls (v_s st') = cls (v_s st).
Proof.
  intros st l st' Hst Hl Hs Hin. unfold cls.
  exact (fam_chk_step _ _ _ _ _ fam_chk_ok st l st' Hst Hl Hs Hin).
Qed.


(* The facts a class shares, proved GENERIC in the lists: a kernel check of
   a lemma stated on cls itself unfolds the computed lists (cls_live's Qed
   hung), so every lemma below is proved over variables and instantiated. *)
Section Generic.
Variables sp l12 lv pbc : list ident.

Lemma g_bit : forall s s' n, clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' ->
  nth n (clsw sp l12 lv pbc s) false = nth n (clsw sp l12 lv pbc s') false.
Proof. intros s s' n E. rewrite E. reflexivity. Qed.

Lemma g_mem : forall s s' n l, nth n (clsw sp l12 lv pbc s) false = memi s l ->
  nth n (clsw sp l12 lv pbc s') false = memi s' l ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (In s l <-> In s' l).
Proof.
  intros s s' n l H1 H2 E. rewrite <- !memi_in, <- H1, <- H2, (g_bit s s' n E). reflexivity.
Qed.

Lemma g_sp : forall s s', clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (In s sp <-> In s' sp).
Proof. intros s s'. apply (g_mem s s' 0 sp); reflexivity. Qed.

Lemma g_l12 : forall s s', clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (In s l12 <-> In s' l12).
Proof. intros s s'. apply (g_mem s s' 1 l12); reflexivity. Qed.

Lemma g_lv : forall s s', clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (In s lv <-> In s' lv).
Proof. intros s s'. apply (g_mem s s' 2 lv); reflexivity. Qed.

Lemma g_pbc : forall s s', clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (In s pbc <-> In s' pbc).
Proof. intros s s'. apply (g_mem s s' 3 pbc); reflexivity. Qed.

Lemma g_eqb : forall s s' n x, nth n (clsw sp l12 lv pbc s) false = Pos.eqb s x ->
  nth n (clsw sp l12 lv pbc s') false = Pos.eqb s' x ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = x <-> s' = x).
Proof.
  intros s s' n x H1 H2 E. pose proof (g_bit s s' n E) as B. rewrite H1, H2 in B.
  split; intros Ex; subst; rewrite Pos.eqb_refl in B; apply Pos.eqb_eq; [ exact (eq_sym B) | exact B ].
Qed.

Lemma g_id : forall s s' x, In x [OW.BOXS; OW.LIDS; OW.COINF] ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = x <-> s' = x).
Proof.
  intros s s' x Hx. destruct Hx as [<- | [<- | [<- | []]]];
    [ apply (g_eqb s s' 4) | apply (g_eqb s s' 5) | apply (g_eqb s s' 6) ]; reflexivity.
Qed.

Lemma g_id2 : forall s s' x, In x [OW.POLES; OW.CANS; OW.TEXTS] ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = x <-> s' = x).
Proof.
  intros s s' x Hx. destruct Hx as [<- | [<- | [<- | []]]];
    [ apply (g_eqb s s' 7) | apply (g_eqb s s' 8) | apply (g_eqb s s' 9) ]; reflexivity.
Qed.
(* the slot table's scripts: the class's tail is one bit per script *)
Lemma map_eqb_id : forall (l : list ident) s s' x, map (Pos.eqb s) l = map (Pos.eqb s') l -> In x l ->
  (s = x <-> s' = x).
Proof.
  induction l as [| y l IH]; intros s s' x E Hx; [ destruct Hx | ].
  cbn [map] in E. injection E as E1 E2. destruct Hx as [-> | Hx]; [ | exact (IH s s' x E2 Hx) ].
  split; intros Ex; subst; rewrite Pos.eqb_refl in E1; apply Pos.eqb_eq; [ exact (eq_sym E1) | exact E1 ].
Qed.

Lemma g_tab : forall s s' x, In x OW.tab_scripts ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = x <-> s' = x).
Proof.
  intros s s' x Hx E. unfold clsw in E. apply (f_equal (skipn 10)) in E. cbn [app skipn] in E.
  apply (map_eqb_id _ s s' x E). right. apply in_or_app. left. exact Hx.
Qed.

Lemma g_mist : forall s s',
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = MISTS <-> s' = MISTS).
Proof.
  intros s s' E. unfold clsw in E. apply (f_equal (skipn 10)) in E. cbn [app skipn] in E.
  exact (map_eqb_id _ s s' MISTS E (or_introl eq_refl)).
Qed.

Lemma g_cfs : forall s s',
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = OW.COINFS <-> s' = OW.COINFS).
Proof.
  intros s s' E. unfold clsw in E. apply (f_equal (skipn 10)) in E. cbn [app skipn] in E.
  apply (map_eqb_id _ s s' OW.COINFS E). right. apply in_or_app. right. left. reflexivity.
Qed.

Lemma g_sink : forall s s' x, In x OW.sink_ids ->
  clsw sp l12 lv pbc s = clsw sp l12 lv pbc s' -> (s = x <-> s' = x).
Proof.
  intros s s' x Hx E. unfold clsw in E. apply (f_equal (skipn 10)) in E. cbn [app skipn] in E.
  apply (map_eqb_id _ s s' x E). right. apply in_or_app. right. right. exact Hx.
Qed.
End Generic.

Notation CL s := (clsw OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids s).

(* THE FAMILY of a start script s0: the states whose script has s0's class
   and is live (stated on clsw with the lists spelled out, so the kernel
   only ever compares them syntactically) *)
(* MARIO's script (2026-11-07, for obj_w's ow_mvm / ow_mact at the step's
   exit): a bhvMario state steps only to bhvMario states, and every frame
   it holds is a repeat count or a bhvMario address (vm, over vm_tab) *)
Definition MARIO : ident := behavior_data._bhvMario.

Definition fr_in (s : ident) (f : frame) : bool :=
  match f with FAddr t _ => Pos.eqb t s | FCount => true end.

Definition own_chk (s : ident) (tab : list vst) : bool :=
  forallb (fun st => negb (Pos.eqb (v_s st) s)
                     || (forallb (fr_in s) (v_k st)
                         && match succs st with
                            | Some l => forallb (fun x => Pos.eqb (v_s x) s) l
                            | None => true
                            end)) tab.

Lemma own_chk_ok : own_chk MARIO vm_tab = true.
Proof. vm_compute. reflexivity. Qed.

Lemma own_chk_st : forall s tab st, own_chk s tab = true -> In st tab -> v_s st = s ->
  forallb (fr_in s) (v_k st) = true
  /\ match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) s) l = true | None => True end.
Proof.
  intros s tab st F Hst Es. unfold own_chk in F. rewrite forallb_forall in F.
  specialize (F st Hst). cbv beta in F. rewrite Es, Pos.eqb_refl in F. cbn [negb orb] in F.
  apply andb_prop in F as [F1 F2]. split; [ exact F1 | ].
  destruct (succs st); [ exact F2 | exact I ].
Qed.

Lemma mario_step : forall st l st', In st vm_tab -> v_s st = MARIO -> succs st = Some l -> In st' l ->
  v_s st' = MARIO.
Proof.
  intros st l st' Hst Es Hs Hin. destruct (own_chk_st _ _ _ own_chk_ok Hst Es) as (_ & F).
  rewrite Hs, forallb_forall in F. apply Pos.eqb_eq. exact (F st' Hin).
Qed.

Lemma mario_frames : forall st f, In st vm_tab -> v_s st = MARIO -> In f (v_k st) ->
  f = FCount \/ exists i, f = FAddr MARIO i.
Proof.
  intros st f Hst Es Hf. destruct (own_chk_st _ _ _ own_chk_ok Hst Es) as (F & _).
  rewrite forallb_forall in F. specialize (F f Hf).
  destruct f as [t i |]; [ right | left; reflexivity ].
  cbn [fr_in] in F. apply Pos.eqb_eq in F. subst t. exists i. reflexivity.
Qed.

Definition Qfam (s0 : ident) (st : vst) : Prop :=
  CL (v_s st) = CL s0 /\ In (v_s st) OW.live_bhvs /\ (s0 = MARIO -> v_s st = MARIO)
  (* 2026-12-28 (P14, P15): the update is walked, so it is no turn script
     whose height obj_w pins (ObjWorld.sink_ids; TurnTab.turn_scripts) *)
  /\ ~ In s0 OW.sink_ids.

Theorem Qfam_closed : forall s0 st l st', In st vm_tab -> Qfam s0 st -> succs st = Some l -> In st' l ->
  Qfam s0 st'.
Proof.
  intros s0 st l st' Hst (Ec & Hl & Hm & Hns) Hs Hin.
  pose proof (fam_chk_step _ _ _ _ _ fam_chk_ok st l st' Hst Hl Hs Hin) as E.
  split; [ rewrite E; exact Ec | split; [ | split; [ | exact Hns ] ] ].
  - exact (proj2 (g_lv OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids _ _ E) Hl).
  - intros E0. exact (mario_step st l st' Hst (Hm E0) Hs Hin).
Qed.

Lemma Qfam_mario : forall s0 st, Qfam s0 st -> s0 = MARIO -> v_s st = MARIO.
Proof. intros s0 st (_ & _ & H & _) E. exact (H E). Qed.

Lemma Qfam_live : forall s0 st, Qfam s0 st -> In (v_s st) OW.live_bhvs.
Proof. intros s0 st (_ & H & _). exact H. Qed.

(* what a family member shares with its start script *)
Lemma Qfam_sp : forall s0 st, Qfam s0 st -> (In (v_s st) OW.sp_scripts <-> In s0 OW.sp_scripts).
Proof. intros s0 st (E & _). exact (g_sp _ _ _ _ _ _ E). Qed.

Lemma Qfam_live12 : forall s0 st, Qfam s0 st -> (In (v_s st) ObjCensus.live12 <-> In s0 ObjCensus.live12).
Proof. intros s0 st (E & _). exact (g_l12 _ _ _ _ _ _ E). Qed.

Lemma Qfam_pbc : forall s0 st, Qfam s0 st -> (In (v_s st) OW.pbc_ids <-> In s0 OW.pbc_ids).
Proof. intros s0 st (E & _). exact (g_pbc _ _ _ _ _ _ E). Qed.

Lemma Qfam_id : forall s0 st x, In x [OW.BOXS; OW.LIDS; OW.COINF] -> Qfam s0 st ->
  (v_s st = x <-> s0 = x).
Proof. intros s0 st x Hx (E & _). exact (g_id _ _ _ _ _ _ _ Hx E). Qed.

Lemma Qfam_id2 : forall s0 st x, In x [OW.POLES; OW.CANS; OW.TEXTS] -> Qfam s0 st ->
  (v_s st = x <-> s0 = x).
Proof. intros s0 st x Hx (E & _). exact (g_id2 _ _ _ _ _ _ _ Hx E). Qed.

Lemma Qfam_tab : forall s0 st x, In x OW.tab_scripts -> Qfam s0 st -> (v_s st = x <-> s0 = x).
Proof. intros s0 st x Hx (E & _). exact (g_tab _ _ _ _ _ _ _ Hx E). Qed.

Lemma Qfam_mist : forall s0 st, Qfam s0 st -> (v_s st = MISTS <-> s0 = MISTS).
Proof. intros s0 st (E & _). exact (g_mist _ _ _ _ _ _ E). Qed.

Lemma Qfam_cfs : forall s0 st, Qfam s0 st -> (v_s st = OW.COINFS <-> s0 = OW.COINFS).
Proof. intros s0 st (E & _). exact (g_cfs _ _ _ _ _ _ E). Qed.

Lemma Qfam_sink : forall s0 st x, In x OW.sink_ids -> Qfam s0 st -> (v_s st = x <-> s0 = x).
Proof. intros s0 st x Hx (E & _). exact (g_sink _ _ _ _ _ _ _ Hx E). Qed.

Lemma Qfam_ns0 : forall s0 st, Qfam s0 st -> ~ In s0 OW.sink_ids.
Proof. intros s0 st (_ & _ & _ & H). exact H. Qed.
Lemma Qfam_ns : forall s0 st, Qfam s0 st -> ~ In (v_s st) OW.sink_ids.
Proof.
  intros s0 st HQ H. apply (Qfam_ns0 s0 st HQ). rewrite (proj1 (Qfam_sink s0 st _ H HQ) eq_refl). exact H.
Qed.

Lemma Qfam_start : forall s0 st, v_s st = s0 -> In s0 OW.live_bhvs -> ~ In s0 OW.sink_ids -> Qfam s0 st.
Proof. intros s0 st <- H N. split; [ reflexivity | split; [ exact H | split; [ intros E; exact E | exact N ] ] ]. Qed.
(* a script that is none of them, by computation *)
Lemma nsink_b : forall s, memi s OW.sink_ids = false -> ~ In s OW.sink_ids.
Proof. intros s E H. apply memi_in in H. rewrite E in H. discriminate H. Qed.
