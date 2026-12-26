(* ======================================================================= *)
(* BuddyCalls.v -- the callees of the cannon buddy's loop, on the real       *)
(* linked program, over BuddyReal's state St.                                *)
(*   quiet_real  sound, approach_s16_symmetric, set_object_visibility and    *)
(*               curr_obj_random_blink write no cell H reads  (Hquiet)       *)
(*   co_real, cod_real  the two camera requests           (Hco, Hcod)        *)
(*   save_real   save_file_set_cannon_unlocked sets the bit (Hsave)          *)
(*   npc1_real, npc0_real  set_mario_npc_dialog           (Hnpc1, Hnpc0)     *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers mario_actions_cutscene.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc.
From SM64.Proofs.WMotRRequiresA Require RenderAnim SndXc UnloadObj LsContract.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView BuddyStep BuddyReal.
Import ListNotations.
Local Open Scope Z_scope.
Module BS := behavior_script.
Module OH := object_helpers.
Module CAM := camera.
Module MC := mario_actions_cutscene.
Local Opaque CM.load.

(* ---- 1. lvalues with a known address, whatever the struct ---- *)
Section LV.
Variables (ge : genv) (e : env) (le : temp_env) (m : mem).
Definition LV (a : expr) (b : block) (o : ptrofs) : Prop := forall b' o' bf', eval_lvalue ge e le m a b' o' bf' -> b' = b /\ o' = o /\ bf' = Full.
Lemma lv_var : forall x ty b, e ! x = None -> Genv.find_symbol ge x = Some b -> LV (Evar x ty) b (Ptrofs.repr 0).
Proof. intros x ty b N S b' o' bf' H. inv H; [ congruence | ]. split; [ congruence | split; reflexivity ]. Qed.
Lemma lv_dt : forall t ty ty' b o, le ! t = Some (Vptr b o) -> LV (Ederef (Etempvar t ty) ty') b o.
Proof.
  intros t ty ty' b o L b' o' bf' H. inv H. match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply RenderAnim.ev_temp in K; rewrite L in K; injection K as <- <- end.
  repeat split; reflexivity.
Qed.
(* an array or a struct is its address *)
Lemma lv_ev : forall a b o v, LV a b o -> (access_mode (typeof a) = By_reference \/ access_mode (typeof a) = By_copy) ->
  match a with Evar _ _ | Ederef _ _ | Efield _ _ _ => True | _ => False end -> eval_expr ge e le m a v -> v = Vptr b o.
Proof.
  intros a b o v L AM Sh K.
  assert (X : exists b0 o0 bf, eval_lvalue ge e le m a b0 o0 bf /\ deref_loc (typeof a) m b0 o0 bf v)
    by (destruct a; try contradiction; inv K; do 3 eexists; split; eassumption).
  destruct X as (b0 & o0 & bf & X1 & X2). destruct (L _ _ _ X1) as (-> & -> & ->). inv X2; try reflexivity. destruct AM; congruence.
Qed.
Lemma lv_idx : forall A i pty ty b o t n at1 k sz at2, LV A b o -> match A with Evar _ _ | Ederef _ _ | Efield _ _ _ => True | _ => False end ->
  typeof A = Tarray t n at1 -> typeof i = Tint sz Signed at2 -> (forall v, eval_expr ge e le m i v -> v = Vint k) ->
  LV (Ederef (Ebinop Oadd A i pty) ty) b (padd o (sizeof ge t * Int.signed k)).
Proof.
  intros A i pty ty b o t n at1 k sz at2 L Sh TA Ti Hi b' o' bf' H. inv H.
  match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply RenderAnim.ev_binop in K as (v1 & v2 & K1 & K2 & K3) end.
  apply (lv_ev _ _ _ _ L) in K1; [ | left; rewrite TA; reflexivity | exact Sh ]. apply Hi in K2. subst v1 v2. rewrite TA, Ti in K3.
  destruct sz; cbn -[sizeof] in K3; rewrite padd_mul in K3; injection K3 as <- <-; repeat split; reflexivity.
Qed.
Lemma lv_fld : forall ce A f ty b o S at1 d, LV A b o -> match A with Evar _ _ | Ederef _ _ | Efield _ _ _ => True | _ => False end ->
  typeof A = Tstruct S at1 -> fo1 ce S f d = true -> (forall id co, ce ! id = Some co -> (genv_cenv ge) ! id = Some co) ->
  LV (Efield A f ty) b (padd o d).
Proof.
  intros ce A f ty b o S at1 d L Sh TA F Hx b' o' bf' H. inv H.
  - match goal with K : eval_expr _ _ _ _ _ _ |- _ => apply (lv_ev _ _ _ _ L) in K; [ | right; rewrite TA; reflexivity | exact Sh ]; injection K as -> -> end.
    match goal with T : typeof A = Tstruct _ _, C : _ ! _ = Some ?co, FO : field_offset _ _ _ = _ |- _ => rewrite TA in T; injection T as <- <-;
      rewrite (fo1_lift ce (genv_cenv ge) S f d co F Hx C) in FO; injection FO as <- <- end.
    split; [ reflexivity | split; [ | reflexivity ] ]. exact (padd_add _ _).
  - match goal with T : typeof A = Tunion _ _ |- _ => rewrite TA in T; discriminate T end.
Qed.
End LV.

(* a test nobody looks at *)
Lemma wp_if_any : forall ge e c a b (Q : post) L m, wp ge e a Q L m -> wp ge e b Q L m -> wp ge e (Sifthenelse c a b) Q L m.
Proof. intros ge e c a b Q L m Ha Hb le t le' m' out A X. inv X. match goal with X : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [ exact (Ha _ _ _ _ _ A X) | exact (Hb _ _ _ _ _ A X) ] end. Qed.
Section RULE.
Variables (ge : genv) (e : env).
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Lemma wp_setl : forall x a ch b o (Q : post) L m, (forall le, agree L le -> LV ge e le m a b o) ->
  match a with Evar _ _ | Ederef _ _ | Efield _ _ _ => True | _ => False end -> access_mode (typeof a) = By_value ch ->
  (forall v, Mem.load ch m b (Ptrofs.unsigned o) = Some v -> Q Out_normal (up x v L) m) -> wp ge e (Sset x a) Q L m.
Proof.
  intros x a ch b o Q L m HL Sh AM H le t le' m' out A X. inv X. exists (up x v L). split; [ apply agree_up; exact A | ].
  assert (Y : exists b0 o0 bf, eval_lvalue ge e le m' a b0 o0 bf /\ deref_loc (typeof a) m' b0 o0 bf v)
    by (match goal with K : eval_expr _ _ _ _ _ _ |- _ => destruct a; try contradiction; inv K; do 3 eexists; split; eassumption end).
  destruct Y as (b0 & o0 & bf & Y1 & Y2). destruct (HL _ A _ _ _ Y1) as (-> & -> & ->). inv Y2; try congruence. apply H. match goal with K : Mem.loadv ?c _ _ = _ |- _ => cbn [Mem.loadv] in K; replace ch with c by congruence; exact K end.
Qed.
Lemma wp_asgl : forall a1 a2 ch b o (Q : post) L m, (forall le, agree L le -> LV ge e le m a1 b o) -> access_mode (typeof a1) = By_value ch ->
  evP ge e m L a2 (fun v2 => cst m v2 (typeof a2) (typeof a1) (fun v => forall m', Mem.store ch m b (Ptrofs.unsigned o) v = Some m' -> Q Out_normal L m')) ->
  wp ge e (Sassign a1 a2) Q L m.
Proof.
  intros a1 a2 ch b o Q L m HL AM H le t le' m' out A X. inv X. exists L. split; [ exact A | ].
  match goal with E1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (HL _ A _ _ _ E1) as (-> & -> & ->) end.
  lazymatch goal with E2 : eval_expr _ _ _ _ _ _, C : sem_cast _ _ _ _ = Some _ |- _ =>
    pose proof (cst_ok _ _ _ _ _ _ C (proj1 (ev_ok ge Hcenv e _ L _ A) _ _ E2 _ H)) as K; cbn beta in K end.
  match goal with S : assign_loc _ _ _ _ _ _ _ _ |- _ => inv S; [ | congruence ] end.
  apply K. match goal with A1 : access_mode _ = By_value ?c |- _ => assert (c = ch) by congruence; subst c end. assumption.
Qed.
End RULE.

Lemma bind_len : forall ps vs le le', bind_parameter_temps ps vs le = Some le' -> length vs = length ps.
Proof.
  induction ps as [| (y, t) ps IH]; intros [| v vs] le le' H; cbn [bind_parameter_temps] in H; try discriminate H; [ reflexivity | ].
  cbn [length]. f_equal. exact (IH _ _ _ H).
Qed.
Lemma arity : forall ge m f va t m' v, eval_funcall function_entry2 ge m (Internal f) va t m' v -> length va = length (fn_params f).
Proof.
  intros ge m f va t m' v H. inv H.
  match goal with FE : function_entry2 _ _ _ _ _ _ _ |- _ => inv FE end.
  match goal with BP : bind_parameter_temps _ _ _ = Some _ |- _ => exact (bind_len _ _ _ _ BP) end.
Qed.

Section CALLS.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Variables pool la bco gmo bms bmp bob brc bsv : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hob : Genv.find_symbol G camera._sObjectCutscene = Some bob.
Hypothesis Hrc : Genv.find_symbol G camera._gRecentCutscene = Some brc.
Hypothesis Hsv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv.
Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Notation oo := (k0 * OSZ).
Hypothesis E : ent lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Notation St := (St lp pool bms bob brc m0 k0).
Notation WQ := (WQ lp pool k0).

Lemma dm_apr : (prog_defmap OH.prog) ! OB._approach_s16_symmetric = Some (Gfun (Internal OH.f_approach_s16_symmetric)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_vis : (prog_defmap OB.prog) ! OB._set_object_visibility = Some (Gfun (Internal OB.f_set_object_visibility)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rad : (prog_defmap OB.prog) ! OB._is_point_within_radius_of_mario = Some (Gfun (Internal OB.f_is_point_within_radius_of_mario)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_blk : (prog_defmap OB.prog) ! OB._curr_obj_random_blink = Some (Gfun (Internal OB.f_curr_obj_random_blink)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rf : (prog_defmap BS.prog) ! OB._random_float = Some (Gfun (Internal BS.f_random_float)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ru : (prog_defmap BS.prog) ! BS._random_u16 = Some (Gfun (Internal BS.f_random_u16)).
Proof. vm_compute. reflexivity. Qed.

Lemma or_ : 0 <= oo /\ oo + 608 <= 4294967295.
Proof. pose proof (k0r lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E). unfold NSLOT, OSZ in *. lia. Qed.
(* a store the frame WQ allows *)
Lemma q_gl : forall id b z, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) BQ = true -> WQ b z.
Proof. intros id b z S N. right. apply existsb_exists in N as (x & I & Q). apply Pos.eqb_eq in Q. subst x. exists id. split; assumption. Qed.
Lemma q_own : forall z d, z = oo + d -> ownb d -> ~ rdc d -> WQ pool z.
Proof. intros z d -> O N. left. split; [ reflexivity | exists d; auto ]. Qed.

(* unread values *)
Ltac un1 := lazymatch goal with
  | |- forall v : val, Mem.load _ _ _ _ = Some v -> _ => first [ ldk | intros ? _ ]
  | |- forall (_ : ptrofs) (_ : bitfield), _ => let bf := fresh "bf" in intros ? bf; destruct bf; unfold drf; evs
  | |- forall v : val, sem_binary_operation _ _ _ _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _
  | |- forall v : val, sem_cast _ _ _ _ = Some v -> _ => intros ? _
  | |- cond _ _ _ _ _ => apply cond_any
  | |- vK _ _ _ _ => unfold vK at 1
  | |- forall b : block, Genv.find_symbol _ _ = Some b -> _ => intros ? ?
  | |- _ /\ _ => split; [ reflexivity | ]
  | |- dK ?v _ => is_var v; destruct v; try exact I
  | |- fK _ _ ?v _ => is_var v; destruct v; try exact I end.
Ltac u1 := first [ stp | gl | un1 | progress anyv ]; evs.
Ltac us := repeat u1.
(* the same, with no temp looked at *)
Ltac ua := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | u1 ].

Lemma apr_real : forall va m v m', calls G OB._approach_s16_symmetric va m v m' -> m' = m.
Proof.
  intros va m v m' (b & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_apr _ _ S F) in H.
  pose proof (arity _ _ _ _ _ _ _ H) as Ar. destruct va as [| v1 [| v2 [| v3 [| v4 va]]]]; try discriminate Ar.
  fstart OH.f_approach_s16_symmetric. us; unfold Post; evs; us; try reflexivity.
Qed.
Lemma rad_real : forall va m v m', calls G OB._is_point_within_radius_of_mario va m v m' -> m' = m.
Proof.
  intros va m v m' (b & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_rad _ _ S F) in H.
  pose proof (arity _ _ _ _ _ _ _ H) as Ar. destruct va as [| v1 [| v2 [| v3 [| v4 [| v5 va]]]]]; try discriminate Ar.
  fstart OB.f_is_point_within_radius_of_mario. ua; unfold Post; evs; ua; try reflexivity.
Qed.
Lemma vis_real : forall m u act st ob rc b d v m', St m u act st ob rc b ->
  calls G OB._set_object_visibility [Vptr pool (Ptrofs.repr oo); d] m v m' -> fr WQ m m'.
Proof.
  intros m u act st ob rc b d v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_vis _ _ S F) in H.
  clear S F bl fd. pose proof or_ as Ro.
  fstart OB.f_set_object_visibility. ua.
  intros vr m1 C. apply rad_real in C. subst m1. ua.
  all: intros m1 S; ofs S; unfold Post; evs; apply (fr_store _ _ _ _ _ _ _ S); intros i Hi; cbn [size_chunk] in Hi;
    apply (q_own i (i - oo)); unfold ownb, rdc; lia.
Qed.
Lemma ru_real : forall m v m', calls G BS._random_u16 [] m v m' -> fr WQ m m'.
Proof.
  intros m v m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12) dm_ru _ _ S F) in H. clear S F bl fd.
  fstart BS.f_random_u16. pose proof (fr_refl WQ m) as Fr.
  assert (Kq : forall mc bg v1 m1, fr WQ m mc -> Genv.find_symbol G BS._gRandomSeed16 = Some bg -> Mem.store Mint16unsigned mc bg 0 v1 = Some m1 -> fr WQ m m1).
  { intros mc bg v1 m1 F1 Sg S. eapply fr_trans; [ exact F1 | ]. apply (fr_store _ _ _ _ _ _ _ S). intros i _. exact (q_gl _ _ _ Sg ltac:(vm_compute; reflexivity)). }
  Ltac seed Kq := repeat first [ lazymatch goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end
    | lazymatch goal with |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ => 
        let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S;
        match goal with Fr : fr _ _ _, Sg : Genv.find_symbol _ _ = Some _ |- _ => let F' := fresh "Fr" in pose proof (Kq _ _ _ _ Fr Sg S) as F'; clear Fr S Sg end end
    | u1 ].
  seed Kq; unfold Post; evs; seed Kq; try assumption.
Qed.
Lemma rf_real : forall m v m', calls G OB._random_float [] m v m' -> fr WQ m m'.
Proof.
  intros m v m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_behavior_script lp H12) dm_rf _ _ S F) in H. clear S F bl fd.
  fstart BS.f_random_float. stp. stp. stp. intros w m1 C. apply ru_real in C. evs. ua; unfold Post; evs; ua; exact C.
Qed.
Lemma blk_real : forall m u act st ob rc b v m', St m u act st ob rc b ->
  calls G OB._curr_obj_random_blink [Vptr pool (Ptrofs.repr (cel oo 27))] m v m' -> fr WQ m m'.
Proof.
  intros m u act st ob rc b v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_blk _ _ S F) in H.
  clear S F bl fd. pose proof or_ as Ro. unfold cel in H.
  assert (Cu : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (edestruct st_rd as (Cu & _); [ .. | exact Cu ]; eassumption).
  assert (Nc : bco <> pool) by (apply (sym_ne lp _ _ _ _ Hco Hp); RenderAnim.neq).
  fstart OB.f_curr_obj_random_blink. pose proof (fr_refl WQ m) as Fr.
  Ltac bst := lazymatch goal with |- forall m1 : mem, Mem.store _ _ _ _ _ = Some m1 -> _ =>
        let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
        match goal with Fr : fr WQ ?mb ?mc |- _ => match type of S with Mem.store _ mc _ _ _ = _ => let F' := fresh "Fr" in
          assert (F' : fr WQ mb m1) by (eapply fr_trans; [ exact Fr | ]; apply (fr_store _ _ _ _ _ _ _ S); let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; cbn [size_chunk] in Hi;
            apply (q_own i (i - (k0 * OSZ))); unfold ownb, rdc; lia); clear Fr S end end end.
  Ltac bk := repeat first [ bst | u1 ].
  bk; [ | unfold Post; evs; assumption .. ].
  intros w m1 C. apply rf_real in C. pose proof (fr_trans _ _ _ _ Fr C) as Fr1. clear Fr.
  assert (Cu1 : Mem.load Mint32 m1 bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
  { apply (fr_keep _ _ _ _ _ _ _ C Cu). intros i _. eapply nq; [ eassumption.. | vm_compute; reflexivity ]. }
  clear C Cu. repeat first [ lazymatch goal with |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | bst | u1 ]; unfold Post; evs; assumption.
Qed.

Theorem quiet_real : forall g va, qarg pool oo g va ->
  forall m u act st ob rc b v m', St m u act st ob rc b -> calls G g va m v m' -> St m' u act st ob rc b.
Proof.
  intros g va Q m u act st ob rc b v m' T C. eapply st_quiet; [ eassumption.. | ].
  destruct Q as [-> | [-> | [(-> & d & ->) | (-> & ->)]]].
  - assert (Cu : Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))) by (edestruct st_rd as (Cu & _); [ .. | exact Cu ]; eassumption).
    pose proof (snd_real lp H12 pool bco Hco oo or_ _ _ _ _ Cu C) as Fr. eapply fr_impl; [ | exact Fr ].
    intros bl z _ (id & I & S). right. exists id. split; [ apply in_or_app; left; exact I | exact S ].
  - apply apr_real in C. subst m'. apply fr_refl.
  - exact (vis_real _ _ _ _ _ _ _ _ _ _ T C).
  - exact (blk_real _ _ _ _ _ _ _ _ _ T C).
Qed.

(* ---- 3. a step on the cells H reads ---- *)
Lemma st_re : forall (F : reg) m m' u act st ob rc b u' act' st' ob' rc', St m u act st ob rc b -> fr F m m' ->
  (forall bl z, F bl z -> WB lp pool bms k0 bl z) -> (forall z, ~ F pool z) -> rd_unl G m' = Some u' ->
  Mem.load Mint32 m' bms 12 = Some (Vint (Int.repr act')) -> 0 <= act' <= 4294967295 ->
  Mem.load Mint16unsigned m' bms 24 = Some (Vint (Int.repr st')) -> 0 <= st' <= 4294967295 ->
  Mem.load Mint8unsigned m' bob 0 = Some (Vint (Int.repr ob')) -> 0 <= ob' <= 4294967295 ->
  Mem.load Mint8unsigned m' brc 0 = Some (Vint (Int.repr rc')) -> 0 <= rc' <= 4294967295 -> St m' u' act' st' ob' rc' b.
Proof.
  intros F m m' u act st ob rc b u' act' st' ob' rc' T Fr I N U A1 A2 S1 S2 O1 O2 R1 R2.
  assert (V : Mem.valid_block m pool) by (eapply st_vb; eassumption).
  constructor; try (split; assumption); try assumption.
  - eapply fr_trans; [ exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | ]. eapply fr_impl; [ | exact Fr ]. intros bl z _. exact (I bl z).
  - eapply bud_eq; [ | exact (s_bud _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]. intros ch d _. apply (fr_load F m m' ch _ _ Fr V). intros i _. exact (N i).
Qed.
(* a store in the global bx, one of the camera's two cells *)
Lemma cells_ne : bob <> brc /\ bob <> pool /\ brc <> pool /\ bob <> bms /\ brc <> bms.
Proof. repeat split; [ apply (sym_ne lp _ _ _ _ Hob Hrc) | apply (sym_ne lp _ _ _ _ Hob Hp) | apply (sym_ne lp _ _ _ _ Hrc Hp) | apply (sym_ne lp _ _ _ _ Hob Hms) | apply (sym_ne lp _ _ _ _ Hrc Hms) ]; RenderAnim.neq. Qed.
Lemma st_glb : forall m u act st ob rc b id bx z c m' ob' rc', St m u act st ob rc b -> Genv.find_symbol G id = Some bx ->
  In id [camera._sObjectCutscene; camera._gRecentCutscene] -> Mem.store Mint8unsigned m bx z c = Some m' ->
  Mem.load Mint8unsigned m' bob 0 = Some (Vint (Int.repr ob')) -> 0 <= ob' <= 4294967295 ->
  Mem.load Mint8unsigned m' brc 0 = Some (Vint (Int.repr rc')) -> 0 <= rc' <= 4294967295 -> St m' u act st ob' rc' b.
Proof.
  intros m u act st ob rc b id bx z c m' ob' rc' T Sx I S O1 O2 R1 R2.
  assert (V : forall id bl, Genv.find_symbol G id = Some bl -> Mem.valid_block m bl) by (intros; eapply st_vb; eassumption).
  assert (Fr : fr (fun bl _ => bl = bx) m m') by (apply (fr_store _ _ _ _ _ _ _ S); intros; reflexivity).
  destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (A1 & A2). destruct (s_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (S1 & S2).
  assert (Nx : bms <> bx) by (apply (sym_ne lp _ _ _ _ Hms Sx); destruct I as [<- | [<- | []]]; RenderAnim.neq).
  eapply (st_re _ m m' u act st ob rc b u act st ob' rc' T Fr); try eassumption.
  - intros bl z' ->. right. right. left. exists id. split; [ destruct I as [<- | [<- | []]]; cbn [In BV]; auto | exact Sx ].
  - intros _ Eq. apply (sym_ne lp _ _ _ _ Hp Sx); [ destruct I as [<- | [<- | []]]; RenderAnim.neq | exact Eq ].
  - rewrite (unl_eq lp _ m m' Fr V); [ exact (s_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | ]. intros id' bl z' I' S' Eq. subst bl.
    revert Sx. apply (fun K => K) in S'. intros Sx. apply (sym_ne lp _ _ _ _ S' Sx); [ | reflexivity ].
    destruct I as [<- | [<- | []]]; destruct I' as [<- | [<- | [<- | []]]]; RenderAnim.neq.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nx). exact A1.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nx). exact S1.
Qed.

(* ---- 4. the camera's requests ---- *)
Lemma dm_soc : (prog_defmap CAM.prog) ! CAM._start_object_cutscene = Some (Gfun (Internal CAM.f_start_object_cutscene)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_co : (prog_defmap CAM.prog) ! OB._cutscene_object = Some (Gfun (Internal CAM.f_cutscene_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cod : (prog_defmap CAM.prog) ! OB._cutscene_object_with_dialog = Some (Gfun (Internal CAM.f_cutscene_object_with_dialog)).
Proof. vm_compute. reflexivity. Qed.
Lemma fo_cut : fo1 (prog_comp_env CAM.prog) CAM._Camera CAM._cutscene 48 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ld8 : forall c, 0 <= c < 256 -> Val.load_result Mint8unsigned (Vint (Int.repr c)) = Vint (Int.repr c).
Proof. intros c H. cbn [Val.load_result]. f_equal. rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)), Int.zero_ext_mod by (change Int.zwordsize with 32; lia). rewrite Int.unsigned_repr by num. change (two_p 8) with 256. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma soc_real : forall m u act st ob rc b c o v m', St m u act st ob rc b -> 0 <= c < 256 ->
  calls G CAM._start_object_cutscene [Vint (Int.repr c); o] m v m' -> St m' u act st c 0 b.
Proof.
  intros m u act st ob rc b c o v m' T Hc (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_camera lp H12) dm_soc _ _ S F) in H. clear S F bl fd.
  destruct cells_ne as (N1 & N2 & N3 & N4 & N5).
  assert (Hob' : Genv.find_symbol G CAM._sObjectCutscene = Some bob) by exact Hob. assert (Hrc' : Genv.find_symbol G CAM._gRecentCutscene = Some brc) by exact Hrc.
  fstart CAM.f_start_object_cutscene.
  destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  stp. stp. unfold vK at 1; evs. gl. split; [ reflexivity | ]. evs. intros w Ew.
  assert (w = Vint (Int.repr c)) by (pose proof (ld8 c Hc) as L; change (Some (Val.load_result Mint8unsigned (Vint (Int.repr c))) = Some w) in Ew; congruence). subst w. clear Ew.
  intros m1 S1. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S1.
  assert (T1 : St m1 u act st c rc b).
  { eapply (st_glb m _ _ _ _ _ _ _ _ _ _ _ _ _ T Hob); [ left; reflexivity | exact S1 | | lia | | exact R2 ].
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S1), ld8 by exact Hc. reflexivity.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (left; congruence). exact R1. }
  clear T S1 R1 R2. destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as (O1 & O2).
  stp. stp. unfold vK at 1; evs. gl. split; [ reflexivity | ]. evs. intros w Ew.
  assert (w = Vint (Int.repr 0)) by (change (Some (Vint (Int.repr 0)) = Some w) in Ew; congruence). subst w. clear Ew.
  intros m2 S2. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S2.
  assert (T2 : St m2 u act st c 0 b).
  { eapply (st_glb m1 _ _ _ _ _ _ _ _ _ _ _ _ _ T1 Hrc); [ right; left; reflexivity | exact S2 | | lia | | lia ].
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (left; congruence). exact O1.
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S2). reflexivity. }
  clear T1 S2 O1 O2.
  assert (Kq : forall mc id bg ch v1 m1, St mc u act st c 0 b -> Genv.find_symbol G id = Some bg -> existsb (Pos.eqb id) BQ = true -> Mem.store ch mc bg 0 v1 = Some m1 -> St m1 u act st c 0 b).
  { intros mc id bg ch v1 mx F1 Sg I S. eapply st_quiet; [ eassumption.. | ]. apply (fr_store _ _ _ _ _ _ _ S). intros i _. exact (q_gl _ _ _ Sg I). }
  us. all: match goal with |- forall _ : mem, _ -> _ => intros m3 S3 | _ => idtac end.
Admitted.
End CALLS.
