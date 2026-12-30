(* ======================================================================= *)
(* BuddyCalls.v -- the callees of the cannon buddy's loop, on the real       *)
(* linked program, over BuddyReal's state St.                                *)
(*   quiet_real  sound, approach_s16_symmetric, set_object_visibility and    *)
(*               curr_obj_random_blink write no cell H reads  (Hquiet)       *)
(*   co_real, cod_real  the two camera requests           (Hco, Hcod)        *)
(*   save_real   save_file_set_cannon_unlocked sets the bit (Hsave)          *)
(*   npc1_real, npc0_real  set_mario_npc_dialog           (Hnpc1, Hnpc0)     *)
(*   buddy_run   one run of the loop, given step_ok and near_ok; without     *)
(*               them: BuddyStand.buddy_run1                                 *)
(*   sqrtf_must  FpuValue.sqrtf_value ("can return the root") already gives  *)
(*               "can return nothing else"                                   *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require memory obj_behaviors save_file object_list_processor level_update camera behavior_script mario object_helpers mario_actions_cutscene.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FpuValue.
From SM64.Proofs.WMotRRequiresA Require RenderAnim SndXc UnloadObj LsContract FpWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyStep BuddyReal.
Import ListNotations.
Local Open Scope Z_scope.
Module BS := behavior_script.
Module OH := object_helpers.
Module CAM := camera.
Module MC := mario_actions_cutscene.
Module SF := save_file.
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
Context {PL : Prop}.
Hypothesis E : entq (PL := PL) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Variable mV : mem.
Notation St := (Stv lp pool bms bob brc m0 k0 v0 mV).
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
  (forall bl z, F bl z -> WB lp pool bms k0 bl z) -> (forall z, ~ F pool z) -> (forall bl z, Genv.find_symbol G memory._gGfxPoolEnd = Some bl -> ~ F bl z) ->
  (forall bl z, Genv.find_symbol G behavior_script._gCurBhvCommand = Some bl -> ~ F bl z) -> rd_unl G m' = Some u' ->
  Mem.load Mint32 m' bms 12 = Some (Vint (Int.repr act')) -> 0 <= act' <= 4294967295 ->
  Mem.load Mint16unsigned m' bms 24 = Some (Vint (Int.repr st')) -> 0 <= st' <= 4294967295 ->
  Mem.load Mint8unsigned m' bob 0 = Some (Vint (Int.repr ob')) -> 0 <= ob' <= 4294967295 ->
  Mem.load Mint8unsigned m' brc 0 = Some (Vint (Int.repr rc')) -> 0 <= rc' <= 4294967295 -> msr pool bms m0 k0 v0 m' act' -> St m' u' act' st' ob' rc' b.
Proof.
  intros F m m' u act st ob rc b u' act' st' ob' rc' T Fr I N Ng Nc U A1 A2 S1 S2 O1 O2 R1 R2 Mr.
  assert (V : Mem.valid_block m pool) by (eapply st_vb; eassumption).
  constructor; try (split; assumption); try assumption.
  - eapply fr_trans; [ exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | ]. eapply fr_impl; [ | exact Fr ]. intros bl z _. exact (I bl z).
  - eapply bud_eq; [ | exact (s_bud _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]. intros ch d _. apply (fr_load F m m' ch _ _ Fr V). intros i _. exact (N i).
  - eapply plc_eq; [ | exact (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]. intros ch d _. apply (fr_load F m m' ch _ _ Fr V). intros i _. exact (N i).
  - eapply gfx_eq; [ exact Fr | intros; eapply st_vb; eassumption | intros bl z S; exact (Ng bl z S) | exact (s_gfx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ].
  - eapply (fun X1 X2 X3 X4 => vc_fr lp pool Hp k0 mV F m m' Fr X1 X2 X3 X4); [ intros; eapply st_vb; eassumption | intros z Fz; destruct (N z Fz) | exact Nc | exact (s_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ].
  - eapply (fun X => tc_fr pool k0 mV F m m' Fr V X); [ intros z Fz; destruct (N z Fz) | exact (s_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ].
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
  destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (A1 & A2). destruct (s_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (S1 & S2).
  assert (Nx : bms <> bx) by (apply (sym_ne lp _ _ _ _ Hms Sx); destruct I as [<- | [<- | []]]; RenderAnim.neq).
  eapply (st_re _ m m' u act st ob rc b u act st ob' rc' T Fr); try eassumption.
  - intros bl z' ->. right. right. left. exists id. split; [ destruct I as [<- | [<- | []]]; cbn [In BV]; auto | exact Sx ].
  - intros _ Eq. apply (sym_ne lp _ _ _ _ Hp Sx); [ destruct I as [<- | [<- | []]]; RenderAnim.neq | exact Eq ].
  - intros bl z' Sg Eq. subst bl. apply (sym_ne lp _ _ _ _ Sg Sx); [ destruct I as [<- | [<- | []]]; RenderAnim.neq | reflexivity ].
  - intros bl z' Sg Eq. subst bl. apply (sym_ne lp _ _ _ _ Sg Sx); [ destruct I as [<- | [<- | []]]; RenderAnim.neq | reflexivity ].
  - rewrite (unl_eq lp _ m m' Fr V); [ exact (s_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | ]. intros id' bl z' I' S' Eq. subst bl.
    revert Sx. apply (fun K => K) in S'. intros Sx. apply (sym_ne lp _ _ _ _ S' Sx); [ | reflexivity ].
    destruct I as [<- | [<- | []]]; destruct I' as [<- | [<- | [<- | []]]]; RenderAnim.neq.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nx). exact A1.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact Nx). exact S1.
  - refine (msr_k _ _ _ _ _ m m' act _ (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)). intros ch z'. exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl Nx)).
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
  destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  stp. stp. unfold vK at 1; evs. gl. split; [ reflexivity | ]. evs. intros w Ew.
  assert (w = Vint (Int.repr c)) by (pose proof (ld8 c Hc) as L; change (Some (Val.load_result Mint8unsigned (Vint (Int.repr c))) = Some w) in Ew; congruence). subst w. clear Ew.
  intros m1 S1. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in S1.
  assert (T1 : St m1 u act st c rc b).
  { eapply (st_glb m _ _ _ _ _ _ _ _ _ _ _ _ _ T Hob); [ left; reflexivity | exact S1 | | lia | | exact R2 ].
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S1), ld8 by exact Hc. reflexivity.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S1) by (left; congruence). exact R1. }
  clear T S1 R1 R2. destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) as (O1 & O2).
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
  us. intros m3 S3. match goal with K : Genv.find_symbol _ _ = Some ?bg |- _ => match type of S3 with Mem.store _ _ bg _ _ = _ => pose proof (Kq _ _ _ _ _ _ T2 K ltac:(vm_compute; reflexivity) S3) as T3 end end.
  us. intros m4 S4. match goal with K : Genv.find_symbol _ _ = Some ?bg |- _ => match type of S4 with Mem.store _ _ bg _ _ = _ => pose proof (Kq _ _ _ _ _ _ T3 K ltac:(vm_compute; reflexivity) S4) as T4 end end.
  unfold Post; evs. exact T4.
Qed.

Lemma view_cut : forall m v, rd_view G m = Some v -> rd_cut G m = Some (v_cut v).
Proof.
  intros m v R. unfold rd_view in R. rewrite Hp, Hl in R.
  repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
  match type of R with match ?w with Vptr _ _ => _ | _ => _ end = _ => destruct w; try discriminate R end.
  repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
  destruct (rd_cut G m) as [c|] eqn:C; [ | discriminate R ].
  repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => destruct A; [ | discriminate R ] end).
  injection R as <-. reflexivity.
Qed.
Lemma st_cut : forall m u act st ob rc b, St m u act st ob rc b -> forall bc w, Genv.find_symbol G CAM._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some w ->
  match w with Vptr cb co => Mem.load Mint8unsigned m cb (Ptrofs.unsigned (padd co 48)) = Some (Vint (Int.repr (v_cut v0))) /\ 0 <= v_cut v0 <= 4294967295 | Vint _ => True | _ => False end.
Proof.
  intros m u act st ob rc b T bc w Sc L. pose proof (view_cut _ _ (e_view _ _ _ _ _ _ _ _ _ _ _ _ E)) as V.
  erewrite <- k_cut in V; [ | eassumption .. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) ]. unfold rd_cut, gl in V. change CA._gCamera with CAM._gCamera in V. rewrite Sc, CM.load_eq, L in V.
  destruct w as [| | | | | cb co]; try discriminate V; try exact I. rewrite CM.load_eq in V. apply zu_inv in V.
  assert (Lc : gl G m0 Mint32 CAM._gCamera 0 = Some (Vptr cb co)).
  { rewrite <- (gl_ld lp m Mint32 _ _ 0 Sc) in L. rewrite <- L. symmetry. eapply k_gl; [ eassumption.. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | vm_compute; reflexivity ]. }
  destruct (e_cam _ _ _ _ _ _ _ _ _ _ _ _ E _ _ Lc) as (Bd & _). unfold padd. rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range co); lia). exact V.
Qed.

(* values of the tests on small unsigned cells *)
Ltac cmpv := lazymatch goal with |- forall v, sem_binary_operation ?g ?op (Vint ?a) ?t1 (Vint ?b) ?t2 ?m = Some v -> _ =>
  let r := lazymatch op with Oeq => constr:(Val.of_bool (Int.eq a b)) | One => constr:(Val.of_bool (negb (Int.eq a b))) | Olt => constr:(Val.of_bool (Int.lt a b))
    | Oand => constr:(Vint (Int.and a b)) | Oor => constr:(Vint (Int.or a b)) | Oadd => constr:(Vint (Int.add a b)) | Oshl => constr:(Vint (Int.shl a b)) end in
  let E := fresh "E" in intros ? E; change (sem_binary_operation g op (Vint a) t1 (Vint b) t2 m) with (Some r) in E; injection E as <- end.
Ltac tst := match goal with |- context [Val.of_bool (Int.eq ?a ?b)] => destruct (Int.eq a b) eqn:? | |- context [Val.of_bool (negb (Int.eq ?a ?b))] => destruct (Int.eq a b) eqn:? end;
  cbn [negb]; unfold Val.of_bool, Vtrue, Vfalse; evs.
Ltac casb := lazymatch goal with |- forall v, sem_cast (Vint ?a) ?t1 ?t2 ?m = Some v -> _ =>
  let E := fresh "E" in intros ? E; let r := eval vm_compute in (sem_cast (Vint a) t1 t2 Mem.empty) in
  lazymatch r with Some (Vint ?q) => let z := eval vm_compute in (Int.unsigned q) in change (sem_cast (Vint a) t1 t2 m) with (Some (Vint (Int.repr z))) in E; injection E as <- end end.
Lemma eq_r : forall a b, 0 <= a <= 4294967295 -> 0 <= b <= 4294967295 -> Int.eq (Int.repr a) (Int.repr b) = true -> a = b.
Proof.
  intros a b Ha Hb H. pose proof (Int.eq_spec (Int.repr a) (Int.repr b)) as K. rewrite H in K. apply (f_equal Int.unsigned) in K.
  rewrite !Int.unsigned_repr in K by num. exact K.
Qed.

Ltac rt := repeat stp.
Ltac ieq := repeat match goal with
  | |- context [Int.sign_ext 16 (Int.repr ?a)] => lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      rewrite (sext_small a) by lia
  | |- context [Int.sign_ext 16 Int.one] => change (Int.sign_ext 16 Int.one) with (Int.repr 1)
  | |- context [Int.eq (Int.repr ?a) (Int.repr ?b)] =>
  lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; lazymatch b with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
  let r := eval vm_compute in (Int.eq (Int.repr a) (Int.repr b)) in change (Int.eq (Int.repr a) (Int.repr b)) with r end.
Theorem co_real : forall m u act st ob rc b o v m', St m u act st ob rc b ->
  calls G OB._cutscene_object [Vint (Int.repr 150); o] m v m' ->
  v = Vint (Int.repr 0) /\ St m' u act st ob rc b \/ v = Vint (Int.repr 1) /\ v_cut v0 = 0 /\ St m' u act st 150 0 b
  \/ v = Vint (Int.repr (-1)) /\ v_cut v0 = 0 /\ rc = 150 /\ St m' u act st ob rc b.
Proof.
  intros m u act st ob rc b o v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_camera lp H12) dm_co _ _ S F) in H. clear S F bl fd.
  assert (Hob' : Genv.find_symbol G CAM._sObjectCutscene = Some bob) by exact Hob. assert (Hrc' : Genv.find_symbol G CAM._gRecentCutscene = Some brc) by exact Hrc.
  destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (O1 & O2). destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  fstart CAM.f_cutscene_object.
  do 6 stp. intros bc Sc. evs. intros w Lw. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in Lw.
  pose proof (st_cut m _ _ _ _ _ _ T bc w Sc Lw) as K. destruct w as [| | | | | cb co]; try contradiction.
  { stp. stp. exact I. }
  destruct K as (C1 & C2). stp.
  eapply (wp_setl G empty_env _ _ Mint8unsigned cb (padd co 48));
    [ intros le A; eapply lv_fld; [ apply lv_dt; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | exact fo_cut | exact (cenv_of lp _ (linked12_LO_camera lp H12)) ] | exact I | reflexivity | ].
  intros w Lc. rewrite C1 in Lc. injection Lc as <-. evs.
  stp. cmpv. tst.
  2:{ rt. unfold Post; evs. ieq. left. split; [ reflexivity | exact T ]. }
  match goal with Q : Int.eq _ _ = true |- _ => apply eq_r in Q; [ rename Q into C0 | lia | lia ] end.
  stp. stp. gl. ldk. evs. stp. cmpv. tst; casb; evs.
  2:{ rt. unfold Post; evs. ieq. left. split; [ reflexivity | exact T ]. }
  rt. gl. ldk. evs. rt. cmpv. tst.
  - match goal with Q : Int.eq _ _ = true |- _ => apply eq_r in Q; [ rename Q into Q150 | lia | lia ] end.
    rt. intros w Ew. change (Some (Vint (Int.repr (-1))) = Some w) in Ew. injection Ew as <-. evs. rt. unfold Post; evs. ieq.
    right. right. split; [ reflexivity | split; [ exact C0 | split; [ exact Q150 | exact T ] ] ].
  - rt. casb. apply cst_any. intros o' w m1 C. pose proof (soc_real _ _ _ _ _ _ _ 150 _ _ _ T ltac:(lia) C) as T1.
    rt. unfold Post; evs. ieq. right. left. split; [ reflexivity | split; [ exact C0 | exact T1 ] ].
Qed.

(* the cell gRecentCutscene, cleared *)
Lemma st_rc0 : forall m u act st ob rc b m', St m u act st ob rc b -> Mem.store Mint8unsigned m brc 0 (Vint (Int.repr 0)) = Some m' -> St m' u act st ob 0 b.
Proof.
  intros m u act st ob rc b m' T S. destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (O1 & O2).
  eapply (st_glb m _ _ _ _ _ _ _ _ _ _ _ _ _ T Hrc); [ right; left; reflexivity | exact S | | exact O2 | | lia ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (left; exact (proj1 cells_ne)). exact O1.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
Qed.
Lemma ld8u : forall m b z v, Mem.load Mint8unsigned m b z = Some v -> v = Vundef \/ exists r, v = Vint (Int.repr r) /\ 0 <= r < 256.
Proof.
  intros m b z v L. pose proof (Mem.load_cast _ _ _ _ _ L) as C. pose proof (Mem.load_type _ _ _ _ _ L) as Ty. cbn in C, Ty.
  destruct v; try contradiction; try discriminate C; [ left; reflexivity | right ]. exists (Int.unsigned i). rewrite Int.repr_unsigned. split; [ reflexivity | ].
  cbn [Val.zero_ext] in C. injection C as C. rewrite C, Int.zero_ext_mod by (change Int.zwordsize with 32; lia). apply Z.mod_pos_bound. reflexivity.
Qed.

(* the statement gRecentCutscene = 0 *)
Ltac rcst := rt; unfold vK at 1; evs; gl; split; [ reflexivity | ]; evs; casb; let m1 := fresh "mr" in intros m1 Sr; change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in Sr.
Theorem cod_real : forall m u act st ob rc b o d v m', St m u act st ob rc b ->
  calls G OB._cutscene_object_with_dialog [Vint (Int.repr 162); o; d] m v m' ->
  exists r, v = Vint (Int.repr r) /\ 0 <= r < 256
    /\ (r = 0 /\ St m' u act st ob rc b \/ r = 0 /\ St m' u act st 162 0 b \/ v_cut v0 = 0 /\ ob = 0 /\ St m' u act st 0 0 b).
Proof.
  intros m u act st ob rc b o d v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_camera lp H12) dm_cod _ _ S F) in H. clear S F bl fd.
  assert (Hob' : Genv.find_symbol G CAM._sObjectCutscene = Some bob) by exact Hob. assert (Hrc' : Genv.find_symbol G CAM._gRecentCutscene = Some brc) by exact Hrc.
  destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (O1 & O2). destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  fstart CAM.f_cutscene_object_with_dialog.
  do 6 stp. intros bc Sc. evs. intros w Lw. change (Ptrofs.unsigned (Ptrofs.repr 0)) with 0 in Lw.
  pose proof (st_cut m _ _ _ _ _ _ T bc w Sc Lw) as K. destruct w as [| | | | | cb co]; try contradiction.
  { stp. stp. exact I. }
  destruct K as (C1 & C2). stp.
  eapply (wp_setl G empty_env _ _ Mint8unsigned cb (padd co 48));
    [ intros le A; eapply lv_fld; [ apply lv_dt; apply A; cbn [fnd]; clo; reflexivity | exact I | reflexivity | exact fo_cut | exact (cenv_of lp _ (linked12_LO_camera lp H12)) ] | exact I | reflexivity | ].
  intros w Lc. rewrite C1 in Lc. injection Lc as <-. evs.
  stp. cmpv. tst.
  2:{ rt. unfold Post; evs. ieq. exists 0. split; [ reflexivity | split; [ lia | left; split; [ reflexivity | exact T ] ] ]. }
  match goal with Q : Int.eq _ _ = true |- _ => apply eq_r in Q; [ rename Q into C0 | lia | lia ] end.
  stp. stp. gl. ldk. evs. stp. cmpv. tst; casb; evs.
  2:{ rt. unfold Post; evs. ieq. exists 0. split; [ reflexivity | split; [ lia | left; split; [ reflexivity | exact T ] ] ]. }
  match goal with Q : Int.eq _ _ = true |- _ => apply eq_r in Q; [ rename Q into Ob0 | lia | lia ] end.
  rt. gl. ldk. evs. rt. cmpv. tst.
  - rt. intros bd Sd. evs. intros w Lr. rt.
    destruct (ld8u _ _ _ _ Lr) as [-> | (r & -> & Rr)]; [ intros w Ew; discriminate Ew | ].
    intros w Ew. change (Some (Vint (Int.sign_ext 16 (Int.repr r))) = Some w) in Ew. injection Ew as <-. rewrite sext_small by lia.
    rcst. pose proof (st_rc0 _ _ _ _ _ _ _ _ T Sr) as T1. rewrite Ob0 in T1.
    rt. unfold Post; evs. rewrite sext_small by lia. exists r. split; [ reflexivity | split; [ exact Rr | ] ]. right. right. split; [ exact C0 | split; [ exact Ob0 | exact T1 ] ].
  - rt. casb. apply cst_any. intros o' w m1 C. pose proof (soc_real _ _ _ _ _ _ _ 162 _ _ _ T ltac:(lia) C) as T1.
    rt. apply bop_any. intros vb. apply cond_any.
    all: rt; us; intros m2 S2; assert (T2 : St m2 u act st 162 0 b)
      by (eapply st_quiet; [ eassumption.. | ]; apply (fr_store _ _ _ _ _ _ _ S2); intros i _; eapply q_gl; [ eassumption | vm_compute; reflexivity ]).
    all: rcst; pose proof (st_rc0 _ _ _ _ _ _ _ _ T2 Sr) as T3; rt; unfold Post; evs; ieq; exists 0; split; [ reflexivity | split; [ lia | ] ];
      right; left; split; [ reflexivity | exact T3 ].
Qed.

(* ---- 5. the save file ---- *)
Let Hsf : forall id co, (prog_comp_env SF.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := cenv_of lp _ (linked12_LO_save lp H12).
Lemma dm_scu : (prog_defmap SF.prog) ! OB._save_file_set_cannon_unlocked = Some (Gfun (Internal SF.f_save_file_set_cannon_unlocked)).
Proof. vm_compute. reflexivity. Qed.
Lemma fo_fi : fo1 (prog_comp_env SF.prog) SF._SaveBuffer SF._files 0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma fo_cs : fo1 (prog_comp_env SF.prog) SF._SaveFile SF._courseStars 12 = true. Proof. vm_compute. reflexivity. Qed.
Lemma fo_fl : fo1 (prog_comp_env SF.prog) SF._SaveFile SF._flags 8 = true. Proof. vm_compute. reflexivity. Qed.
Definition tSF : type := Tstruct SF._SaveFile noattr.
Definition SAVT (tn : ident) : expr :=
  Ederef (Ebinop Oadd (Ederef (Ebinop Oadd (Efield (Evar SF._gSaveBuffer (Tstruct SF._SaveBuffer noattr)) SF._files (tarray (tarray tSF 2) 4))
    (Ebinop Osub (Etempvar tn tshort) (Econst_int (Int.repr 1) tint) tint) (tptr (tarray tSF 2))) (tarray tSF 2)) (Econst_int (Int.repr 0) tint) (tptr tSF)) tSF.
Lemma lv_sav : forall le m tn f, le ! tn = Some (Vint f) -> 1 <= Int.signed f <= 4 -> LV G empty_env le m (SAVT tn) bsv (Ptrofs.repr (112 * (Int.signed f - 1))).
Proof.
  intros le m tn f L Rf.
  assert (S8 : Int.signed (Int.sub f (Int.repr 1)) = Int.signed f - 1).
  { rewrite Int.sub_signed. change (Int.signed (Int.repr 1)) with 1. apply Int.signed_repr. num. }
  replace (Ptrofs.repr (112 * (Int.signed f - 1))) with
    (padd (padd (padd (Ptrofs.repr 0) 0) (sizeof G (tarray tSF 2) * Int.signed (Int.sub f (Int.repr 1)))) (sizeof G tSF * Int.signed (Int.repr 0))).
  - unfold SAVT. eapply lv_idx; [ | exact I | reflexivity | reflexivity | intros v K; exact (RenderAnim.ev_const _ _ _ _ _ _ _ K) ].
    eapply lv_idx; [ | exact I | reflexivity | reflexivity | ].
    + eapply lv_fld; [ apply lv_var; [ reflexivity | exact Hsv ] | exact I | reflexivity | exact fo_fi | exact Hsf ].
    + intros v K. apply RenderAnim.ev_binop in K as (v1 & v2 & K1 & K2 & K3). apply RenderAnim.ev_temp in K1. apply RenderAnim.ev_const in K2.
      rewrite L in K1. injection K1 as <-. subst v2. change (Some (Vint (Int.sub f (Int.repr 1))) = Some v) in K3. congruence.
  - change (sizeof G (tarray tSF 2)) with (sizeof G tSF * 2). rewrite S8. change (Int.signed (Int.repr 0)) with 0.
    pose proof (sz_file G Hsf) as Z. change (Tstruct SF._SaveFile noattr) with tSF in Z. rewrite Z. unfold padd.
    repeat match goal with |- context [Ptrofs.unsigned (Ptrofs.repr ?x)] => rewrite (Ptrofs.unsigned_repr x) by num end. f_equal. lia.
Qed.
Lemma lv_star : forall le m tn tc f c, le ! tn = Some (Vint f) -> 1 <= Int.signed f <= 4 -> le ! tc = Some (Vint c) -> 0 <= Int.signed c <= 24 ->
  LV G empty_env le m (Ederef (Ebinop Oadd (Efield (SAVT tn) SF._courseStars (tarray tuchar 25)) (Etempvar tc tshort) (tptr tuchar)) tuchar)
    bsv (Ptrofs.repr (112 * (Int.signed f - 1) + 12 + Int.signed c)).
Proof.
  intros le m tn tc f c L Rf Lc Rc.
  replace (Ptrofs.repr (112 * (Int.signed f - 1) + 12 + Int.signed c)) with (padd (padd (Ptrofs.repr (112 * (Int.signed f - 1))) 12) (sizeof G tuchar * Int.signed c)).
  - eapply lv_idx; [ | exact I | reflexivity | reflexivity | intros v K; apply RenderAnim.ev_temp in K; congruence ].
    eapply lv_fld; [ exact (lv_sav _ _ _ _ L Rf) | exact I | reflexivity | exact fo_cs | exact Hsf ].
  - change (sizeof G tuchar) with 1. unfold padd.
    repeat match goal with |- context [Ptrofs.unsigned (Ptrofs.repr ?x)] => rewrite (Ptrofs.unsigned_repr x) by num end. f_equal. lia.
Qed.
Lemma lv_flag : forall le m tn f, le ! tn = Some (Vint f) -> 1 <= Int.signed f <= 4 ->
  LV G empty_env le m (Efield (SAVT tn) SF._flags tuint) bsv (Ptrofs.repr (112 * (Int.signed f - 1) + 8)).
Proof.
  intros le m tn f L Rf. replace (Ptrofs.repr (112 * (Int.signed f - 1) + 8)) with (padd (Ptrofs.repr (112 * (Int.signed f - 1))) 8).
  - eapply lv_fld; [ exact (lv_sav _ _ _ _ L Rf) | exact I | reflexivity | exact fo_fl | exact Hsf ].
  - unfold padd. rewrite Ptrofs.unsigned_repr by num. reflexivity.
Qed.
Lemma bit_set : forall x, Z.testbit (Int.unsigned (Int.zero_ext 8 (Int.zero_ext 8 (Int.or x (Int.repr 128))))) 7 = true.
Proof.
  intros x. change (Int.testbit (Int.zero_ext 8 (Int.zero_ext 8 (Int.or x (Int.repr 128)))) 7 = true).
  rewrite !Int.bits_zero_ext by lia. rewrite Int.bits_or by (change Int.zwordsize with 32; lia). change (Int.testbit (Int.repr 128) 7) with true.
  rewrite orb_true_r. reflexivity.
Qed.

Theorem save_real : forall m u act st ob rc b v m', St m u act st ob rc b ->
  calls G OB._save_file_set_cannon_unlocked [] m v m' -> St m' true act st ob rc b.
Proof.
  intros m u act st ob rc b v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_save lp H12) dm_scu _ _ S F) in H. clear S F bl fd.
  destruct (e_sav _ _ _ _ _ _ _ _ _ _ _ _ E) as ((f & Lf & Rf) & (c & Lc & Rc)).
  assert (Kg : forall ch id z, offid id = true -> gl G m ch id z = gl G m0 ch id z)
    by (intros; eapply k_gl; [ eassumption.. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | assumption ]).
  rewrite <- Kg in Lf by (vm_compute; reflexivity). rewrite <- Kg in Lc by (vm_compute; reflexivity). clear Kg.
  pose proof (s_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Ru. unfold rd_unl in Ru. rewrite Lf, Lc in Ru. cbn [zs] in Ru.
  rewrite (gl_ld lp m _ _ _ _ Hsv) in Ru. unfold S_FILE, S_STARS in Ru.
  set (zc := 112 * (Int.signed f - 1) + 12 + Int.signed c) in *.
  destruct (Mem.load Mint8unsigned m bsv zc) as [[| x | | | |]|] eqn:Lx; try discriminate Ru. clear Ru.
  unfold gl in Lf, Lc. destruct (Genv.find_symbol G SF._gCurrSaveFileNum) as [bf|] eqn:Sf; [ | discriminate Lf ].
  destruct (Genv.find_symbol G SF._gCurrCourseNum) as [bc|] eqn:Sc; [ | discriminate Lc ]. rewrite CM.load_eq in Lf, Lc.
  assert (Nf : bf <> bsv) by (apply (sym_ne lp _ _ _ _ Sf Hsv); RenderAnim.neq). assert (Nc : bc <> bsv) by (apply (sym_ne lp _ _ _ _ Sc Hsv); RenderAnim.neq).
  fstart SF.f_save_file_set_cannon_unlocked.
  do 3 stp. gl. ldk. evs. do 2 stp. gl. ldk. evs. do 2 stp. gl. ldk. evs. do 2 stp. gl. ldk. evs. stp.
  assert (Zr : Ptrofs.unsigned (Ptrofs.repr zc) = zc) by (apply Ptrofs.unsigned_repr; subst zc; num).
  Ltac tl A := apply A; cbn [fnd]; clo; reflexivity.
  eapply (wp_setl G empty_env _ _ Mint8unsigned bsv (Ptrofs.repr zc)); [ intros le A; eapply (lv_star le m SF._t'6 SF._t'7 f c); [ tl A | exact Rf | tl A | exact Rc ] | exact I | reflexivity | ].
  rewrite Zr. ldk. evs.
  eapply (wp_asgl G empty_env Hcenv _ _ Mint8unsigned bsv (Ptrofs.repr zc)); [ intros le A; eapply (lv_star le m SF._t'4 SF._t'5 f c); [ tl A | exact Rf | tl A | exact Rc ] | reflexivity | ].
  rewrite Zr. evs. cmpv. change (Int.shl (Int.repr 1) (Int.repr 7)) with (Int.repr 128). evs. cmpv. evs.
  intros w Ew. change (Some (Vint (Int.zero_ext 8 (Int.or x (Int.repr 128)))) = Some w) in Ew. injection Ew as <-.
  intros m1 S1. pose proof (Mem.load_store_same _ _ _ _ _ _ S1) as Ly. cbn [Val.load_result] in Ly.
  set (y := Int.zero_ext 8 (Int.zero_ext 8 (Int.or x (Int.repr 128)))) in *. pose proof (bit_set x) as By. fold y in By. clearbody y.
  assert (F1 : fr (fun bl _ => bl = bsv) m m1) by (apply (fr_store _ _ _ _ _ _ _ S1); intros; reflexivity).
  clear Lx. carry S1. clear S1.
  do 3 stp. gl. ldk. evs. do 2 stp. gl. ldk. evs. do 1 stp.
  set (zf := 112 * (Int.signed f - 1) + 8). assert (Zr2 : Ptrofs.unsigned (Ptrofs.repr zf) = zf) by (apply Ptrofs.unsigned_repr; subst zf; num).
  eapply (wp_setl G empty_env _ _ Mint32 bsv (Ptrofs.repr zf)); [ intros le A; eapply (lv_flag le m1 SF._t'2 f); [ tl A | exact Rf ] | exact I | reflexivity | ].
  intros w Lw. evs.
  eapply (wp_asgl G empty_env Hcenv _ _ Mint32 bsv (Ptrofs.repr zf)); [ intros le A; eapply (lv_flag le m1 SF._t'1 f); [ tl A | exact Rf ] | reflexivity | ].
  rewrite Zr2. evs. cmpv. apply bop_any. intros w1. apply cst_any. intros w2 m2 S2.
  assert (Ly2 : Mem.load Mint8unsigned m2 bsv zc = Some (Vint y)) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S2); [ exact Ly | right; right; cbn [size_chunk]; subst zc zf; lia ]).
  assert (F2 : fr (fun bl _ => bl = bsv) m1 m2) by (apply (fr_store _ _ _ _ _ _ _ S2); intros; reflexivity).
  repeat match goal with K : Mem.load ?ch m1 ?bb 0 = Some ?w |- _ => lazymatch goal with _ : Mem.load ch m2 bb 0 = Some w |- _ => fail | _ =>
    assert (Mem.load ch m2 bb 0 = Some w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (left; congruence); exact K) end end.
  clear S2 Ly Lw. us. intros m3 S3.
  match goal with K : Genv.find_symbol _ _ = Some ?bg |- _ => match type of S3 with Mem.store _ _ bg _ _ = _ => rename K into Sm; rename bg into bgm end end.
  unfold Post; evs. 
  assert (F3 : fr (fun bl _ => bl = bsv \/ bl = bgm) m m3).
  { eapply fr_trans; [ eapply fr_impl; [ | exact F1 ]; auto | ]. eapply fr_trans; [ eapply fr_impl; [ | exact F2 ]; auto | ].
    apply (fr_store _ _ _ _ _ _ _ S3). intros; right; reflexivity. }
  assert (NE : forall id bl, Genv.find_symbol G id = Some bl -> id <> SF._gSaveBuffer -> id <> SF._gSaveFileModified -> bl <> bsv /\ bl <> bgm).
  { intros id bl Sx N1 N2. split; [ exact (sym_ne lp _ _ _ _ Sx Hsv N1) | exact (sym_ne lp _ _ _ _ Sx Sm N2) ]. }
  assert (KL : forall ch id bl z, Genv.find_symbol G id = Some bl -> id <> SF._gSaveBuffer -> id <> SF._gSaveFileModified -> Mem.load ch m3 bl z = Mem.load ch m bl z).
  { intros ch id bl z Sx N1 N2. destruct (NE _ _ Sx N1 N2). apply (fr_load _ _ _ ch bl z F3); [ eapply st_vb; eassumption | intros i _ [K | K]; contradiction ]. }
  destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (A1 & A2). destruct (s_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (B1 & B2).
  destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (O1 & O2). destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  eapply (st_re _ m m3 u act st ob rc b true act st ob rc T F3).
  - intros bl z [-> | ->]; [ right; right; left; exists SF._gSaveBuffer; split; [ apply in_eqb; vm_compute; reflexivity | exact Hsv ]
      | right; left; exists SF._gSaveFileModified; split; [ apply in_eqb; vm_compute; reflexivity | exact Sm ] ].
  - intros z [K | K]; destruct (NE _ _ Hp ltac:(RenderAnim.neq) ltac:(RenderAnim.neq)); contradiction.
  - intros bl z Sg [K | K]; destruct (NE _ _ Sg ltac:(RenderAnim.neq) ltac:(RenderAnim.neq)); contradiction.
  - intros bl z Sg [K | K]; destruct (NE _ _ Sg ltac:(RenderAnim.neq) ltac:(RenderAnim.neq)); contradiction.
  - assert (Lf3 : Mem.load Mint16signed m3 bf 0 = Some (Vint f)) by (rewrite (KL _ _ _ _ Sf) by RenderAnim.neq; assumption).
    assert (Lc3 : Mem.load Mint16signed m3 bc 0 = Some (Vint c)) by (rewrite (KL _ _ _ _ Sc) by RenderAnim.neq; assumption).
    unfold rd_unl. rewrite (gl_ld lp m3 _ _ _ _ Sf), (gl_ld lp m3 _ _ _ _ Sc), Lf3, Lc3. cbn [zs]. rewrite (gl_ld lp m3 _ _ _ _ Hsv).
    unfold S_FILE, S_STARS. fold zc.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (left; exact (not_eq_sym (sym_ne lp _ _ _ _ Sm Hsv ltac:(RenderAnim.neq)))).
    rewrite Ly2. cbn [zu]. rewrite By. reflexivity.
  - rewrite (KL _ _ _ _ Hms) by RenderAnim.neq. exact A1.
  - exact A2.
  - rewrite (KL _ _ _ _ Hms) by RenderAnim.neq. exact B1.
  - exact B2.
  - rewrite (KL _ _ _ _ Hob) by RenderAnim.neq. exact O1.
  - exact O2.
  - rewrite (KL _ _ _ _ Hrc) by RenderAnim.neq. exact R1.
  - exact R2.
  - refine (msr_k _ _ _ _ _ m m3 act _ (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)). intros ch z. exact (KL ch _ _ z Hms ltac:(RenderAnim.neq) ltac:(RenderAnim.neq)).
Qed.

(* ---- 6. set_mario_npc_dialog ---- *)
Lemma dm_npc : (prog_defmap MC.prog) ! OB._set_mario_npc_dialog = Some (Gfun (Internal MC.f_set_mario_npc_dialog)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_rdy : (prog_defmap MC.prog) ! MC._mario_ready_to_speak = Some (Gfun (Internal MC.f_mario_ready_to_speak)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_sma : (prog_defmap mario.prog) ! MC._set_mario_action = Some (Gfun (Internal mario.f_set_mario_action)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_smc : (prog_defmap mario.prog) ! mario._set_mario_action_cutscene = Some (Gfun (Internal mario.f_set_mario_action_cutscene)).
Proof. vm_compute. reflexivity. Qed.
Definition MT : list (ident * ident * Z) := [(mario._MarioState, mario._flags, 4); (mario._MarioState, mario._action, 12); (mario._MarioState, mario._prevAction, 16);
  (mario._MarioState, mario._actionState, 24); (mario._MarioState, mario._actionTimer, 26); (mario._MarioState, mario._actionArg, 28); (mario._MarioState, mario._usedObj, 128)].
Lemma MT_ok : forallb (fun p => fo1 (prog_comp_env mario.prog) (fst (fst p)) (snd (fst p)) (snd p)) MT = true.
Proof. vm_compute. reflexivity. Qed.
Definition msf (f : ident) : option Z := option_map snd (find (fun p : ident * ident * Z => Pos.eqb (fst (fst p)) mario._MarioState && Pos.eqb (snd (fst p)) f) MT).
Lemma lv_ms : forall le m t ty f fty d, le ! t = Some (Vptr bms Ptrofs.zero) -> msf f = Some d ->
  LV G empty_env le m (Efield (Ederef (Etempvar t ty) (Tstruct mario._MarioState noattr)) f fty) bms (padd Ptrofs.zero d).
Proof.
  intros le m t ty f fty d L M. eapply lv_fld; [ apply lv_dt; exact L | exact I | reflexivity | exact (fo1_tab _ MT _ f d MT_ok M) | exact (cenv_of lp _ (linked12_LO_mario lp H12)) ].
Qed.
Definition MR : reg := fun bl z => bl = bms /\ mscl z.

(* closed int operations *)
Ltac cin := repeat match goal with
  | |- context [?f (Int.repr ?a) (Int.repr ?b)] =>
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; lazymatch b with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      lazymatch f with Int.and => idtac | Int.or => idtac | Int.shl => idtac | Int.add => idtac end;
      let r := eval vm_compute in (Int.unsigned (f (Int.repr a) (Int.repr b))) in change (f (Int.repr a) (Int.repr b)) with (Int.repr r)
  | |- context [Int.lt (Int.repr ?a) (Int.repr ?b)] => 
      lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end; lazymatch b with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
      let r := eval vm_compute in (Int.lt (Int.repr a) (Int.repr b)) in lazymatch r with true => idtac | false => idtac end; change (Int.lt (Int.repr a) (Int.repr b)) with r end;
  ieq; cbn [negb]; unfold Val.of_bool, Vtrue, Vfalse; change Int.one with (Int.repr 1); change Int.zero with (Int.repr 0).
Ltac notb := lazymatch goal with |- forall v, sem_unary_operation Onotbool (Vint ?a) ?t ?m = Some v -> _ =>
  let E := fresh "E" in intros ? E; change (sem_unary_operation Onotbool (Vint a) t m) with (Some (Val.of_bool (Int.eq a Int.zero))) in E; injection E as <- end.
Ltac msl := lazymatch goal with |- wp G empty_env (Sset _ (Efield (Ederef (Etempvar ?t _) _) ?f ?ty)) _ ?L ?m =>
  let d := eval vm_compute in (msf f) in lazymatch d with Some ?d =>
  let ch := eval cbv in (access_mode ty) in lazymatch ch with By_value ?ch =>
  eapply (wp_setl G empty_env _ _ ch bms (padd Ptrofs.zero d)); [ intros le A; apply lv_ms; [ apply A; cbn [fnd]; clo; reflexivity | reflexivity ] | exact I | reflexivity | ];
  change (Ptrofs.unsigned (padd Ptrofs.zero d)) with d; first [ ldk | intros ? _ ]; evs end end end.
Ltac msa := lazymatch goal with |- wp G empty_env (Sassign (Efield (Ederef (Etempvar ?t _) _) ?f ?ty) _) _ ?L ?m =>
  let d := eval vm_compute in (msf f) in lazymatch d with Some ?d =>
  let ch := eval cbv in (access_mode ty) in lazymatch ch with By_value ?ch =>
  eapply (wp_asgl G empty_env Hcenv _ _ ch bms (padd Ptrofs.zero d)); [ intros le A; apply lv_ms; [ apply A; cbn [fnd]; clo; reflexivity | reflexivity ] | reflexivity | ];
  change (Ptrofs.unsigned (padd Ptrofs.zero d)) with d; evs end end end.
Ltac cmpc := cmpv; cin; evs.
Ltac n1 := first [ msl | stp | gl | ldk; evs | cmpc | notb; cin; evs | casb; evs | progress (cin; evs) ].

Definition RD : Z := 536875782.
Lemma rdy_real : forall m act v m', Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero) -> Mem.load Mint32 m bms 12 = Some (Vint (Int.repr act)) ->
  act = 4874 \/ act = RD -> calls G MC._mario_ready_to_speak [] m v m' -> m' = m /\ v = Vint (Int.repr (if act =? 4874 then 1 else 0)).
Proof.
  intros m act v m' Lp La Ha (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_cut lp H12) dm_rdy _ _ S F) in H. clear S F bl fd.
  assert (Hmp' : Genv.find_symbol G MC._gMarioState = Some bmp) by exact Hmp.
  destruct Ha as [-> | ->]; unfold RD in *; cbn [Z.eqb Pos.eqb]; fstart MC.f_mario_ready_to_speak; repeat n1.
  all: unfold Post; evs; cin; try (split; reflexivity).
Qed.
Ltac miss := unfold select_switch; rewrite ?LidStep.sel_miss by lia; cbn [select_switch_case select_switch_default].
Ltac hit := miss; rewrite zeq_true; cbn [seq_of_labeled_statement].
Lemma smc_real : forall m a v m', calls G mario._set_mario_action_cutscene [Vptr bms Ptrofs.zero; Vint (Int.repr RD); a] m v m' -> m' = m /\ v = Vint (Int.repr RD).
Proof.
  intros m a v m' (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_mario lp H12) dm_smc _ _ S F) in H. clear S F bl fd.
  unfold RD in *. fstart mario.f_set_mario_action_cutscene. stp. swi.
  change (Int.unsigned (Int.repr 536875782)) with 536875782. miss. cbn [seq_of_labeled_statement]. stp. cbn [outcome_switch]. rt. unfold Post; evs.
  intros w Ew. change (Some (Vint (Int.repr 536875782)) = Some w) in Ew. injection Ew as <-. split; reflexivity.
Qed.
(* what a run in Mario's state leaves, the fields still to be stored included *)
Lemma mr_store : forall m0' m ch d v m', fr MR m0' m -> Mem.store ch m bms d v = Some m' -> (forall i, d <= i < d + size_chunk ch -> mscl i) -> fr MR m0' m'.
Proof. intros m0' m ch d v m' Fr S D. eapply fr_trans; [ exact Fr | ]. apply (fr_store _ _ _ _ _ _ _ S). intros i Hi. exact (conj eq_refl (D i Hi)). Qed.
Ltac mst := lazymatch goal with |- forall m1 : mem, Mem.store ?ch ?m ?b ?d ?v = Some m1 -> _ =>
  let m1 := fresh "mm" in let S := fresh "S" in let L := fresh "L" in let F' := fresh "Fr" in intros m1 S;
  repeat match goal with K : Mem.load ?ch' m ?b' ?z' = ?w |- _ => first [ 
      let K' := fresh "K" in assert (K' : Mem.load ch' m1 b' z' = w) by (rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact K | first [ left; congruence | right; cbn [size_chunk]; lia ] ]); clear K | clear K ] end;
  pose proof (Mem.load_store_same _ _ _ _ _ _ S) as L;
  match goal with Fr : fr MR _ m |- _ => pose proof (mr_store _ _ _ _ _ _ Fr S ltac:(cbn [size_chunk]; unfold mscl; lia)) as F'; clear Fr S end end.
Lemma sma_real : forall m a v m', Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero) ->
  calls G MC._set_mario_action [Vptr bms Ptrofs.zero; Vint (Int.repr RD); a] m v m' ->
  fr MR m m' /\ Mem.load Mint32 m' bms 12 = Some (Vint (Int.repr RD)) /\ Mem.load Mint16unsigned m' bms 24 = Some (Vint (Int.repr 0))
  /\ Mem.load Mint32 m' bms 128 = Mem.load Mint32 m bms 128 /\ Mem.load Mint16unsigned m' bms 26 = Some (Vint (Int.repr 0)).
Proof.
  intros m a v m' Lp (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_mario lp H12) dm_sma _ _ S F) in H. clear S F bl fd.
  pose proof (fr_refl MR m) as Fr. pose proof (eq_refl (Mem.load Mint32 m bms 128)) as Lw. unfold RD in *.
  fstart mario.f_set_mario_action.
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m /\ lsub [(mario._m, Vptr bms Ptrofs.zero); (mario._action, Vint (Int.repr 536875782)); (mario._actionArg, a)] L).
  { apply wp_switch; [ assumption | ]; evs. cmpv. cin. intros n En. cbn in En. injection En as <-.
    change (Int.unsigned (Int.repr 256)) with 256. hit. stp. stp. stp. stp. casb. apply cst_any. intros a' w m1 C.
    apply smc_real in C as (-> & ->). unfold RD. repeat n1. cbn [outcome_switch]. split; [ reflexivity | split; [ reflexivity | ] ]. known. }
  intros o L mm (-> & -> & Ls). apply (wp_weak _ _ _ _ _ _ _ Ls). clear Ls L.
  Ltac n2 := first [ msa | mst | msl | stp | gl | ldk; evs | cmpc | notb; cin; evs | casb; evs | lazymatch goal with |- cst _ _ _ _ _ => apply cst_any; intro | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intro end | progress (cin; evs)
    | lazymatch goal with |- forall v, sem_unary_operation _ _ _ _ = Some v -> _ => intros ? _ | |- cond _ _ _ _ _ => apply cond_any end ].
  repeat n2; (split; [ assumption | split; [ assumption | split; [ assumption | split; assumption ] ] ]).
Qed.

(* he waits or reads: so he did at the entry *)
Lemma act0 : forall m u act st ob rc b, St m u act st ob rc b -> act = A_WAIT \/ act = A_READ -> v_act v0 = A_WAIT \/ v_act v0 = A_READ.
Proof.
  intros m u act st ob rc b T H. destruct (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as [K | (A & _)]; [ | exact A ].
  destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (L & R).
  destruct (st_core lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E) as (_ & (L0 & R0) & _).
  rewrite K, L0 in L. assert (L' : Int.repr (v_act v0) = Int.repr act) by congruence. clear L. rename L' into L. apply (f_equal Int.unsigned) in L. rewrite !Int.unsigned_repr in L by (change Int.max_unsigned with 4294967295; lia). rewrite L. exact H.
Qed.
(* a run in Mario's state, his position kept *)
Lemma st_ms : forall m m' u act st ob rc b act' st', St m u act st ob rc b -> fr MR m m' ->
  Mem.load Mint32 m' bms 12 = Some (Vint (Int.repr act')) -> 0 <= act' <= 4294967295 ->
  Mem.load Mint16unsigned m' bms 24 = Some (Vint (Int.repr st')) -> 0 <= st' <= 4294967295 ->
  act = A_WAIT \/ act = A_READ -> act' = A_READ -> Mem.load Mint32 m' bms 128 = Mem.load Mint32 m bms 128 \/ Mem.load Mint32 m' bms 128 = Some (slot_v pool k0) ->
  Mem.load Mint16unsigned m' bms 26 = Mem.load Mint16unsigned m bms 26 \/ tmv bms m' -> St m' u act' st' ob rc b.
Proof.
  intros m m' u act st ob rc b act' st' T Fr A1 A2 B1 B2 Ha Ha' Us Tm.
  assert (V : forall id bl, Genv.find_symbol G id = Some bl -> Mem.valid_block m bl) by (intros; eapply st_vb; eassumption).
  assert (KL : forall ch id bl z, Genv.find_symbol G id = Some bl -> id <> level_update._gMarioStates -> Mem.load ch m' bl z = Mem.load ch m bl z).
  { intros ch id bl z Sx N. apply (fr_load _ _ _ ch bl z Fr (V _ _ Sx)). intros i _ (K & _). exact (sym_ne lp _ _ _ _ Sx Hms N K). }
  destruct (s_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (O1 & O2). destruct (s_rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R1 & R2).
  eapply (st_re _ m m' u act st ob rc b u act' st' ob rc T Fr); try assumption.
  - intros bl z (-> & N). right. right. right. split; [ reflexivity | exact N ].
  - intros z (K & _). exact (sym_ne lp _ _ _ _ Hp Hms ltac:(RenderAnim.neq) K).
  - intros bl z Sg (K & _). exact (sym_ne lp _ _ _ _ Sg Hms ltac:(RenderAnim.neq) K).
  - intros bl z Sg (K & _). exact (sym_ne lp _ _ _ _ Sg Hms ltac:(RenderAnim.neq) K).
  - rewrite (unl_eq lp _ m m' Fr V); [ exact (s_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | ]. intros id bl z I Sx (K & _).
    apply (sym_ne lp _ _ _ _ Sx Hms); [ | exact K ]. destruct I as [<- | [<- | [<- | []]]]; RenderAnim.neq.
  - rewrite (KL _ _ _ _ Hob) by RenderAnim.neq. exact O1.
  - rewrite (KL _ _ _ _ Hrc) by RenderAnim.neq. exact R1.
  - right. split; [ exact (act0 m u act st ob rc b T Ha) | split; [ exact Ha' | split ] ].
    + destruct Us as [Us | Us]; [ | right; exact Us ]. rewrite Us. destruct (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as [K | (_ & _ & K & _)]; [ left; exact (K Mint32 128) | exact K ].
    + intros T0. destruct Tm as [Tm | Tm]; [ | exact Tm ]. unfold tmv in *. rewrite Tm. destruct (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as [K | (_ & _ & _ & K)]; [ rewrite K; exact T0 | exact (K T0) ].
Qed.
Lemma st_ptr : forall m u act st ob rc b, St m u act st ob rc b -> Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero).
Proof.
  intros m u act st ob rc b T. rewrite <- (gl_ld lp m _ _ _ _ Hmp). erewrite k_gl; [ | eassumption.. | exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) | vm_compute; reflexivity ].
  rewrite (gl_ld lp m0 _ _ _ _ Hmp). exact (e_ptr _ _ _ _ _ _ _ _ _ _ _ _ E).
Qed.
Lemma lt8 : forall s, 0 <= s <= 8 -> Int.lt (Int.repr s) (Int.repr 8) = (s <? 8).
Proof. intros s H. apply lt_repr; lia. Qed.
Lemma eq8 : forall s, 0 <= s <= 8 -> Int.eq (Int.repr s) (Int.repr 8) = (s =? 8).
Proof. intros s H. apply LidStep.eq_repr; lia. Qed.

Theorem npc0_real : forall m u ob rc b v m', St m u A_READ 8 ob rc b ->
  calls G OB._set_mario_npc_dialog [Vint (Int.repr 0)] m v m' -> St m' u A_READ 9 ob rc b.
Proof.
  intros m u ob rc b v m' T (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_cut lp H12) dm_npc _ _ S F) in H. clear S F bl fd.
  pose proof (st_ptr _ _ _ _ _ _ _ T) as Lp. destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (A1 & A2). destruct (s_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (B1 & B2).
  assert (Hmp' : Genv.find_symbol G MC._gMarioState = Some bmp) by exact Hmp. pose proof (fr_refl MR m) as Fr. pose proof (eq_refl (Mem.load Mint32 m bms 128)) as Lw. pose proof (eq_refl (Mem.load Mint16unsigned m bms 26)) as Lt. unfold A_READ in *.
  assert (Nm : bmp <> bms) by (apply (sym_ne lp _ _ _ _ Hmp Hms); RenderAnim.neq).
  fstart MC.f_set_mario_npc_dialog. repeat n2.
  all: unfold Post; evs; apply (st_ms m _ _ _ _ _ _ _ _ _ T); first [ assumption | lia | (right; reflexivity) | reflexivity | (left; assumption) ].
Qed.
Theorem npc1_real : forall m u act st ob rc b v m', St m u act st ob rc b -> act = A_WAIT \/ act = A_READ /\ st <= 8 ->
  calls G OB._set_mario_npc_dialog [Vint (Int.repr 1)] m v m' ->
  act = A_READ /\ st = 8 /\ v = Vint (Int.repr 2) /\ St m' u act st ob rc b
  \/ v = Vint (Int.repr 1) /\ (act = A_READ /\ St m' u act st ob rc b \/ act = A_WAIT /\ St m' u A_READ 0 ob rc b).
Proof.
  intros m u act st ob rc b v m' T Ha (bl & fd & t & S & F & H). rewrite (is_fn_of lp _ _ _ (linked12_LO_cut lp H12) dm_npc _ _ S F) in H. clear S F bl fd.
  pose proof (st_ptr _ _ _ _ _ _ _ T) as Lp. destruct (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (A1 & A2). destruct (s_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (B1 & B2).
  assert (Hmp' : Genv.find_symbol G MC._gMarioState = Some bmp) by exact Hmp. pose proof (fr_refl MR m) as Fr. unfold A_READ, A_WAIT in *.
  assert (Nm : bmp <> bms) by (apply (sym_ne lp _ _ _ _ Hmp Hms); RenderAnim.neq).
  assert (HR : forall m1 w m2, m1 = m -> calls G MC._mario_ready_to_speak [] m1 w m2 -> m2 = m /\ w = Vint (Int.repr (if act =? 4874 then 1 else 0))).
  { intros m1 w m2 -> C. refine (rdy_real _ act _ _ Lp A1 _ C). unfold RD. destruct Ha as [Ha | (Ha & _)]; auto. }
  Ltac n3 E1 E2 := first [ rewrite E1; evs | rewrite E2; cin; evs | n2 ].
  destruct Ha as [-> | (-> & Hs)].
  - fstart MC.f_set_mario_npc_dialog. repeat n2.
    intros w m1 C. apply (HR m w m1 eq_refl) in C as (-> & ->). cbn [Z.eqb Pos.eqb]. repeat n2.
    unfold vK at 1; evs. intros bo Sbo. evs. intros vo Lvo.
    assert (Evo : vo = slot_v pool k0).
    { assert (bo = bco) as -> by (change MC._gCurrentObject with obj_behaviors._gCurrentObject in Sbo; congruence). rewrite Ptrofs.unsigned_repr in Lvo by (change Ptrofs.max_unsigned with 4294967295; lia).
      rewrite (proj1 (ltac:(eapply st_rd; eassumption))) in Lvo. injection Lvo as <-. reflexivity. }
    unfold slot_v in Evo. subst vo. repeat n2.
    intros w m2 C. match goal with K : Mem.load Mint32 ?mx bmp 0 = Some _, C : calls _ _ _ ?mx _ _ |- _ => destruct (sma_real _ _ _ _ K C) as (F2 & L1 & L2 & L3 & L4) end.
    match goal with Fr : fr MR m _ |- _ => pose proof (fr_trans _ _ _ _ Fr F2) as F3 end. unfold RD in *.
    repeat n2. unfold Post; evs. right. split; [ reflexivity | right; split; [ reflexivity | ] ].
    apply (st_ms m _ _ _ _ _ _ _ _ _ T F3 L1); [ lia | exact L2 | lia | left; reflexivity | reflexivity | right; rewrite L3; assumption | right; eexists; exact L4 ].
  - destruct (Z.eq_dec st 8) as [-> | N8].
    + fstart MC.f_set_mario_npc_dialog. repeat n2. unfold Post; evs. left. split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | exact T ] ] ].
    + assert (E1 : Int.lt (Int.repr st) (Int.repr 8) = true) by (rewrite lt8 by lia; apply Z.ltb_lt; lia).
      assert (E2 : Int.eq (Int.repr st) (Int.repr 8) = false) by (rewrite eq8 by lia; apply Z.eqb_neq; exact N8).
      fstart MC.f_set_mario_npc_dialog. repeat n3 E1 E2. unfold Post; evs. right. split; [ reflexivity | left; split; [ reflexivity | exact T ] ].
Qed.

(* ---- 7. THE LOOP, over a real memory: two callees are left ---- *)
Lemma dm_loop : (prog_defmap OB.prog) ! OB._bobomb_buddy_cannon_dialog = Some (Gfun (Internal OB.f_bobomb_buddy_cannon_dialog))
  /\ (prog_defmap OB.prog) ! OB._bobomb_buddy_act_idle = Some (Gfun (Internal OB.f_bobomb_buddy_act_idle))
  /\ (prog_defmap OB.prog) ! OB._bobomb_buddy_act_turn_to_talk = Some (Gfun (Internal OB.f_bobomb_buddy_act_turn_to_talk))
  /\ (prog_defmap OB.prog) ! OB._bobomb_buddy_act_talk = Some (Gfun (Internal OB.f_bobomb_buddy_act_talk))
  /\ (prog_defmap OB.prog) ! OB._bobomb_buddy_actions = Some (Gfun (Internal OB.f_bobomb_buddy_actions)).
Proof. vm_compute. repeat split; reflexivity. Qed.
(* object_step keeps him in his place: proved in BuddyStand (step_real), given
   what sqrtf returns *)
Definition step_ok : Prop := forall m u act st ob rc b v m', St m u act st ob rc b -> placed b = true -> calls G OB._object_step [] m v m' ->
  exists b', St m' u act st ob rc b' /\ placed b' = true /\ b_a b' = b_a b /\ b_s b' = b_s b /\ b_i b' = b_i b /\ b_r b' = b_r b.
(* proved in BuddyNear (near_real), given what sqrtf returns *)
Definition near_ok : Prop := forall m u act st ob rc b bl v m', St m u act st ob rc b -> placed b = true -> Genv.find_symbol G OB._bhvCannonClosed = Some bl ->
  calls G OB._cur_obj_nearest_object_with_behavior [Vptr bl (Ptrofs.repr 0)] m v m' ->
  St m' u act st ob rc b /\ (v = Vint (Int.repr 0) /\ forallb (fun l => negb (live l)) (v_lids v0) = true \/ exists o, v = Vptr pool o).
(* one run of the loop, from any later state of the update: v1 is the view there *)
Theorem buddy_run : step_ok -> near_ok -> forall v1 b1, holdv v1 = true -> v_buds v1 = [b1] -> v_lids v1 = v_lids v0 -> v_cut v1 = v_cut v0 ->
  forall m, St m (v_unl v1) (v_act v1) (v_st v1) (v_obj v1) (v_rec v1) b1 ->
  forall t0 m' vr, eval_funcall function_entry2 G m (Internal OB.f_bhv_bobomb_buddy_loop) [] t0 m' vr ->
  exists u act st ob rc b, St m' u act st ob rc b /\ Fin v1 u act st ob rc b.
Proof.
  intros Hstep Hnear v1 b1 Hv Hb Hli Hcu m T t0 m' vr H. destruct dm_loop as (D1 & D2 & D3 & D4 & D5).
  assert (Fn : forall id f, (prog_defmap OB.prog) ! id = Some (Gfun (Internal f)) -> is_fn G id f) by (intros id f D; exact (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) D)).
  eapply (loop_run G Hcenv pool bco oo Hco or_ (v_lids v0) St) with (cut := v_cut v0) (v0 := v1) (b0 := b1); try eassumption; try reflexivity.
  all: first [ apply Fn; assumption | exact quiet_real | exact npc1_real | exact npc0_real | exact cod_real | exact co_real | exact save_real
    | eapply st_rd; eassumption | eapply st_rng; eassumption | eapply st_a; eassumption | eapply st_s1; eassumption | eapply st_i; eassumption
    | eapply st_o; eassumption | eapply st_f; eassumption | eapply st_l; eassumption ].
Qed.
End CALLS.

(* ---- 8. sqrtf returns the root and nothing else ---- *)
From compcert Require Import Linking.
Lemma dm_sqrtf : (prog_defmap OH.prog) ! OH._sqrtf = Some (Gfun (External (EF_external "sqrtf" sqrtf_sig) (tfloat :: nil) tfloat cc_default)).
Proof. vm_compute. reflexivity. Qed.
Lemma sqrtf_res : forall lp b fd, linked12 lp -> Genv.find_symbol (globalenv lp) OH._sqrtf = Some b ->
  Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fd -> fd = External (EF_external "sqrtf" sqrtf_sig) (tfloat :: nil) tfloat cc_default.
Proof.
  intros lp b fd H12 Hs Hf.
  destruct (FpWalk.ext_resolve lp OH.prog OH._sqrtf [OH._sqrtf] "sqrtf" b fd H12 (linked12_LO_object_helpers lp H12) eq_refl FpWalk.sqrtf_ni
    ltac:(rewrite dm_sqrtf; reflexivity) Hs Hf) as (sg & ta & tr & cc & ->).
  assert (Hdm' : (prog_defmap lp) ! OH._sqrtf = Some (Gfun (External (EF_external "sqrtf" sg) ta tr cc))) by (apply LinkedTwelve.resolves_defmap; exists b; split; assumption).
  pose proof (linked12_LO_object_helpers lp H12) as LO.
  Local Transparent Linker_program.
  unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as [LO _].
  destruct (prog_defmap_linkorder _ _ _ _ LO dm_sqrtf) as (gd & Hg & Hl).
  change (prog_defmap (program_of_program lp)) with (prog_defmap lp) in Hg. rewrite Hdm' in Hg. injection Hg as <-.
  inv Hl. match goal with H : linkorder _ _ |- _ => inv H end. reflexivity.
Qed.
Lemma sqrtf_must : sqrtf_value -> forall lp, linked12 lp -> forall b fd x m t v m', sqrt_in x = true ->
  Genv.find_symbol (globalenv lp) OH._sqrtf = Some b -> Genv.find_funct (globalenv lp) (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 (globalenv lp) m fd [Vsingle x] t m' v -> v = Vsingle (Float32.sqrt x) /\ m' = m.
Proof.
  intros SV lp H12 b fd x m t v m' Hx Hs Hf H. rewrite (sqrtf_res lp b fd H12 Hs Hf) in H. inv H.
  match goal with K : external_call _ _ _ _ _ _ _ |- _ => rename K into K0 end. cbn [external_call] in K0.
  destruct (ec_determ (external_functions_properties "sqrtf" sqrtf_sig) _ _ _ _ _ _ _ _ _ K0 (SV _ x m Hx)) as (M & Q).
  inv M. destruct (Q eq_refl) as (-> & ->). split; reflexivity.
Qed.
