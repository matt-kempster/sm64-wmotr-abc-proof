(* ======================================================================= *)
(* CamCut.v -- play_cutscene, run whole: head, one shot (CamShot), tail.     *)
(*   CL          the six cells the camera shares with clause H, as numbers   *)
(*   tail_run    the tail: timer and shot become CamPlay.tl of the duration, *)
(*               and the cutscene that ended becomes gRecentCutscene         *)
(*   play_run    play_cutscene, from TABS and the known cells: a row of      *)
(*               play_rows, one of its effects, then the tail                *)
(*   gc_writers_ok   who stores gCamera, by computation                      *)
(* A cutscene that is no case of the switch leaves cutsceneDuration          *)
(* uninitialized; the tail tests it and that run is stuck.                   *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab CamEff CamKnowTab CamKnow CamLeft CamStatTab CamStat CamPlayTab CamPlay CamShot.
From SM64.Proofs Require FpuFloor MtxfBody.
From SM64.Proofs.WMotRRequiresA Require AudioInv TabDef Tabs RoCensus.
From SM64.Proofs.WMotRRequiresA.Unwired Require CamWrites.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* ---- 1. arithmetic ---- *)
Lemma eq_z : forall a b, sgn16 a -> sgn16 b -> Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros a b A B. unfold sgn16 in *. pose proof (Int.eq_spec (Int.repr a) (Int.repr b)) as E. destruct (Z.eqb_spec a b) as [-> | N]; [ apply Int.eq_true | ].
  destruct (Int.eq _ _); [ exfalso; apply N | reflexivity ]. apply (f_equal Int.signed) in E.
  rewrite !Int.signed_repr in E by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). exact E.
Qed.
Lemma lt_z : forall a b, sgn16 a -> sgn16 b -> Int.lt (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros a b A B. unfold sgn16 in *. unfold Int.lt. rewrite !Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  destruct (zlt a b), (Z.ltb_spec a b); auto; lia.
Qed.
Lemma add_z : forall a, Int.sign_ext 16 (Int.add (Int.repr a) (Int.repr 1)) = Int.repr (short (a + 1)).
Proof.
  intros a. unfold short. rewrite Int.repr_signed. f_equal. unfold Int.add. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.
Lemma short_id : forall a, sgn16 a -> short a = a.
Proof.
  intros a A. unfold sgn16 in A. unfold short.
  rewrite <- (Int.signed_repr a) at 2 by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). f_equal.
  apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_sign_ext by lia. rewrite !Int.testbit_repr by (destruct (zlt i 16); change Int.zwordsize with 32 in *; lia).
  destruct (zlt i 16) as [L | L]; [ reflexivity | ].
  rewrite !Z.testbit_odd, !Z.shiftr_div_pow2 by lia. change (2 ^ (16 - 1)) with 32768.
  assert (B : 32768 <= 2 ^ i) by (change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia).
  destruct (Z_lt_le_dec a 0) as [N | P].
  - rewrite <- (Z.div_unique a 32768 (-1) (a + 32768)) by lia. rewrite <- (Z.div_unique a (2 ^ i) (-1) (a + 2 ^ i)) by lia. reflexivity.
  - rewrite !Z.div_small by lia. reflexivity.
Qed.
Lemma and_z : forall a, sgn16 a -> Int.eq (Int.and (Int.repr a) (Int.repr 32768)) Int.zero = (0 <=? a).
Proof.
  intros a A. unfold sgn16 in A.
  assert (P : forall i, 0 <= i < 32 -> Int.testbit (Int.repr 32768) i = (15 =? i)).
  { intros i Hi. rewrite Int.testbit_repr by exact Hi. change 32768 with (2 ^ 15). apply Z.pow2_bits_eqb. lia. }
  assert (B : Int.testbit (Int.repr a) 15 = negb (0 <=? a)).
  { rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia). rewrite Z.testbit_odd, Z.shiftr_div_pow2 by lia. change (2 ^ 15) with 32768. destruct (Z.leb_spec 0 a) as [L | L].
    - rewrite Z.div_small by lia. reflexivity.
    - rewrite <- (Z.div_unique a 32768 (-1) (a + 32768)) by lia. reflexivity. }
  pose proof (Int.eq_spec (Int.and (Int.repr a) (Int.repr 32768)) Int.zero) as E. destruct (0 <=? a); cbn [negb] in B.
  - replace (Int.and (Int.repr a) (Int.repr 32768)) with Int.zero; [ apply Int.eq_true | ]. symmetry. apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and, Int.bits_zero by exact Hi. rewrite P by exact Hi. destruct (Z.eqb_spec 15 i) as [<- | _]; [ rewrite B; reflexivity | apply andb_false_r ].
  - destruct (Int.eq _ _); [ exfalso | reflexivity ]. apply (f_equal (fun x => Int.testbit x 15)) in E.
    rewrite Int.bits_and, B, P, Int.bits_zero in E by (change Int.zwordsize with 32; lia). discriminate E.
Qed.
Lemma bvb : forall b m, bool_val (Val.of_bool b) tint m = Some b.
Proof. intros [] m; reflexivity. Qed.
Lemma op_ne : forall ce a t b m v, t = tshort \/ t = tuchar -> sem_binary_operation ce One (Vint a) t (Vint b) tint m = Some v -> v = Val.of_bool (negb (Int.eq a b)).
Proof. intros ce a t b m v [-> | ->] H; change (Some (Val.of_bool (negb (Int.eq a b))) = Some v) in H; injection H as <-; reflexivity. Qed.
Lemma op_eq : forall ce a t b t2 m v, (t = tshort /\ t2 = tshort) \/ (t = tuchar /\ t2 = tint) -> sem_binary_operation ce Oeq (Vint a) t (Vint b) t2 m = Some v -> v = Val.of_bool (Int.eq a b).
Proof. intros ce a t b t2 m v [(-> & ->) | (-> & ->)] H; change (Some (Val.of_bool (Int.eq a b)) = Some v) in H; injection H as <-; reflexivity. Qed.
Lemma op_lt : forall ce a b m v, sem_binary_operation ce Olt (Vint a) tshort (Vint b) tint m = Some v -> v = Val.of_bool (Int.lt a b).
Proof. intros ce a b m v H; change (Some (Val.of_bool (Int.lt a b)) = Some v) in H; injection H as <-; reflexivity. Qed.
Lemma op_and : forall ce a b m v, sem_binary_operation ce Oand (Vint a) tshort (Vint b) tint m = Some v -> v = Vint (Int.and a b).
Proof. intros ce a b m v H; change (Some (Vint (Int.and a b)) = Some v) in H; injection H as <-; reflexivity. Qed.
Lemma op_not : forall a m v, sem_unary_operation Onotbool (Vint a) tint m = Some v -> v = Val.of_bool (Int.eq a Int.zero).
Proof. intros a m v H; change (Some (Val.of_bool (negb (negb (Int.eq a Int.zero)))) = Some v) in H; injection H as <-; rewrite negb_involutive; reflexivity. Qed.
Lemma ca_b : forall b m v, sem_cast (Val.of_bool b) tint tbool m = Some v -> v = Val.of_bool b.
Proof. intros [] m v H; vm_compute in H; injection H as <-; reflexivity. Qed.
Ltac opi Op := first [ apply op_ne in Op; [ | auto; fail ] | apply op_eq in Op; [ | auto; fail ] | apply op_lt in Op | apply op_and in Op ]; subst.
Ltac pg := repeat match goal with |- _ /\ _ => split end; repeat first [ assumption | rewrite PTree.gss; try reflexivity | rewrite PTree.gso by discriminate ].
Lemma sgn_c : forall n, (-32768 <=? n) && (n <? 32768) = true -> sgn16 n.
Proof. intros n H. apply andb_prop in H as (A & B). apply Z.leb_le in A. apply Z.ltb_lt in B. exact (conj A B). Qed.
Lemma tl_sgn : forall d T s, sgn16 T -> sgn16 s -> sgn16 (fst (tl d T s)) /\ sgn16 (snd (tl d T s)).
Proof.
  intros d T s A B. assert (Z0 : sgn16 0) by (apply sgn_c; reflexivity). unfold tl. destruct (negb (d =? 0) && (0 <=? T)); [ | split; exact Z0 ]. cbv zeta.
  assert (Q : sgn16 (if T <? 16383 then T + 1 else T)) by (unfold sgn16 in *; destruct (Z.ltb_spec T 16383); lia).
  destruct (_ =? d); cbn [fst snd]; [ split; [ exact Z0 | apply s16 ] | split; assumption ].
Qed.

(* ---- 2. straight code ---- *)
Fixpoint strt (s : statement) : bool :=
  match s with Sskip | Sset _ _ | Sassign _ _ => true | Ssequence a b | Sifthenelse _ a b => strt a && strt b | _ => false end.
Lemma bind_c : forall c ty tm v le, bind_parameter_temps [(c, ty)] [v] (create_undef_temps tm) = Some le -> le ! c = Some v /\ forall x w, x <> c -> le ! x = Some w -> w = Vundef.
Proof.
  intros c ty tm v le H. cbn [bind_parameter_temps] in H. injection H as <-. split; [ apply PTree.gss | ]. intros x w N G. rewrite PTree.gso in G by exact N. exact (MtxfBody.create_undef_temps_get _ _ _ G).
Qed.
Lemma strt_ok : forall ge e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> strt s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out X. induction X; intros Q; try discriminate Q; try reflexivity; cbn [strt] in Q; try (apply andb_prop in Q as (Q1 & Q2)); auto.
  destruct b; auto.
Qed.
Lemma sqn : forall ge e le m a b t le' m' out, exec_stmt function_entry2 ge e le m (Ssequence a b) t le' m' out -> strt a = true ->
  exists t1 le1 m1 t2, exec_stmt function_entry2 ge e le m a t1 le1 m1 Out_normal /\ exec_stmt function_entry2 ge e le1 m1 b t2 le' m' out.
Proof. intros ge e le m a b t le' m' out X H. apply sq_i in X as [X | (X & N)]; [ exact X | destruct (N (strt_ok _ _ _ _ _ _ _ _ _ X H)) ]. Qed.

Notation TV x ty := (Etempvar x ty).
Notation IC n := (Econst_int (Int.repr n) tint).
Notation CS := (Tstruct camera._Camera noattr).
Notation PCS := (Tstruct camera._PlayerCameraState noattr).
Notation DUR := camera._cutsceneDuration.
Definition pl_tm : statement :=
  Ssequence (Ssequence (Sset camera._t'7 (Evar TIMER tshort)) (Sifthenelse (Ebinop Olt (TV camera._t'7 tshort) (IC 16383) tint)
      (Ssequence (Sset camera._t'8 (Evar TIMER tshort)) (Sassign (Evar TIMER tshort) (Ebinop Oadd (TV camera._t'8 tshort) (IC 1) tint))) Sskip))
    (Ssequence (Sset camera._t'5 (Evar TIMER tshort)) (Sifthenelse (Ebinop Oeq (TV camera._t'5 tshort) (TV DUR tshort) tint)
      (Ssequence (Ssequence (Sset camera._t'6 (Evar SHOT tshort)) (Sassign (Evar SHOT tshort) (Ebinop Oadd (TV camera._t'6 tshort) (IC 1) tint)))
        (Sassign (Evar TIMER tshort) (IC 0))) Sskip)).
Definition pl_ev : statement := Ssequence (Sset camera._t'4 (Evar camera._sMarioCamState (tptr PCS)))
  (Sassign (Efield (Ederef (TV camera._t'4 (tptr PCS)) PCS) camera._cameraEvent tshort) (IC 0)).
Definition pl_z : statement := Ssequence pl_ev (Ssequence (Sassign (Evar SHOT tshort) (IC 0)) (Sassign (Evar TIMER tshort) (IC 0))).
Definition pl_t1 : statement := Sifthenelse (Ebinop One (TV DUR tshort) (IC 0) tint)
  (Ssequence (Sset camera._t'9 (Evar TIMER tshort)) (Sset camera._t'1 (Ecast (Eunop Onotbool (Ebinop Oand (TV camera._t'9 tshort) (IC 32768) tint) tint) tbool)))
  (Sset camera._t'1 (IC 0)).
Definition pl_t2 : statement := Ssequence (Sset camera._t'3 cutE) (Sifthenelse (Ebinop Oeq (TV camera._t'3 tuchar) (IC 0) tint)
  (Sset camera._t'2 (Ecast (Ebinop One (TV camera._oldCutscene tuchar) (IC 0) tint) tbool)) (Sset camera._t'2 (IC 0))).
Definition pl_yaw : statement := Sassign (Evar camera._sAreaYawChange tshort) (IC 0).
Lemma tail_eq : play_tail = Ssequence (Ssequence pl_t1 (Sifthenelse (TV camera._t'1 tint) pl_tm pl_z))
  (Ssequence pl_yaw (Ssequence pl_t2 (Sifthenelse (TV camera._t'2 tint) (Sassign (Evar RECC tuchar) (TV camera._oldCutscene tuchar)) Sskip))).
Proof. vm_compute. reflexivity. Qed.
Definition ptc (t : ident) : fcls := if Pos.eqb t camera._c then fC cf_SZ else if Pos.eqb t camera._t'4 then fF else fA.
Notation plv := [camera._filler].
Lemma play_good : good (prog_comp_env camera.prog) plv ptc fA play_flags = true /\ good (prog_comp_env camera.prog) plv ptc fA pl_ev = true
  /\ good (prog_comp_env camera.prog) plv ptc fA pl_yaw = true /\ strt play_flags = true /\ strt play_tail = true
  /\ forallb (fun x => nin x (asgd play_flags)) (DUR :: KEEPT) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma x_facts : forall r x, In r play_rows -> In x (pr_l r) -> e_obj x = false /\ e_rec x = false /\ forall t, e_tim x = Some t -> sgn16 t.
Proof.
  assert (A : forallb (fun r => forallb (fun x => negb (e_obj x) && negb (e_rec x) && match e_tim x with Some t => (-32768 <=? t) && (t <? 32768) | None => true end) (pr_l r)) play_rows = true)
    by (vm_compute; reflexivity).
  intros r x I J. pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) A r I) x J) as Q. cbv beta in Q. apply andb_prop in Q as (Q & C). apply andb_prop in Q as (Q & B).
  apply negb_true_iff in Q, B. split; [ exact Q | split; [ exact B | ] ]. intros t E. rewrite E in C. exact (sgn_c _ C).
Qed.

(* gCamera: the only two bodies of the walk that store it are update_camera
   (its own argument) and reset_camera, and reset_camera is not in
   update_camera's call closure.  CamHole.GK (in FK) is the run's side. *)
Fixpoint st_gc (s : statement) : bool :=
  match s with
  | Sassign l _ => is_gc l
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => st_gc a || st_gc b
  | Sswitch _ l => st_gc_ls l
  | Slabel _ a => st_gc a
  | _ => false end
with st_gc_ls (l : labeled_statements) : bool := match l with LSnil => false | LScons _ s r => st_gc s || st_gc_ls r end.
Definition gc_writers : list ident := map (fun e => fst (fst e)) (filter (fun e => let '(fid, i, _) := e in
  match nth_error lprogs i with
  | Some p => match (prog_defmap p) ! fid with Some (Gfun (Internal f)) => st_gc (fn_body f) | _ => false end
  | None => false end) cf_walk).
Lemma gc_writers_ok : forallb (fun x => Pos.eqb x camera._reset_camera || Pos.eqb x camera._update_camera) gc_writers = true
  /\ RoCensus.memi camera._reset_camera CamWrites.cl_all = false /\ RoCensus.memi camera._update_camera CamWrites.cl_all = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Section CUT.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation ge := (lp_ge lp).
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Hypothesis Hlsai : AudioInv.ls_frame_ai lp.
  Variables (cb : block) (co : Z).
  Hypothesis HSZ : 0 <= co /\ co + cf_SZ <= Ptrofs.max_unsigned.
  Hypothesis Hgcb : forall g b, Genv.find_symbol ge g = Some b -> b <> cb.
  Variable nl : block.
  Hypothesis HG : forall g b, Genv.find_symbol ge g = Some b -> Plt b nl.
  Hypothesis Hcbnl : Plt cb nl.
  Notation AI := (AudioInv.AudioInv ge).
  Notation vokm := (vokm ge ch_FP cb co cf_SZ nl).
  Notation St := (St ge ch_FP ch_pins cb co cf_SZ nl AI).
  Notation FR := (FR ge ch_FP ch_pins cb co cf_SZ nl).
  Notation KTP := (KTP ge ch_FP cb co cf_SZ nl).
  Notation KEIL := (KEIL nl).
  Notation FK := (FK ge).
  Notation ce := (prog_comp_env camera.prog).
  Notation cp := (Vptr cb (Ptrofs.repr co)).
  Notation X := (exec_stmt function_entry2 ge).
  Notation TABS := (TabDef.TABS ge).
  Notation ld := (ld lp).
  Notation rdc m := (Mem.load Mint8unsigned m cb (co + 48)).
  Notation cce := (CamLeft.cam_ce lp H12).

  Definition GG (m m' : mem) : Prop := FR XP2 m m' /\ FK m m' /\ St m'.
  Lemma GG_tr : forall a b c, GG a b -> GG b c -> GG a c.
  Proof. intros a b c (A & B & _) (A' & B' & C'). exact (conj (FR_tr lp cb co nl _ _ _ _ A A') (conj (FK_tr lp _ _ _ B B') C')). Qed.
  Lemma GG_rf : forall a, St a -> GG a a.
  Proof. intros a S. exact (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ _) (conj (FK_rf lp _) S)). Qed.
  Lemma GG_n : forall a b, GG a b -> Ple (Mem.nextblock a) (Mem.nextblock b).
  Proof. intros a b (F & _). exact (FR_n lp cb co nl _ _ _ F). Qed.
  (* the shared cells *)
  Definition CL (m : mem) (cu tm sh ob rc ts : int) : Prop := rdc m = Some (Vint cu) /\ ld Mint16signed TIMER m = Some (Vint tm) /\ ld Mint16signed SHOT m = Some (Vint sh)
    /\ ld Mint8unsigned OBJC m = Some (Vint ob) /\ ld Mint8unsigned RECC m = Some (Vint rc) /\ ld Mint32 TS m = Some (Vint ts).
  Definition tsr (x : eff) (ts ts' : int) : Prop := match e_ts x with Some b => Int.testbit ts' 1 = b /\ Int.testbit ts' 6 = Int.testbit ts 6 | None => ts' = ts end.
  Lemma gk_ld : forall ch g m m', gkeep lp ch g m m' -> ld ch g m' = ld ch g m.
  Proof. intros ch g m m' K. unfold CamShot.ld. destruct (Genv.find_symbol ge g) as [b|] eqn:S; [ exact (K b S) | reflexivity ]. Qed.
  Lemma ld_i : forall ch g m v, ld ch g m = Some v -> exists b, Genv.find_symbol ge g = Some b /\ Mem.load ch m b 0 = Some v.
  Proof. intros ch g m v L. unfold CamShot.ld in L. destruct (Genv.find_symbol ge g) as [b|]; [ eauto | discriminate L ]. Qed.
  Lemma ld_s : forall ch g m b, Genv.find_symbol ge g = Some b -> ld ch g m = Mem.load ch m b 0.
  Proof. intros ch g m b S. unfold CamShot.ld. rewrite S. reflexivity. Qed.
  Lemma CL_ef : forall x m m' cu tm sh ob rc ts, EF lp cb co x m m' -> e_obj x = false -> e_rec x = false -> CL m cu tm sh ob rc ts ->
    exists ts', CL m' (if e_cut x then Int.zero else cu) (match e_tim x with Some t => Int.repr t | None => tm end) sh ob rc ts' /\ tsr x ts ts'.
  Proof.
    intros x m m' cu tm sh ob rc ts (E1 & E2 & E3 & E4 & E5 & E6) Eo Er (C1 & C2 & C3 & C4 & C5 & C6). rewrite Eo in E4. rewrite Er in E5. cbn [zk] in E4, E5.
    destruct (ld_i _ _ _ _ C2) as (bt & St0 & _). destruct (ld_i _ _ _ _ C6) as (bs & Ss & Ls).
    assert (Q : exists ts', ld Mint32 TS m' = Some (Vint ts') /\ tsr x ts ts').
    { unfold tsr. rewrite (ld_s _ _ _ _ Ss). destruct (e_ts x); [ destruct (E3 bs ts Ss Ls) as (f & L & B); eauto | rewrite (E3 bs Ss); eauto ]. }
    destruct Q as (ts' & Q1 & Q2). exists ts'. split; [ | exact Q2 ]. split; [ destruct (e_cut x); congruence | ].
    split; [ destruct (e_tim x); [ rewrite (ld_s _ _ _ _ St0); exact (E2 bt St0) | rewrite (gk_ld _ _ _ _ E2); exact C2 ] | ].
    rewrite (gk_ld _ _ _ _ E6), (gk_ld _ _ _ _ E4), (gk_ld _ _ _ _ E5). auto.
  Qed.
  Lemma CL_id : forall m m' cu tm sh ob rc ts, EF lp cb co e_id m m' -> CL m cu tm sh ob rc ts -> CL m' cu tm sh ob rc ts.
  Proof. intros m m' cu tm sh ob rc ts E C. destruct (CL_ef e_id m m' cu tm sh ob rc ts E eq_refl eq_refl C) as (ts' & C' & Q). cbn in Q. subst ts'. exact C'. Qed.
  Lemma CL_old : forall m m' cu tm sh ob rc ts, olds nl m m' -> CL m cu tm sh ob rc ts -> CL m' cu tm sh ob rc ts.
  Proof.
    intros m m' cu tm sh ob rc ts O (C1 & C). assert (L : forall ch g, ld ch g m' = ld ch g m) by (intros ch g; apply gk_ld; intros b S; exact (O b ch 0 (HG _ _ S))).
    unfold CL. rewrite !L, (O cb _ _ Hcbnl). exact (conj C1 C).
  Qed.

  Section RUN.
  Variable e : env.
  Hypothesis Ee : forall x, x <> camera._filler -> e ! x = None.
  Lemma ktp2 : forall m le x v, KTP m ptc le -> x <> camera._c -> x <> camera._t'4 -> KTP m ptc (PTree.set x v le).
  Proof.
    intros m le x v P N1 N2 t w G. rewrite PTree.gsspec in G. destruct (peq t x) as [-> | _]; [ | exact (P t w G) ]. unfold ptc.
    rewrite (proj2 (Pos.eqb_neq _ _) N1), (proj2 (Pos.eqb_neq _ _) N2). intros b o _. exact I.
  Qed.
  (* a store of the timer, the shot number or the recent cutscene *)
  Lemma cst : forall le m y ty r ch t le' m' out, X e le m (Sassign (Evar y ty) r) t le' m' out ->
    (y = TIMER \/ y = SHOT) /\ ty = tshort /\ ch = Mint16signed \/ y = RECC /\ ty = tuchar /\ ch = Mint8unsigned ->
    KEIL m plv e -> KTP m ptc le -> St m -> le' = le /\ out = Out_normal /\ GG m m' /\ KEIL m' plv e /\ KTP m' ptc le /\ exists v0 v, eval_expr ge e le m r v0 /\ sem_cast v0 (typeof r) ty m = Some v
      /\ ld ch y m' = Some (Val.load_result ch v) /\ rdc m' = rdc m /\ forall ch' g, Pos.eqb g y = false -> ld ch' g m' = ld ch' g m.
  Proof.
    intros le m y ty r ch t le' m' out H Y K P S.
    assert (Yn : e ! y = None) by (apply Ee; destruct Y as [([-> | ->] & _) | (-> & _)]; discriminate).
    assert (Ok : fp_storeF TSF ce ch_FP ch_pins plv ptc (Evar y ty) r = true) by (unfold fp_storeF; apply orb_true_iff; right; destruct Y as [([-> | ->] & -> & _) | (-> & -> & _)]; vm_compute; reflexivity).
    assert (Ng : is_gc (Evar y ty) = false) by (destruct Y as [([-> | ->] & _) | (-> & _)]; reflexivity).
    assert (Am : access_mode ty = By_value ch) by (destruct Y as [(_ & -> & ->) | (_ & -> & ->)]; reflexivity).
    pose proof (ts_store lp cb co HSZ Hgcb nl HG ce plv ptc e _ r le m t le' m' out cce Ok Ng K P S H) as (F & Fk & S'). clear Y Ok Ng.
    pose proof (conj F (conj Fk S') : GG m m') as Gg.
    inv H. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L; [ congruence | ] end.
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; cbn [typeof] in *; try congruence end.
    match goal with E : access_mode ty = By_value _ |- _ => rewrite Am in E; injection E as <- end. cbn [Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
    match goal with E : Mem.store _ _ _ _ _ = Some _ |- _ => rename E into St0 end. match goal with E : Genv.find_symbol _ y = Some _ |- _ => rename E into Sy end.
    split; [ reflexivity | split; [ reflexivity | split; [ exact Gg | ] ] ]. pose proof (GG_n _ _ Gg) as Nb.
    split; [ exact (KEIL_mono nl _ _ _ _ Nb K) | split; [ exact (KTP_mono ge ch_FP cb co cf_SZ nl _ _ _ _ Nb P) | ] ].
    do 2 eexists. split; [ eassumption | split; [ eassumption | split; [ rewrite (ld_s _ _ _ _ Sy); exact (Mem.load_store_same _ _ _ _ _ _ St0) | split ] ] ].
    - apply (Mem.load_store_other _ _ _ _ _ _ St0). left. intros E. exact (Hgcb _ _ Sy (eq_sym E)).
    - intros ch' g N. apply gk_ld. exact (st_keep lp _ _ _ _ _ _ _ Sy St0 ch' g N).
  Qed.
  Lemma rd : forall le m g ch v w, eval_expr ge e le m (Evar g tshort) v -> g <> camera._filler -> ch = Mint16signed -> ld ch g m = Some w -> v = w.
  Proof. intros le m g ch v w H N -> L. destruct (gv_i _ _ _ _ _ _ _ _ H (Ee g N) eq_refl) as (b & S & L'). rewrite (ld_s _ _ _ _ S) in L. congruence. Qed.
  Ltac tvv K := first [ apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in K
    | match type of K with eval_expr _ _ ?l _ (Etempvar ?x _) _ => match goal with L : l ! x = Some _ |- _ => apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q L) in K end end ]; subst.

  Lemma sx : forall a, sgn16 a -> Int.sign_ext 16 (Int.repr a) = Int.repr a.
  Proof. intros a A. pose proof (short_id a A) as E. unfold short in E. apply (f_equal Int.repr) in E. rewrite Int.repr_signed in E. exact E. Qed.
  Lemma z16 : sgn16 0. Proof. apply sgn_c. reflexivity. Qed.
  (* the store of a constant 0 *)
  Lemma cst0 : forall le m y t le' m' out, X e le m (Sassign (Evar y tshort) (IC 0)) t le' m' out -> y = TIMER \/ y = SHOT -> KEIL m plv e -> KTP m ptc le -> St m ->
    le' = le /\ GG m m' /\ KEIL m' plv e /\ KTP m' ptc le /\ ld Mint16signed y m' = Some (Vint (Int.repr 0)) /\ rdc m' = rdc m /\ forall ch' g, Pos.eqb g y = false -> ld ch' g m' = ld ch' g m.
  Proof.
    intros le m y t le' m' out H Y K P S. destruct (cst _ _ _ _ _ _ _ _ _ _ H (or_introl (conj Y (conj eq_refl eq_refl))) K P S) as (-> & _ & Gg & K' & P' & v0 & v & Ev & Ec & L & R & O).
    apply ci_i in Ev. subst v0. cbn in Ec. injection Ec as <-. cbn in L. auto 8.
  Qed.
  (* the store of a cell plus one *)
  Lemma cst1 : forall le m y tx a t le' m' out, X e le m (Ssequence (Sset tx (Evar y tshort)) (Sassign (Evar y tshort) (Ebinop Oadd (TV tx tshort) (IC 1) tint))) t le' m' out ->
    y = TIMER \/ y = SHOT -> tx <> camera._c -> tx <> camera._t'4 -> KEIL m plv e -> KTP m ptc le -> St m -> ld Mint16signed y m = Some (Vint (Int.repr a)) ->
    exists v, le' = PTree.set tx v le /\ GG m m' /\ KEIL m' plv e /\ KTP m' ptc le' /\ ld Mint16signed y m' = Some (Vint (Int.repr (short (a + 1)))) /\ rdc m' = rdc m /\ forall ch' g, Pos.eqb g y = false -> ld ch' g m' = ld ch' g m.
  Proof.
    intros le m y tx a t le' m' out H Y N1 N2 K P S La. apply sqn in H as (? & ? & ? & ? & H1 & H); [ | reflexivity ]. apply st_i in H1 as (w & Ew & -> & -> & _).
    apply (rd _ _ _ Mint16signed _ _) with (4 := La) in Ew; [ | destruct Y as [-> | ->]; discriminate | reflexivity ]. subst w.
    destruct (cst _ _ _ _ _ _ _ _ _ _ H (or_introl (conj Y (conj eq_refl eq_refl))) K (ktp2 _ _ _ _ P N1 N2) S) as (-> & _ & Gg & K' & P' & v0 & v & Ev & Ec & L & R & O).
    apply bin_i in Ev as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2. tvv E1. change (Some (Vint (Int.add (Int.repr a) (Int.repr 1))) = Some v0) in Op. injection Op as <-. cbn in Ec. injection Ec as <-. cbn [Val.load_result] in L.
    rewrite Int.sign_ext_idem in L by lia. rewrite add_z in L. eexists. split; [ reflexivity | auto 8 ].
  Qed.

  Theorem tail_run : forall le m t le' m' out d k T s cu ob rc ts, X e le m play_tail t le' m' out -> KEIL m plv e -> KTP m ptc le -> St m -> le ! camera._c = Some cp ->
    le ! DUR = Some (Vint (Int.repr d)) -> le ! camera._oldCutscene = Some (Vint (Int.repr k)) -> 0 <= k < 256 -> sgn16 d -> sgn16 T -> sgn16 s ->
    CL m cu (Int.repr T) (Int.repr s) ob rc ts ->
    out = Out_normal /\ GG m m' /\ CL m' cu (Int.repr (fst (tl d T s))) (Int.repr (snd (tl d T s))) ob (if Int.eq cu Int.zero && negb (k =? 0) then Int.repr k else rc) ts.
  Proof.
    intros le m t le' m' out d k T s cu ob rc ts H K P S Lc Ld Lo Hk Hd HT Hs C. pose proof (strt_ok _ _ _ _ _ _ _ _ _ H (proj1 (proj2 (proj2 (proj2 (proj2 play_good)))))) as ->. split; [ reflexivity | ].
    rewrite tail_eq in H. apply sqn in H as (? & le3 & m3 & ? & HA & H); [ | reflexivity ]. apply sqn in HA as (? & le1 & m1 & ? & H1 & HB); [ | reflexivity ].
    (* the test *)
    assert (Q1 : m1 = m /\ KTP m ptc le1 /\ le1 ! camera._c = Some cp /\ le1 ! DUR = Some (Vint (Int.repr d)) /\ le1 ! camera._oldCutscene = Some (Vint (Int.repr k))
      /\ le1 ! camera._t'1 = Some (Val.of_bool (negb (d =? 0) && (0 <=? T)))).
    { unfold pl_t1 in H1. apply if_i in H1 as (vb & bz & Eb & Bb & H1). apply bin_i in Eb as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2. tvv E1. opi Op.
      cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. rewrite (eq_z d 0 Hd z16) in H1. destruct (d =? 0); cbn [negb andb] in H1 |- *.
      - apply st_i in H1 as (w & Ew & -> & -> & _). apply ci_i in Ew. subst w. split; [ reflexivity | ]. split; [ apply ktp2; [ exact P | discriminate | discriminate ] | ].
        pg.
      - apply sqn in H1 as (? & ? & ? & ? & H2 & H1); [ | reflexivity ]. apply st_i in H2 as (w & Ew & -> & -> & _). apply (rd _ _ _ Mint16signed _ _) with (4 := proj1 (proj2 C)) in Ew; [ | discriminate | reflexivity ]. subst w.
        apply st_i in H1 as (w & Ew & -> & -> & _). split; [ reflexivity | ]. split; [ repeat (apply ktp2; [ | discriminate | discriminate ]); exact P | ].
        pg.
        apply ca_i in Ew as (w1 & Ew & Ec). inv Ew; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        match goal with E : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply bin_i in E as (uu1 & uu2 & E1 & E2 & Op) end. apply ci_i in E2. subst uu2. tvv E1. opi Op.
        match goal with U : sem_unary_operation _ _ _ _ = Some _ |- _ => apply op_not in U; subst end.
        rewrite (and_z T HT) in Ec. apply ca_b in Ec. subst w. reflexivity. }
    destruct Q1 as (-> & P1 & Lc1 & Ld1 & Lo1 & L1). clear H1 P Lc Ld Lo.
    apply if_i in HB as (vb & bz & Eb & Bb & HB). tvv Eb. cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-.
    (* the timer and the shot *)
    assert (Q2 : GG m m3 /\ KEIL m3 plv e /\ KTP m3 ptc le3 /\ le3 ! camera._c = Some cp /\ le3 ! camera._oldCutscene = Some (Vint (Int.repr k))
      /\ CL m3 cu (Int.repr (fst (tl d T s))) (Int.repr (snd (tl d T s))) ob rc ts).
    { assert (Lk : le3 ! camera._c = Some cp /\ le3 ! camera._oldCutscene = Some (Vint (Int.repr k))).
      { rewrite <- Lc1, <- Lo1. destruct (negb (d =? 0) && (0 <=? T)); split; apply (asgd_ok _ _ _ _ _ _ _ _ _ _ HB); vm_compute; reflexivity. }
      destruct Lk as (Lc3 & Lo3). destruct C as (C1 & C2 & C3 & C4 & C5 & C6). unfold tl. destruct (negb (d =? 0) && (0 <=? T)) eqn:Z1.
      - unfold pl_tm in HB. apply sqn in HB as (? & le4 & m4 & ? & H1 & HB); [ | reflexivity ]. cbv zeta. set (T1 := if T <? 16383 then T + 1 else T) in *.
        assert (S1 : sgn16 T1) by (unfold T1, sgn16 in *; destruct (Z.ltb_spec T 16383); lia).
        assert (Q : GG m m4 /\ KEIL m4 plv e /\ KTP m4 ptc le4 /\ le4 ! DUR = Some (Vint (Int.repr d)) /\ CL m4 cu (Int.repr T1) (Int.repr s) ob rc ts).
        { assert (Ld4 : le4 ! DUR = Some (Vint (Int.repr d))) by (rewrite <- Ld1; apply (asgd_ok _ _ _ _ _ _ _ _ _ _ H1); vm_compute; reflexivity).
          apply sqn in H1 as (? & ? & ? & ? & H2 & H1); [ | reflexivity ]. apply st_i in H2 as (w & Ew & -> & -> & _). apply (rd _ _ _ Mint16signed _ _) with (4 := C2) in Ew; [ | discriminate | reflexivity ]. subst w.
          apply if_i in H1 as (vb & bz & Eb & Bb & H1). apply bin_i in Eb as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2. tvv E1. opi Op.
          cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. rewrite (lt_z T 16383 HT (sgn_c 16383 eq_refl)) in H1. unfold T1 in *.
          pose proof (ktp2 _ _ camera._t'7 (Vint (Int.repr T)) P1 ltac:(discriminate) ltac:(discriminate)) as P2. destruct (T <? 16383).
          - destruct (cst1 _ _ _ _ T _ _ _ _ H1 (or_introl eq_refl) ltac:(discriminate) ltac:(discriminate) K P2 S C2) as (v & -> & Gg & K' & P' & L & R & O).
            rewrite (short_id _ S1) in L. split; [ exact Gg | split; [ exact K' | split; [ exact P' | split; [ exact Ld4 | ] ] ] ]. unfold CL. rewrite R, L, !O by reflexivity. auto 8.
          - apply sk_i in H1 as (-> & -> & _). split; [ exact (GG_rf _ S) | unfold CL; auto 12 ]. }
        destruct Q as (G1 & K4 & P4 & Ld4 & (D1 & D2 & D3 & D4 & D5 & D6)). clear H1.
        apply sqn in HB as (? & ? & ? & ? & H2 & HB); [ | reflexivity ]. apply st_i in H2 as (w & Ew & -> & -> & _). apply (rd _ _ _ Mint16signed _ _) with (4 := D2) in Ew; [ | discriminate | reflexivity ]. subst w.
        pose proof (ktp2 _ _ camera._t'5 (Vint (Int.repr T1)) P4 ltac:(discriminate) ltac:(discriminate)) as P5.
        apply if_i in HB as (vb & bz & Eb & Bb & HB). apply bin_i in Eb as (uu1 & uu2 & E1 & E2 & Op). tvv E1. assert (uu2 = Vint (Int.repr d)) by (refine (tv_inv _ _ _ _ _ _ _ _ E2 _); rewrite PTree.gso by discriminate; exact Ld4). subst uu2.
        opi Op. cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. rewrite (eq_z T1 d S1 Hd) in HB. destruct (T1 =? d); cbn [fst snd].
        + apply sqn in HB as (? & le5 & m5 & ? & H2 & HB); [ | reflexivity ]. pose proof G1 as (_ & _ & S4).
          destruct (cst1 _ _ _ _ s _ _ _ _ H2 (or_intror eq_refl) ltac:(discriminate) ltac:(discriminate) K4 P5 S4 D3) as (v & -> & G2 & K5 & P6 & L & R & O). pose proof G2 as (_ & _ & S5).
          destruct (cst0 _ _ _ _ _ _ _ HB (or_introl eq_refl) K5 P6 S5) as (-> & G3 & K6 & P7 & L' & R' & O').
          split; [ exact (GG_tr _ _ _ G1 (GG_tr _ _ _ G2 G3)) | split; [ exact K6 | split; [ exact P7 | split; [ exact Lc3 | split; [ exact Lo3 | ] ] ] ] ].
          unfold CL. rewrite R', R, L', !O' by reflexivity. rewrite L, !O by reflexivity. auto 8.
        + apply sk_i in HB as (-> & -> & _). split; [ exact G1 | unfold CL; auto 12 ].
      - unfold pl_z in HB. apply sqn in HB as (? & le4 & m4 & ? & H1 & HB); [ | reflexivity ].
        destruct (good_snd lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl ce plv ptc fA cce pl_ev (proj1 (proj2 play_good)) _ _ _ _ _ _ _ H1 K P1 S) as (F1 & S4 & P4 & _ & Fk & Ei).
        pose proof (conj F1 (conj Fk S4) : GG m m4) as G1. pose proof (KEIL_mono nl _ _ _ _ (GG_n _ _ G1) K) as K4.
        destruct (CL_id _ _ _ _ _ _ _ _ Ei (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 C6)))))) as (D1 & D2 & D3 & D4 & D5 & D6).
        apply sqn in HB as (? & le5 & m5 & ? & H2 & HB); [ | reflexivity ].
        destruct (cst0 _ _ _ _ _ _ _ H2 (or_intror eq_refl) K4 P4 S4) as (-> & G2 & K5 & P5 & L & R & O). pose proof G2 as (_ & _ & S5).
        destruct (cst0 _ _ _ _ _ _ _ HB (or_introl eq_refl) K5 P5 S5) as (-> & G3 & K6 & P6 & L' & R' & O').
        split; [ exact (GG_tr _ _ _ G1 (GG_tr _ _ _ G2 G3)) | split; [ exact K6 | split; [ exact P6 | split; [ exact Lc3 | split; [ exact Lo3 | ] ] ] ] ].
        unfold CL. cbn [fst snd]. rewrite R', R, L', !O' by reflexivity. rewrite L, !O by reflexivity. auto 8. }
    destruct Q2 as (G1 & K3 & P3 & Lc3 & Lo3 & C3). clear HB C L1 Lc1 Ld1 Lo1 P1. pose proof G1 as (_ & _ & S3).
    (* the recent cutscene *)
    apply sqn in H as (? & le4 & m4 & ? & H1 & H); [ | reflexivity ].
    destruct (good_snd lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl ce plv ptc fA cce pl_yaw (proj1 (proj2 (proj2 play_good))) _ _ _ _ _ _ _ H1 K3 P3 S3) as (F1 & S4 & P4 & _ & Fk & Ei).
    assert (le4 = le3) by (inv H1; reflexivity). subst le4. clear H1. pose proof (conj F1 (conj Fk S4) : GG m3 m4) as G2. pose proof (KEIL_mono nl _ _ _ _ (GG_n _ _ G2) K3) as K4.
    pose proof (CL_id _ _ _ _ _ _ _ _ Ei C3) as C4. pose proof (GG_tr _ _ _ G1 G2) as G3. clear G1 G2 F1 Fk Ei C3 K3 P3 S3.
    apply sqn in H as (? & le5 & m5 & ? & H1 & H); [ | reflexivity ].
    assert (Q3 : m5 = m4 /\ KTP m4 ptc le5 /\ le5 ! camera._oldCutscene = Some (Vint (Int.repr k)) /\ le5 ! camera._t'2 = Some (Val.of_bool (Int.eq cu Int.zero && negb (k =? 0)))).
    { unfold pl_t2 in H1. apply sqn in H1 as (? & ? & ? & ? & H2 & H1); [ | reflexivity ]. apply st_i in H2 as (w & Ew & -> & -> & _).
      assert (Rc : rdc m4 = Some w) by (eapply cut_read; try exact Ew; eassumption). rewrite (proj1 C4) in Rc. injection Rc as <-. clear Ew.
      apply if_i in H1 as (vb & bz & Eb & Bb & H1). apply bin_i in Eb as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2. tvv E1. opi Op.
      cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. change (Int.repr 0) with Int.zero in H1. destruct (Int.eq cu Int.zero); cbn [andb].
      - apply st_i in H1 as (w & Ew & -> & -> & _). split; [ reflexivity | split; [ repeat (apply ktp2; [ | discriminate | discriminate ]); exact P4 | ] ].
        pg.
        apply ca_i in Ew as (w1 & Ew & Ec). apply bin_i in Ew as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2. assert (uu1 = Vint (Int.repr k)) by (refine (tv_inv _ _ _ _ _ _ _ _ E1 _); rewrite PTree.gso by discriminate; exact Lo3). subst uu1.
        opi Op. change Int.zero with (Int.repr 0) in Ec. rewrite (eq_z k 0 ltac:(unfold sgn16; lia) z16) in Ec. apply ca_b in Ec. subst w. reflexivity.
      - apply st_i in H1 as (w & Ew & -> & -> & _). apply ci_i in Ew. subst w. split; [ reflexivity | split; [ repeat (apply ktp2; [ | discriminate | discriminate ]); exact P4 | ] ].
        pg. }
    destruct Q3 as (-> & P5 & Lo5 & L2). clear H1.
    apply if_i in H as (vb & bz & Eb & Bb & H). tvv Eb. cbn [typeof] in Bb; rewrite bvb in Bb. injection Bb as <-. destruct (Int.eq cu Int.zero && negb (k =? 0)).
    - destruct (cst _ _ _ _ _ _ _ _ _ _ H (or_intror (conj eq_refl (conj eq_refl eq_refl))) K4 P5 S4) as (_ & _ & G4 & _ & _ & v0 & v & Ev & Ec & L & R & O).
      tvv Ev. cbn in Ec. injection Ec as <-. cbn in L. rewrite Int.zero_ext_idem in L by lia. split; [ exact (GG_tr _ _ _ G3 G4) | ]. destruct C4 as (D1 & D2 & D3 & D4 & D5 & D6).
      assert (Zk : Int.zero_ext 8 (Int.repr k) = Int.repr k).
      { apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_zero_ext by lia. destruct (zlt i 8); [ reflexivity | ].
        rewrite Int.testbit_repr by exact Hi. rewrite Z.testbit_odd, Z.shiftr_div_pow2 by lia. rewrite Z.div_small; [ reflexivity | ]. split; [ lia | ]. assert (2 ^ 8 <= 2 ^ i) by (apply Z.pow_le_mono_r; lia). change (2 ^ 8) with 256 in *. lia. }
      rewrite Zk in L. unfold CL. rewrite R, L, !O by reflexivity. auto 8.
    - apply sk_i in H as (_ & -> & _). split; [ exact G3 | exact C4 ].
  Qed.
  End RUN.
  (* one shot and the tail, on the cells *)
  Definition PLAY (k T s : Z) (ob rc ts : int) (m' : mem) : Prop := exists r x ts', In r play_rows /\ In x (pr_l r) /\ pr_k r = k /\ pr_s r = s /\ tsr x ts ts' /\
    CL m' (if e_cut x then Int.zero else Int.repr k) (Int.repr (fst (tl (pr_d r) (match e_tim x with Some t => t | None => T end) s)))
      (Int.repr (snd (tl (pr_d r) (match e_tim x with Some t => t | None => T end) s))) ob (if e_cut x then Int.repr k else rc) ts'.
  Lemma body_run : forall e le m t le' m' out k T s ob rc ts, X e le m (fn_body camera.f_play_cutscene) t le' m' out -> (forall x, x <> camera._filler -> e ! x = None) ->
    KEIL m plv e -> KTP m ptc le -> St m -> KF lp m -> TABS m -> le ! camera._c = Some cp -> (forall v, le ! DUR = Some v -> v = Vundef) ->
    0 < k < 256 -> ~ In k NO_CUT -> sgn16 T -> sgn16 s -> CL m (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts -> out = Out_normal /\ GG m m' /\ PLAY k T s ob rc ts m'.
  Proof.
    intros e le m t le' m' out k T s ob rc ts H Ee K P S Kf Tb Lc Lu Hk Nk HT Hs C.
    destruct play_good as (Gf & _ & _ & Sf & _ & Nf). destruct play_eq as (c & d & Ef & Eb). rewrite Eb in H. clear Eb.
    rewrite Ef in Sf. cbn [strt] in Sf. apply andb_prop in Sf as (Sc & Sd).
    assert (Zk : Int.zero_ext 8 (Int.repr k) = Int.repr k) by exact (byte_ext _ _ _ _ (proj1 C)).
    (* two reads *)
    apply sqn in H as (? & le1 & m1 & ? & H1 & H); [ | reflexivity ].
    assert (Q : m1 = m /\ KTP m ptc le1 /\ le1 ! camera._c = Some cp /\ (forall v, le1 ! DUR = Some v -> v = Vundef)).
    { apply sqn in H1 as (? & ? & ? & ? & H2 & H1); [ | reflexivity ]. apply st_i in H2 as (w1 & _ & -> & -> & _). apply st_i in H1 as (w2 & _ & -> & -> & _).
      split; [ reflexivity | split; [ repeat (apply ktp2; [ | discriminate | discriminate ]); exact P | split; [ pg | ] ] ]. intros v G. do 2 (rewrite PTree.gso in G by discriminate). exact (Lu v G). }
    destruct Q as (-> & P1 & Lc1 & Lu1). clear H1 P Lc Lu.
    apply sqn in H as (? & le2 & m1 & ? & H1 & H); [ | reflexivity ].
    assert (Q : m1 = m /\ KTP m ptc le2 /\ le2 ! camera._c = Some cp /\ (forall v, le2 ! DUR = Some v -> v = Vundef) /\ le2 ! camera._oldCutscene = Some (Vint (Int.repr k))).
    { apply sqn in H1 as (? & ? & ? & ? & H2 & H1); [ | reflexivity ]. apply st_i in H2 as (w & Ew & -> & -> & _).
      assert (Rc : rdc m = Some w) by (eapply cut_read; try exact Ew; eassumption). rewrite (proj1 C) in Rc. injection Rc as <-. clear Ew.
      apply st_i in H1 as (w & Ew & -> & -> & _). apply ca_i in Ew as (w1 & Ew & Ec). apply (fun Q => tv_inv _ _ _ _ _ _ _ _ Q (PTree.gss _ _ _)) in Ew. subst w1.
      change (Some (Vint (Int.zero_ext 8 (Int.repr k))) = Some w) in Ec. rewrite Zk in Ec. injection Ec as <-.
      split; [ reflexivity | split; [ repeat (apply ktp2; [ | discriminate | discriminate ]); exact P1 | split; [ pg | split; [ | pg ] ] ] ]. intros v G. do 2 (rewrite PTree.gso in G by discriminate). exact (Lu1 v G). }
    destruct Q as (-> & P2 & Lc2 & Lu2 & Lo2). clear H1 P1 Lc1 Lu1 le1.
    (* the two flag words *)
    apply sqn in H as (tc & le3 & m1 & ? & H1 & H); [ | exact Sc ]. apply sqn in H as (td & le4 & m2 & ? & H2 & H); [ | exact Sd ].
    pose proof (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2) as Hf. rewrite <- Ef in Hf. clear H1 H2.
    destruct (good_snd lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl ce plv ptc fA cce _ Gf _ _ _ _ _ _ _ Hf K P2 S) as (F1 & S2 & P4 & _ & Fk & Ei).
    pose proof (conj F1 (conj Fk S2) : GG m m2) as G1. pose proof (KEIL_mono nl _ _ _ _ (GG_n _ _ G1) K) as K2. pose proof (CL_id _ _ _ _ _ _ _ _ Ei C) as C2.
    assert (Ks : forall x, In x (DUR :: KEEPT) -> le4 ! x = le2 ! x) by (intros y I; exact (asgd_ok _ _ _ _ _ _ _ _ _ _ Hf (proj1 (forallb_forall _ _) Nf y I))).
    pose proof (Ks DUR ltac:(left; reflexivity)) as K_d. pose proof (Ks camera._c ltac:(right; left; reflexivity)) as K_c. pose proof (Ks camera._oldCutscene ltac:(right; right; left; reflexivity)) as K_o. clear Ks Hf.
    rewrite Lc2 in K_c. rewrite Lo2 in K_o. rewrite <- K_d in Lu2. clear K_d P2 Lc2 Lo2.
    assert (Kf2 : KF lp m2) by (eapply KF_fr; [ .. | exact Kf ]; eassumption).
    assert (Tb2 : TABS m2) by (eapply TABS_fr; [ .. | exact Tb ]; eassumption).
    (* the switch *)
    apply sq_i in H as [(? & le5 & m5 & ? & H1 & H) | (H1 & N)].
    2: { exfalso. apply sq_i in H1 as [(? & le5 & m5 & ? & H1 & H2) | (H1 & N1)]; [ | inv H1; congruence ]. apply st_i in H1 as (w & Ew & -> & -> & _).
      assert (Rc : rdc m2 = Some w) by (eapply cut_read; try exact Ew; eassumption). rewrite (proj1 C2) in Rc. injection Rc as <-.
      apply N. eapply (sw_run lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl); [ exact H2 | apply PTree.gss | lia | exact Nk | exact Ee | rewrite PTree.gso by discriminate; exact K_c | exact S2 | exact Kf2 | exact Tb2 | exact (proj1 (proj2 (proj2 C2))) | exact Hs ]. }
    apply sq_i in H1 as [(? & le6 & m6 & ? & H1 & H2) | (H1 & N1)]; [ | congruence ]. apply st_i in H1 as (w & Ew & -> & -> & _).
    assert (Rc : rdc m2 = Some w) by (eapply cut_read; try exact Ew; eassumption). rewrite (proj1 C2) in Rc. injection Rc as <-. clear Ew.
    assert (Q : Out_normal = Out_normal /\ (forall x, In x KEEPT -> le5 ! x = (PTree.set camera._t'10 (Vint (Int.repr k)) le4) ! x) /\
      (SHOTR lp cb co nl k s le5 m2 m5 \/ (le5 = PTree.set camera._t'10 (Vint (Int.repr k)) le4 /\ m5 = m2))).
    { eapply (sw_run lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl); [ exact H2 | apply PTree.gss | lia | exact Nk | exact Ee | rewrite PTree.gso by discriminate; exact K_c | exact S2 | exact Kf2 | exact Tb2 | exact (proj1 (proj2 (proj2 C2))) | exact Hs ]. }
    destruct Q as (_ & Ks & [Sh | (-> & ->)]).
    - destruct Sh as (r & xx & Ir & Ix & Ek & Es & Hd & Ld & F5 & S5 & Fk5 & E5). destruct (x_facts r xx Ir Ix) as (Xo & Xr & Xt).
      pose proof (conj F5 (conj Fk5 S5) : GG m2 m5) as G2. destruct (CL_ef xx _ _ _ _ _ _ _ _ E5 Xo Xr C2) as (ts' & C5 & Ht).
      pose proof (Ks camera._c ltac:(left; reflexivity)) as L_c. pose proof (Ks camera._oldCutscene ltac:(right; left; reflexivity)) as L_o. pose proof (Ks camera._t'4 ltac:(right; right; left; reflexivity)) as L_4.
      rewrite PTree.gso in L_c by discriminate. rewrite PTree.gso in L_o by discriminate. rewrite PTree.gso in L_4 by discriminate.
      assert (P5 : KTP m5 ptc le5).
      { pose proof (KTP_mono ge ch_FP cb co cf_SZ nl _ _ _ _ (GG_n _ _ G2) P4) as P'. intros y v G. pose proof (P' y v) as Q. unfold ptc in *.
        destruct (Pos.eqb_spec y camera._c) as [-> | _]; [ rewrite L_c in G; exact (Q G) | ]. destruct (Pos.eqb_spec y camera._t'4) as [-> | _]; [ rewrite L_4 in G; exact (Q G) | ]. intros b o _. exact I. }
      set (T' := match e_tim xx with Some t0 => t0 | None => T end) in *. assert (HT' : sgn16 T') by (unfold T'; destruct (e_tim xx) eqn:Et; [ exact (Xt _ eq_refl) | exact HT ]).
      assert (C5' : CL m5 (if e_cut xx then Int.zero else Int.repr k) (Int.repr T') (Int.repr s) ob rc ts') by (unfold T'; destruct (e_tim xx); exact C5).
      rewrite K_c in L_c. rewrite K_o in L_o.
      destruct (tail_run e Ee _ _ _ _ _ _ _ k T' s _ _ _ _ H (KEIL_mono nl _ _ _ _ (GG_n _ _ G2) K2) P5 S5 L_c Ld L_o ltac:(lia) Hd HT' Hs C5') as (Eo & G3 & C6).
      split; [ exact Eo | split; [ exact (GG_tr _ _ _ G1 (GG_tr _ _ _ G2 G3)) | ] ]. exists r, xx, ts'. do 5 (split; [ assumption | ]). fold T'.
      rewrite (proj2 (Z.eqb_neq k 0)) in C6 by lia. cbn [negb] in C6. rewrite andb_true_r in C6. destruct (e_cut xx); [ exact C6 | ].
      change Int.zero with (Int.repr 0) in C6. assert (Ne : Int.eq (Int.repr k) (Int.repr 0) = false) by (rewrite (eq_z k 0 ltac:(unfold sgn16; lia) z16); apply Z.eqb_neq; lia). rewrite Ne in C6. exact C6.
    - (* no case: the duration is uninitialized, and the tail tests it *)
      exfalso. rewrite tail_eq in H. apply sqn in H as (? & ? & ? & ? & H & _); [ | reflexivity ]. apply sqn in H as (? & ? & ? & ? & H & _); [ | reflexivity ].
      unfold pl_t1 in H. apply if_i in H as (vb & bz & Eb & _). apply bin_i in Eb as (uu1 & uu2 & E1 & E2 & Op). apply ci_i in E2. subst uu2.
      inv E1; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with G : (PTree.set _ _ _) ! DUR = Some _ |- _ => rewrite PTree.gso in G by discriminate; apply Lu2 in G; subst end. discriminate Op.
  Qed.

  Theorem play_run : forall b fd m t m' vres k T s ob rc ts, Genv.find_symbol ge camera._play_cutscene = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [cp] t m' vres -> St m -> KF lp m -> TABS m ->
    0 < k < 256 -> ~ In k NO_CUT -> sgn16 T -> sgn16 s -> CL m (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts -> GG m m' /\ PLAY k T s ob rc ts m'.
  Proof.
    intros b fd m t m' vres k T s ob rc ts Sy Ff H S Kf Tb Hk Nk HT Hs C.
    assert (fd = Internal camera.f_play_cutscene) by (eapply (find_int lp H12 _ 34%nat); try exact Sy; try exact Ff; try reflexivity; vm_compute; reflexivity). subst fd.
    assert (Q : FR XP2 m m' /\ St m' /\ vokm m' fA vres /\ FK m m' /\ PLAY k T s ob rc ts m').
    { eapply (body_rel lp cb co Hgcb nl HG camera.f_play_cutscene [fC cf_SZ] fA plv ptc (fun m1 => KF lp m1 /\ TABS m1 /\ CL m1 (Int.repr k) (Int.repr T) (Int.repr s) ob rc ts)
        (fun _ m2 => PLAY k T s ob rc ts m2) eq_refl eq_refl); [ exact H | | exact S | | | ].
      - constructor; [ exact (cp_ok lp cb co HSZ nl m) | constructor ].
      - intros m1 O. split; [ | split; [ eapply TABS_old; [ .. | exact Tb ]; eassumption | exact (CL_old _ _ _ _ _ _ _ _ O C) ] ].
        intros x ch z v b0 I Sx. rewrite (O b0 ch z (HG _ _ Sx)). exact (Kf x ch z v b0 I Sx).
      - intros m1 m2 _ O (r & x & ts' & A1 & A2 & A3 & A4 & A5 & A6). exists r, x, ts'. do 5 (split; [ assumption | ]). exact (CL_old _ _ _ _ _ _ _ _ O A6).
      - intros e le m0 t0 le' m2 out Xb Bp (Kf0 & Tb0 & C0) K0 P0 S0.
        assert (Ee : forall x, x <> camera._filler -> e ! x = None).
        { intros x N. destruct (e ! x) as [[b0 ty]|] eqn:E; [ | reflexivity ]. destruct (proj1 K0 _ _ _ E) as (Q & _). cbn [mem_idf existsb] in Q. rewrite orb_false_r in Q. apply Pos.eqb_eq in Q. contradiction. }
        change (fn_params camera.f_play_cutscene) with [(camera._c, CAMP)] in Bp. apply bind_c in Bp as (Bc & Bu).
        destruct (body_run _ _ _ _ _ _ _ k T s ob rc ts Xb Ee K0 P0 S0 Kf0 Tb0 Bc (fun v => Bu DUR v ltac:(discriminate)) Hk Nk HT Hs C0) as (-> & (F1 & Fk1 & S1) & Pl).
        exact (conj F1 (conj S1 (conj I (conj Fk1 Pl)))). }
    destruct Q as (A & B & _ & D & Pl). exact (conj (conj A (conj D B)) Pl).
  Qed.
End CUT.
