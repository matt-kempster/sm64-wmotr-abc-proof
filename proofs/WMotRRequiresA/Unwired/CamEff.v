(* ======================================================================= *)
(* CamEff.v -- CamEffTab's effects are sound: a run of a tabled body, from   *)
(* a memory whose pins hold, does to the cells the camera shares with       *)
(* clause H (Camera.cutscene, gCutsceneTimer, gTimeStopState) exactly what  *)
(* ONE of the listed effects says (EF), and writes no other of ch_cells      *)
(* (their globals stay out of the frame FR .. XP2) nor turns on the flags'   *)
(* bit 11 (FK).  Structural induction over es; statements the walk accepts   *)
(* come from CamHole.                                                       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import String List ZArith Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Clightdefs Errors.
From SM64.Generated Require camera object_helpers object_list_processor level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootSound CamFootTable ObjTable CamFootInst.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamHole CamEffTab.
From SM64.Proofs Require CameraModeBody MtxfBody FpuFloor MathGeomGated ObjHelpersBodies PrintBodies LocalVarsSurface SpawnBodies OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require LsContract AudioInv.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Scheme stm_ind2 := Induction for statement Sort Prop
  with lst_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stm_lst_ind from stm_ind2, lst_ind2.

(* ---- 1. the lists ---- *)
Lemma un_l : forall a b x, In x a -> In x (un a b).
Proof. intros. apply nodup_In, in_or_app. auto. Qed.
Lemma un_r : forall a b x, In x b -> In x (un a b).
Proof. intros. apply nodup_In, in_or_app. auto. Qed.
Lemma cp_in : forall a b x y, In x a -> In y b -> In (e_seq x y) (cp a b).
Proof. intros a b x y A B. apply nodup_In, in_flat_map. exists x. split; [ exact A | apply in_map; exact B ]. Qed.

Definition X5 : list ident := [TIMER; TS; OBJC; RECC; SHOT].
Definition TSF (x : ident) : bool := mem_idf x X5.
Definition XP2 : list ident := X5 ++ ch_XP.
Lemma x5_in : forall x, TSF x = true -> In x X5.
Proof. intros x H. apply existsb_exists in H as (y & I & E). apply Pos.eqb_eq in E. subst y. exact I. Qed.
Lemma tsf_chk : forall x, TSF x = true -> mem_idf x X5 = true /\ mem_idf x (map fst ch_pins) = false.
Proof. intros x H. split; [ exact H | ]. apply x5_in in H. repeat (destruct H as [<- | H]; [ vm_compute; reflexivity | ]). destruct H. Qed.
Lemma tsf_ls : forallb (fun x => negb (mem_idf x LsContract.ls_ids)) X5 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tsf_flg : mem_idf FLGID X5 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma suf_select : forall (P : labeled_statements -> Prop), (forall o s r, P (LScons o s r) -> P r) ->
  forall n sl, P sl -> P (select_switch n sl).
Proof.
  intros P Hp n sl H. unfold select_switch.
  assert (D : P (select_switch_default sl)).
  { induction sl as [| [k|] s l IH]; [ exact H | | exact H ]. exact (IH (Hp _ _ _ H)). }
  assert (C : forall l, select_switch_case n sl = Some l -> P l).
  { clear D. induction sl as [| [k|] s l IH]; intros l0 E; [ discriminate E | | ].
    - cbn [select_switch_case] in E. destruct (zeq k n); [ injection E as <-; exact H | exact (IH (Hp _ _ _ H) _ E) ].
    - cbn [select_switch_case] in E. exact (IH (Hp _ _ _ H) _ E). }
  destruct (select_switch_case n sl) as [l|]; [ exact (C l eq_refl) | exact D ].
Qed.

Lemma tv_inv : forall ge e le m x ty w v, eval_expr ge e le m (Etempvar x ty) w -> le ! x = Some v -> w = v.
Proof. intros ge e le m x ty w v E L. inv E; [ congruence | match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end ]. Qed.
Ltac am_no := match goal with A : access_mode _ = _ |- _ => discriminate A end.
Section EFF.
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
  Notation CEok := (CEok ge).
  Notation out_ok := (out_ok ge ch_FP cb co cf_SZ nl).
  Notation FK := (FK ge).

  Definition gkeep (ch : memory_chunk) (id : ident) (m m' : mem) : Prop :=
    forall b, Genv.find_symbol ge id = Some b -> Mem.load ch m' b 0 = Mem.load ch m b 0.
  Definition zk (z : bool) (id : ident) (m m' : mem) : Prop :=
    if z then forall b, Genv.find_symbol ge id = Some b -> Mem.load Mint8unsigned m' b 0 = Some (Vint Int.zero) else gkeep Mint8unsigned id m m'.
  (* the shot number is never written by a tabled body *)
  Definition EF2 (x : eff) (m m' : mem) : Prop := zk (e_obj x) OBJC m m' /\ zk (e_rec x) RECC m m' /\ gkeep Mint16signed SHOT m m'.
  (* one effect, between two memories *)
  Definition EF (x : eff) (m m' : mem) : Prop :=
    (if e_cut x then Mem.load Mint8unsigned m' cb (co + 48) = Some (Vint Int.zero)
     else Mem.load Mint8unsigned m' cb (co + 48) = Mem.load Mint8unsigned m cb (co + 48)) /\
    match e_tim x with
    | Some n => forall b, Genv.find_symbol ge TIMER = Some b -> Mem.load Mint16signed m' b 0 = Some (Vint (Int.repr n))
    | None => gkeep Mint16signed TIMER m m' end /\
    match e_ts x with
    | Some on => forall b f, Genv.find_symbol ge TS = Some b -> Mem.load Mint32 m b 0 = Some (Vint f) ->
        exists f', Mem.load Mint32 m' b 0 = Some (Vint f') /\ Int.testbit f' 1 = on /\ Int.testbit f' 6 = Int.testbit f 6
    | None => gkeep Mint32 TS m m' end /\ EF2 x m m'.
  Lemma zk_seq : forall x y id a b c, zk x id a b -> zk y id b c -> zk (x || y) id a c.
  Proof. intros x y id a b c A B. destruct y; [ rewrite orb_true_r; exact B | rewrite orb_false_r ]. unfold zk in *. destruct x; intros g S; rewrite (B g S); exact (A g S). Qed.
  (* a store of another global keeps a cell *)
  Lemma st_keep : forall g b ch z v m m', Genv.find_symbol ge g = Some b -> Mem.store ch m b z v = Some m' -> forall ch' id, Pos.eqb id g = false -> gkeep ch' id m m'.
  Proof.
    intros g b ch z v m m' S X ch' id N b' S'. apply (Mem.load_store_other _ _ _ _ _ _ X). left. intros ->.
    rewrite (Genv.genv_vars_inj ge _ _ S' S), Pos.eqb_refl in N. discriminate N.
  Qed.
  (* the other cells, off a store of one global *)
  Ltac ef2 Sy St0 := split; [ | split ]; (eapply st_keep; [ exact Sy | exact St0 | reflexivity ]).
  Lemma EF_seq : forall x y a b c, EF x a b -> EF y b c -> EF (e_seq x y) a c.
  Proof.
    intros [cx tx sx ox rx] [cy ty sy oy ry] a b c (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). unfold EF, e_seq, later. cbn [e_cut e_tim e_ts e_obj e_rec] in *.
    split; [ | split; [ | split; [ | split; [ exact (zk_seq _ _ _ _ _ _ A4 B4) | split; [ exact (zk_seq _ _ _ _ _ _ A5 B5) | intros g S; rewrite (B6 g S); exact (A6 g S) ] ] ] ] ].
    - destruct cy; [ rewrite orb_true_r; exact B1 | rewrite orb_false_r, B1; exact A1 ].
    - destruct ty as [n|]; [ exact B2 | ]. destruct tx as [n|]; intros g S; rewrite (B2 g S); exact (A2 g S).
    - destruct sy as [n|].
      + intros g f S L. destruct sx as [k|].
        * destruct (A3 g f S L) as (f1 & L1 & _ & E1). destruct (B3 g f1 S L1) as (f2 & L2 & D & E2). exists f2. rewrite E2, E1. auto.
        * rewrite <- (A3 g S) in L. exact (B3 g f S L).
      + destruct sx as [k|]; [ intros g f S L; rewrite (B3 g S); exact (A3 g f S L) | intros g S; rewrite (B3 g S); exact (A3 g S) ].
  Qed.
  Lemma EF2_seq : forall x y a b c, EF2 x a b -> EF2 y b c -> EF2 (e_seq x y) a c.
  Proof. intros x y a b c (A4 & A5 & A6) (B4 & B5 & B6). exact (conj (zk_seq _ _ _ _ _ _ A4 B4) (conj (zk_seq _ _ _ _ _ _ A5 B5) (fun g S => eq_trans (B6 g S) (A6 g S)))). Qed.
  Lemma EF_refl : forall m, EF e_id m m.
  Proof. intros m. repeat split; intros g _; reflexivity. Qed.
  Lemma EF_id : forall m m', FR ch_XP m m' -> HB cb co m m' -> St m -> EF e_id m m'.
  Proof.
    intros m m' F B (_ & Nl). split; [ exact (ch_cut_same cb co nl Hcbnl m m' B Nl) | ].
    repeat split; intros b S; refine (ch_cell_same lp cb co Hgcb nl HG m m' F Nl _ b _ S _ _); unfold ch_cells, TIMER, TS, OBJC, RECC, SHOT; cbn [In]; tauto.
  Qed.

  Lemma FR_tr : forall X a b c, FR X a b -> FR X b c -> FR X a c.
  Proof. intros X. exact (CamFootSound.FR_trans ge ch_FP ch_pins cb co cf_SZ nl X). Qed.
  Lemma FR_n : forall X a b, FR X a b -> Ple (Mem.nextblock a) (Mem.nextblock b).
  Proof. intros X. exact (CamFootSound.FR_nb ge ch_FP ch_pins cb co cf_SZ nl X). Qed.
  Lemma FK_tr : forall a b c, FK a b -> FK b c -> FK a c.
  Proof.
    intros a b c (A' & A2) (B' & B2). split; [ | exact (Mem.unchanged_on_trans _ _ _ _ A2 B2) ]. intros bf f S L.
    destruct (A' bf f S L) as (f1 & L1 & I1). destruct (B' bf f1 S L1) as (f2 & L2 & I2). exists f2. auto.
  Qed.
  Lemma FK_rf : forall a, FK a a.
  Proof. intros a. split; [ intros bf f S L; exists f; auto | apply Mem.unchanged_on_refl ]. Qed.
  Lemma XP2_ch : forall m m', FR ch_XP m m' -> FR XP2 m m'.
  Proof.
    intros m m'. apply (fr_mono lp cb co nl). intros x H. unfold mem_idf in *. apply existsb_exists in H as (y & I & E). apply existsb_exists. exists y. split; [ apply in_or_app; right; exact I | exact E ].
  Qed.
  Lemma XP2_ts : forall m m', FR X5 m m' -> FR XP2 m m' /\ FKF ge m m'.
  Proof.
    intros m m' F. split.
    - revert F. apply (fr_mono lp cb co nl). intros x H. unfold mem_idf in *. apply existsb_exists in H as (y & I & E). apply existsb_exists. exists y. split; [ apply in_or_app; left; exact I | exact E ].
    - exact (fk_fr ge ch_FP ch_pins cb co nl HG Hgcb ch_XP ch_spc_ok (proj1 ch_flg_chk) X5 m m' tsf_flg F).
  Qed.
  Lemma tsf_InvS : forall x b, TSF x = true -> Genv.find_symbol ge x = Some b -> forall ch m z v m', Mem.store ch m b z v = Some m' -> AI m -> AI m'.
  Proof.
    intros x b E S ch m z v m' St0. apply AudioInv.AudioInv_unch. intros b' ch' z' (g & Hg & Hs).
    apply (Mem.load_store_other _ _ _ _ _ _ St0). left. intros ->. rewrite (Genv.genv_vars_inj ge _ _ Hs S) in Hg.
    destruct (tsf_chk x E) as (Q & _).
    pose proof (x5_in x E) as I.
    pose proof (proj1 (forallb_forall _ _) tsf_ls x I) as N. cbv beta in N. rewrite (In_mem_idf _ _ Hg) in N. discriminate N.
  Qed.
  (* a store of the timer or the stop word by name, or into the footprint *)
  Lemma ts_store : forall ce lv tc e l r le m t le' m' out, CEok ce -> fp_storeF TSF ce ch_FP ch_pins lv tc l r = true -> is_gc l = false ->
    KEIL m lv e -> KTP m tc le -> St m -> exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out -> FR XP2 m m' /\ FK m m' /\ St m'.
  Proof.
    intros ce lv tc e l r le m t le' m' out Hce Ok Ng K P S X.
    destruct (CamFlag.sf_store ge ch_FP ch_pins cb co cf_SZ nl HSZ HG (fun x c H => proj1 (ch_pin_off x c H)) (fun x _ b _ Q => Hgcb x b Q) X5 AI
      (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl)) TSF tsf_chk tsf_InvS ce Hce lv tc e l r le m t le' m' out Ok K P S X) as (F & S').
    destruct (XP2_ts _ _ F) as (F2 & Fk). split; [ exact F2 | split; [ split; [ exact Fk | ] | exact S' ] ].
    eapply (gk_store ge ch_FP ch_pins cb co nl); try eassumption; try exact (proj1 ch_flg_chk).
  Qed.

  (* ---- 2. the three functions whose effect is read off their arguments ---- *)
  Lemma find_int : forall p i g f b fd, nth_error lprogs i = Some p -> (prog_defmap p) ! g = Some (Gfun (Internal f)) ->
    Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
  Proof.
    intros p i g f b fd Hn Hd S F. destruct (linkorder_resolves_funct lp _ _ _ (cfLO lp H12 i p Hn) Hd) as (b' & S' & F'). unfold lp_ge in S, F.
    rewrite S in S'. injection S' as <-. rewrite F' in F. injection F as <-. reflexivity.
  Qed.
  Lemma tt_ne : forall a b, Genv.find_symbol ge TIMER = Some a -> Genv.find_symbol ge TS = Some b -> a <> b.
  Proof. intros a b A B ->. discriminate (Genv.genv_vars_inj ge _ _ A B). Qed.
  Lemma st_ts : forall m b v m', Genv.find_symbol ge TS = Some b -> Mem.store Mint32 m b 0 v = Some m' ->
    Mem.load Mint8unsigned m' cb (co + 48) = Mem.load Mint8unsigned m cb (co + 48) /\ gkeep Mint16signed TIMER m m' /\ Mem.load Mint32 m' b 0 = Some (Val.load_result Mint32 v).
  Proof.
    intros m b v m' S X. split; [ | split ].
    - apply (Mem.load_store_other _ _ _ _ _ _ X). left. intros E. exact (Hgcb _ _ S (eq_sym E)).
    - intros a A. apply (Mem.load_store_other _ _ _ _ _ _ X). left. exact (tt_ne _ _ A S).
    - exact (Mem.load_store_same _ _ _ _ _ _ X).
  Qed.
  Definition tsfun (on : bool) : ident := if on then object_helpers._set_time_stop_flags else object_helpers._clear_time_stop_flags.
  Lemma empty_keil : forall m, KEIL m [] empty_env.
  Proof. intros m. split; [ intros x b ty H; unfold empty_env in H; rewrite PTree.gempty in H; discriminate H | intros x H; discriminate H ]. Qed.
  Lemma ktp_any : forall m le, KTP m (fun _ => fA) le.
  Proof. intros m le t v _ b o _. exact I. Qed.
  Lemma ts_fun : forall on b fd, Genv.find_symbol ge (tsfun on) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    type_of_fundef fd = Tfunction [tint] tvoid cc_default /\
    forall m n t m' vres, eval_funcall function_entry2 ge m fd [Vint n] t m' vres -> Int.testbit n 1 = true -> Int.testbit n 6 = false -> St m ->
      FR XP2 m m' /\ St m' /\ vres = Vundef /\ FK m m' /\ EF (E false None (Some on)) m m'.
  Proof.
    intros on b fd S F.
    assert (Q : fd = Internal (if on then object_helpers.f_set_time_stop_flags else object_helpers.f_clear_time_stop_flags)).
    { destruct on; eapply (find_int _ 21%nat); try exact S; try exact F; try reflexivity; vm_compute; reflexivity. }
    subst fd. split; [ destruct on; reflexivity | ]. intros m n t m' vres X B1 B6 S0.
    assert (Y : exists le t1 le1 r, exec_stmt function_entry2 ge empty_env le m (Sassign (Evar TS tuint) r) t1 le1 m' Out_normal /\ vres = Vundef /\
      fp_storeF TSF (prog_comp_env object_helpers.prog) ch_FP ch_pins [] (fun _ => fA) (Evar TS tuint) r = true /\
      forall bt f, Genv.find_symbol ge TS = Some bt -> Mem.load Mint32 m bt 0 = Some (Vint f) ->
        Mem.store Mint32 m bt 0 (Vint (if on then Int.or f n else Int.and f (Int.xor n (Int.repr (-1))))) = Some m').
    { destruct on; inv X.
      all: match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
      all: match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
      all: match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
      all: match goal with H : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body object_helpers.f_set_time_stop_flags object_helpers.f_clear_time_stop_flags] in H; inv H end.
      all: try (match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _, N : _ <> Out_normal |- _ => inv H; congruence end).
      all: match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
      all: match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => pose proof H as HA; inv H end.
      all: match goal with H : Mem.free_list _ _ = Some _ |- _ => cbn in H; injection H as <- end.
      all: match goal with H : outcome_result_value _ _ _ _ |- _ => cbn in H; subst vres end.
      all: (eexists _, _, _, _; split; [ exact HA | split; [ reflexivity | split; [ vm_compute; reflexivity | ] ] ]).
      all: intros bt f Sb Lb.
      all: repeat match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H
        | H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H | H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H
        | H : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv H | H : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv H
        | H : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv H | H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H
        | H : empty_env ! _ = Some _ |- _ => unfold empty_env in H; rewrite PTree.gempty in H; discriminate H end.
      all: repeat match goal with H : Genv.find_symbol _ _ = Some ?q |- _ => tryif constr_eq q bt then fail else (let Q := fresh in assert (Q : Some q = Some bt) by (rewrite <- Sb; symmetry; exact H); injection Q as ->; clear H) end.
      all: match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; try am_no end.
      all: match goal with H : access_mode _ = _ |- _ => injection H as <- end.
      all: match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H; try am_no end.
      all: match goal with H : access_mode _ = _ |- _ => injection H as <- end.
      all: cbn [Mem.loadv Mem.storev] in *; change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
      all: match goal with H : Mem.load _ _ _ _ = Some ?v |- _ => tryif constr_eq H Lb then fail else (rewrite Lb in H; injection H as <-) end.
      all: repeat match goal with H : (PTree.set _ _ _) ! _ = Some _ |- _ => cbn in H; injection H as <- end.
      all: repeat match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
      all: match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end; assumption. }
    destruct Y as (le & t1 & le1 & r & X1 & Ev & Ok & St1).
    destruct (ts_store _ [] (fun _ => fA) empty_env _ r le m t1 le1 m' Out_normal (fun id c Hc => linkorder_comp_env_extends lp _ id c (cfLO lp H12 21%nat _ eq_refl) Hc) Ok eq_refl
      (empty_keil m) (ktp_any m le) S0 X1) as (F1 & F2 & F3).
    refine (conj F1 (conj F3 (conj Ev (conj F2 _)))).
    assert (Z : exists bt v, Genv.find_symbol ge TS = Some bt /\ Mem.store Mint32 m bt 0 v = Some m').
    { inv X1. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H; [ unfold empty_env in *; rewrite PTree.gempty in *; discriminate | ] end.
      match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H; try am_no end. match goal with H : access_mode _ = _ |- _ => injection H as <- end. eexists _, _. split; eassumption. }
    destruct Z as (bt & v & Sb & Sv). destruct (st_ts _ _ _ _ Sb Sv) as (E1 & E2 & _). split; [ exact E1 | split; [ exact E2 | split; [ | ef2 Sb Sv ] ] ]. cbn [e_ts].
    intros b0 f Sb0 L. pose proof (st_ts _ _ _ _ Sb0 (St1 b0 f Sb0 L)) as (_ & _ & L'). eexists. split; [ exact L' | ].
    destruct on.
    - rewrite !Int.bits_or by (change Int.zwordsize with 32; lia). rewrite B1, B6, orb_true_r, orb_false_r. auto.
    - rewrite !Int.bits_and, !Int.bits_xor by (change Int.zwordsize with 32; lia). rewrite B1, B6. change (Int.testbit (Int.repr (-1)) 1) with true. change (Int.testbit (Int.repr (-1)) 6) with true.
      cbn [xorb]. rewrite andb_false_r, andb_true_r. auto.
  Qed.
  Definition evty : type := tptr (Tfunction [tptr (Tstruct camera._Camera noattr)] tvoid cc_default).
  (* cutscene_event(f, c, ..) runs f(c), or nothing *)
  Lemma ce_fun : forall b fd, Genv.find_symbol ge camera._cutscene_event = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    type_of_fundef fd = Tfunction [evty; tptr (Tstruct camera._Camera noattr); tshort; tshort] tint cc_default /\
    forall m vf vc va vb t m' vres, eval_funcall function_entry2 ge m fd [vf; vc; va; vb] t m' vres ->
      m' = m \/ exists fh vc' t' r, Genv.find_funct ge vf = Some fh /\ eval_funcall function_entry2 ge m fh [vc'] t' m' r /\ (forall b0 o0, vc' = Vptr b0 o0 -> vc = Vptr b0 o0).
  Proof.
    intros b fd S F. assert (Q : fd = Internal camera.f_cutscene_event) by (eapply (find_int _ 34%nat); try exact S; try exact F; try reflexivity; vm_compute; reflexivity).
    subst fd. split; [ reflexivity | ]. intros m vf vc va vb t m' vres X. inv X.
    match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.free_list _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    match goal with H : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => cbn [fn_body camera.f_cutscene_event] in H; clear - H; rename H into X end.
    repeat match goal with
    | H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => destruct b
    | H : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv H
    | H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H
    end; try (left; reflexivity); try congruence.
    all: match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv H end.
    all: right.
    all: repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    all: match goal with H : classify_fun _ = _ |- _ => cbn in H; injection H as <- <- <- end.
    all: match goal with E : eval_expr _ _ _ _ (Etempvar camera._event _) ?w |- _ => assert (w = vf) by (apply (tv_inv _ _ _ _ _ _ _ _ E); reflexivity); subst w end.
    all: match goal with E : eval_expr _ _ _ _ (Etempvar camera._c _) ?w |- _ => assert (w = vc) by (apply (tv_inv _ _ _ _ _ _ _ _ E); reflexivity); subst w end.
    all: do 4 eexists; split; [ eassumption | split; [ eassumption | ] ].
    all: intros b0 o0 ->; match goal with H : sem_cast ?a _ _ _ = Some _ |- ?a = _ => exact (sem_cast_vptr_inv _ _ _ _ _ _ H) end.
  Qed.

  (* ---- 3. what a statement does ---- *)
  Definition pick (r : res) (out : outcome) : option (list eff) :=
    match out with Out_normal => Some (r_n r) | Out_break => Some (r_b r) | Out_continue => None | Out_return _ => Some (r_r r) end.
  Definition did (r : res) (out : outcome) (m m' : mem) : Prop := match pick r out with Some l => exists x, In x l /\ EF x m m' | None => True end.
  Definition Sound (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (rc : fcls) (s : statement) (r : res) : Prop :=
    forall e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> KEIL m lv e -> KTP m tc le -> St m ->
      FR XP2 m m' /\ St m' /\ KTP m' tc le' /\ out_ok m' rc out /\ FK m m' /\ did r out m m'.
  (* what a function does *)
  Definition fsd (fd : Clight.fundef) (s : fsig) (l : list eff) : Prop := forall m vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres ->
    Forall2 (vokm m) (fst s) vargs -> St m -> FR XP2 m m' /\ St m' /\ vokm m' (snd s) vres /\ FK m m' /\ exists x, In x l /\ EF x m m'.
  Definition TG (t2 : etab) : Prop := forall g s l, et_find g t2 = Some (s, l) -> forall b fd, Genv.find_symbol ge g = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fsd fd s l.
  Lemma ch_fsd : forall g s, ft_find g ch_tab = Some s -> forall b fd, Genv.find_symbol ge g = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fsd fd s [e_id].
  Proof.
    intros g [pcs rc] H b fd S Hff m vargs t m' vres X A S0.
    destruct (ch_spec lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl g pcs rc H b fd S Hff m vargs t m' vres X A S0) as (F & S' & V & (B & K)).
    refine (conj (XP2_ch _ _ F) (conj S' (conj V (conj K _)))). exists e_id. split; [ left; reflexivity | exact (EF_id _ _ F B S0) ].
  Qed.

  Section STM.
  Variables (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (rc : fcls) (t2 : etab).
  Hypothesis Hce : CEok ce.
  Hypothesis Ht2 : TG t2.
  Notation Snd := (Sound ce lv tc rc).

  Lemma good_snd : forall s, good ce lv tc rc s = true -> forall e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
    KEIL m lv e -> KTP m tc le -> St m -> FR XP2 m m' /\ St m' /\ KTP m' tc le' /\ out_ok m' rc out /\ FK m m' /\ EF e_id m m'.
  Proof.
    intros s Hg e le m t le' m' out X K P S. unfold good in Hg. apply andb_prop in Hg as (Hg & Hf). apply andb_prop in Hg as (Hw & Hh).
    pose proof (ch_leaf_both := lf_both lp H12 Hsq Hlsai cb co HSZ Hgcb nl HG Hcbnl).
    assert (L1 : forall fd s0, chLeaf lp fd s0 -> fspec ge ch_FP ch_pins cb co cf_SZ nl ch_XP AI fd s0).
    { intros fd0 [p r] L m0 va t0 m0' vr X0 A S0. destruct (proj1 (ch_leaf_both fd0 p r L m0 va t0 m0' vr X0 A S0)) as (F & R). split; [ | exact R ].
      apply (fr_mono lp cb co nl cf_XP); [ | exact F ]. intros x H. unfold ch_XP. cbn [mem_idf existsb]. unfold mem_idf in H. rewrite H. apply orb_true_r. }
    assert (L2 : forall fd pcs rc0, chLeaf lp fd (pcs, rc0) -> forall m0 vargs t0 m0' vres,
      eval_funcall function_entry2 ge m0 fd vargs t0 m0' vres -> Forall2 (vokm m0) pcs vargs -> St m0 -> HK ge cb co m0 m0').
    { intros fd0 p r L m0 va t0 m0' vr X0 A S0. destruct (ch_leaf_both fd0 p r L m0 va t0 m0' vr X0 A S0) as ((F & _) & B & Gk).
      exact (conj B (lf_FK lp cb co Hgcb nl HG _ _ F Gk)). }
    pose proof (CamFlag.sf_mutual ge ch_FP ch_pins cb co cf_SZ nl HSZ HG (fun x c H => proj1 (ch_pin_off x c H)) (fun x _ b _ Q => Hgcb x b Q) ch_XP AI
      (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl)) ch_spc ch_spc_ok (ch_HInvS lp) ch_tab ch_it (chLeaf lp) L1
      (tabG ge ch_FP ch_pins ch_tab ch_it (chLeaf lp) (ch_tab_good lp H12))
      (itG ge ch_FP ch_pins ch_tab ch_it (chLeaf lp) (ch_it_good lp H12))) as M1.
    destruct (proj2 (proj1 M1 _ _ _ _ _ _ _ _ X) ce lv tc rc Hce K Hw P S) as (F & S' & P' & O).
    destruct (proj1 (hk_mutual ge ch_FP ch_pins cb co nl HSZ HG Hgcb Hcbnl (fun x c H => proj1 (ch_pin_off x c H)) ch_XP AI (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl))
      ch_tab ch_it (chLeaf lp) ch_spc_ok (ch_HInvS lp) (proj1 ch_flg_chk) L1 L2 (ch_tab_good lp H12) (ch_it_good lp H12)) _ _ _ _ _ _ _ _ X ce lv tc rc Hce K Hw Hh Hf P S) as (B & Fk).
    exact (conj (XP2_ch _ _ F) (conj S' (conj P' (conj O (conj Fk (EF_id _ _ F B S)))))).
  Qed.
  Lemma did_id : forall r out m m', (forall l, pick r out = Some l -> In e_id l) -> EF e_id m m' -> did r out m m'.
  Proof. intros r out m m' H E. unfold did. destruct (pick r out) as [l|]; [ exists e_id; exact (conj (H l eq_refl) E) | exact I ]. Qed.
  Lemma storeF_mono : forall l r, fp_storeF TSC ce ch_FP ch_pins lv tc l r = true -> fp_storeF TSF ce ch_FP ch_pins lv tc l r = true.
  Proof.
    intros l r H. unfold fp_storeF in *. apply orb_prop in H as [H | H]; [ rewrite H; reflexivity | ]. apply orb_true_iff. right.
    destruct l; try discriminate H. apply andb_prop in H as (B & A). rewrite B. cbn [andb]. unfold TSC in A.
    apply orb_prop in A as [A | A]; [ apply orb_prop in A as [A | A] | ]; apply Pos.eqb_eq in A; subst i; reflexivity.
  Qed.
  Lemma s_store : forall l r x, e_store ce lv tc l r = Some x -> forall e le m t le' m' out, exec_stmt function_entry2 ge e le m (Sassign l r) t le' m' out ->
    KEIL m lv e -> KTP m tc le -> St m -> le' = le /\ out = Out_normal /\ FR XP2 m m' /\ St m' /\ FK m m' /\ EF x m m'.
  Proof.
    intros l r x H e le m t le' m' out X K P S. unfold e_store in H. destruct (fp_storeF _ ce ch_FP ch_pins lv tc l r) eqn:Ok; [ | discriminate H ]. cbn [negb] in H.
    assert (Ng : is_gc l = false).
    { destruct l; try reflexivity. cbn [is_gc]. destruct (Pos.eqb_spec i GCID) as [-> | _]; [ | reflexivity ]. destruct (kval r); [ | discriminate H ].
      change (Pos.eqb GCID TIMER) with false in H. change (Pos.eqb GCID OBJC) with false in H. change (Pos.eqb GCID RECC) with false in H. discriminate H. }
    destruct (ts_store ce lv tc e l r le m t le' m' out Hce (storeF_mono _ _ Ok) Ng K P S X) as (F & Fk & S').
    destruct (kval r) as [n|] eqn:Kv; [ | discriminate H ]. inv X.
    match goal with E : eval_expr _ _ _ _ r ?w |- _ => destruct (kval_ok _ _ _ _ _ _ _ Kv E) as (-> & Tr) end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => rename C into Hc end. match goal with C : assign_loc _ _ _ _ _ _ _ _ |- _ => rename C into Ha end.
    match goal with C : eval_lvalue _ _ _ _ l _ _ _ |- _ => rename C into Hl end.
    refine (conj eq_refl (conj eq_refl (conj F (conj S' (conj Fk _))))). rewrite Tr in Hc.
    destruct l as [ | | | | y ty | | | | | | | a f ty | | ]; try discriminate H.
    - destruct (Pos.eqb_spec y TIMER) as [-> | N]; cbn [andb] in H; [ destruct (mem_idf TIMER lv) eqn:Nl; [ discriminate H | ]; destruct (type_eq ty tshort) as [-> | ]; [ | discriminate H ]; cbn [negb andb proj_sumbool] in H; injection H as <- | ].
      { cbn [typeof] in Hc, Ha. cbn in Hc. injection Hc as <-.
      inv Hl. { match goal with E : e ! TIMER = Some _ |- _ => destruct (proj1 K _ _ _ E) as (Q & _); congruence end. }
      match goal with E : Genv.find_symbol _ TIMER = Some _ |- _ => rename E into Sy end.
      inv Ha; try am_no. match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
      match goal with E : Mem.store _ _ _ _ _ = Some _ |- _ => rename E into St0 end. split; [ | split; [ | split; [ | ef2 Sy St0 ] ] ]; cbn [e_cut e_tim e_ts].
      + apply (Mem.load_store_other _ _ _ _ _ _ St0). left. intros E. exact (Hgcb _ _ Sy (eq_sym E)).
      + intros b Sb. rewrite Sb in Sy. injection Sy as <-. rewrite (Mem.load_store_same _ _ _ _ _ _ St0). cbn [Val.load_result].
        rewrite Int.sign_ext_idem by lia. rewrite Int.repr_signed. reflexivity.
      + intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ St0). left. intros E. exact (tt_ne _ _ Sy Sb (eq_sym E)). }
      destruct (Pos.eqb y OBJC || Pos.eqb y RECC) eqn:Ey; [ | discriminate H ]. destruct (mem_idf y lv) eqn:Nl; [ discriminate H | ]. destruct (type_eq ty tuchar) as [-> | ]; [ | discriminate H ].
      destruct (Int.eq n Int.zero) eqn:En; [ | discriminate H ]. pose proof (Int.eq_spec n Int.zero) as Z0. rewrite En in Z0. subst n.
      cbn [negb andb proj_sumbool] in H. injection H as <-. cbn [typeof] in Hc, Ha. cbn in Hc. injection Hc as <-.
      inv Hl. { match goal with E : e ! y = Some _ |- _ => destruct (proj1 K _ _ _ E) as (Q & _); congruence end. }
      match goal with E : Genv.find_symbol _ y = Some _ |- _ => rename E into Sy end.
      inv Ha; try am_no. match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *.
      match goal with E : Mem.store _ _ _ _ _ = Some _ |- _ => rename E into St0 end.
      assert (Z1 : forall b, Genv.find_symbol ge y = Some b -> Mem.load Mint8unsigned m' b 0 = Some (Vint Int.zero)).
      { intros b Sb. rewrite Sb in Sy. injection Sy as <-. exact (Mem.load_store_same _ _ _ _ _ _ St0). }
      split; [ apply (Mem.load_store_other _ _ _ _ _ _ St0); left; intros E; exact (Hgcb _ _ Sy (eq_sym E)) | ]. unfold EF2. cbn [e_tim e_ts e_obj e_rec].
      apply orb_prop in Ey as [Ey | Ey]; apply Pos.eqb_eq in Ey; subst y;
        (split; [ | split; [ | split; [ | split ] ] ]); first [ exact Z1 | eapply st_keep; [ exact Sy | exact St0 | reflexivity ] ].
    - destruct (Pos.eqb_spec f camera._cutscene) as [-> | N]; [ | discriminate H ]. destruct (type_eq ty tuchar) as [-> | ]; [ | discriminate H ].
      destruct (Int.eq n Int.zero) eqn:En; [ | discriminate H ]. pose proof (Int.eq_spec n Int.zero) as Z0. rewrite En in Z0. subst n.
      destruct (Z.eqb_spec (ch_off ce (typeof a) camera._cutscene) 48) as [Eo | N]; [ | discriminate H ].
      destruct (CamFootKit.flv ce ch_FP ch_pins lv tc a) as [ | | k | k | ] eqn:Ef; try discriminate H. destruct (Z.eqb_spec k cf_SZ) as [-> | N]; [ | discriminate H ].
      cbn [andb proj_sumbool] in H. injection H as <-. cbn [typeof] in Hc, Ha. cbn in Hc. injection Hc as <-.
      inv Hl; [ | match goal with T : typeof a = Tunion _ _ |- _ => rewrite T in Eo; cbn in Eo; discriminate Eo end ].
      match goal with T : typeof a = Tstruct ?id _, C : (genv_cenv ge) ! ?id = Some ?c0, X : field_offset _ _ _ = OK _, V : eval_expr _ _ _ _ a _ |- _ =>
          rename T into Ht; rename C into Hc0; rename X into Hfo; rename V into Hva end.
      unfold ch_off in Eo. rewrite Ht in Eo. destruct (ce ! id) as [c1|] eqn:Ec; [ | discriminate Eo ]. rewrite (Hce _ _ Ec) in Hc0. injection Hc0 as <-.
      destruct (fx_flv_copy ce ch_FP ch_pins lv tc a ltac:(rewrite Ht; reflexivity)) as [Ex | Ex]; [ rewrite Ef in Ex; discriminate Ex | rewrite Ef in Ex ].
      pose proof (cf_x ge ch_FP ch_pins cb co cf_SZ nl HSZ AI ce Hce lv tc e _ _ a _ K P S Hva _ _ eq_refl) as Pa. rewrite Ex in Pa. destruct Pa as (-> & Pa1 & Pa2).
      assert (Hcm : complete_members ce (co_members c1) = true).
      { unfold fp_storeF, fp_store in Ok. apply orb_prop in Ok as [Ok | Ok]; [ | discriminate Ok ]. apply andb_prop in Ok as (_ & Ok).
        cbn [CamFootKit.flv] in Ok. unfold ffield in Ok. rewrite Ht, Ec in Ok. destruct (complete_members ce (co_members c1)); [ reflexivity | discriminate Ok ]. }
      rewrite (field_offset_stable ce (genv_cenv ge) Hce _ _ Hcm) in Hfo. rewrite Hfo in Eo. destruct bf; [ | discriminate Eo ]. subst delta.
      assert (Eo : Ptrofs.unsigned (Ptrofs.add ofs0 (Ptrofs.repr 48)) = co + 48).
      { unfold cf_SZ in *. rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 48), Ptrofs.unsigned_repr; [ lia | lia | split; [ lia | ] ]. vm_compute; discriminate. }
      inv Ha; try am_no. match goal with E : access_mode _ = _ |- _ => injection E as <- end. cbn [Mem.storev] in *. rewrite Eo in *.
      match goal with E : Mem.store _ _ _ _ _ = Some _ |- _ => rename E into St0 end.
      split; [ | split; [ | split; [ | repeat split; intros b Sb; apply (Mem.load_store_other _ _ _ _ _ _ St0); left; exact (Hgcb _ _ Sb) ] ] ]; cbn [e_cut e_tim e_ts].
      + rewrite (Mem.load_store_same _ _ _ _ _ _ St0). reflexivity.
      + intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ St0). left. exact (Hgcb _ _ Sb).
      + intros b Sb. apply (Mem.load_store_other _ _ _ _ _ _ St0). left. exact (Hgcb _ _ Sb).
    Qed.

  (* the callee's work, seen from the caller *)
  Definition Snd0 (l : list eff) (o : option ident) (le le' : temp_env) (m m' : mem) : Prop :=
    FR XP2 m m' /\ St m' /\ KTP m' tc le' /\ FK m m' /\ exists x, In x l /\ EF x m m'.
  Lemma ktp_opt : forall m m' o le v, FR XP2 m m' -> KTP m tc le -> match o with None => True | Some id => vokm m' (tc id) v end -> KTP m' tc (set_opttemp o v le).
  Proof.
    intros m m' o le v F P H t0 v0 Hg. pose proof (CamFootSound.KTP_mono ge ch_FP cb co cf_SZ nl m m' tc le (FR_n _ _ _ F) P) as P'.
    destruct o as [ti|]; cbn [set_opttemp] in Hg; [ | exact (P' _ _ Hg) ].
    destruct (peq t0 ti) as [-> | Hne]; [ rewrite PTree.gss in Hg; injection Hg as <-; exact H | rewrite PTree.gso in Hg by exact Hne; exact (P' _ _ Hg) ].
  Qed.
  Lemma nv_none : forall m e g, KEIL m lv e -> mem_idf g lv = false -> e ! g = None.
  Proof. intros m e g K N. destruct (e ! g) as [[b ty]|] eqn:E; [ | reflexivity ]. destruct (proj1 K _ _ _ E) as (Hm & _). congruence. Qed.
  Lemma call_ts : forall on bf fd x n e le m t m' vres targs tres cc vargs, Genv.find_symbol ge (tsfun on) = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
    type_of_fundef fd = Tfunction targs tres cc -> eval_exprlist ge e le m [x] targs vargs -> eval_funcall function_entry2 ge m fd vargs t m' vres ->
    kval x = Some n -> Int.testbit n 1 = true -> Int.testbit n 6 = false -> KTP m tc le -> St m -> Snd0 [E false None (Some on)] None le le m m'.
  Proof.
    intros on bf fd x n e le m t m' vres targs tres cc vargs Sy Hff Ty Hel Xf Kv B1 B6 P S.
    destruct (ts_fun on bf fd Sy Hff) as (T & W). rewrite T in Ty. injection Ty as <- <- <-. inv Hel.
    match goal with C : eval_exprlist _ _ _ _ [] _ _ |- _ => inv C end.
    match goal with C : eval_expr _ _ _ _ x ?w |- _ => destruct (kval_ok _ _ _ _ _ _ _ Kv C) as (-> & Tx) end.
    match goal with C : sem_cast _ _ _ _ = Some _ |- _ => rewrite Tx in C; cbn in C; injection C as <- end.
    destruct (W _ _ _ _ _ Xf B1 B6 S) as (F & S' & _ & Fk & E0).
    refine (conj F (conj S' (conj (ktp_opt m m' None le vres F P I) (conj Fk _)))). eexists. split; [ left; reflexivity | exact E0 ].
  Qed.
  Lemma call_ev : forall bf fd h ty c a1 a2 e le m t m' vres targs tres cc vargs c1 r l, Genv.find_symbol ge camera._cutscene_event = Some bf -> Genv.find_funct ge (Vptr bf Ptrofs.zero) = Some fd ->
    type_of_fundef fd = Tfunction targs tres cc -> eval_exprlist ge e le m [Evar h ty; c; a1; a2] targs vargs -> eval_funcall function_entry2 ge m fd vargs t m' vres ->
    (exists ta tr c0, ty = Tfunction ta tr c0) -> mem_idf h lv = false -> fx ce ch_FP ch_pins lv tc c = fC cf_SZ -> fle (fC cf_SZ) c1 = true ->
    (forall b1 fd1, Genv.find_symbol ge h = Some b1 -> Genv.find_funct ge (Vptr b1 Ptrofs.zero) = Some fd1 -> fsd fd1 ([c1], r) l) ->
    KEIL m lv e -> KTP m tc le -> St m -> Snd0 (un [e_id] l) None le le m m'.
  Proof.
    intros bf fd h ty c a1 a2 e le m t m' vres targs tres cc vargs c1 r ll Sy Hff Ty Hel Xf (ta & tr & cc0 & ->) Nh Fc Hle Hf K P S.
    destruct (ce_fun bf fd Sy Hff) as (T & W). rewrite T in Ty. injection Ty as <- <- <-.
    repeat match goal with C : eval_exprlist _ _ _ _ _ _ _ |- _ => inv C end.
    match goal with C : eval_expr _ _ _ _ (Evar h _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ C (nv_none m e h K Nh)) as (bh & Sh & ->) end.
    match goal with C : sem_cast (Vptr bh _) _ _ _ = Some _ |- _ => cbn in C; injection C as <- end.
    match goal with C : eval_expr _ _ _ _ c ?w, D : sem_cast ?w _ _ _ = Some ?u |- _ => rename C into Ec; rename D into Dc; rename u into vc; rename w into wc end.
    pose proof (cf_x ge ch_FP ch_pins cb co cf_SZ nl HSZ AI ce Hce lv tc e _ _ c _ K P S Ec) as Pc. rewrite Fc in Pc.
    destruct (W _ _ _ _ _ _ _ _ Xf) as [-> | (fh & vc' & t' & r0 & F1 & X1 & V1)].
    - refine (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ m) (conj S (conj P (conj (FK_rf m) _)))). exists e_id. split; [ apply un_l; left; reflexivity | apply EF_refl ].
    - assert (A : Forall2 (vokm m) (fst ([c1], r)) [vc']).
      { constructor; [ | constructor ]. intros b0 o0 E0. apply (fle_vok _ _ _ _ _ _ _ Hle Pc). rewrite (V1 _ _ E0) in Dc. exact (sem_cast_vptr_inv _ _ _ _ _ _ Dc). }
      destruct (Hf bh fh Sh F1 _ _ _ _ _ X1 A S) as (F & S' & _ & Fk & x & Ix & E0).
      refine (conj F (conj S' (conj (ktp_opt m m' None le vres F P I) (conj Fk _)))). exists x. split; [ apply un_r; exact Ix | exact E0 ].
  Qed.
  Local Opaque ch_tab ch_FP ch_pins ch_it CamFootKit.fx fargs_ok kval.
  Lemma s_call : forall o a al l, e_call ce lv tc t2 o a al = Some l -> forall e le m t le' m' out, exec_stmt function_entry2 ge e le m (Scall o a al) t le' m' out ->
    KEIL m lv e -> KTP m tc le -> St m -> out = Out_normal /\ Snd0 l o le le' m m'.
  Proof.
    intros o a al l H e le m t le' m' out X K P S. unfold e_call in H. destruct (CameraModeBody.direct_fid a) as [g|] eqn:Ed; [ | discriminate H ].
    destruct (CameraModeBody.direct_fid_inv _ _ Ed) as (targs' & tres' & cc' & ->). destruct (mem_idf g lv) eqn:Ng; [ discriminate H | ].
    inv X. match goal with C : classify_fun _ = _ |- _ => cbn in C; injection C as <- <- <- end.
    match goal with C : eval_expr _ _ _ _ (Evar g _) _ |- _ => destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ C (nv_none m e g K Ng)) as (bf & Sy & ->) end.
    match goal with C : Genv.find_funct _ _ = Some ?q |- _ => rename C into Hff; rename q into fd end. match goal with C : eval_exprlist _ _ _ _ _ _ _ |- _ => rename C into Hel end.
    match goal with C : eval_funcall _ _ _ _ _ _ _ ?w |- _ => rename C into Xf; rename w into vres end. match goal with C : type_of_fundef _ = _ |- _ => rename C into Ty end.
    split; [ reflexivity | ].
    destruct (Pos.eqb g object_helpers._set_time_stop_flags || Pos.eqb g object_helpers._clear_time_stop_flags) eqn:Ets.
    { assert (Eg : exists on, g = tsfun on /\ Pos.eqb g object_helpers._set_time_stop_flags = on).
      { apply orb_prop in Ets as [Q | Q]; [ exists true; apply Pos.eqb_eq in Q; subst g; split; reflexivity | ]. apply Pos.eqb_eq in Q. subst g. exists false. split; reflexivity. }
      clear Ets. destruct Eg as (on & Eg & Eon). rewrite Eon in H.
      destruct o; [ discriminate H | ]. destruct al as [| x [| ]]; try discriminate H. destruct (kval x) as [n|] eqn:Kv; [ | discriminate H ].
      destruct (Int.testbit n 1 && negb (Int.testbit n 6)) eqn:Bn; [ | discriminate H ]. injection H as <-. apply andb_prop in Bn as (B1 & B6). apply negb_true_iff in B6.
      rewrite Eg in Sy. exact (call_ts on bf fd x n e le m t m' vres _ _ _ _ Sy Hff Ty Hel Xf Kv B1 B6 P S). }
    clear Ets. destruct (Pos.eqb_spec g camera._cutscene_event) as [Ece | Nce].
    { destruct o; [ discriminate H | ]. destruct al as [| f [| c [| a1 [| a2 [| ]]]]]; try discriminate H.
      destruct (CameraModeBody.direct_fid f) as [h|] eqn:Edf; [ | discriminate H ].
      destruct (fx ce ch_FP ch_pins lv tc c) as [ | | k | | ] eqn:Fc; try discriminate H.
      destruct (Z.eqb_spec k cf_SZ) as [-> | ]; [ | discriminate H ]. destruct (mem_idf h lv) eqn:Nh; [ discriminate H | ]. cbn [negb orb] in H.
      destruct (CameraModeBody.direct_fid_inv _ _ Edf) as (ta & tr & cc0 & ->). rewrite Ece in Sy.
      pose proof (fun c1 r l0 => call_ev bf fd h (Tfunction ta tr cc0) c a1 a2 e le m t m' vres targs' tres' cc' vargs c1 r l0 Sy Hff Ty Hel Xf
        (ex_intro _ ta (ex_intro _ tr (ex_intro _ cc0 eq_refl))) Nh Fc) as Q.
      destruct (ft_find h ch_tab) as [[p1 r1]|] eqn:Fh.
      - destruct p1 as [| c1 [| ]]; try discriminate H.
        destruct (fle (fC cf_SZ) c1) eqn:Hle; [ | discriminate H ]. injection H as <-. exact (Q c1 r1 [e_id] Hle (ch_fsd h _ Fh) K P S).
      - destruct (et_find h t2) as [[[p2 r2] l2]|] eqn:Eh; [ | discriminate H ]. destruct p2 as [| c1 [| ]]; try discriminate H.
        destruct (fle (fC cf_SZ) c1) eqn:Hle; [ | discriminate H ]. injection H as <-. exact (Q c1 r2 l2 Hle (Ht2 h _ _ Eh) K P S). }
    destruct (et_find g t2) as [[[pcs rc'] l']|] eqn:Eg; [ | discriminate H ].
    destruct (fargs_ok ce ch_FP ch_pins lv tc al pcs) eqn:Ea; [ | discriminate H ]. cbn [andb] in H.
    destruct (match o with None => true | Some id => fle rc' (tc id) end) eqn:Eo; [ | discriminate H ]. injection H as <-.
    pose proof (fargs_sound ge e le m ce ch_FP ch_pins lv tc cb co cf_SZ nl Hce HSZ P (proj1 K) (proj2 K) (proj1 (proj1 S)) _ _ _ Hel _ Ea) as A.
    destruct (Ht2 g _ _ Eg bf fd Sy Hff _ _ _ _ _ Xf A S) as (F & S' & V & Fk & E0).
    refine (conj F (conj S' (conj (ktp_opt m m' o le vres F P _) (conj Fk E0)))).
    destruct o as [id|]; [ exact (fle_vok _ _ _ _ _ _ _ Eo V) | exact I ].
  Qed.
  Definition into (a b : res) : Prop := incl (r_n a) (r_n b) /\ incl (r_b a) (r_b b) /\ incl (r_r a) (r_r b).
  Lemma snd_mono : forall s a b, into a b -> Snd s a -> Snd s b.
  Proof.
    intros s a b (I1 & I2 & I3) H e le m t le' m' out X K P S. destruct (H e le m t le' m' out X K P S) as (F & S' & P' & O & Fk & D).
    refine (conj F (conj S' (conj P' (conj O (conj Fk _))))). unfold did in *. destruct out; cbn [pick] in *; auto; destruct D as (x & Ix & E); exists x; auto.
  Qed.
  Lemma snd_good : forall s r, good ce lv tc rc s = true -> (forall e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> forall l, pick r out = Some l -> In e_id l) -> Snd s r.
  Proof.
    intros s r G Hr e le m t le' m' out X K P S. destruct (good_snd s G e le m t le' m' out X K P S) as (F & S' & P' & O & Fk & E).
    exact (conj F (conj S' (conj P' (conj O (conj Fk (did_id r out m m' (Hr _ _ _ _ _ _ _ X) E)))))).
  Qed.
  Lemma snd_all : forall s, good ce lv tc rc s = true -> Snd s (R [e_id] [e_id] [e_id]).
  Proof. intros s G. apply (snd_good _ _ G). intros e le m t le' m' out _ l Q. destruct out; cbn [pick r_n r_b r_r] in Q; try discriminate Q; injection Q as <-; left; reflexivity. Qed.
  Lemma snd_seq : forall a b x y, Snd a x -> Snd b y -> Snd (Ssequence a b) (r_seq x y).
  Proof.
    intros a b x y Ha Hb e le m t le' m' out X K P S. inv X.
    - match goal with A : exec_stmt _ _ _ _ _ a _ _ _ _, B : exec_stmt _ _ _ _ _ b _ _ _ _ |- _ => rename A into Xa; rename B into Xb end.
      destruct (Ha _ _ _ _ _ _ _ Xa K P S) as (F1 & S1 & P1 & _ & K1 & D1). destruct (Hb _ _ _ _ _ _ _ Xb (CamFootSound.KEIL_mono nl _ _ _ _ (FR_n _ _ _ F1) K) P1 S1) as (F2 & S2 & P2 & O2 & K2 & D2).
      refine (conj (FR_tr _ _ _ _ F1 F2) (conj S2 (conj P2 (conj O2 (conj (FK_tr _ _ _ K1 K2) _))))).
      unfold did in *. cbn [pick] in D1. destruct D1 as (u & Iu & Eu).
      destruct out; cbn [pick r_seq r_n r_b r_r] in *; auto; destruct D2 as (v & Iv & Ev); exists (e_seq u v); (split; [ | exact (EF_seq _ _ _ _ _ Eu Ev) ]);
        [ apply un_r | | apply un_r ]; exact (cp_in _ _ _ _ Iu Iv).
    - match goal with A : exec_stmt _ _ _ _ _ a _ _ _ _ |- _ => destruct (Ha _ _ _ _ _ _ _ A K P S) as (F1 & S1 & P1 & O1 & K1 & D1) end.
      refine (conj F1 (conj S1 (conj P1 (conj O1 (conj K1 _))))). unfold did in *.
      destruct out; cbn [pick r_seq r_n r_b r_r] in *; auto; try congruence; destruct D1 as (u & Iu & Eu); exists u; (split; [ apply un_l; exact Iu | exact Eu ]).
  Qed.
  Lemma into_l : forall x y, into x (r_un x y).
  Proof. intros x y. repeat split; intros u H; apply un_l; exact H. Qed.
  Lemma into_r : forall x y, into y (r_un x y).
  Proof. intros x y. repeat split; intros u H; apply un_r; exact H. Qed.
  (* any suffix of the cases *)
  Fixpoint Suf (r : res) (l : labeled_statements) : Prop :=
    Snd (seq_of_labeled_statement l) r /\ match l with LSnil => True | LScons _ _ l' => Suf r l' end.
  Lemma suf_hd : forall r l, Suf r l -> Snd (seq_of_labeled_statement l) r.
  Proof. intros r l H. destruct l; exact (proj1 H). Qed.
  Lemma suf_mono : forall a b l, into a b -> Suf a l -> Suf b l.
  Proof. intros a b l I. induction l as [| o s l IH]; intros (A & B); (split; [ exact (snd_mono _ _ _ I A) | ]); [ exact B | exact (IH B) ]. Qed.
  Lemma snd_skip : Snd Sskip (r_one [e_id]).
  Proof. intros e le m t le' m' out X K P S. inv X. refine (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ _) (conj S (conj P (conj I (conj (FK_rf _) _))))). exists e_id. split; [ left; reflexivity | apply EF_refl ]. Qed.
  Notation es' := (es ce lv tc rc t2).
  Notation es_ls' := (es_ls ce lv tc rc t2).
  Theorem es_sound : (forall s r, es' s = Some r -> Snd s r) /\ (forall l h a, es_ls' l = Some (h, a) -> Snd (seq_of_labeled_statement l) h /\ Suf a l).
  Proof.
    apply stm_lst_ind.
    - intros r H. injection H as <-. exact snd_skip.
    - intros l r0 r H. cbn [es] in H. destruct (good ce lv tc rc (Sassign l r0)) eqn:G.
      + injection H as <-. apply (snd_good _ _ G). intros e le m t le' m' out X k Q. inv X. injection Q as <-. left; reflexivity.
      + destruct (e_store ce lv tc l r0) as [x|] eqn:E; [ | discriminate H ]. injection H as <-. intros e le m t le' m' out X K P S.
        destruct (s_store _ _ _ E _ _ _ _ _ _ _ X K P S) as (-> & -> & F & S' & Fk & Ex).
        refine (conj F (conj S' (conj (CamFootSound.KTP_mono ge ch_FP cb co cf_SZ nl _ _ _ _ (FR_n _ _ _ F) P) (conj I (conj Fk _))))). exists x. split; [ left; reflexivity | exact Ex ].
    - intros i x r H. cbn [es] in H. destruct (good ce lv tc rc (Sset i x)) eqn:G; [ | discriminate H ]. injection H as <-.
      apply (snd_good _ _ G). intros e le m t le' m' out X k Q. inv X. injection Q as <-. left; reflexivity.
    - intros o a al r H. cbn [es] in H. destruct (good ce lv tc rc (Scall o a al)) eqn:G.
      + injection H as <-. apply (snd_good _ _ G). intros e le m t le' m' out X k Q. inv X. injection Q as <-. left; reflexivity.
      + destruct (e_call ce lv tc t2 o a al) as [l|] eqn:E; [ | discriminate H ]. injection H as <-. intros e le m t le' m' out X K P S.
        destruct (s_call _ _ _ _ E _ _ _ _ _ _ _ X K P S) as (-> & F & S' & P' & Fk & D). exact (conj F (conj S' (conj P' (conj I (conj Fk D))))).
    - intros o ef tl al r H. cbn [es] in H. discriminate H.
    - intros a IHa b IHb r H. cbn [es] in H. destruct (fl_pair lv a b && good ce lv tc rc (Ssequence a b)) eqn:G.
      + injection H as <-. apply andb_prop in G as (Gp & G). apply (snd_good _ _ G). intros e le m t le' m' out X k Q.
        destruct a; try discriminate Gp. destruct b; try (cbn [fl_pair] in Gp; destruct e0; discriminate Gp).
        inv X; repeat match goal with A : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv A | A : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv A end; [ | congruence ].
        injection Q as <-. left; reflexivity.
      + destruct (es' a) as [x|]; [ | discriminate H ]. destruct (es' b) as [y|]; [ | discriminate H ]. injection H as <-. exact (snd_seq _ _ _ _ (IHa _ eq_refl) (IHb _ eq_refl)).
    - intros c a IHa b IHb r H. cbn [es] in H. destruct (es' a) as [x|]; [ | discriminate H ]. destruct (es' b) as [y|]; [ | discriminate H ]. injection H as <-.
      intros e le m t le' m' out X K P S. inv X. match goal with A : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => rename A into Xc; destruct q end.
      + exact (snd_mono _ _ _ (into_l x y) (IHa _ eq_refl) _ _ _ _ _ _ _ Xc K P S).
      + exact (snd_mono _ _ _ (into_r x y) (IHb _ eq_refl) _ _ _ _ _ _ _ Xc K P S).
    - intros a _ b _ r H. cbn [es] in H. destruct (good ce lv tc rc (Sloop a b)) eqn:G; [ | discriminate H ]. injection H as <-. exact (snd_all _ G).
    - intros r H. injection H as <-. intros e le m t le' m' out X K P S. inv X.
      refine (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ _) (conj S (conj P (conj I (conj (FK_rf _) _))))). exists e_id. split; [ left; reflexivity | apply EF_refl ].
    - intros r H. cbn [es] in H. destruct (good ce lv tc rc Scontinue) eqn:G; [ | discriminate H ]. injection H as <-. exact (snd_all _ G).
    - intros [a|] r H; cbn [es] in H.
      + destruct (good ce lv tc rc (Sreturn (Some a))) eqn:G; [ | discriminate H ]. injection H as <-.
        apply (snd_good _ _ G). intros e le m t le' m' out X k Q. inv X. injection Q as <-. left; reflexivity.
      + injection H as <-. intros e le m t le' m' out X K P S. inv X.
        refine (conj (CamFootSound.FR_refl _ _ _ _ _ _ _ _ _) (conj S (conj P (conj I (conj (FK_rf _) _))))). exists e_id. split; [ left; reflexivity | apply EF_refl ].
    - intros a l IH r H. cbn [es] in H. fold (es_ls ce lv tc rc t2) in H. destruct (es_ls' l) as [[h x]|] eqn:El; [ | discriminate H ]. injection H as <-.
      destruct (IH _ _ eq_refl) as (_ & Su). intros e le m t le' m' out X K P S. inv X.
      match goal with A : exec_stmt _ _ _ _ _ (seq_of_labeled_statement _) _ _ _ ?o |- _ => rename A into Xc; rename o into o1 end.
      match type of Xc with exec_stmt _ _ _ _ _ (seq_of_labeled_statement (select_switch ?n l)) _ _ _ _ =>
        destruct (suf_hd _ _ (suf_select (Suf x) (fun _ _ _ Q => proj2 Q) n l Su) _ _ _ _ _ _ _ Xc K P S) as (F & S' & P' & O & Fk & D) end.
      refine (conj F (conj S' (conj P' (conj _ (conj Fk _))))); [ destruct o1; cbn; auto | ].
      unfold did in *. destruct o1; cbn [outcome_switch pick r_n r_r] in *; auto; destruct D as (u & Iu & Eu); exists u; (split; [ | exact Eu ]).
      + apply un_r, un_r. exact Iu.
      + apply un_r, un_l. exact Iu.
    - intros l a _ r H. cbn [es] in H. destruct (good ce lv tc rc (Slabel l a)) eqn:G; [ | discriminate H ]. injection H as <-. exact (snd_all _ G).
    - intros l r H. cbn [es] in H. destruct (good ce lv tc rc (Sgoto l)) eqn:G; [ | discriminate H ]. injection H as <-. exact (snd_all _ G).
    - intros h a H. injection H as <- <-. split; [ exact snd_skip | split; [ exact snd_skip | exact I ] ].
    - intros o s IHs l IHl h a H. cbn [es_ls] in H. fold (es ce lv tc rc t2) in H. destruct (es' s) as [x|]; [ | discriminate H ]. destruct (es_ls' l) as [[h0 a0]|]; [ | discriminate H ].
      injection H as <- <-. destruct (IHl _ _ eq_refl) as (Hh & Ha). pose proof (snd_seq _ _ _ _ (IHs _ eq_refl) Hh) as Q. cbn [seq_of_labeled_statement Suf].
      split; [ exact Q | split; [ exact (snd_mono _ _ _ (into_l _ _) Q) | exact (suf_mono _ _ _ (into_r _ _) Ha) ] ].
  Qed.
  End STM.

  (* ---- 4. bodies, and the table ---- *)
  (* any body, from what its statement does, for ANY relation D that reads old
     cells; the facts Q0 hold where the body starts *)
  Definition olds (m m1 : mem) : Prop := forall b ch z, Plt b nl -> Mem.load ch m1 b z = Mem.load ch m b z.
  Lemma body_rel : forall f pcs rc lv tc (Q0 : mem -> Prop) (D : mem -> mem -> Prop), lv = map fst (fn_vars f) -> fpar_ok tc (map fst (fn_params f)) pcs = true ->
    forall m vargs t m3 vres, eval_funcall function_entry2 ge m (Internal f) vargs t m3 vres -> Forall2 (vokm m) pcs vargs -> St m ->
    (forall m1, olds m m1 -> Q0 m1) -> (forall m1 m2, olds m m1 -> olds m2 m3 -> D m1 m2 -> D m m3) ->
    (forall e le m t le' m' out, exec_stmt function_entry2 ge e le m (fn_body f) t le' m' out -> bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le ->
      Q0 m -> KEIL m lv e -> KTP m tc le -> St m ->
      FR XP2 m m' /\ St m' /\ out_ok m' rc out /\ FK m m' /\ match out with Out_normal | Out_return _ => D m m' | _ => True end) ->
    FR XP2 m m3 /\ St m3 /\ vokm m3 rc vres /\ FK m m3 /\ D m m3.
  Proof.
    intros f pcs rc lv tc Q0 D0 Elv Hpar m vargs t m3 vres X Hva S0 HQ HD Hb. inv X. set (lv := map fst (fn_vars f)) in *.
    match goal with C : function_entry2 _ _ _ _ _ _ _ |- _ => rename C into Hentry end. match goal with C : outcome_result_value _ _ _ _ |- _ => rename C into Hor end.
    match goal with C : Mem.free_list _ _ = Some _ |- _ => rename C into Hfree end. match goal with C : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename C into Xb end.
    pose proof (Hb _ _ _ _ _ _ _ Xb) as Snd0. pose proof S0 as (HP & Hnl). pose proof Hentry as Hen. inv Hen.
    match goal with Ha : alloc_variables _ _ ?a _ ?b ?c |- _ => rename Ha into Hav; rename b into e1; rename c into m1 end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some ?q |- _ => rename Hb into Hbp; rename q into le1 end.
    match type of Hfree with Mem.free_list ?a _ = _ => rename a into m2 end.
    destruct (av_old ge _ _ _ _ _ Hav) as (N1 & P1).
    pose proof (av_blocks ge _ _ _ _ _ (Mem.nextblock m) Hav ltac:(intros z b ty Hx; rewrite PTree.gempty in Hx; discriminate Hx) (Ple_refl _)) as Hblk.
    assert (K1 : KEIL m1 lv e1).
    { split.
      - intros z b ty Hx. destruct (Hblk _ _ _ Hx) as (B1 & B2). split; [ | split; [ exact (Ple_trans _ _ _ Hnl B1) | exact B2 ] ].
        destruct (mem_idf z lv) eqn:E0; [ reflexivity | exfalso ].
        rewrite (av_unbound ge _ _ _ _ _ Hav z (inl_id_notin _ _ E0)) in Hx. rewrite PTree.gempty in Hx. discriminate Hx.
      - intros z Hx. destruct (LocalVarsSurface.alloc_variables_in_bound _ _ _ _ _ _ Hav z (inl_id_In _ _ Hx)) as (b & ty & E0). congruence. }
    assert (HP1 : KTP m1 tc le1).
    { intros t0 v Hg. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hg) as [Hu | (i & Hi & Hvi)].
      - apply MtxfBody.create_undef_temps_get in Hu. subst v. apply fvok_undef.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (c & Hc).
        refine (fle_vok _ _ _ _ _ _ _ (fpar_ok_nth _ _ _ _ _ _ Hpar Hi Hc) _).
        exact (fvok_mono _ _ _ _ _ _ _ _ _ _ N1 (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hc Hvi)). }
    (* entry and exit touch no block older than nl *)
    assert (Ka : forall b ch z, Plt b nl -> Mem.load ch m1 b z = Mem.load ch m b z).
    { intros b ch z L. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (av_unchanged_on ge (fun _ _ => True) _ _ _ _ _ Hav)); [ exact (Plt_Ple_trans _ _ _ L Hnl) | intros; exact I ]. }
    pose proof (Snd0 Hbp (HQ _ Ka)) as Snd1. clear Snd0.
    destruct (CamFootSound.cf_wrap ge ch_FP ch_pins cb co cf_SZ nl HG (fun x c H => proj1 (ch_pin_off x c H)) (fun x _ b _ Q => Hgcb x b Q) XP2 AI
      (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl)) f vargs m e1 le1 m1 m2 _ vres m3 rc Hentry Hor Hfree S0
      (fun S1 => match Snd1 K1 HP1 S1 with conj A (conj B (conj D _)) => conj A (conj B D) end)) as (F & S' & V).
    assert (S1 : St m1).
    { split; [ | exact (Ple_trans _ _ _ Hnl N1) ].
      exact (CamFootSound.pins_unch ge ch_FP ch_pins cb co cf_SZ nl HG (fun x c H => proj1 (ch_pin_off x c H)) (fun x _ b _ Q => Hgcb x b Q) AI
        (ch_HInv lp cb co Hgcb nl HG cf_SZ ch_pins (or_intror eq_refl)) _ _ HP Hnl (av_unchanged_on _ _ _ _ _ _ _ Hav)). }
    destruct (Snd1 K1 HP1 S1) as (_ & (_ & Nl2) & _ & Fk & D).
    assert (Kf : forall b ch z, Plt b nl -> Mem.load ch m3 b z = Mem.load ch m2 b z).
    { intros b ch z L. refine (Mem.load_unchanged_on_1 (fun b0 _ => Plt b0 nl) _ _ _ _ _ _ _ _); [ | exact (Plt_Ple_trans _ _ _ L Nl2) | intros; exact L ].
      apply (free_list_unchanged_on _ _ _ _ Hfree). intros b0 lo hi i Hin _ Q.
      destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He). destruct (Hblk _ _ _ He) as (B1 & _).
      exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q (Ple_trans _ _ _ Hnl B1))). }
    refine (conj F (conj S' (conj V (conj _ _)))).
    - split. 2: { refine (Mem.unchanged_on_trans _ _ _ _ (av_unchanged_on ge _ _ _ _ _ _ Hav) (Mem.unchanged_on_trans _ _ _ _ (proj2 Fk) _)).
        apply (free_list_unchanged_on _ _ _ _ Hfree). intros b0 lo hi i Hin _ Q. destruct (boe_inv ge _ _ _ _ Hin) as (id & ty & He). destruct (Hblk _ _ _ He) as (B1 & _).
        exact (Plt_strict _ (Plt_Ple_trans _ _ _ (HG _ _ Q) (Ple_trans _ _ _ Hnl B1))). }
      destruct Fk as (Fk & _). intros bf f0 S L. rewrite <- (Ka bf _ _ (HG _ _ S)) in L. destruct (Fk bf f0 S L) as (f1 & L1 & Q). exists f1. rewrite (Kf bf _ _ (HG _ _ S)). auto.
    - refine (HD m1 m2 Ka Kf _). match type of Hor with outcome_result_value ?o _ _ _ => destruct o end; cbn [outcome_result_value] in *; try contradiction; exact D.
  Qed.
  Lemma EF_old : forall x m m1 m2 m3, olds m m1 -> olds m2 m3 -> EF x m1 m2 -> EF x m m3.
  Proof.
    intros u m m1 m2 m3 Ka Kf (E1 & E2 & E3 & E4 & E5 & E6).
    assert (Zk : forall z id, zk z id m1 m2 -> zk z id m m3).
    { intros z id Q. unfold zk, gkeep in *. destruct z; intros b Sb; rewrite (Kf b _ _ (HG _ _ Sb)); [ | rewrite <- (Ka b _ _ (HG _ _ Sb)) ]; exact (Q b Sb). }
    unfold EF, gkeep in *. split; [ | split; [ | split; [ | split; [ exact (Zk _ _ E4) | split; [ exact (Zk _ _ E5) | intros b Sb; rewrite (Kf b _ _ (HG _ _ Sb)), <- (Ka b _ _ (HG _ _ Sb)); exact (E6 b Sb) ] ] ] ] ].
    + rewrite (Kf cb) by exact Hcbnl. rewrite <- (Ka cb) by exact Hcbnl. exact E1.
    + destruct (e_tim u); intros b Sb; rewrite (Kf b _ _ (HG _ _ Sb)); [ | rewrite <- (Ka b _ _ (HG _ _ Sb)) ]; exact (E2 b Sb).
    + destruct (e_ts u).
      * intros bb f0 Sb L. rewrite (Kf bb _ _ (HG _ _ Sb)). rewrite <- (Ka bb _ _ (HG _ _ Sb)) in L. exact (E3 bb f0 Sb L).
      * intros b Sb. rewrite (Kf b _ _ (HG _ _ Sb)), <- (Ka b _ _ (HG _ _ Sb)). exact (E3 b Sb).
  Qed.
  Lemma body_gen : forall f pcs rc lv tc l (Q0 : mem -> Prop), lv = map fst (fn_vars f) -> fpar_ok tc (map fst (fn_params f)) pcs = true ->
    (forall e le m t le' m' out, exec_stmt function_entry2 ge e le m (fn_body f) t le' m' out -> Q0 m -> KEIL m lv e -> KTP m tc le -> St m ->
      FR XP2 m m' /\ St m' /\ out_ok m' rc out /\ FK m m' /\ match out with Out_normal | Out_return _ => exists x, In x l /\ EF x m m' | _ => True end) ->
    forall m vargs t m3 vres, eval_funcall function_entry2 ge m (Internal f) vargs t m3 vres -> Forall2 (vokm m) pcs vargs -> St m ->
    (forall m1, (forall b ch z, Plt b nl -> Mem.load ch m1 b z = Mem.load ch m b z) -> Q0 m1) ->
    FR XP2 m m3 /\ St m3 /\ vokm m3 rc vres /\ FK m m3 /\ exists x, In x l /\ EF x m m3.
  Proof.
    intros f pcs rc lv tc l Q0 Elv Hpar Hb m vargs t m3 vres X Hva S0 HQ.
    refine (body_rel f pcs rc lv tc Q0 (fun a b => exists x, In x l /\ EF x a b) Elv Hpar m vargs t m3 vres X Hva S0 HQ _ (fun e le m0 t0 le' m' out Xb _ => Hb e le m0 t0 le' m' out Xb)).
    intros m1 m2 Ka Kf (x & Ix & E). exists x. exact (conj Ix (EF_old x _ _ _ _ Ka Kf E)).
  Qed.
  Lemma ef_body_sound : forall ce t2 s f l, CEok ce -> TG t2 -> ef_body ce t2 s f = Some l -> fsd (Internal f) s l.
  Proof.
    intros ce t2 [pcs rc] f l Hce Ht H m vargs t m3 vres X Hva S0. unfold ef_body in H. cbn [fst snd] in H, Hva |- *.
    destruct (fpar_ok _ (map fst (fn_params f)) pcs) eqn:Hpar; [ | discriminate H ]. destruct (Nat.eqb _ _); [ | discriminate H ]. cbn [andb] in H.
    destruct (es ce _ _ rc t2 (fn_body f)) as [x|] eqn:Ex; [ | discriminate H ]. injection H as <-.
    refine (body_gen f pcs rc _ _ _ (fun _ => True) eq_refl Hpar _ m vargs t m3 vres X Hva S0 (fun _ _ => I)).
    intros e le m0 t0 le' m' out Xb _ K P S1. destruct (proj1 (es_sound ce _ _ rc t2 Hce Ht) _ _ Ex _ _ _ _ _ _ _ Xb K P S1) as (F & S' & _ & O & Fk & D).
    refine (conj F (conj S' (conj O (conj Fk _)))). unfold did in D. destruct out; cbn [pick] in D; auto; destruct D as (u & Iu & Eu); exists u; (split; [ | exact Eu ]);
      [ apply un_l | apply un_r ]; exact Iu.
  Qed.
  Lemma ef_ent_sound : forall t2 g i s l b fd, TG t2 -> ef_ent t2 (g, i, s) = Some l -> Genv.find_symbol ge g = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fsd fd s l.
  Proof.
    intros t2 g i s l b fd Ht H S F. unfold ef_ent in H. destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate H ].
    destruct ((prog_defmap p) ! g) as [[[f|ef]|v]|] eqn:Edm; try discriminate H. rewrite (find_int p i g f b fd Hn Edm S F).
    apply (ef_body_sound (prog_comp_env p) t2 s f l); [ | exact Ht | exact H ].
    intros id c Hc. exact (linkorder_comp_env_extends lp p id c (cfLO lp H12 i p Hn) Hc).
  Qed.
  Lemma ef_chk_sound : forall t, ef_chk t = true -> TG t.
  Proof.
    induction t as [| [x [s l]] t IH]; intros H; [ intros g s l Q; discriminate Q | ]. cbn [ef_chk] in H. apply andb_prop in H as (H1 & H2). specialize (IH H1).
    intros g s0 l0 Q b fd S F. unfold et_find in Q. cbn [find fst] in Q. destruct (Pos.eqb_spec x g) as [-> | N]; [ | exact (IH g s0 l0 Q b fd S F) ].
    injection Q as <- <-. destruct (find (fun e : positive * nat * fsig => Pos.eqb (fst (fst e)) g) ef_live) as [[[y i] s1]|]; [ | discriminate H2 ]. destruct (ef_ent t (g, i, s)) as [l'|] eqn:E; [ | discriminate H2 ].
    unfold eff_same in H2. destruct (list_eq_dec eff_eq l l') as [-> | ]; [ | discriminate H2 ]. exact (ef_ent_sound t g i s l' b fd IH E S F).
  Qed.
  (* THE RESULT *)
  Theorem ef_sound : TG ef_tab.
  Proof. exact (ef_chk_sound ef_tab ef_tab_ok). Qed.
End EFF.
