(* ====================================================================== *)
(* StCan (GOAL 2): the object dispatcher's first call, the real           *)
(* check_common_object_cancels, PROVED (StatSplit.obj_cancel_row).        *)
(*                                                                        *)
(* As MvCan does for the moving group: the body is walked on the link     *)
(* once per live action label, from two more start facts, INPUT_SQUISHED  *)
(* clear and the water-plunge test false (here against a float,           *)
(* (f32) (waterLevel - 100)).  What is left is the low-health branch, to  *)
(* ACT_STANDING_DEATH.                                                    *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Relations Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs
  Ctypes Ctypesdefs Cop Clight ClightBigstep Linking.
From SM64.Generated Require mario mario_actions_object level_update.
From SM64.Proofs Require Import Interp.SymExec2 Interp.LinkGenv MarioModel.LinkedTwelve
  MarioModel.OsDmaFloor HeightInvariant HeightMoveCatalog WMotRLevel RealFrameLinked AirborneSurface.
From SM64.Proofs.WMotRRequiresA Require Import FpuFloor ExtInert FfWorld FrameSplit AirSplit AirXc AirRun AirSum
  FfRun KbRun WithGe MvKeep KbRow MovSplit StatSplit MvRun MvJoin ProRows.
Import ListNotations.

Definition ocnpcx : list fact :=
  [Fbits (Sinit RM 2 Mint16unsigned) (Int.repr 64);
   Fbool (Sbinop Olt (Sinit RM 64 Mfloat32) tfloat
            (Scast (Sbinop Osub (Sinit RM 118 Mint16signed) tshort (Sconst (Vint (Int.repr 100))) tint) tint tfloat) tfloat) tint false].

Definition ocn_walk : bool :=
  with_ge ge12 false (fun g => forallb (fun nf : Z * ident =>
    match mv_run None ocnpcx mergeS (fst nf) g OBJ.f_check_common_object_cancels with
    | Some cs => forallb (mvk_okS true (fst nf) g) cs
    | None => false end) obj_case_list).

(* vm_cast_no_check: the kernel computes the walks once, at Qed *)
Lemma ocncheck12 : ocn_walk = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma ocn_walk_in : forall n f, In (n, f) obj_case_list ->
  mv_walkX None ocnpcx true mergeS n OBJ.f_check_common_object_cancels = true.
Proof.
  pose proof ocncheck12 as H. unfold ocn_walk, mv_walkX, with_ge in *. intros n f I.
  destruct ge12 as [g |]; [| discriminate H].
  exact (proj1 (forallb_forall _ _) H _ I).
Qed.

Lemma ocn_labels : forall n f, In (n, f) obj_case_list ->
  (forall st, mode_of_action (Int.repr n) st = M_Ground) /\ Int.repr n <> ACT_LEDGE_GRAB
  /\ Int.eq (Int.repr n) (Int.repr SB_ACT) = false.
Proof.
  intros n f I. rewrite obj_case_list_eq in I. cbn [In] in I.
  repeat (destruct I as [I | I]; [injection I as <- _;
    split; [intros st; unfold mode_of_action, roll_prep; vm_compute; reflexivity
           | split; [vm_compute; discriminate | vm_compute; reflexivity]] |]).
  destruct I.
Qed.

Lemma dm_ocn : (prog_defmap OBJ.prog) ! OBJ._check_common_object_cancels
  = Some (Gfun (Internal OBJ.f_check_common_object_cancels)).
Proof. vm_compute. reflexivity. Qed.

(* a walk without helpers (MvRun.jhelp).  A lemma: solved by a tactic inside
   the row's term, the term's elaboration does not end *)
Lemma ocn_no_help : forall js, @None jhelp = Some js -> jhelp_ok js.
Proof. intros js E. discriminate E. Qed.

Lemma wl_fo : FrameSplit.mario_fo mario._MarioState mario._waterLevel = Some (118, Full).
Proof. vm_compute. reflexivity. Qed.

Section CAN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Local Notation G := (globalenv lp).
Hypothesis Hdma : os_dma_floor.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variable MWF : mem -> Prop.

Lemma ocn_start : forall m gp E c0, read_cells bm m c0 -> budget_ok c0 -> fresh bm m ->
  e_blk E RM = bm -> e_base E RM = Ptrofs.zero ->
  (exists inp, Mem.load Mint16unsigned m bm 2 = Some (Vint inp)) ->
  forall f, In f ocnpcx -> fact_holds G (R0F G) m (ufF G m gp) E f.
Proof.
  intros m gp E c0 RC Hb Hfr EB EZ (inp & Li) f I.
  pose proof (fresh_inputs _ _ Hfr) as (WL & INP).
  pose proof RC as (_ & _ & _ & Ly & _).
  destruct Hb as ((Fy & _ & _ & Hy0 & _) & _).
  destruct I as [<- | [<- | []]]; cbn [fact_holds].
  - exists inp. cbn [den]. unfold addr. rewrite EZ, EB, Ptrofs.unsigned_zero, Z.add_0_l. split; [exact Li | exact (proj1 (INP _ Li))].
  - exists (Vint Int.zero). cbn [den]. unfold addr. rewrite EZ, EB, Ptrofs.unsigned_zero, !Z.add_0_l.
    change (Mem.load Mfloat32 m bm 64) with (Mem.load Mfloat32 m bm OFS_POSY). rewrite Ly.
    change (Mem.load Mint16signed m bm 118) with (Mem.load Mint16signed m bm WL_OFF). rewrite WL.
    split; [| reflexivity].
    change (Some (Val.of_bool (Float32.cmp Clt (c_posy c0)
              (Float32.of_int (Int.sub (Int.repr (-11000)) (Int.repr 100))))) = Some (Vint Int.zero)).
    rewrite (plunge_false _ Fy Hy0). reflexivity.
Qed.

Theorem obj_cancel_proved : obj_cancel_row lp bm MWF.
Proof.
  intros fd v Hr m t m' vr c Hok Hw (Hmarg & (n & f & Hin & Hact) & Hfr) Hok' Hc Hb Hev.
  pose proof (resolve_pin_fd lp _ _ _ _ (linked12_LO_obj lp H12) dm_ocn Hr) as ->.
  (* the pointer: the plunge test reads through it *)
  assert (EVV : v = Vptr bm Ptrofs.zero).
  { destruct (fc_entry G m OBJ.f_check_common_object_cancels [v] t m' vr eq_refl Hev) as (le0 & le' & t' & out & Hbind & H).
    assert (Hle : le0 ! MOV._m = Some v).
    { change (fn_params OBJ.f_check_common_object_cancels) with [(MOV._m, tyMSp)] in Hbind.
      cbn [bind_parameter_temps] in Hbind. injection Hbind as <-. apply PTree.gss. }
    unfold OBJ.f_check_common_object_cancels in H. cbn [fn_body] in H.
    (* the first statement reads m->waterLevel *)
    assert (K : forall s0 t0 le2 m2 out2, exec_stmt function_entry2 G empty_env le0 m
        (Ssequence (Sset OBJ._t'7 (Efield (Ederef (Etempvar OBJ._m tyMSp) (Tstruct mario._MarioState noattr))
                                    mario._waterLevel tshort)) s0) t0 le2 m2 out2 -> v = Vptr bm Ptrofs.zero).
    { intros s0 t0 le2 m2 out2 Hx. apply (seq_set_inv lp) in Hx as (vw & Ew & _).
      exact (proj1 (ev_fld lp H12 bm OBJ._m le0 m v mario._waterLevel tshort Mint16signed 118 vw Hle
                      Hmarg wl_fo ltac:(lia) eq_refl Ew)). }
    apply seq_inv in H as [(t1 & le1 & m1 & t2 & H1 & _) | (t1 & H1 & _)]; exact (K _ _ _ _ _ H1). }
  subst v. destruct Hok as (Vm & _).
  assert (NS : MarioFoot.nostop n = true)
    by exact (proj1 (forallb_forall (fun x => MarioFoot.nostop (fst x)) obj_case_list) ltac:(vm_compute; reflexivity) _ Hin).
  destruct (ocn_labels n f Hin) as (Hg & Hnl & Hsb).
  assert (NX : forall f0, In f0 ocnpcx -> fact_nlt NBF f0).
  { intros f0 [<- | [<- | []]]; cbn [fact_nlt nlt]; repeat split; unfold Plt, NBF, RM; reflexivity. }
  destruct (kb_rowT lp H12 bm Hbm n OBJ.f_check_common_object_cancels _ (incl_refl _) ocnpcx true ocn_start False
              (mv_kfinal lp H12 Hdma Hsq Hsqf None mergeS n _ ocnpcx true NX ocn_no_help (ocn_walk_in n f Hin) Hg Hnl)
              (or_introl Hsb) m t m' vr c Vm Hw Hc Hb Hact Hfr Hev NS) as ((K & W & C) & [X | F] & _).
  - discriminate X.
  - exact (conj K (conj W (conj C F))).
Qed.
End CAN.
