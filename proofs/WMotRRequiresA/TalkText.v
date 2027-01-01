(* ======================================================================= *)
(* TalkText.v -- check_npc_talk and interact_text on the buddy, run for      *)
(* real.                                                                     *)
(*   cnt_wp     either he starts to talk (three stores, the push, WAIT) or   *)
(*              the push is all that happened                                *)
(*   it_wp      the same for interact_text, the buddy's subtype being NPC    *)
(* The push is a section parameter here (PUSH); TalkRun.push_run gives it.   *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require surface_collision mario interaction math_util.
From SM64.Proofs Require Import MarioModel.MathGeomGated MarioModel.MathBodies.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import FloorList CeilList TerrainSound.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FfWorld.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Generated Require level_update object_list_processor.
From SM64.Proofs.WMotRRequiresA Require CollSlots MarioFoot ObjWorld ObjKit AirXc MpiPush MpiText CtrCall FpuFloor InteractFoot.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlat WallOff HoldMore HoldKeep CopyHold WallStay SpawnStay StepCalls.
From SM64.Proofs.WMotRRequiresA Require Import SpawnRun TalkPush TalkRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Lemma wp_if_any : forall ge e c a b (Q : post) L m, wp ge e a Q L m -> wp ge e b Q L m -> wp ge e (Sifthenelse c a b) Q L m.
Proof. intros ge e c a b Q L m Ha Hb le t le' m' out A X. inv X. match goal with X : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ => destruct bb; [ exact (Ha _ _ _ _ _ A X) | exact (Hb _ _ _ _ _ A X) ] end. Qed.

Definition TALKED : int := Int.repr 32768.   (* INT_STATUS_INTERACTED = 1 << 15 *)
Definition M10 : float32 := Float32.neg (Float32.of_bits (Int.repr 1092616192)).

Section W.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcm : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Rcu : resolves_to ge mario._set_mario_action_cutscene mario.f_set_mario_action_cutscene.
Hypothesis Rsm : resolves_to ge INT._set_mario_action mario.f_set_mario_action.
Hypothesis Rmc : resolves_to ge INT._mario_can_talk INT.f_mario_can_talk.
Hypothesis Rmo : resolves_to ge INT._mario_obj_angle_to_object INT.f_mario_obj_angle_to_object.
Hypothesis Rcn : resolves_to ge INT._check_npc_talk INT.f_check_npc_talk.
Hypothesis Ha2 : forall va m v m', calls ge INT._atan2s va m v m' -> m' = m.
Notation evf := (eval_funcall function_entry2 ge).
Lemma res_i : forall g f, resolves_to ge g f -> forall b fd, Genv.find_symbol ge g = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal f.
Proof. intros g f R b fd S F. rewrite Genv.find_funct_find_funct_ptr in F. exact (R _ _ S F). Qed.

Ltac a1 := first [ lazymatch goal with
  | |- wp _ _ (Sset _ _) _ _ _ => apply wp_seta; intros ?; evs
  | |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if_any; evs end | stp ].

(* neither helper writes memory *)
Lemma mct_mem : forall m a b t m' vr, evf m (Internal INT.f_mario_can_talk) [a; b] t m' vr -> m' = m.
Proof using Hcenv.
  intros m a b t m' vr H. fstart INT.f_mario_can_talk. repeat a1; unfold Post; evs; repeat any1; reflexivity.
Qed.
Lemma moa_mem : forall m a b t m' vr, evf m (Internal INT.f_mario_obj_angle_to_object) [a; b] t m' vr -> m' = m.
Proof using Hcenv Ha2.
  intros m a b t m' vr H. fstart INT.f_mario_obj_angle_to_object.
  repeat lazymatch goal with |- wp _ _ (Scall _ _ _) _ _ _ => fail | |- _ => a1 end.
  eapply wp_call_ev; [ reflexivity | ]. intros le va _ _ w m1 C. apply Ha2 in C as ->. evs.
  repeat a1; unfold Post; evs; repeat any1; reflexivity.
Qed.

Variables (bm pool : block) (oo : Z).
Hypothesis Roo : 0 <= oo <= 900000.
(* before and after the push *)
Variables (P : mem -> Prop) (Q : mem -> mem -> Prop).
Hypothesis PUSH : forall m1 v m2, P m1 ->
  calls ge INT._push_mario_out_of_object [Vptr bm (Ptrofs.repr 0); Vptr pool (Ptrofs.repr oo); Vsingle M10] m1 v m2 -> Q m1 m2.

(* the buddy's status, m->interactObj, m->usedObj *)
Definition three_st (m m3 : mem) : Prop := exists m1 m2, Mem.store Mint32 m pool (oo + 308) (Vint TALKED) = Some m1
  /\ Mem.store Mint32 m1 bm 120 (Vptr pool (Ptrofs.repr oo)) = Some m2 /\ Mem.store Mint32 m2 bm 128 (Vptr pool (Ptrofs.repr oo)) = Some m3.
Definition T_out (m m' : mem) : Prop :=
  Q m m' \/ exists m3 m4, three_st m m3 /\ Q m3 m4 /\ fr (FSw bm) m4 m' /\ Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 4874))
    /\ Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr 0)).
Ltac icast := let v := fresh "v" in let E := fresh "E" in intros v E; match type of E with sem_cast (Vint ?i) _ _ _ = _ => change (Some (Vint i) = Some v) in E end; injection E as <-; evs.
Ltac pad := let v := fresh "v" in let E := fresh "E" in intros v E;
  match type of E with sem_unary_operation Oneg (Vsingle ?f) _ _ = _ => change (Some (Vsingle (Float32.neg f)) = Some v) in E end;
  injection E as <-; fold M10; evs; repeat fcast.
Theorem cnt_wp : forall m t m' vr, P m -> (forall m3, three_st m m3 -> P m3) ->
  evf m (Internal INT.f_check_npc_talk) [Vptr bm (Ptrofs.repr 0); Vptr pool (Ptrofs.repr oo)] t m' vr -> T_out m m'.
Proof using All.
  intros m t m' vr P0 P3 H. fstart INT.f_check_npc_talk.
  assert (LAST : forall L, fnd L INT._m = Some (Vptr bm (Ptrofs.repr 0)) -> fnd L INT._o = Some (Vptr pool (Ptrofs.repr oo)) ->
    wp ge empty_env (match fn_body INT.f_check_npc_talk with Ssequence _ s => s | s => s end) Post L m).
  { intros L K1 K2. unfold INT.f_check_npc_talk. cbn [fn_body]. stp. stp. rewrite K1, K2. evs. pad. intros v1 m1 C. apply (PUSH _ _ _ P0) in C.
    evs. stp. unfold Post. evs. repeat any1. left. exact C. }
  unfold INT.f_check_npc_talk in LAST. cbn [fn_body] in LAST.
  stp. stp. stp. apply wp_seta. intros ?. evs. apply wp_if_any; evs.
  2: { stp. stp. stp. apply LAST; reflexivity. }
  stp. stp. repeat any1. intros w5 m5 (b5 & fd5 & t5 & F1 & F2 & EV). rewrite (res_i _ _ Rmc _ _ F1 F2) in EV. apply mct_mem in EV as ->. clear F1 F2.
  evs. apply wp_seta. intros ?. evs. apply wp_if_any; evs; [ | stp; apply LAST; reflexivity ].
  stp. stp. stp. intros w6 m6 (b6 & fd6 & t6 & F1 & F2 & EV). rewrite (res_i _ _ Rmo _ _ F1 F2) in EV. apply moa_mem in EV as ->. clear F1 F2. evs.
  stp. apply wp_seta. intros ?. evs. apply wp_seta. intros ?. evs. stp.
  apply wp_if_any; evs.
  1: apply wp_seta; intros ?.
  2: stp.
  all: evs; apply wp_if_any; evs; [ | stp; apply LAST; reflexivity ].
  all: stp; stp; split; [ reflexivity | ]; intros w7 E7; change (Some (Vint TALKED) = Some w7) in E7; injection E7 as <-; evs;
    intros m1 S1; ofs S1; replace (oo + 136 + 0 + 4 * 43) with (oo + 308) in S1 by lia.
  all: stp; fpt ge Hcenv Hcm bm INT._m 120; evs; intros m2 S2; ofs S2.
  all: stp; fpt ge Hcenv Hcm bm INT._m 128; evs; intros m3 S3; ofs S3.
  all: assert (T3 : three_st m m3) by (exists m1, m2; auto).
  all: stp; stp; pad; intros v7 m4 C; apply (PUSH _ _ _ (P3 _ T3)) in C; evs.
  all: stp; stp; repeat icast; intros w8 m8 (b8 & fd8 & t8 & F1 & F2 & EV); rewrite (res_i _ _ Rsm _ _ F1 F2) in EV; clear F1 F2.
  all: apply (wait_sma ge Hcenv Hcm Rcu bm) in EV as (E1 & E2 & E3); evs; stp; unfold Post; evs; repeat any1.
  all: right; exists m3, m4; auto.
Qed.

Ltac bvu := let b := fresh "b" in let E := fresh "E" in intros b E;
  match type of E with bool_val (Vint ?i) _ _ = _ => change (Some (negb (Int.eq i Int.zero)) = Some b) in E end; injection E as <-; try change (Int.eq Int.zero Int.zero) with true; cbn [negb].
(* the buddy's subtype: NPC, not SIGN (HoldMore.bud_type) *)
Theorem it_wp : forall m ty s0 t m' vr, P m -> (forall m3, three_st m m3 -> P m3) ->
  Mem.load Mint32 m pool (oo + 400) = Some (Vint s0) -> Int.eq (Int.and s0 NPC) Int.zero = false -> Int.and s0 SIGN = Int.zero ->
  evf m (Internal INT.f_interact_text) [Vptr bm (Ptrofs.repr 0); ty; Vptr pool (Ptrofs.repr oo)] t m' vr -> T_out m m'.
Proof using All.
  intros m ty s0 t m' vr P0 P3 L0 N1 N2 H. fstart INT.f_interact_text.
  assert (SUB : forall v, Mem.load Mint32 m pool (u (padd (padd (padd (Ptrofs.repr oo) 136) 0) (4 * Int.signed (Int.repr 66)))) = Some v -> v = Vint s0).
  { intros v E. ofs E. replace (oo + 136 + 0 + 4 * 66) with (oo + 400) in E by lia. congruence. }
  stp. stp. stp. stp. stp. intros w1 E1. apply SUB in E1 as ->. evs. stp.
  intros v1 E1. change (Some (Vint (Int.and s0 SIGN)) = Some v1) in E1. injection E1 as <-. rewrite N2. evs.
  bvu. stp. stp. intros w2 E2. apply SUB in E2 as ->. evs. stp.
  intros v2 E2. change (Some (Vint (Int.and s0 NPC)) = Some v2) in E2. injection E2 as <-. evs.
  bvu. rewrite N1. cbn [negb].
  stp. stp. intros w3 m3 (b3 & fd3 & t3 & F1 & F2 & EV). rewrite (res_i _ _ Rcn _ _ F1 F2) in EV. apply (cnt_wp _ _ _ _ P0 P3) in EV. clear F1 F2.
  evs. apply wp_seta. intros ?. evs. stp. unfold Post. evs. repeat any1. exact EV.
Qed.
End W.

(* ---- the real program ---- *)
Section LINK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation LOs := (linked12_LO_surf lp H12).
Notation LOma := (linked12_LO_mario lp H12).
Notation LOi := (linked12_LO_int lp H12).
Notation LOu := (linked12_LO_math lp H12).
Variables (bm pool : block) (k km : Z).
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hpb : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Rk : 0 <= k < 240.
Hypothesis Rm : 0 <= km < 240.
Hypothesis Nk : k <> km.

Lemma cenv_sl : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. intros id co Hc. refine (linkorder_comp_env_extends lp _ id co _ Hc). exact (ObjKit.oLO lp H12 31 SL.prog eq_refl). Qed.
Lemma cenv_ma : forall id co, (prog_comp_env mario.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. intros id co Hc. exact (linkorder_comp_env_extends lp _ id co LOma Hc). Qed.
Lemma cenv_in : forall id co, (prog_comp_env INT.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. intros id co Hc. exact (linkorder_comp_env_extends lp _ id co LOi Hc). Qed.
Lemma sq_calls : forall va m v m', calls G INT._sqrtf va m v m' -> m' = m.
Proof. intros va m v m' (b & fd & t & Hs & Hff & Hev). exact (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t m' v Hs Hff Hev). Qed.
Lemma a2_calls : forall va m v m', calls G INT._atan2s va m v m' -> m' = m.
Proof.
  intros va m v m' (b & fd & t & Hs & Hff & Hev). rewrite (res_i G _ _ (AirXc.res_link lp _ _ _ LOu MpiPush.dm_a2I) _ _ Hs Hff) in Hev.
  exact (proj1 (atan2s_value_contract G (AirXc.res_link lp _ _ _ LOu AirXc.dm_al) _ _ _ _ _ Hev)).
Qed.
Lemma sym_neq : forall id b, Genv.find_symbol G id = Some b -> id <> level_update._gMarioStates -> b <> bm.
Proof. intros id b S N ->. exact (N (Genv.genv_vars_inj _ _ _ S Hbm)). Qed.
Lemma nst_bm : ~ is_static G bm.
Proof.
  intros (id & Hin & Hs). refine (sym_neq id bm Hs _ eq_refl). unfold ff_statics in Hin. cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | []]]]; intros E; vm_compute in E; discriminate E.
Qed.
Lemma pool_bm : pool <> bm.
Proof. apply (sym_neq _ _ Hpb). intros E. vm_compute in E. discriminate E. Qed.

(* what the push needs of the memory: Mario's cells, the buddy's cells, the walls of the strip *)
Record atb (x y z : float32) (m : mem) : Prop := {
  ab_w : world G bm m;
  ab_q : forall X Z lb, near X Z = true -> quiet G m X lb Z;
  ab_s : sine_ok G m;
  ab_x : Mem.load Mfloat32 m bm 60 = Some (Vsingle x);
  ab_y : Mem.load Mfloat32 m bm 64 = Some (Vsingle y);
  ab_z : Mem.load Mfloat32 m bm 68 = Some (Vsingle z);
  ab_o : Mem.load Mint32 m bm 136 = Some (Vptr pool (Ptrofs.repr (km * 608)));
  ab_r : exists r, Mem.load Mfloat32 m pool (k * 608 + 504) = Some (Vsingle r) /\ btw 0 100 r = true;
  ab_r2 : exists r, Mem.load Mfloat32 m pool (km * 608 + 504) = Some (Vsingle r) /\ btw 0 50 r = true;
  ab_bx : exists bx, Mem.load Mfloat32 m pool (k * 608 + 160) = Some (Vsingle bx) /\ feq bx 3684 = true;
  ab_bz : exists bz, Mem.load Mfloat32 m pool (k * 608 + 168) = Some (Vsingle bz) /\ feq bz 4660 = true;
  ab_h : btw (-8000) 8000 y = true }.
Definition pushed (x y z : float32) (m m' : mem) : Prop :=
  fr (FP G bm) m m' /\ Mem.load Mfloat32 m' bm 64 = Some (Vsingle y)
  /\ exists x' z', Mem.load Mfloat32 m' bm 60 = Some (Vsingle x') /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z')
     /\ (x' = x /\ z' = z \/ near x' z' = true).
Lemma m10_fin : fin (-10) (-10) M10.
Proof. apply feq_fin; [ lia | vm_compute; reflexivity ]. Qed.
Lemma rad_sum : forall r1 r2, btw 0 100 r1 = true -> btw 0 50 r2 = true -> fb 140 (Float32.add (Float32.add r1 r2) M10).
Proof.
  intros r1 r2 B1 B2. pose proof (btw_v 0 100 r1 ltac:(lia) ltac:(lia) B1) as F1. pose proof (btw_v 0 50 r2 ltac:(lia) ltac:(lia) B2) as F2.
  pose proof (add_fin 0 100 0 50 r1 r2 ltac:(lia) ltac:(lia) F1 F2) as F3.
  pose proof (add_fin (0 + 0) (100 + 50) (-10) (-10) _ M10 ltac:(lia) ltac:(lia) F3 m10_fin) as F4.
  destruct F4 as (F4 & L1 & L2). apply fb_fin. split; [ exact F4 | ].
  split; [ eapply Rle_trans; [ apply IZR_le | exact L1 ]; lia | eapply Rle_trans; [ exact L2 | apply IZR_le ]; lia ].
Qed.
Theorem push_lp : forall x y z m1 v m2, atb x y z m1 ->
  calls G INT._push_mario_out_of_object [Vptr bm (Ptrofs.repr 0); Vptr pool (Ptrofs.repr (k * 608)); Vsingle M10] m1 v m2 -> pushed x y z m1 m2.
Proof using All.
  intros x y z m1 v m2 A (b & fd & t & Hs & Hff & Hev).
  rewrite (res_i G _ _ (AirXc.res_link lp _ _ _ LOi MpiText.dm_push) _ _ Hs Hff) in Hev. clear Hs Hff.
  destruct A as [A1 A2 A3 A4 A5 A6 A7 (r1 & A8 & B8) (r2 & A9 & B9) (bx & A10 & B10) (bz & A11 & B11) A12].
  destruct (CtrCall.sym_ex lp _ mario._gSineTable LOu ltac:(vm_compute; reflexivity)) as (bs & Sbs).
  pose proof (CtrCall.sym_ex lp _ SC._gNumCalls LOs ltac:(vm_compute; reflexivity)) as Snc.
  eapply push_run with (ge := G) (oo := k * 608) (mo := km * 608) (bs := bs) (r1 := r1) (r2 := r2) (bx := bx) (bz := bz); [ .. | exact Hev ]; clear Hev;
    lazymatch goal with
    | |- cenv_has _ => exact (AirXc.cenv_has_link lp LOs)
    | |- forall id co, (prog_comp_env SL.prog) ! id = _ -> _ => exact cenv_sl
    | |- forall id co, (prog_comp_env mario.prog) ! id = _ -> _ => exact cenv_ma
    | |- forall id co, (prog_comp_env INT.prog) ! id = _ -> _ => exact cenv_in
    | |- resolves_to _ SC._find_wall_collisions_from_list _ => exact (AirXc.res_link lp _ _ _ LOs AirXc.dm_wfl)
    | |- resolves_to _ SC._find_wall_collisions _ => exact (AirXc.res_link lp _ _ _ LOs AirXc.dm_fw)
    | |- resolves_to _ INT._f32_find_wall_collision _ => exact (AirXc.res_link lp _ _ _ LOs MpiPush.dm_f32w)
    | |- resolves_to _ INT._find_floor _ => exact (AirXc.res_link lp _ _ _ LOs MpiPush.dm_ffI)
    | |- resolves_to _ mario._find_ceil _ => exact (AirXc.res_link lp _ _ _ LOs AirXc.dm_fc)
    | |- ffl_pinned _ => exact (AirXc.res_link lp _ _ _ LOs AirXc.dm_ffl)
    | |- fcl_pinned _ => exact (AirXc.res_link lp _ _ _ LOs AirXc.dm_fcl)
    | |- exists bn, _ => exact Snc
    | |- forall va m v m', calls _ INT._sqrtf _ _ _ _ -> _ => exact sq_calls
    | |- forall va m v m', calls _ INT._atan2s _ _ _ _ -> _ => exact a2_calls
    | |- ~ _ => exact nst_bm
    | |- fb _ _ => exact (rad_sum _ _ B8 B9)
    | |- _ <= _ <= _ => lia
    | |- _ => assumption end.
Qed.

(* the walls of the strip push nothing (HoldMore.walls_off) *)
Lemma strip_quiet : forall m v, walls_off G m v -> forall X Z lb, near X Z = true -> quiet G m X lb Z.
Proof.
  intros m v (W1 & _) X Z lb N. split; [ exact (near_grid _ _ N) | ]. exists C_STRIP. split; [ exact (near_cell _ _ N) | ].
  intros hd s y r H O _ Fy Fr Hr. exact (W1 hd s X y Z r H O N Fy Fr Hr).
Qed.
(* the searches' world is a fact of every frame-world memory *)
Theorem ffw_world : forall m, ffw G bm m -> world G bm m.
Proof using Hbm.
  intros m (NB & (d & F) & _). pose proof (ff_W _ _ _ _ F) as (_ & W2 & _ & W4 & _ & W6 & _).
  assert (LO : forall b, W G bm b -> Plt b (Genv.genv_next G)).
  { intros b [-> | (id & _ & S)]; [ exact (Genv.genv_symb_range _ _ Hbm) | exact (Genv.genv_symb_range _ _ S) ]. }
  assert (HI : forall b, Ple (Genv.genv_next G) b -> ~ W G bm b) by (intros b P X; apply LO in X; unfold Plt, Ple in *; lia).
  split.
  - intros b (id & _ & S). exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) NB).
  - intros id bp I S. destruct (W2 id bp I S) as (V & _ & N). split; [ exact V | ]. intros [E | E]; [ | exact (N E) ].
    refine (sym_neq id bp S _ E). intros ->. revert I. vm_compute. intros I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - intros hd P. pose proof (proj1 (W6 hd P)) as D. clear P. induction D as [ | bn on nx V O L D IH ]; [ constructor | ].
    apply wf_cons with nx; [ exact V | refine (HI _ _); unfold Plt, Ple in *; lia | exact L | exact IH ].
  - intros hd b o P O. destruct (W4 hd _ P O) as (b' & o' & E & V & _). injection E as <- <-. split; [ exact V | exact (HI _ (proj2 (W6 hd P) b o O)) ].
Qed.

(* ---- the three stores before the push ---- *)
Section THREE.
Variables m m3 : mem.
Hypothesis T : three_st bm pool (k * 608) m m3.
Lemma t3_ld : forall ch b z, (b = pool -> z + size_chunk ch <= k * 608 + 308 \/ k * 608 + 312 <= z) ->
  (b = bm -> z + size_chunk ch <= 120 \/ 132 <= z \/ 124 <= z /\ z + size_chunk ch <= 128) -> Mem.load ch m3 b z = Mem.load ch m b z.
Proof using All.
  intros ch b z A B. destruct T as (m1 & m2 & S1 & S2 & S3).
  rewrite (Mem.load_store_other _ _ _ _ _ _ S3), (Mem.load_store_other _ _ _ _ _ _ S2), (Mem.load_store_other _ _ _ _ _ _ S1); [ reflexivity | .. ];
    cbn [size_chunk]; match goal with |- ?x <> ?y \/ _ => destruct (eq_block x y) as [E | E]; [ right | left; exact E ] end; first [ specialize (A E); lia | specialize (B E); lia ].
Qed.
Lemma t3_nb : Mem.nextblock m3 = Mem.nextblock m.
Proof using All. destruct T as (m1 & m2 & S1 & S2 & S3). rewrite (Mem.nextblock_store _ _ _ _ _ _ S3), (Mem.nextblock_store _ _ _ _ _ _ S2). exact (Mem.nextblock_store _ _ _ _ _ _ S1). Qed.
Lemma t3_st : Mem.load Mint32 m3 pool (k * 608 + 308) = Some (Vint TALKED).
Proof using All.
  destruct T as (m1 & m2 & S1 & S2 & S3). pose proof pool_bm as N.
  rewrite (Mem.load_store_other _ _ _ _ _ _ S3), (Mem.load_store_other _ _ _ _ _ _ S2) by (left; exact N). exact (Mem.load_store_same _ _ _ _ _ _ S1).
Qed.
Lemma t3_us : Mem.load Mint32 m3 bm 128 = Some (Vptr pool (Ptrofs.repr (k * 608))).
Proof using All. destruct T as (m1 & m2 & S1 & S2 & S3). exact (Mem.load_store_same _ _ _ _ _ _ S3). Qed.
Lemma t3_io : Mem.load Mint32 m3 bm 120 = Some (Vptr pool (Ptrofs.repr (k * 608))).
Proof using All. destruct T as (m1 & m2 & S1 & S2 & S3). rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; cbn [size_chunk]; lia). exact (Mem.load_store_same _ _ _ _ _ _ S2). Qed.
Hypothesis FW : ffw G bm m.
Hypothesis LV : lvl_w G m.
Hypothesis Lo : Mem.load Mint32 m bm 136 = Some (Vptr pool (Ptrofs.repr (km * 608))).
Hypothesis TO : MarioFoot.touched m pool (Ptrofs.repr (km * 608)) k.
Lemma ukm : u (Ptrofs.repr (km * 608)) = km * 608.
Proof using All. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
Lemma t3_mf : @MarioFoot.MFzb True True G bm m m3.
Proof using All.
  pose proof ukm as U. pose proof pool_bm as Npb.
  assert (GL : forall id b ch z, Genv.find_symbol G id = Some b -> id <> level_update._gMarioStates -> id <> object_list_processor._gObjectPool ->
    Mem.load ch m3 b z = Mem.load ch m b z).
  { intros id b ch z S N1 N2. apply t3_ld; [ intros ->; exfalso; exact (N2 (Genv.genv_vars_inj _ _ _ S Hpb)) | intros E; exfalso; exact (sym_neq id b S N1 E) ]. }
  assert (GN : forall id b, Genv.find_symbol G id = Some b -> ~ Ple (Genv.genv_next G) b)
    by (intros id b S P; pose proof (Genv.genv_symb_range _ _ S); unfold Plt, Ple in *; lia).
  assert (L12 : Mem.load Mint32 m3 bm 12 = Mem.load Mint32 m bm 12)
    by (apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; cbn [size_chunk]; lia ]).
  apply (MarioFoot.mf_dynb G bm m m3 pool (Ptrofs.repr (km * 608)) FW LV); unfold MarioFoot.same; rewrite ?U.
  - rewrite t3_nb. apply Ple_refl.
  - exact Lo.
  - intros ch b z _ P. apply t3_ld; intros ->; exfalso; [ exact (GN _ _ Hpb P) | exact (GN _ _ Hbm P) ].
  - intros id b ch z I S. apply (GL id b ch z S); intros ->; revert I; apply MarioFoot.mf_not_in; vm_compute; reflexivity.
  - intros b S. left. apply (GL _ b _ _ S); intros E; vm_compute in E; discriminate E.
  - apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; change MARIOOBJ_OFF with 136; lia ].
  - apply t3_ld; [ intros _; change NUMCOLL_OFF with 118; cbn [size_chunk]; lia | intros E; exfalso; exact (Npb E) ].
  - intros i I. apply t3_ld; [ intros _; change COLL_OFF with 120; cbn [size_chunk]; lia | intros E; exfalso; exact (Npb E) ].
  - apply t3_ld; [ intros _; cbn [size_chunk]; lia | intros E; exfalso; exact (Npb E) ].
  - split; [ | intros _ a L _; left; rewrite <- L12; exact L ].
    intros _ a _ _. exists pool, (Ptrofs.repr (km * 608)), k. split; [ exact Rk | split; [ | exact t3_us ] ].
    rewrite <- Lo. apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; cbn [size_chunk]; change MARIOOBJ_OFF with 136; lia ].
  - intros _ j dd ch Rj _ I. pose proof (MarioFoot.mf_cells_in _ _ I) as B. apply t3_ld; [ intros _ | intros E; exfalso; exact (Npb E) ].
    destruct (Z.eq_dec j k) as [-> | Nj]; [ | lia ].
    unfold MarioFoot.mf_cells in I. cbn [In] in I. change O_POSY with 164 in I. change HITBOX_DOWN_OFF with 520 in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
  - intros _ j Rj _. destruct (Z.eq_dec j k) as [-> | Nj]; [ right; exact (conj TO (or_introl Logic.I)) | left ].
    change MarioFoot.MF_IST with 308. apply t3_ld; [ intros _; cbn [size_chunk]; lia | intros E; exfalso; exact (Npb E) ].
  - intros _ j dd ch Rj _ (B1 & B2 & B3). change MarioFoot.MF_IST with 308 in B3. apply t3_ld; [ intros _ | intros E; exfalso; exact (Npb E) ].
    destruct (Z.eq_dec j k) as [-> | Nj]; lia.
  - intros dd ch I. apply t3_ld; [ intros _ | intros E; exfalso; exact (Npb E) ].
    rewrite ?U. unfold FfKeepCheck.own_cells in I. cbn [In] in I.
    repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
  - apply MarioFoot.flg_same. intros b S. apply (GL _ b _ _ S); intros E; vm_compute in E; discriminate E.
  - apply MarioFoot.tnum_same. intros b S. apply (GL _ b _ _ S); intros E; vm_compute in E; discriminate E.
  - intros p mo z M I. change MARIOOBJ_OFF with 136 in M. rewrite Lo in M. injection M as <- <-. unfold MarioFoot.ST_CELLS in I. cbn [In] in I.
    destruct I as [<- | [<- | [<- | [<- | []]]]]; [ right; exists k; exact (conj Rk t3_io) | left | right; exists k; exact (conj Rk t3_us) | left ];
      (apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; cbn [size_chunk]; lia ]).
  - intros b S. split; apply (GL _ b _ _ S); intros E; vm_compute in E; discriminate E.
  - apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; change FFW_BODY with 152; cbn [size_chunk]; lia ].
Qed.
Lemma t3_atb : forall x y z, gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm 136 -> CollSlots.used_slot bm m -> atb x y z m -> atb x y z m3.
Proof using All.
  intros x y z GO US [A1 A2 A3 A4 A5 A6 A7 (r1 & A8 & B8) (r2 & A9 & B9) (bx & A10 & B10) (bz & A11 & B11) A12].
  assert (K : HK0 G m m3).
  { apply (mf_hk0 G bm m m3 km t3_mf US Rm GO). intros pb mo (S & g & Sg & L). unfold gl in GO. rewrite Sg, CM.load_eq, L, Lo in GO. injection GO as _ ->. reflexivity. }
  assert (N : Ple (Mem.nextblock m) (Mem.nextblock m3)) by (rewrite t3_nb; apply Ple_refl).
  pose proof pool_bm as Npb.
  assert (Lb : forall ch d w, d + size_chunk ch <= 120 \/ 132 <= d -> Mem.load ch m bm d = Some w -> Mem.load ch m3 bm d = Some w)
    by (intros ch d w R L; rewrite <- L; apply t3_ld; [ intros E; exfalso; exact (Npb (eq_sym E)) | intros _; lia ]).
  assert (Lp : forall ch d w, d + size_chunk ch <= k * 608 + 308 \/ k * 608 + 312 <= d -> Mem.load ch m pool d = Some w -> Mem.load ch m3 pool d = Some w)
    by (intros ch d w R L; rewrite <- L; apply t3_ld; [ intros _; exact R | intros E; exfalso; exact (Npb E) ]).
  split; try (apply Lb; [ cbn [size_chunk]; lia | assumption ]); try assumption.
  - exact (hk_world G bm m m3 K N A1).
  - intros X Z lb Nr. exact (hk_quiet G bm m m3 K N A1 X lb Z (A2 X Z lb Nr)).
  - intros b Sb. destruct (A3 b Sb) as (V & S1 & S2). split; [ unfold Mem.valid_block in *; rewrite t3_nb; exact V | ].
    assert (E : forall ch i, Mem.load ch m3 b i = Mem.load ch m b i).
    { intros ch i. apply t3_ld; intros E; exfalso.
      - rewrite E in Sb. pose proof (Genv.genv_vars_inj _ _ _ Sb Hpb) as Q. vm_compute in Q. discriminate Q.
      - refine (sym_neq _ b Sb _ E). intros Q. vm_compute in Q. discriminate Q. }
    destruct S2 as (S2 & S3 & S4). split; [ intros i v L; rewrite E in L; exact (S1 i v L) | rewrite !E; split; [ exact S2 | split; [ exact S3 | ] ] ].
    intros i f g Hi L1 L2. rewrite E in L1, L2. exact (S4 i f g Hi L1 L2).
  - exists r1. split; [ apply Lp; [ cbn [size_chunk]; lia | exact A8 ] | exact B8 ].
  - exists r2. split; [ apply Lp; [ cbn [size_chunk]; lia | exact A9 ] | exact B9 ].
  - exists bx. split; [ apply Lp; [ cbn [size_chunk]; lia | exact A10 ] | exact B10 ].
  - exists bz. split; [ apply Lp; [ cbn [size_chunk]; lia | exact A11 ] | exact B11 ].
Qed.
End THREE.

(* ---- interact_text on the buddy ---- *)
Lemma res_ma : forall id f, (prog_defmap mario.prog) ! id = Some (Gfun (Internal f)) -> resolves_to G id f.
Proof. intros id f D. exact (AirXc.res_link lp _ _ _ LOma D). Qed.
Lemma res_in : forall id f, (prog_defmap INT.prog) ! id = Some (Gfun (Internal f)) -> resolves_to G id f.
Proof. intros id f D. exact (AirXc.res_link lp _ _ _ LOi D). Qed.
(* his cells flags, action .. actionArg, pos, interactObj, usedObj; the statics; the buddy's status *)
Definition TK : reg := fun b i => b = bm /\ (4 <= i < 8 \/ 12 <= i < 32 \/ 60 <= i < 72 \/ 120 <= i < 124 \/ 128 <= i < 132)
  \/ is_static G b \/ b = pool /\ k * 608 + 308 <= i < k * 608 + 312.
Definition placed_at (x y z : float32) (m' : mem) : Prop := Mem.load Mfloat32 m' bm 64 = Some (Vsingle y)
  /\ exists x' z', Mem.load Mfloat32 m' bm 60 = Some (Vsingle x') /\ Mem.load Mfloat32 m' bm 68 = Some (Vsingle z')
     /\ (x' = x /\ z' = z \/ near x' z' = true).
Inductive told (x y z : float32) (m m' : mem) : Prop :=
  | t_push : pushed x y z m m' -> told x y z m m'
  | t_talk : fr TK m m' -> placed_at x y z m' -> Mem.load Mint32 m' pool (k * 608 + 308) = Some (Vint TALKED) ->
      Mem.load Mint32 m' bm 12 = Some (Vint (Int.repr 4874)) -> Mem.load Mint16unsigned m' bm 24 = Some (Vint (Int.repr 0)) -> told x y z m m'.
Lemma three_fr : forall m m3, three_st bm pool (k * 608) m m3 -> fr TK m m3.
Proof.
  intros m m3 (m1 & m2 & S1 & S2 & S3).
  eapply fr_trans; [ eapply fr_store; [ exact S1 | ] | eapply fr_trans; [ eapply fr_store; [ exact S2 | ] | eapply fr_store; [ exact S3 | ] ] ];
    cbn [size_chunk]; intros i Hi; unfold TK; [ right; right | left | left ]; (split; [ reflexivity | lia ]).
Qed.
Theorem text_run : forall x y z m ty s0 t m' vr, ffw G bm m -> lvl_w G m -> CollSlots.used_slot bm m ->
  gl G m Mint32 OLP._gMarioObject 0 = Mem.load Mint32 m bm 136 -> MarioFoot.touched m pool (Ptrofs.repr (km * 608)) k ->
  atb x y z m ->
  Mem.load Mint32 m pool (k * 608 + 400) = Some (Vint s0) -> Int.eq (Int.and s0 NPC) Int.zero = false -> Int.and s0 SIGN = Int.zero ->
  eval_funcall function_entry2 G m (Internal INT.f_interact_text) [Vptr bm (Ptrofs.repr 0); ty; Vptr pool (Ptrofs.repr (k * 608))] t m' vr ->
  told x y z m m'.
Proof using All.
  intros x y z m ty s0 t m' vr FW LV US GO TO A L0 N1 N2 H.
  assert (P3 : forall m3, three_st bm pool (k * 608) m m3 -> atb x y z m3) by (intros m3 T; exact (t3_atb m m3 T FW LV (ab_o _ _ _ _ A) TO x y z GO US A)).
  assert (R : 0 <= k * 608 <= 900000) by lia.
  pose proof (it_wp G cenv_sl cenv_ma (res_ma mario._set_mario_action_cutscene _ ltac:(vm_compute; reflexivity)) (res_ma INT._set_mario_action _ ltac:(vm_compute; reflexivity))
    (res_in _ _ MpiText.dm_mct) (res_in _ _ InteractFoot.dm_moa) (res_in _ _ MpiText.dm_cnt) a2_calls bm pool (k * 608) R (atb x y z) (pushed x y z)
    (push_lp x y z) m ty s0 t m' vr A P3 L0 N1 N2 H) as [Q | (m3 & m4 & T & (F4 & Y4 & x' & z' & X4 & Z4 & N4) & F5 & Ac & St)]; [ exact (t_push _ _ _ _ _ Q) | ].
  pose proof pool_bm as Npb. pose proof nst_bm as Nst.
  assert (Nps : ~ is_static G pool).
  { intros (id & Hin & Hs). pose proof (Genv.genv_vars_inj _ _ _ Hs Hpb) as E. subst id. unfold ff_statics in Hin. cbn [In] in Hin.
    destruct Hin as [E | [E | [E | []]]]; vm_compute in E; discriminate E. }
  assert (Kp : forall d v, d = 60 \/ d = 64 \/ d = 68 -> Mem.load Mfloat32 m4 bm d = Some v -> Mem.load Mfloat32 m' bm d = Some v).
  { intros d v D L. eapply fr_keep; [ exact F5 | exact L | ]. cbn [size_chunk]. intros i Hi (_ & J). lia. }
  apply t_talk; [ .. | exact Ac | exact St ].
  - eapply fr_trans; [ exact (three_fr _ _ T) | eapply fr_trans; [ eapply fr_impl; [ | exact F4 ] | eapply fr_impl; [ | exact F5 ] ] ].
    + intros b i _ [(-> & J) | J]; [ left; split; [ reflexivity | lia ] | right; left; exact J ].
    + intros b i _ (-> & J). left. split; [ reflexivity | lia ].
  - split; [ apply Kp; auto | exists x', z'; split; [ apply Kp; auto | split; [ apply Kp; auto | exact N4 ] ] ].
  - eapply fr_keep; [ exact F5 | eapply fr_keep; [ exact F4 | exact (t3_st m m3 T) | ] | ].
    + intros i _ [(E & _) | J]; [ exact (Npb E) | exact (Nps J) ].
    + intros i _ (E & _). exact (Npb E).
Qed.
End LINK.
