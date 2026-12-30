(* LidWord.v -- the lid's init and loop as rows of LidRow, from the init of an unlocked lid (open_row).                           *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script level_update mario obj_behaviors.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal CensusV2 SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjLoop ClearKeep BhvStep FpuFloor FpuValue PollKeep HoldTer NvTab RedRoom SurfXf.
From SM64.Proofs.WMotRRequiresA Require LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk LidPi LidTurn LidEnt LidLoop LidStay LidOpen.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module LE := LidEnt.
Module OB := obj_behaviors.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT bco bcc k0 m0 st0 := (LidTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 (XK k0 m0)).

(* LidRow.nat_row with the fact it lacks: an update begun at word 0 has set the lid's home (LidTurn.HJ).  Without it the row is
   false at word 5: JT's ghost is still at word 0 and pins the place only, and the init puts the cannon at the lid's home.    *)
Definition nat_rowH (i : nat) (f : ident) : Prop :=
  forall fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0,
  LE.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 2 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.LIDS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  forall bfn fd m t m1 vr, Genv.find_symbol G f = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL i m -> JT bco bcc k0 m0 st0 m ->
  ((v_i st0 <= 4)%nat -> OW.lid_home m pool (k0 * OW.OSZ)) ->
  eval_funcall function_entry2 G m fd [] t m1 vr ->
  JT bco bcc k0 m0 st0 m1 /\ (OW.lid_home m pool (k0 * OW.OSZ) -> OW.lid_home m1 pool (k0 * OW.OSZ)).
(* OPEN: the unlocked lid's init: a cannon spawned at the lid's home, then the lid's action 3 and flags 0 *)
Definition open_row : Prop :=
  forall fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0,
  LE.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL ->
  A m0 -> HoldTer.PW lp pool la m0 -> OW.tsa G m0 = false -> OW.ctrv G m0 + 2 <= OW.NS + OW.DS ->
  In st0 vm_tab -> v_s st0 = OW.LIDS -> BhvStep.Vo lp pool (k0 * OW.OSZ) m0 st0 -> XK k0 m0 m0 ->
  LidHold.v_unl v = true ->
  forall m m1, LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l m -> JT bco bcc k0 m0 st0 m -> ((v_i st0 <= 4)%nat -> OW.lid_home m pool (k0 * OW.OSZ)) ->
  LidOpen.ini G m m1 -> BhvStep.nvB (NvTab.PVr lp m) m m1 ->
  JT bco bcc k0 m0 st0 m1 /\ (OW.lid_home m pool (k0 * OW.OSZ) -> OW.lid_home m1 pool (k0 * OW.OSZ)).

Section W.
Variables (fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : LidHold.view) (l : LidHold.lid) (BL : block) (st0 : vst).
Hypothesis CT : LE.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL.
Hypothesis Is0 : exists s, s = st0 /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis E0 : v_s st0 = OW.LIDS.
Notation oo := (k0 * OW.OSZ).
Notation J0 := (JT bco bcc k0 m0 st0).
Lemma w_d : (List.length (v_k st0) <= 8)%nat.
Proof using Is0 E0. destruct Is0 as (s & E & I). rewrite <- E. exact (PollKeep.vm_depth s I). Qed.
Lemma w_r : OW.rings m0 pool la = Some rs.
Proof using CT. eapply LidView.vs_rings. eapply LE.c_v0. exact CT. Qed.
Lemma w_i : In k0 (nth 9 rs []).
Proof using CT. eapply LidView.vs_in. eapply LE.c_v0. exact CT. Qed.
Lemma w_co : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Proof using CT. eapply LE.c_co. exact CT. Qed.
Lemma w_cc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Proof using CT. eapply LE.c_cc. exact CT. Qed.
Lemma w_k : 0 <= k0 < OW.NSLOT.
Proof using CT. eapply LE.c_k. exact CT. Qed.
Lemma w_nv : forall m fid bfn fd t m1 vr, J0 m -> RedRoom.vt_has fid = true -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd nil t m1 vr -> BhvStep.nvB (NvTab.PVr lp m) m m1.
Proof using All.
  exact (LidLoop.nat_nv lp H12 bm bc oc0 SafeB Hbm Hbc pool la bco bcc Hp Hl w_co w_cc k0 m0 st0 w_k rs w_r w_i w_d E0 Is0 Hsq
    (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms)).
Qed.
Lemma w_stay : forall m m1, J0 m -> SurfXf.fr (LidStep.Ro pool oo (LidReal.Qs lp)) m m1 -> BhvStep.pback m m1 -> BhvStep.cur bco pool oo m1 -> BhvStep.nvC (NvTab.PVr lp m) m m1 -> LidLoop.act6 pool k0 m1 ->
  ((v_i st0 <= 4)%nat -> LidLoop.posk pool k0 m m1) -> J0 m1 /\ (OW.lid_home m pool oo -> OW.lid_home m1 pool oo).
Proof using All.
  exact (LidLoop.stay lp H12 bm bc oc0 SafeB Hbm Hbc pool la bco bcc Hp Hl w_co w_cc k0 m0 st0 w_k rs w_r w_i w_d E0 Is0 Hsq
    (TurnWalk.scr_s lp SafeB Hsyms) (NvTab.gsv_safe lp SafeB Hsyms)).
Qed.
End W.

Theorem nat_8 : open_row -> nat_rowH 8 OB._bhv_cannon_closed_loop.
Proof using All.
  intros HR fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 bfn fd m t m1 vr Sf Ff HI J Hm Ev.
  pose proof (w_nv fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 m _ bfn fd t m1 vr J LidLoop.loop_vt Sf Ff Ev) as Nv.
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) LidUpd.dm_lp _ _ Sf Ff) in Ev.
  destruct (LidStay.loop_keep lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT m t m1 vr HI Ev)
    as [(_ & ->) | [(_ & Q & U & R) | (_ & F & C & Ac & PK)]].
  - exact (conj J (fun h => h)).
  - exact (HR fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 U m m1 Q J Hm R Nv).
  - refine (w_stay fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 m m1 J F (proj1 Nv) C (proj2 Nv) Ac _).
    intros L. refine (PK _). destruct (LE.word0 lp H12 pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT st0 I0 E0 V) as (O & [E | E]); rewrite E in O, L; [ exact O | lia ].
Qed.
Theorem nat_5 : open_row -> nat_rowH 5 OB._bhv_cannon_closed_init.
Proof using All.
  intros HR fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 bfn fd m t m1 vr Sf Ff HI J Hm Ev.
  pose proof (w_nv fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 m _ bfn fd t m1 vr J LidLoop.init_vt Sf Ff Ev) as Nv.
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) LidReal.dm_ini _ _ Sf Ff) in Ev.
  destruct (LidStay.init_keep lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT m t m1 vr HI Ev) as [(_ & ->) | (Q & U & R)].
  - exact (conj J (fun h => h)).
  - exact (HR fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 U m m1 Q J Hm R Nv).
Qed.
End S.
