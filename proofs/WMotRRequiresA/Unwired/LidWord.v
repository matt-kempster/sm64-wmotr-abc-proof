(* LidWord.v -- the lid's init and loop as rows of LidRow; an unlocked lid's init is OpenRow.open_ok.                             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script level_update mario obj_behaviors.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve MWFReal CensusV2 SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjLoop ClearKeep BhvStep FpuFloor FpuValue PollKeep HoldTer NvTab RedRoom SurfXf.
From SM64.Proofs.WMotRRequiresA Require LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk LidPi LidTurn LidRow LidEnt LidLoop LidStay LidOpen OpenRow.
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
Lemma w_ul : forall m, LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l m -> LidStep.unl_ok G (LidHold.v_unl v) m.
Proof using H12 CT.
  clear - H12 CT. intros m HA. destruct CT.
  assert (Un : forall mm, SurfXf.fr (LidStep.Ro pool oo (LidReal.Qs lp)) m mm -> LidStep.unl_ok G (LidHold.v_unl v) mm) by (eapply LidUpd.am_unl; eassumption).
  exact (Un m (SurfXf.fr_refl _ _)).
Qed.
Lemma w_sp : forall m, LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l m -> forall mx vx ms, mx = m -> Mem.load Mint32 mx bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  LidStep.spawn G pool oo mx vx ms -> LidStep.sp_ok pool bco oo vx ms.
Proof using H12 CT. clear - H12 CT. intros m HA. destruct CT. eapply LidUpd.am_sp; eassumption. Qed.
(* the unlocked lid's init: a cannon spawned at the lid's home, then the lid's action 3 and flags 0 *)
Lemma w_open : LidHold.v_unl v = true -> forall m m1 st, LidUpd.Am lp pool la bco PB no so bcc k0 m0 rs l m -> J0 m -> ((v_i st0 <= 4)%nat -> OW.lid_home m pool oo) ->
  In st vm_tab -> BhvStep.vmc G bcc pool oo m st -> LidOpen.ini G m m1 -> J0 m1 /\ (OW.lid_home m pool oo -> OW.lid_home m1 pool oo).
Proof using All.
  intros Un m m1 st HA J H I V Hi. pose proof w_d as Wd. pose proof w_r as Wr. pose proof w_i as Wi. pose proof w_co as Wo. pose proof w_cc as Wc. pose proof w_k as Wk.
  pose proof (w_ul m HA) as Ul. rewrite Un in Ul. pose proof (w_sp m HA) as Sp.
  destruct (OpenRow.open_ok lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc pool la bco bcc Hp Hl Wo Wc k0 m0 st0 Wk rs Wr Wi Wd E0 Is0 m m1 st J H I V Ul Sp Hi) as (J1 & H1).
  exact (conj J1 (fun _ => H1)).
Qed.
End W.

Theorem nat_8 : LidRow.nat_row lp bm bc oc0 SafeB pool la 8 OB._bhv_cannon_closed_loop.
Proof using All.
  intros fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 bfn fd m t m1 vr Sf Ff HI J Hm (st & Ist & Vm) Ev.
  pose proof (w_nv fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 m _ bfn fd t m1 vr J LidLoop.loop_vt Sf Ff Ev) as Nv.
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) LidUpd.dm_lp _ _ Sf Ff) in Ev.
  destruct (LidStay.loop_keep lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT m t m1 vr HI Ev)
    as [(_ & ->) | [(_ & Q & U & R) | (_ & F & C & Ac & PK)]].
  - exact (conj J (fun h => h)).
  - exact (w_open fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 U m m1 st Q J Hm Ist Vm R).
  - refine (w_stay fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 m m1 J F (proj1 Nv) C (proj2 Nv) Ac _).
    intros L. refine (PK _). destruct (LE.word0 lp H12 pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT st0 I0 E0 V) as (O & [E | E]); rewrite E in O, L; [ exact O | lia ].
Qed.
Theorem nat_5 : LidRow.nat_row lp bm bc oc0 SafeB pool la 5 OB._bhv_cannon_closed_init.
Proof using All.
  intros fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT HA HP Ts Bd I0 E0 V X0 bfn fd m t m1 vr Sf Ff HI J Hm (st & Ist & Vm) Ev.
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) LidReal.dm_ini _ _ Sf Ff) in Ev.
  destruct (LidStay.init_keep lp H12 Hsq Hsv pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL CT m t m1 vr HI Ev) as [(_ & ->) | (Q & U & R)].
  - exact (conj J (fun h => h)).
  - exact (w_open fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL st0 CT (ex_intro _ st0 (conj eq_refl I0)) E0 U m m1 st Q J Hm Ist Vm R).
Qed.
End S.
