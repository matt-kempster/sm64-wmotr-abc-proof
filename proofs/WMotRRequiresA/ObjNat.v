(* ObjNat.v -- SinkTurn.DW over the calls of object_step that keep to the running slot (ObjFrame.self_tab_n, NativeVals.nat_tab and nx_tab). *)
From compcert Require Import Coqlib Integers Floats Values AST Clight ClightBigstep Memory Memdata Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld AnimData AnimWorld RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRows ObjExit ObjFamily ObjPhase PreKeep PostKeep PostWalk TailRun PollKeep BhvStep ClearKeep StepFree SlotHole ObjAnchor SlotMore FpuFloor NvTab SurfXf EnvSwap ObjFlags StoreKeeps CannonKeep.
From SM64.Proofs.WMotRRequiresA Require SpawnRow SinkSwap.
From SM64.Proofs.WMotRRequiresA Require ObjStep SlotUpd SlotMore MarioCouV MarioTail GeoVals BuddyFit BhvKeep NonTerWalk FieldWinCensus ObjFld LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_off.
Module SF := SinkSwap.SF.
Notation NoP := (fun _ : block => False).
Notation PH := PreKeep.PreHole.

From SM64.Proofs.WMotRRequiresA Require GsfrKeep SinkTurn LivesKeep ObjGlob ObjStepRun ObjStepGlb.
From SM64.Generated Require obj_behaviors.
From SM64.Proofs.WMotRRequiresA Require NativeVals ObjFrame ObjSelf SpawnNv.
Module OB := SM64.Generated.obj_behaviors.

Definition nx_tab : list NvTab.nent := [(OB._turn_obj_away_from_surface, 43%nat, false, true); (OB._turn_obj_away_from_steep_floor, 43%nat, false, true);
  (OB._calc_obj_friction, 43%nat, false, true); (OB._obj_update_pos_vel_xz, 43%nat, false, true)].
Definition vt1 : list NvTab.vent := NvTab.vt_of NvTab.vt0 NativeVals.nat_tab.
Definition vt2 : list NvTab.vent := NvTab.vt_of vt1 nx_tab.
Lemma nx_ok : NvTab.tab_ok NvTab.gsv vt1 nx_tab = true. Proof. vm_compute. reflexivity. Qed.
Definition kanys (ks : list ObjSelf.skind) : bool := forallb (fun k => match k with ObjSelf.KAny => true | _ => false end) ks.
Definition ent (T : list ObjFrame.s_cand) (V : list NvTab.vent) (f : ident) (n : nat) : bool := existsb (fun c => let '(g, i, ks) := c in Pos.eqb g f && Nat.eqb i 43 && Nat.eqb (length ks) n && kanys ks) T
  && existsb (fun e => let '(g, r, p) := e in Pos.eqb g f && p) V.
Lemma ent_ok : forall T V f n, ent T V f n = true -> exists i ks r, In (f, i, ks) T /\ kanys ks = true /\ length ks = n /\ In (f, r, true) V.
Proof.
  intros T V f n E. unfold ent in E. apply andb_prop in E as (E1 & E2).
  apply existsb_exists in E1 as (((g1 & i) & ks) & I1 & E1). apply andb_prop in E1 as (E1 & Ka). apply andb_prop in E1 as (E1 & El). apply andb_prop in E1 as (Eg & _).
  apply Pos.eqb_eq in Eg. subst g1. apply Nat.eqb_eq in El.
  apply existsb_exists in E2 as (((g2 & r) & p) & I2 & E2). apply andb_prop in E2 as (Eg & ->). apply Pos.eqb_eq in Eg. subst g2.
  exists i, ks, r. auto.
Qed.
Lemma nx_all : forallb (fun c => ent ObjFrame.self_tab_n vt2 (fst c) (snd c)) [(OB._turn_obj_away_from_steep_floor, 4%nat); (OB._obj_update_pos_vel_xz, 0%nat)] = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation Pobjc := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables (bco pool bcc : block) (k0 : Z).
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Hk0 : 0 <= k0 < ObjWorld.NSLOT.
Notation oo := (k0 * ObjWorld.OSZ).
Notation cur := (BhvStep.cur bco pool oo).
Notation Vo := (BhvStep.Vo lp pool oo).
(* the real script and its stand-in *)
Variables S0 Sd : ident.
Notation sd := {| v_s := Sd; v_i := 0%nat; v_k := [] |}.
Hypothesis Tsd : exists s, s = sd /\ In s vm_tab.   (* docs/coq-traps.md, vm_tab *)
Hypothesis Ssd : exists b, Genv.find_symbol G Sd = Some b.
Hypothesis P0 : SF.plain S0.
Hypothesis Pd : SF.plain Sd.
Hypothesis L0 : In S0 ObjWorld.live_bhvs.
Hypothesis Ld : In Sd ObjWorld.live_bhvs.
Hypothesis C12 : In S0 ObjCensus.live12 <-> In Sd ObjCensus.live12.
Hypothesis Cpb : In S0 ObjWorld.pbc_ids <-> In Sd ObjWorld.pbc_ids.
Hypothesis Nsk : ~ In Sd ObjWorld.sink_ids.
Hypothesis Nfl : ~ In Sd ObjWorld.flg_ids.
Variables (ls : list nat) (hd : val).
Notation XS := (ObjStep.XN lp (ObjStep.XR lp bm ls) hd pool k0).
Notation GR nb := (ObjRows.GR lp pool oo bcc nb).
Notation dwp := (SinkTurn.DW lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation GG := (SinkTurn.GG lp bm bc oc0 SafeB pool k0 Sd ls hd).
Notation INV nb := (ObjInv.INVk lp bm bc oc0 SafeB bco pool oo bcc sd nb XS sd).
Notation ghk := (SinkTurn.ghk lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd).
Notation sd_nf := (ObjStepRun.sd_nf Sd Pd).
Notation sd_tab := (ObjStepRun.sd_tab Sd Tsd).
Notation sd_nsp := (ObjStepRun.sd_nsp Sd Pd).
Notation sd_fam := (ObjStepRun.sd_fam Sd Ld Nsk).

Notation DWA l := (l lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k0 Hco Hp Hcc Hk0 S0 Sd Tsd Ssd P0 Pd L0 Ld C12 Cpb Nsk Nfl ls hd) (only parsing).
Notation scr_s := (ObjStep.scr_safe lp SafeB (sbs_bhv lp SafeB Hsyms)).
(* the real memory is load-closed in SafeB, and gMarioObject holds a slot *)
Lemma dw_lc : forall m, dwp m -> NvTab.LC lp m SafeB /\ forall S, NvTab.LC lp m S -> NvTab.RC3 lp S m.
Proof using All.
  intros m D. destruct (ghk m D) as (nb & g & L & Hcu & (HP & _) & (Hgn & U & NV) & Va).
  pose proof HP as ((_ & _ & HM) & _).
  assert (Hv : forall b, SafeB b -> Plt b (Mem.nextblock g)) by exact (mwf_real_safe_valid lp bm bc oc0 SafeB g HM).
  split.
  { apply (NvTab.lc_step lp g m SafeB (Ple_trans _ _ _ Hgn L) NV). split; [ exact (NvTab.gsv_safe lp SafeB Hsyms) | split; [ exact scr_s | split; [ exact Hv | ] ] ].
    intros b ofs b' o' Hb Lo. exact (mwf_real_chase_step lp bm bc oc0 SafeB g b ofs b' o' HM Hb Lo). }
  intros S (Sg & _ & Sv & Sc). assert (HR : SpawnNv.R7 S m) by (split; [ exact Sv | exact Sc ]). split; [ exact HR | ].
  intros x b Hx Hs. unfold CensusV2.mem_id, NvTab.cs in Hx. cbn [existsb] in Hx. rewrite orb_false_r in Hx. apply Pos.eqb_eq in Hx. subst x.
  assert (HPl : S pool).
  { apply (proj2 HR bco Ptrofs.zero pool (Ptrofs.repr oo)); [ | exact Hcu ]. apply (Sg BhvStep.BS._gCurrentObject bco); [ vm_compute; reflexivity | exact Hco ]. }
  split; [ exact (Plt_Ple_trans _ _ _ (Va _ b Hs) (Ple_trans _ _ _ Hgn L)) | ].
  destruct HP as (_ & _ & _ & _ & _ & How). destruct How as (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  change object_list_processor._gMarioObject with mario._gMarioObject in S5. rewrite Hs in S5. injection S5 as <-. rewrite Hp in S1. injection S1 as <-.
  destruct (ObjWorld.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & _ & Lo & _).
  assert (Nb : b <> bcc) by exact (ClearKeep.symne_b _ _ _ _ _ Hcc Hs ltac:(vm_compute; reflexivity)).
  assert (Np : b <> pool) by exact (ClearKeep.symne_b _ _ _ _ _ Hp Hs ltac:(vm_compute; reflexivity)).
  assert (Lm : Mem.load Mint32 m b 0 = Some (ObjWorld.slot_v pool k)).
  { rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (BhvStep.valid_of_load _ _ _ _ _ Lo)); [ exact Lo | ].
    intros i _. split; [ exact Nb | intros (E & _); exact (Np E) ]. }
  intros v Lv. rewrite Lm in Lv. injection Lv as <-. intros bb o1 E. injection E as <- _. exact HPl.
Qed.
Theorem dw_nat : forall f i ks r args m bf fd t m' v, dwp m -> In (f, i, ks) ObjFrame.self_tab_n -> kanys ks = true -> length args = length ks -> In (f, r, true) vt2 ->
  Genv.find_symbol G f = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd args t m' v -> dwp m'.
Proof using All.
  intros f i ks r args m bf fd t m' v D Hin Ka Le Hv S Ff Hev.
  assert (Ho : 0 <= oo <= 145312) by (clear -Hk0; unfold ObjWorld.OSZ, ObjWorld.NSLOT in *; lia).
  destruct (dw_lc m D) as (LC0 & RC). pose proof (SinkTurn.dw_cur lp bm bc oc0 SafeB bco pool bcc k0 Sd ls hd m D) as Hc.
  destruct (ghk m D) as (nb & g & L & _ & _ & (Hgn & _) & Va).
  assert (Vm : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (Va _ b Sb) (Ple_trans _ _ _ Hgn L))).
  apply (DWA ObjStepRun.dw_sfr m m' D).
  - refine (ObjFrame.obj_body_frame_x lp H12 Hsq pool bco (Ptrofs.repr oo) Hp Hco _ (Some ObjFrame.allow_n) ObjFrame.XBn (Mem.nextblock m) ObjFrame.self_tab_n ObjFrame.self_walk_ok_n
              f i ks bf fd m args t m' v Hin S Ff Hev _ Hc _).
    + change Ptrofs.max_unsigned with 4294967295. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). unfold ObjFrame.OSZ. lia.
    + clear -Ka Le. revert args Le. induction ks as [| k ks IH]; intros [| a args] Le; try discriminate Le; [ constructor | ].
      cbn [kanys forallb] in Ka. apply andb_prop in Ka as (K1 & K2). constructor; [ destruct k; try discriminate K1; exact I | exact (IH K2 args (eq_add_S _ _ Le)) ].
    + split; [ exact (Vm _ _ Hp) | ]. intros b0 [-> | (_ & Lt & _)]; [ exact (Vm _ _ Hco) | exact Lt ].
  - apply (NvTab.nvB_all lp m m' SafeB LC0). intros S1 HS. apply SpawnNv.NI_nvB.
    pose proof (NvTab.tab_sound lp H12 S1 NvTab.gsv (proj1 HS) NativeVals.nat_tab NvTab.vt0 (NvTab.vt0_good lp H12 Hsq S1) NativeVals.nat_tab_ok) as T0.
    pose proof (NvTab.tab_sound lp H12 S1 NvTab.gsv (proj1 HS) nx_tab vt1 T0 nx_ok) as T.
    exact (proj1 (T f r true Hv bf fd S Ff m m args t m' v Hev (fun E => ltac:(discriminate E)) (RC S1 HS) (SpawnNv.NI_refl S1 m))).
Qed.
Lemma dw_ent : forall f n args m bf fd t m' v, dwp m -> ent ObjFrame.self_tab_n vt2 f n = true -> length args = n ->
  Genv.find_symbol G f = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd args t m' v -> dwp m'.
Proof using All.
  intros f n args m bf fd t m' v D E Le S Ff Hev. destruct (ent_ok _ _ _ _ E) as (i & ks & r & I1 & Ka & El & I2).
  exact (dw_nat f i ks r args m bf fd t m' v D I1 Ka (eq_trans Le (eq_sym El)) I2 S Ff Hev).
Qed.
End S.
