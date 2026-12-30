(* BuddyPc.v -- the pink Bob-omb Buddy's whole update keeps the invariant and the lists (buddy_pc).  BuddyRow says it as TurnRow.turn_nt; kept apart, for TurnRow's imports take 11 GB. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require object_list_processor level_update mario behavior_data.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked SpawnInit HeightInvariant.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM WMotRWorld ObjWorld ObjRing FpuValue.
From SM64.Proofs.WMotRRequiresA Require BhvStep FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import SurfXf LidHold LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyUpd BuddyTurn.
From SM64.Proofs.WMotRRequiresA Require NvTab BuddyPhi BuddyCut BuddyOw BuddyFit BuddyEnv StarKeep ObjLoop ClearKeep MarioSplice ObjExit FfWorld HoldMore LidPlace.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module BX := BhvStep.
Module OW := ObjWorld.

Section ROW.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV : sqrtf_value.
Hypothesis SS : FpuFloor.sqrtf_spec.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SpawnInit.SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Lemma runs_one : forall m pool k x y, OW.runs G pool m k x = true -> OW.runs G pool m k y = true -> x = y.
Proof.
  intros m pool k x y R1 R2. unfold OW.runs in *. destruct (OW.ld32 m pool (k * OW.OSZ + OW.O_CMD)) as [[| | | | | b o] |]; try discriminate R1.
  exact (Genv.genv_vars_inj G _ _ (OW.sym_is_sound _ _ _ R1) (OW.sym_is_sound _ _ _ R2)).
Qed.
Lemma runs_st : forall m pool k st, BX.Vo lp pool (k * OW.OSZ) m st -> OW.runs G pool m k BUDS = true -> v_s st = BUDS.
Proof.
  intros m pool k st ((b & S & L) & _) R. apply (runs_one m pool k _ _); [ | exact R ]. unfold OW.runs, OW.ld32. rewrite StarKeep.CM.load_eq. change OW.O_CMD with 460 in *. rewrite L.
  unfold OW.sym_is. rewrite S. apply Pos.eqb_refl.
Qed.
Theorem buddy_pc : forall pool la k m t m' vr, Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  An m -> LidPlace.holdp G m -> HoldMore.more G m -> BuddyPlace.bplace G m -> BuddyEnv.buddy_env G m -> BuddyFit.turn lp pool la m k ->
  eval_funcall function_entry2 G m (Internal BX.BS.f_cur_obj_update) [] t m' vr -> An m' /\ exists rs, OW.rings m' pool la = Some rs /\ In k (nth 4 rs []).
Proof using All.
  intros pool la k m t m' vr Hp Hl A Hd Mo Bp Be Tu Ev. pose proof Tu as (T1 & T2 & T4).
  destruct (BuddyFit.prem_of lp H12 bm bc oc0 SafeB Hbm pool la Hp Hl m k A Hd Mo Bp Be Tu)
    as (v & b0 & rs & bco & bcc & gmo & bmp & bob & brc & bsv & P).
  pose proof P as [Sco Scc Smo Smp Sob Src Ssv E Hv Bw Vm Dw Hm].
  pose proof (BuddyFit.sq_same lp H12 SS) as Sq.
  destruct (BuddyUpd.buddy_core lp H12 SV SS Sq pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hbm Smp Sob Src Ssv m k v b0 rs E Hv Bw t m' vr Ev Vm Hm (fun _ => Dw))
    as (u & act & st & ob & rc & b & E' & Fi & Fr & Ty & _ & Ms & st1 & I1 & Es1 & V1).
  assert (Hk : 0 <= k < OW.NSLOT) by exact (k0r lp pool la bco gmo bm bmp m k v b0 rs E).
  split; [ | exists rs; exact (conj (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E') (e_in _ _ _ _ _ _ _ _ _ _ _ _ E')) ].
  destruct (st_core lp pool la bco gmo bm bmp bob brc Hp Hl Hbm Sob Src m k v b0 rs E) as (_ & (La & Ra) & _ & (Lo & Ro) & _).
  destruct (st_core lp pool la bco gmo bm bmp bob brc Hp Hl Hbm Sob Src m' k _ b rs E') as (_ & (La' & _) & (Ls' & _) & (Lo' & Ro') & _).
  cbn [vw v_act v_st v_obj] in La', Ls', Lo', Ro'.
  pose proof (BuddyFit.an_phi lp bm bc oc0 SafeB m A) as Ph.
  assert (Cut : FfWorld.cut_w G m').
  { intros b1 S1. rewrite Sob in S1. injection S1 as <-. exists (Int.repr ob). split; [ exact Lo' | ].
    destruct (proj1 (proj2 (proj2 (proj2 Fi)))) as [-> | Ob].
    - destruct (proj1 (FfWorld.lvl_w_cam G m (BuddyFit.phi_lvl lp bm m Ph)) bob Sob) as (n & Ln & Cn). rewrite Lo in Ln. injection Ln as <-. exact Cn.
    - unfold isin in Ob. cbn [existsb] in Ob. unfold FfWorld.cut_ok. rewrite Int.unsigned_repr by exact Ro'.
      repeat (apply orb_prop in Ob as [Ob | Ob]; [ apply Z.eqb_eq in Ob; rewrite Ob; split; discriminate | ]). discriminate Ob. }
  assert (NV : BX.nvB (NvTab.PVr lp m) m m').
  { refine (buddy_nv lp H12 SV SS Sq pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hbm Smp Sob Src Ssv m k v b0 rs E Hv Bw SafeB t m' vr _ Ev Vm Hm (fun _ => Dw)).
    exact (BuddyCut.LCS lp bm bc oc0 SafeB Hsyms m A). }
  pose proof (e_nb _ _ _ _ _ _ _ _ _ _ _ _ E) as Nx.
  assert (gva : forall id b1, Genv.find_symbol G id = Some b1 -> Mem.valid_block m b1) by (intros id b1 S; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) Nx)).
  assert (Npb : pool <> bm). { intros X. rewrite X in Hp. pose proof (Genv.genv_vars_inj _ _ _ Hp Hbm) as Z0. vm_compute in Z0. discriminate Z0. }
  destruct (BX.vm_ok_Vo lp pool (k * OW.OSZ) m k eq_refl Vm) as (st0 & I0 & V0).
  assert (Es0 : v_s st0 = BUDS) by exact (runs_st m pool k st0 V0 T2).
  set (CT := ObjExit.cut (Mem.nextblock m) m').
  assert (CL : forall ch b1 z, Mem.valid_block m b1 -> Mem.load ch CT b1 z = Mem.load ch m' b1 z) by (intros ch b1 z V; apply ObjExit.cut_load_old; [ exact (proj1 Fr) | exact V ]).
  assert (OA : forall Y, fr (WB lp pool bm k) m Y -> Mem.nextblock Y = Mem.nextblock m -> (forall b1 o k1 p, Mem.valid_block m b1 -> (Mem.perm Y b1 o k1 p <-> Mem.perm m b1 o k1 p)) ->
    (forall ch z, Mem.load ch Y pool z = Mem.load ch m' pool z) -> (forall ch z, Mem.load ch Y bm z = Mem.load ch m bm z) \/ (forall ch z, Mem.load ch Y bm z = Mem.load ch m' bm z) -> OW.obj_w G bm Y).
  { intros Y FY NY PY LY MY.
    refine (BuddyOw.ow_after lp bm pool k m Y Hp Hbm Hk FY NY PY _ st0 st1 _ Es0 Es1 V0 _ _ _ _ (BuddyFit.an_ow lp bm bc oc0 SafeB m A)).
    - intros la1 rs1 S1 R1. rewrite Hl in S1. injection S1 as <-. rewrite (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) in R1. injection R1 as <-. exact (BuddyFit.in_all rs 4 k (e_in _ _ _ _ _ _ _ _ _ _ _ _ E)).
    - constructor; [ exact I0 | constructor; [ exact I1 | constructor ] ].
    - exact (BuddyUpd.vo_cells lp pool k m' Y st1 I1 (fun ch z _ _ => LY ch z) V1).
    - rewrite !LY. destruct Ty as [Ty | (T30 & _)]; [ left; apply (Ty Mint32); left; change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia | right; exact T30 ].
    - destruct MY as [MY | MY]; rewrite MY; [ left; reflexivity | ]. destruct Ms as [Ms | (_ & _ & [U | U] & _)]; [ left; apply Ms | left; exact U | right; eexists; split; [ exact U | ] ].
      right. exists k. exact (conj Hk eq_refl).
    - intros a La1 Ua. destruct MY as [MY | MY]; rewrite MY in La1 |- *; [ exact (conj La1 eq_refl) | ]. destruct Ms as [Ms | (_ & Er & _)]; [ rewrite !Ms in *; exact (conj La1 eq_refl) | exfalso ].
      rewrite La', Er in La1. injection La1 as <-. exact (BuddyPhi.not_used Ua). }
  assert (NC : BX.nvB (NvTab.PVr lp m) m CT) by exact (BuddyCut.nv_ct lp m m' NV).
  assert (FC : fr (WB lp pool bm k) m CT).
  { split; [ apply Ple_refl | constructor; [ apply Ple_refl | intros b1 o k1 p _ V; exact (iff_sym (proj1 NC b1 o k1 p V)) | intros b1 o K Pr; exact (Mem.unchanged_on_contents _ _ _ (proj2 Fr) b1 o K Pr) ] ]. }
  assert (OC : OW.obj_w G bm CT).
  { apply OA; [ exact FC | reflexivity | exact (proj1 NC) | intros ch z; exact (CL ch pool z (gva _ _ Hp)) | right; intros ch z; exact (CL ch bm z (gva _ _ Hbm)) ]. }
  assert (XU : Mem.unchanged_on (fun b1 z => b1 = bm \/ ~ WB lp pool bm k b1 z) m (MarioSplice.splice CT m bm 4 128)) by exact (BuddyCut.x_un lp bm Hbm pool k m m' Hp Fr NV).
  assert (NVX : BX.nvB (NvTab.PVr lp m) m (MarioSplice.splice CT m bm 4 128)) by exact (BuddyCut.nv_x lp bm m m' NV).
  assert (OX : OW.obj_w G bm (MarioSplice.splice CT m bm 4 128)).
  { apply OA.
    - split; [ apply Ple_refl | ]. refine (Mem.unchanged_on_implies _ _ _ _ XU _). intros b1 z (_ & W) _. right. exact W.
    - reflexivity.
    - exact (proj1 NVX).
    - intros ch z. rewrite <- (CL ch pool z (gva _ _ Hp)). apply (fr_load _ CT _ ch pool z (MarioSplice.spl_fr CT m bm 4 128)); [ exact (gva _ _ Hp) | intros i _ (X & _); exact (Npb X) ].
    - left. intros ch z. apply (Mem.load_unchanged_on_1 _ _ _ ch bm z XU (gva _ _ Hbm)). intros i _. left. reflexivity. }
  refine (BuddyCut.cut_pc lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc pool k m m' Hp Hk A bco Sco _ Fr _ _ Cut _ _ OC OX).
  - exact (e_cur _ _ _ _ _ _ _ _ _ _ _ _ E).
  - exact NV.
  - intros s Hs. destruct (OW.runs G pool m k s) eqn:R; [ exfalso | reflexivity ].
    pose proof (runs_one m pool k _ _ R T2) as Es. subst s. revert Hs. vm_compute. intros Hs. repeat (destruct Hs as [Hs | Hs]; [ discriminate Hs | ]). exact Hs.
  - destruct Ty as [Ty | (T30 & _)].
    + assert (B : HoldMore.bud_type m pool k).
      { destruct Mo as (v1 & p1 & l1 & bk & _ & Sp1 & Sl1 & Rb & Bt & _). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
        apply Bt. unfold ring_runs in Rb. rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) 4) in Rb by (unfold NLIST; lia). injection Rb as <-.
        apply filter_In. exact (conj (e_in _ _ _ _ _ _ _ _ _ _ _ _ E) T2). }
      destruct B as ((t0 & Lt & D) & _). exists t0. split; [ rewrite <- Lt; apply (Ty Mint32); left; change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia | ].
      destruct D as [-> | (-> & _)]; clear; vm_compute; (split; [ tauto | split; discriminate ]).
    + exists (Int.repr 8388608). split; [ exact T30 | ]. clear. vm_compute. split; [ tauto | split; discriminate ].
  - destruct Ms as [Ms | (Aa & -> & U & Tm)]; [ left; exact Ms | right ].
    split; [ | split; [ exact La' | split; [ exists (Int.repr st); exact Ls' | split; [ | exact U ] ] ] ].
    + rewrite La. destruct Aa as [-> | ->]; [ left | right ]; reflexivity.
    + apply Tm. destruct Ph as ((_ & c & (_ & _ & Lc & _) & _) & _). exists (c_timer c). exact Lc.
Qed.
End ROW.
