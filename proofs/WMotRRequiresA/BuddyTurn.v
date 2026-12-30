(* BuddyTurn.v -- TurnRow.turn_nt at bhvBobombBuddyOpensCannon (the pink Bob-omb Buddy's whole update).      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera mario object_helpers behavior_script.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked SpawnInit Generic.PermWalk Generic.PermTab.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing FpuValue.
From SM64.Proofs.WMotRRequiresA Require BhvStep FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfXf LidHold LidReal LidView BuddyStep BuddyPlace BuddyReal BuddyCalls SlotUpd SlotMore BuddyUpd.
From SM64.Proofs.WMotRRequiresA Require CouPerm CouNv NvTab BuddyPhi BuddyDrop BuddyCut BuddyFit TurnRow NonTerWalk ObjLists ClearKeep MarioSplice ObjExit FfWorld HoldMore StarKeep LidPlace.
From SM64.Generated Require behavior_data.
From SM64.Proofs Require Import HeightInvariant.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module OW := ObjWorld.

(* the natives his script calls are in CouPerm's table *)
Lemma nat_ids : forall st w fid, In st vm_tab -> v_s st = BUDS -> word_at BUDS (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words BUDS) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> inl_id fid CouPerm.IDS = true.
Proof.
  intros st w fid I Es Hw Ho Hn. pose proof (bud_i st I Es) as Bi. destruct st as [ss ii kk]. cbn [v_i v_s] in *. clear I Es.
  assert (C : ii = 12%nat \/ ii = 16%nat).
  { do 19 (destruct ii as [| ii]; [ vm_compute in Hw; first [ discriminate Hw | injection Hw as <-; first [ discriminate Ho | auto ] ] | ]). lia. }
  destruct C as [-> | ->]; vm_compute in Hn; injection Hn as <-; vm_compute; reflexivity.
Qed.

Section PERM.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis SV : sqrtf_value.
Hypothesis SS : FpuFloor.sqrtf_spec.
Hypothesis Hsq : forall va m v m', calls G OH._sqrtf va m v m' -> m' = m.
Variables pool la bco bcc gmo bms bmp bob brc bsv : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hob : Genv.find_symbol G camera._sObjectCutscene = Some bob.
Hypothesis Hrc : Genv.find_symbol G camera._gRecentCutscene = Some brc.
Hypothesis Hsv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv.
Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Notation oo := (k0 * OSZ).
Hypothesis E : entq (PL := True) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Hypothesis Hv : holdv v0 = true.
Hypothesis Bw0 : SlotUpd.BW lp pool bco k0 m0.
Let Hk0 : 0 <= k0 < NSLOT := k0r lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E.
Notation I2 := (IS2 lp pool bms bob brc m0 k0 v0 b0).
Notation X2 := (IX2 lp pool bms bob brc m0 k0 v0).
Let i_cu : forall i m m', fr (CU pool bcc k0) m m' -> I2 i m -> I2 i m' := is2_cu lp pool la bco bcc gmo bms bmp bob brc Hp Hcc Hms Hob Hrc m0 k0 v0 b0 rs E.
Let x_cu : forall i m m', fr (CU pool bcc k0) m m' -> X2 i m -> X2 i m' := ix2_cu lp pool la bco bcc gmo bms bmp bob brc Hp Hcc Hms Hob Hrc m0 k0 v0 b0 rs E.
Let x_cur : forall i m, X2 i m -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0) :=
  fun i m P => istx_cur lp pool la bco gmo bms bmp bob brc Hp Hco Hms m0 k0 v0 b0 rs E Bw0 i m (proj1 P).
Let i_bw : forall i m, I2 i m -> SlotUpd.BW lp pool bco k0 m := fun i m P => ist_bw lp pool la bco gmo bms bmp bob brc Hp Hco Hms m0 k0 v0 b0 rs E Bw0 i m (proj1 P).
Let i_step : forall st w m m1 l st', In st vm_tab -> v_s st = BUDS -> word_at BUDS (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF2 lp pool k0 BUDS (v_i st) w m m1 -> I2 (v_i st) m -> if Z.shiftr w 24 =? 9 then X2 (v_i st') m1 else I2 (v_i st') m1 :=
  fun st w m m1 l st' I Q Hw Hs Hin X P => word_step2 lp H12 SV Hsq pool la bco gmo bms bmp bob brc bsv Hp Hl Hco Hms Hmp Hob Hrc Hsv m0 k0 v0 b0 rs E Hv Bw0
    _ _ w m m1 (bud_word st l st' I Q Hs Hin) Hw X P.
Let i_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = BUDS -> word_at BUDS (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> I2 (v_i s0) m ->
  nth_error (words BUDS) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> BX.vmc G bcc pool oo m st -> BX.vmc G bcc pool oo m1 st :=
  fun s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 P =>
    word_nat lp H12 SV Hsq pool la bco bcc gmo bms bmp bob brc bsv Hp Hl Hco Hcc Hms Hmp Hob Hrc Hsv m0 k0 v0 b0 rs E Bw0 s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 (proj1 P).
Let gvu : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b := fun id b S => Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (e_nb _ _ _ _ _ _ _ _ _ _ _ _ E).
Theorem buddy_kp : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  vm_ok G pool m0 k0 -> buddy_at_home m0 pool k0 -> (fresh m0 pool oo -> BuddyDrop.dpw G m0) -> KP m0 m'.
Proof.
  intros t m' vr Ev Vk Hm Dw. destruct (start_st lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E Vk Hm) as (st & Hst & Es & HV & Start).
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> I2 (v_i st) m).
  { intros m R _. destruct Start as [(-> & Fr) | (-> & Pc)].
    - split; [ exact (start_0 lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E (Dw Fr) Fr m R) | right; split; intros; lia ].
    - split; [ exact (start_15 lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E Hv Pc m R) | left; split; [ lia | ] ].
      intros ch z Z0. apply (fr_load _ m0 m ch _ _ R (gvu _ _ Hp)). intros i Hi (_ & D). cbv beta in D. lia. }
  refine (CouPerm.cou_kp lp H12 SS pool bco bcc Hp Hco Hcc k0 Hk0 BUDS I2 X2 (fun i m m' R => i_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) (fun i m m' R => x_cu i m m' (SlotUpd.pf_cu lp pool bcc k0 m m' R)) x_cur i_bw bud_ops
     (srows2 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 BUDS I2 X2 (fun i m m' R => i_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) x_cu i_bw bud_ops i_step i_nat
       (fun i _ m _ _ P => word_ff lp pool la bco gmo bms bmp bob brc Hp Hms m0 k0 v0 b0 rs E i m (proj1 P)))
     (fun st w m m1 l st' I Q Hw Hs Hin X P => i_step st w m m1 l st' I Q Hw Hs Hin (or_introl X) P) i_nat nat_ids m0 t m' vr st Ev Hst Es HV (bw_o _ _ _ _ _ Bw0) gvu I0).
Qed.
Notation env := (CouNv.env pool gmo bms bmp).
Lemma env_wb : forall m, fr (WB lp pool bms k0) m0 m -> (exists n, Mem.load Mint32 m bms 12 = Some (Vint n)) -> env m.
Proof.
  intros m F N. destruct (e_mar _ _ _ _ _ _ _ _ _ _ _ _ E) as (km & _ & L). split; [ | split; [ exists (Ptrofs.repr (km * OSZ)) | exact N ] ].
  - rewrite (kg lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m _ _ _ _ F Hmp) by (vm_compute; reflexivity). exact (e_ptr _ _ _ _ _ _ _ _ _ _ _ _ E).
  - rewrite (kg lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m _ _ _ _ F Hmo) by (vm_compute; reflexivity). exact L.
Qed.
Lemma dn_env : forall m, DN lp pool bms bob brc m0 k0 v0 m -> env m.
Proof.
  intros m (u & act & st & ob & rc & b & T & _).
  exact (env_wb m (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) (ex_intro _ _ (proj1 (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)))).
Qed.
Lemma i2_env : forall i m, I2 i m -> env m.
Proof.
  intros i m (P & _). pose proof (ist_wb lp pool bms bob brc m0 k0 v0 b0 i m P) as F. unfold IST in P. destruct (Nat.leb i 14); [ | destruct (Nat.leb i 16) ].
  - destruct P as (_ & W & _). refine (env_wb m F _). destruct (st_core lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E) as (_ & (La & _) & _).
    eexists. rewrite <- La. apply (fr_load _ m0 m _ _ _ W (gvu _ _ Hms)). intros z _ [(Eb & _) | (id & I & S)].
    + pose proof Hms as Q. rewrite Eb in Q. pose proof (Genv.genv_vars_inj _ _ _ Q Hp) as X. vm_compute in X. discriminate X.
    + rewrite (Genv.genv_vars_inj _ _ _ S Hms) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - destruct P as (b1 & _ & T). exact (env_wb m F (ex_intro _ _ (proj1 (s_act _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)))).
  - exact (dn_env m P).
Qed.
(* every pointer his update stores into an old block aims into every load-closed set *)
Theorem buddy_nv : forall SB t m' vr, NvTab.LC lp m0 SB -> eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  vm_ok G pool m0 k0 -> buddy_at_home m0 pool k0 -> (fresh m0 pool oo -> BuddyDrop.dpw G m0) -> BX.nvB (NvTab.PVr lp m0) m0 m'.
Proof.
  intros SB t m' vr LC Ev Vk Hm Dw. destruct (start_st lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E Vk Hm) as (st & Hst & Es & HV & Start).
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> I2 (v_i st) m).
  { intros m R _. destruct Start as [(-> & Fr) | (-> & Pc)].
    - split; [ exact (start_0 lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E (Dw Fr) Fr m R) | right; split; intros; lia ].
    - split; [ exact (start_15 lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E Hv Pc m R) | left; split; [ lia | ] ].
      intros ch z Z0. apply (fr_load _ m0 m ch _ _ R (gvu _ _ Hp)). intros i Hi (_ & D). cbv beta in D. lia. }
  refine (CouNv.cou_nv lp H12 SS pool bco bcc gmo bms bmp Hp Hco Hcc Hmo Hms Hmp k0 Hk0 m0 SB LC (bw_o _ _ _ _ _ Bw0) gvu BUDS I2 X2 (fun i m m' R => i_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) (fun i m m' R => x_cu i m m' (SlotUpd.pf_cu lp pool bcc k0 m m' R)) x_cur i_bw i2_env (fun i m P => dn_env m (proj2 (proj1 P))) bud_ops
     (srows2 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 BUDS I2 X2 (fun i m m' R => i_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) x_cu i_bw bud_ops i_step i_nat
       (fun i _ m _ _ P => word_ff lp pool la bco gmo bms bmp bob brc Hp Hms m0 k0 v0 b0 rs E i m (proj1 P)))
     (fun st w m m1 l st' I Q Hw Hs Hin X P => i_step st w m m1 l st' I Q Hw Hs Hin (or_introl X) P) i_nat nat_ids t m' vr st Ev Hst Es HV I0).
Qed.
End PERM.

(* ---- the row: TurnRow.turn_nt at his script ---- *)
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
Notation FS := (NonTerWalk.FS lp bm bc oc0 SafeB).
Notation CT := (fun m m' => ObjExit.cut (Mem.nextblock m) m').
Hypothesis OwC : forall pool la m k m', Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  FS pool la (NonTerWalk.si 4) m -> NonTerWalk.at_turn lp pool la m 4 k BUDS -> NonTerWalk.cou lp m m' -> OW.obj_w G bm (CT m m').
Hypothesis OwX : forall pool la m k m', Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gObjectListArray = Some la ->
  FS pool la (NonTerWalk.si 4) m -> NonTerWalk.at_turn lp pool la m 4 k BUDS -> NonTerWalk.cou lp m m' -> OW.obj_w G bm (MarioSplice.splice (CT m m') m bm 4 128).
Lemma bud_ring : forallb (fun L => implb (existsb (Pos.eqb BUDS) (NonTerWalk.scripts L)) (Nat.eqb L 4)) ObjLists.nt_rings = true.
Proof. vm_compute. reflexivity. Qed.
Theorem buddy_turn_nt : TurnRow.at_syms lp (fun pool la => forall L k m m', In L ObjLists.nt_rings -> FS pool la (NonTerWalk.si L) m ->
  NonTerWalk.at_turn lp pool la m L k behavior_data._bhvBobombBuddyOpensCannon -> NonTerWalk.cou lp m m' -> An m' /\ exists rs, OW.rings m' pool la = Some rs /\ In k (nth L rs [])).
Proof using All.
  intros pool la Hp Hl L k m m' HL F T C.
  pose proof (proj1 (forallb_forall _ _) bud_ring L HL) as Q. cbv beta in Q. pose proof T as (T1 & T2 & T3 & T4).
  assert (E0 : existsb (Pos.eqb BUDS) (NonTerWalk.scripts L) = true) by (apply existsb_exists; exists BUDS; split; [ exact T3 | apply Pos.eqb_refl ]).
  rewrite E0 in Q. apply Nat.eqb_eq in Q. subst L. clear E0.
  pose proof (OwC pool la m k m' Hp Hl F T C) as OC. pose proof (OwX pool la m k m' Hp Hl F T C) as OX.
  destruct F as (A & (Hh & Mo & Bp & Be & _)). destruct C as (t & vr & Ev).
  assert (Hd : LidPlace.holdp G m) by exact (proj1 (proj1 Hh)).
  destruct (BuddyFit.prem_of lp H12 bm bc oc0 SafeB Hbm pool la Hp Hl m k A Hd Mo Bp Be (conj T1 (conj T2 T4)))
    as (v & b0 & rs & bco & bcc & gmo & bmp & bob & brc & bsv & P).
  pose proof P as [Sco Scc Smo Smp Sob Src Ssv E Hv Bw Vm Dw Hm].
  pose proof (BuddyFit.sq_same lp SS) as Sq.
  destruct (BuddyUpd.buddy_core lp H12 SV SS Sq pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hbm Smp Sob Src Ssv m k v b0 rs E Hv Bw t m' vr Ev Vm Hm (fun _ => Dw))
    as (u & act & st & ob & rc & b & E' & Fi & Fr & Ty & _ & Ms & _).
  assert (Hk : 0 <= k < OW.NSLOT) by exact (k0r lp pool la bco gmo bm bmp m k v b0 rs E).
  split; [ | exists rs; exact (conj (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E') (e_in _ _ _ _ _ _ _ _ _ _ _ _ E')) ].
  destruct (st_core lp pool la bco gmo bm bmp bob brc Hp Hl Hbm Sob Src m k v b0 rs E) as (_ & (La & Ra) & _ & (Lo & Ro) & _).
  destruct (st_core lp pool la bco gmo bm bmp bob brc Hp Hl Hbm Sob Src m' k _ b rs E') as (_ & (La' & _) & (Ls' & _) & (Lo' & Ro') & _).
  cbn [vw v_act v_st v_obj] in La', Ls', Lo', Ro'.
  pose proof (BuddyFit.an_phi lp bm bc oc0 SafeB m A) as Ph.
  assert (Cut : FfWorld.cut_w G m').
  { intros b1 S1. rewrite Sob in S1. injection S1 as <-. exists (Int.repr ob). split; [ exact Lo' | ].
    destruct (proj1 (proj2 (proj2 (proj2 Fi)))) as [-> | Ob].
    - destruct (proj1 (proj1 (proj2 (BuddyFit.phi_lvl lp bm m Ph))) bob Sob) as (n & Ln & Cn). rewrite Lo in Ln. injection Ln as <-. exact Cn.
    - unfold isin in Ob. cbn [existsb] in Ob. unfold FfWorld.cut_ok. rewrite Int.unsigned_repr by exact Ro'. lia. }
  refine (BuddyCut.cut_pc lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc pool k m m' Hp Hk A bco Sco _ Fr _ _ Cut _ _ OC OX).
  - exact (e_cur _ _ _ _ _ _ _ _ _ _ _ _ E).
  - refine (buddy_nv lp H12 SV SS Sq pool la bco bcc gmo bm bmp bob brc bsv Hp Hl Sco Scc Smo Hbm Smp Sob Src Ssv m k v b0 rs E Hv Bw SafeB t m' vr _ Ev Vm Hm (fun _ => Dw)).
    exact (BuddyCut.LCS lp bm bc oc0 SafeB Hsyms m A).
  - intros s Hs. destruct (OW.runs G pool m k s) eqn:R; [ exfalso | reflexivity ].
    pose proof (TurnRow.runs_one lp pool m k _ _ R T2) as Es. subst s. revert Hs. vm_compute. intros Hs. repeat (destruct Hs as [Hs | Hs]; [ discriminate Hs | ]). exact Hs.
  - destruct Ty as [Ty | (T30 & _)].
    + assert (B : HoldMore.bud_type m pool k).
      { destruct Mo as (v1 & p1 & l1 & bk & _ & Sp1 & Sl1 & Rb & Bt & _). rewrite Hp in Sp1. injection Sp1 as <-. rewrite Hl in Sl1. injection Sl1 as <-.
        apply Bt. unfold ring_runs in Rb. rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) 4) in Rb by (unfold NLIST; lia). injection Rb as <-.
        apply filter_In. exact (conj (e_in _ _ _ _ _ _ _ _ _ _ _ _ E) T2). }
      destruct B as ((t0 & Lt & D) & _). exists t0. split; [ rewrite <- Lt; apply (Ty Mint32); left; change O_INTERACT_TYPE with 304; cbn [size_chunk]; lia | ].
      destruct D as [-> | (-> & _)]; vm_compute; (split; [ tauto | split; discriminate ]).
    + exists (Int.repr 8388608). split; [ exact T30 | ]. vm_compute. split; [ tauto | split; discriminate ].
  - destruct Ms as [Ms | (Aa & -> & U & Tm)]; [ left; exact Ms | right ].
    split; [ | split; [ exact La' | split; [ exists (Int.repr st); exact Ls' | split; [ | exact U ] ] ] ].
    + rewrite La. destruct Aa as [-> | ->]; [ left | right ]; reflexivity.
    + apply Tm. destruct Ph as ((_ & c & (_ & _ & Lc & _) & _) & _). exists (c_timer c). exact Lc.
Qed.
End ROW.
