(* ====================================================================== *)
(* TailRun.v -- UNWIRED: one run of cur_obj_update's tail                 *)
(* (BhvStep.COU_POST), put together from PostWalk's pieces:               *)
(*   mid_frame  the flag-gated middle changes only the slot's cells off   *)
(*              the protected windows XB, for what is known of the flags; *)
(*   mid_val    it stores no pointer but into every load-closed set       *)
(*              (NvTab; mtxf_mul by TailFoot.mul_spec);                   *)
(*   tail_run   the whole tail: m -> mC (own slot only, these values,     *)
(*              activeFlags bit 0 kept, the action timer's step), then at *)
(*              most one room counter.                                    *)
(* ====================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script math_util object_helpers.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjSelf ObjFrame ObjInv ObjLoop SlotHole PreKeep ObjPhase
  FpuFloor RenderAnim NvTab SpawnNv.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs.WMotRRequiresA.Unwired Require TailFoot TailPe PostWalk.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module MU := SM64.Generated.math_util.
Module RA := RenderAnim.
Module PR := PreKeep.
Module PO := PostWalk.
Module TF := TailFoot.
Notation NoP := (fun _ : block => False).

(* ---- the stored values: the tail's callees and its middle against the
   value walker, mtxf_mul a proved entry ---- *)
Definition vt1 : list NvTab.vent := (MU._mtxf_mul, false, true) :: NvTab.vt0.
Definition T_val : list NvTab.nent :=
 [(MU._mtxf_rotate_zxy_and_translate, 13%nat, false, true);
  (OH._obj_apply_scale_to_matrix, 21%nat, false, true);
  (OH._obj_apply_scale_to_transform, 21%nat, false, true);
  (OH._cur_obj_scale, 21%nat, false, true);
  (OH._cur_obj_move_xz_using_fvel_and_yaw, 21%nat, false, true);
  (OH._cur_obj_move_y_with_terminal_vel, 21%nat, false, true);
  (OH._obj_build_transform_from_pos_and_angle, 21%nat, false, true);
  (OH._obj_set_throw_matrix_from_transform, 21%nat, false, false);
  (OH._obj_build_transform_relative_to_parent, 21%nat, false, false);
  (OH._obj_set_face_angle_to_move_angle, 21%nat, false, false);
  (BS._obj_update_gfx_pos_and_angle, 42%nat, false, true)].
Lemma T_val_ok : NvTab.tab_ok NvTab.gsv vt1 T_val = true.
Proof. vm_compute. reflexivity. Qed.
Definition mid_vc (kb : Z -> option bool) : bool :=
  match TailPe.pe BS._objFlags kb [BS._objFlags] PO.MID with
  | Some (s, _) => NvTab.nyc NvTab.gsv (NvTab.vt_of vt1 T_val) false true (TailPe.FS BS._objFlags PO.mTs s)
  | None => false
  end.
Lemma mid_vc_any : mid_vc PO.kb_any = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mTs_of : TailPe.mi BS._objFlags (map fst PO.mTs) = false.
Proof. vm_compute. reflexivity. Qed.
Lemma mTs_dm : (prog_defmap MU.prog) ! MU._mtxf_mul = Some (Gfun (Internal MU.f_mtxf_mul)).
Proof. exact TF.dm_mul. Qed.

(* ---- a change of slot k0's cells in H only ---- *)
Definition UN (pool : block) (oc : Z) (H : Z -> Prop) (m m1 : mem) : Prop :=
  Mem.unchanged_on (fun b o => ~ (b = pool /\ H (o - oc))) m m1.
Definition HX (XB : list (Z * Z)) (i : Z) : Prop := 0 <= i < 608 /\ forall r, In r XB -> ~ (fst r <= i < snd r).
Definition Hol (XB : list (Z * Z)) (i : Z) : Prop := PO.TH i \/ PO.LH i \/ HX XB i.

Lemma un_mono : forall pool oc (H H' : Z -> Prop) m m1, (forall i, H i -> H' i) -> UN pool oc H m m1 -> UN pool oc H' m m1.
Proof.
  intros pool oc H H' m m1 I U. apply (Mem.unchanged_on_implies _ _ _ _ U). intros b o N _ (E & K). exact (N (conj E (I _ K))).
Qed.
Lemma un_trans : forall pool oc H a b c, UN pool oc H a b -> UN pool oc H b c -> UN pool oc H a c.
Proof. intros pool oc H a b c A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.
Lemma un_ld : forall pool oc H m m1 ch off, UN pool oc H m m1 -> Mem.valid_block m pool ->
  (forall i, off <= i < off + size_chunk ch -> ~ H i) ->
  Mem.load ch m1 pool (oc + off) = Mem.load ch m pool (oc + off).
Proof.
  intros pool oc H m m1 ch off U V N. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V).
  intros i Hi (_ & K). exact (N (i - oc) ltac:(lia) K).
Qed.

(* activeFlags and the flag word through two masks *)
Lemma and_se16 : forall f c, Int.and (Int.repr 65535) c = c -> Int.and (Int.sign_ext 16 f) c = Int.and f c.
Proof.
  intros f c H. rewrite <- H, <- !Int.and_assoc.
  assert (Z16 : forall x, Int.and x (Int.repr 65535) = Int.zero_ext 16 x)
    by (intros x; rewrite Int.zero_ext_and by lia; reflexivity).
  rewrite !Z16, Int.zero_ext_sign_ext by (change Int.zwordsize with 32; lia). reflexivity.
Qed.
Lemma bf_off : forall M f k, Int.and f M = Int.zero ->
  Int.and (Int.repr 65535) (Int.shl Int.one (Int.repr k)) = Int.shl Int.one (Int.repr k) ->
  Int.and M (Int.shl Int.one (Int.repr k)) = Int.shl Int.one (Int.repr k) ->
  TailPe.Bf (Int.sign_ext 16 f) k = false.
Proof.
  intros M f k H A B. unfold TailPe.Bf. rewrite (and_se16 f _ A), <- B, <- Int.and_assoc, H, Int.and_zero_l, Int.eq_true. reflexivity.
Qed.

Lemma ni_step : forall S m0 m m', SpawnNv.NI S m0 m -> Ple (Mem.nextblock m) (Mem.nextblock m') ->
  BhvStep.nvB NoP m m' -> SpawnNv.NI S m0 m'.
Proof.
  intros S m0 m m' N L V. pose proof (proj1 (proj1 N)) as L0.
  destruct (BhvStep.nvB_trans S m0 m m' (SpawnNv.NI_nvB _ _ _ N) (NvTab.nvB_mono _ _ _ _ (fun b F => False_ind _ F) V) L0) as (P & C).
  split; [ split; [ exact (Ple_trans _ _ _ L0 L) | exact C ] | exact P ].
Qed.

Section RUN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Notation cur := (BhvStep.cur go pool oc).
  Notation R0 := (PO.R0 go pool k0).
  Notation SFX XB m := (ObjSelf.SFP (Some []) XB G (Mem.nextblock m) pool go (Ptrofs.repr oc) 608).

  Lemma Uoc : Ptrofs.unsigned (Ptrofs.repr oc) = oc.
  Proof using Hk0. apply PR.Uj. exact Hk0. Qed.
  Lemma Hoc : Ptrofs.unsigned (Ptrofs.repr oc) + 608 <= Ptrofs.max_unsigned.
  Proof using Hk0. rewrite Uoc. clear - Hk0. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia. Qed.

  Lemma r0_go : forall m, R0 m -> Mem.valid_block m go.
  Proof using Type. intros m (C & _). exact (BhvStep.valid_of_load _ _ _ _ _ C). Qed.

  (* stated at prog_comp_env BS.prog: conversion from PO.ceB unfolds the program *)
  Lemma bs_cext : ObjSelf.cext G (prog_comp_env BS.prog).
  Proof using H12. intros id co Hc. exact (SymbolicLinking.linkorder_comp_env_extends lp BS.prog id co (linked12_LO_behavior_script lp H12) Hc). Qed.

  Theorem mid_frame : forall kb XB T f le m t le' m' out, PO.mid_ck kb XB T = true -> R0 m ->
    le ! BS._objFlags = Some (Vint f) -> (forall k b, kb k = Some b -> TailPe.Bf f k = b) ->
    xs le m PO.MID t le' m' out -> UN pool oc (HX XB) m m' /\ R0 m'.
  Proof using All.
    intros kb XB T f le m t le' m' out Hck HR Hf KB H. pose proof HR as (Hc & Hv). unfold PO.mid_ck in Hck.
    destruct (TailPe.pe BS._objFlags kb [BS._objFlags] PO.MID) as [[s d'] |] eqn:Ep; [ | discriminate Hck ].
    apply andb_prop in Hck as [C1 C2].
    pose proof (TailPe.pe_call BS._objFlags kb G f PO.mTs _ _ _ _ _ _ _ _ _ H Hf KB Ep mTs_of) as Hev.
    pose proof bs_cext as Hce.
    assert (F : Mem.unchanged_on (SFX XB m) m m').
    { refine (ObjSelf.s_fun_frame (Some []) XB G (Mem.nextblock m) pool go (Ptrofs.repr oc) 608 Hpool Hgo Hoc (TF.m_tab T) (TF.mLeaf lp)
        (TF.m_leaf_ok lp H12 Hsq pool go Hpool Hgo (Ptrofs.repr oc) Hoc (Some []) XB (Mem.nextblock m)) _
        [ObjSelf.KAny] _ m [Vint f] t m' Vundef _ Hev _ Hc _).
      - intros fid ks Hfi b fd Hs Hff. unfold TF.m_tab, ObjFrame.s_tab_of in Hfi. rewrite <- app_assoc in Hfi.
        destruct (ObjSelf.st_find_split T _ fid ks Hfi) as [(i0 & Hi) | Hl].
        + exact (TF.m_in_good lp H12 (Some []) XB T C2 fid i0 ks Hi b fd Hs Hff).
        + right. exists fid. split; [ exact Hl | exists b; exact (conj Hs Hff) ].
      - left. exists (TailPe.FS BS._objFlags PO.mTs s), (prog_comp_env BS.prog).
        split; [ reflexivity | split; [ exact Hce | exact C1 ] ].
      - constructor; [ exact I | constructor ].
      - split; [ exact Hv | ]. intros b [-> | (_ & V & _)]; [ exact (r0_go m HR) | exact V ]. }
    split; [ | split ].
    - apply (Mem.unchanged_on_implies _ _ _ _ F). intros b o N Vb. unfold ObjSelf.SFP, ObjSelf.PB.
      destruct (peq b pool) as [-> | Np]; [ left; split; [ reflexivity | ] | right; right ].
      + unfold ObjSelf.own, ObjSelf.obad. rewrite Uoc.
        destruct (existsb (fun r => (fst r <=? o - oc) && (o - oc <? snd r)) XB) eqn:Ex.
        * right. apply existsb_exists in Ex as (r & Hr & Er). apply andb_prop in Er as [E1 E2].
          apply Z.leb_le in E1. apply Z.ltb_lt in E2. exists r. split; [ exact Hr | lia ].
        * left. intros Ho. apply N. split; [ reflexivity | split; [ lia | ] ]. intros r Hr Er.
          assert (Et : existsb (fun r => (fst r <=? o - oc) && (o - oc <? snd r)) XB = true)
            by (apply existsb_exists; exists r; split; [ exact Hr | apply andb_true_intro; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia ]).
          rewrite Ex in Et. discriminate Et.
      + exact (conj Np (conj Vb (fun '(ex_intro _ x (conj Hx _)) => Hx))).
    - unfold BhvStep.cur in *. eapply Mem.load_unchanged_on; [ exact F | | exact Hc ]. intros i _. right. left. reflexivity.
    - exact (Mem.valid_block_unchanged_on _ _ _ _ F Hv).
  Qed.

  Lemma mul_good : forall S, NvTab.sres3 lp S MU._mtxf_mul false true.
  Proof using H12.
    intros S b fd Hs Hff m0 m vargs t m' vres Hev _ _ N. split; [ | discriminate ].
    rewrite (ObjPhase.fun_of lp _ _ _ (linked12_LO_math lp H12) TF.dm_mul b fd Hs Hff) in Hev.
    assert (L : exists a1 a2 a3, vargs = [a1; a2; a3]).
    { clear N. inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
      match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp0 end.
      destruct vargs as [| a1 [| a2 [| a3 [| a4 r]]]]; cbn in Hbp0; try discriminate Hbp0. exists a1, a2, a3. reflexivity. }
    destruct L as (a1 & a2 & a3 & ->).
    destruct (TF.mul_spec lp H12 _ _ _ _ _ _ _ Hev) as (P & V & _). exact (ni_step S m0 m m' N P V).
  Qed.

  Theorem mid_val : forall S m0 f le m t le' m' out,
    (forall x b, mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> S b) ->
    NvTab.RC3 lp S m0 -> SpawnNv.NI S m0 m -> le ! BS._objFlags = Some (Vint f) ->
    xs le m PO.MID t le' m' out -> SpawnNv.NI S m0 m'.
  Proof using H12 Hsq.
    intros S m0 f le m t le' m' out HS HR N Hf H. pose proof mid_vc_any as Hck. unfold mid_vc in Hck.
    destruct (TailPe.pe BS._objFlags PO.kb_any [BS._objFlags] PO.MID) as [[s d'] |] eqn:Ep; [ | discriminate Hck ].
    pose proof (TailPe.pe_call BS._objFlags PO.kb_any G f PO.mTs _ _ _ _ _ _ _ _ _ H Hf
                  (fun k b (E : None = Some b) => ltac:(discriminate E)) Ep mTs_of) as Hev.
    assert (V1 : NvTab.vt_good lp S vt1).
    { intros fid r p [E | Hin]; [ injection E as <- <- <-; exact (mul_good S) | exact (NvTab.vt0_good lp H12 Hsq S fid r p Hin) ]. }
    pose proof (NvTab.tab_sound lp H12 S NvTab.gsv HS T_val vt1 V1 T_val_ok) as V2.
    exact (proj1 (NvTab.nyc_body lp H12 S NvTab.gsv HS _ _ false true Hck V2 m0 m _ t m' Vundef Hev
                    (fun E => ltac:(discriminate E)) HR N)).
  Qed.

  Definition RCs (m : mem) : Prop := (exists S0, NvTab.LC lp m S0) /\ forall S, NvTab.LC lp m S -> NvTab.RC3 lp S m.

  Lemma setf_step : forall le m t le' m' out, R0 m -> xs le m PO.SETF t le' m' out ->
    m' = m /\ exists f, Mem.load Mint32 m pool (oc + 140) = Some (Vint f) /\ le' ! BS._objFlags = Some (Vint (Int.sign_ext 16 f)).
  Proof using All.
    intros le m t le' m' out HR H. unfold PO.SETF in H.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply (BhvStep.ld_cur lp go pool oc Hgo) in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply RA.set_inv in X1 as (v & Ev & -> & -> & _).
    assert (Lv : Mem.load Mint32 m pool (oc + 140) = Some v).
    { refine (PO.own_ld lp go pool k0 Hgo Hk0 Hpool PO.ceB BS._t'32 (PR.RW BS._asU32 tuint BS._t'32 1) 140 Mint32 _ m v
                (PO.ceB_cext lp H12) (PTree.gss _ _ _) _ _ eq_refl Ev); [ vm_compute; reflexivity | unfold OW.OSZ; lia ]. }
    apply RA.set_inv in H as (w & Ew & -> & -> & _). split; [ reflexivity | ].
    apply RA.ev_cast in Ew as (w1 & Ew & C1). apply RA.ev_cast in Ew as (w2 & Ew & C2).
    apply RA.ev_temp in Ew. rewrite PTree.gss in Ew. injection Ew as <-. cbn [typeof] in C1, C2.
    destruct v as [ | f | | | | ]; try (cbn in C2; discriminate C2).
    exists f. split; [ exact Lv | ]. cbn in C2. injection C2 as <-. cbn in C1. injection C1 as <-.
    rewrite PTree.gss. rewrite Int.sign_ext_idem by (change Int.zwordsize with 32; lia). reflexivity.
  Qed.

  Definition APT (m m1 : mem) : Prop := forall a p t0, OW.can_apt m pool oc a p t0 ->
    OW.can_apt m1 pool oc a (fst (ObjInv.post_apt a p t0)) (snd (ObjInv.post_apt a p t0)).

  Lemma apt_un : forall H m m1 a p t0, UN pool oc H m m1 -> Mem.valid_block m pool ->
    (forall i, 332 <= i < 344 \/ 396 <= i < 400 -> ~ H i) -> OW.can_apt m pool oc a p t0 -> OW.can_apt m1 pool oc a p t0.
  Proof using All.
    intros H m m1 a p t0 U V N (A1 & A2 & A3). unfold OW.can_apt.
    rewrite !(un_ld pool oc H m m1) by (try exact U; try exact V; intros i Hi; apply N; unfold OW.O_ACTION, OW.O_PREVACT, OW.O_TIMER, RAW_OFF in Hi;
      cbn [size_chunk] in Hi; lia). auto.
  Qed.

  Lemma xbg_apt : forall i, 332 <= i < 344 \/ 396 <= i < 400 -> ~ HX TF.XBg i.
  Proof using All.
    intros i Hi (_ & N).
    assert (K : exists r, In r TF.XBg /\ fst r <= i < snd r)
      by (destruct Hi; [ exists (332, 344) | exists (396, 400) ]; (split; [ unfold TF.XBg, ObjFrame.XBn; cbn [app In]; tauto | cbn [fst snd]; lia ])).
    destruct K as (r & Hr & E). exact (N r Hr E).
  Qed.
  Lemma xbg_fl : forall i, 116 <= i < 118 -> ~ HX TF.XBg i.
  Proof using All.
    intros i Hi (_ & N). apply (N (116, 118)); [ unfold TF.XBg, ObjFrame.XBn; cbn [app In]; tauto | cbn [fst snd]; lia ].
  Qed.

  Theorem tail_run : forall le m t le' m' out, R0 m -> RCs m -> xs le m BhvStep.COU_POST t le' m' out ->
    exists f mC, Mem.load Mint32 m pool (oc + 140) = Some (Vint f) /\ R0 mC /\ PO.CTR lp mC m'
      /\ BhvStep.nvB (NvTab.PVr lp m) m mC /\ Ple (Mem.nextblock m) (Mem.nextblock mC)
      /\ SlotHole.fb0 mC pool oc = SlotHole.fb0 m pool oc /\ APT m mC
      /\ (forall kb XB T, PO.mid_ck kb XB T = true ->
            (forall k b, kb k = Some b -> TailPe.Bf (Int.sign_ext 16 f) k = b) -> UN pool oc (Hol XB) m mC).
  Proof using All.
    intros le m t le' m' out HR ((S0 & HL0) & HRC) H. rewrite PO.post_shape in H.
    apply PR.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
    apply (PO.tim_step lp H12 Hsq go pool bcc k0 Hgo Hk0 Hpg Hbp) in X1 as ((C1 & R1) & A1); [ | exact HR ].
    apply PR.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
    apply (PO.act_step lp H12 Hsq go pool bcc k0 Hgo Hk0 Hpg Hbp) in X1 as ((C2 & R2) & A2); [ | exact R1 ].
    pose proof (PR.ch_trans _ _ _ _ _ _ _ C1 C2) as CA. clear C1 C2.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply setf_step in X1 as (-> & f & Lf & Of); [ | exact R2 ].
    apply (PO.sqs_split lp _ _ _ _ _ _ _ _ PO.mids_plain) in H as (? & ? & mB & ? & X1 & H).
    change (PO.sqs PO.MIDs Sskip) with PO.MID in X1.
    destruct (mid_frame _ _ _ _ _ _ _ _ _ _ PO.mid_any R2 Of (fun k b (E : None = Some b) => ltac:(discriminate E)) X1) as (UB & R3).
    apply (PO.last_step lp H12 Hsq go pool bcc k0 Hgo Hk0 Hpg Hbp Hpool) in H as (mC & (CC & R4 & F4) & Ct); [ | exact R3 ].
    pose proof (proj2 HR) as V0. pose proof (proj2 R2) as VA. pose proof (proj2 R3) as VB.
    destruct CA as (UA & NA & BA). destruct CC as (UC & NC & BC).
    change (UN pool oc PO.TH m mA) in UA. change (UN pool oc PO.LH mB mC) in UC.
    exists f, mC. split; [ | split; [ exact R4 | split; [ exact Ct | split; [ | split; [ | split; [ | split ] ] ] ] ] ].
    - rewrite <- Lf. symmetry. apply (un_ld pool oc PO.TH m mA Mint32 140 UA V0). unfold PO.TH. cbn [size_chunk]. intros; lia.
    - apply (NvTab.nvB_all lp m mC S0 HL0). intros S HS. apply SpawnNv.NI_nvB.
      apply (ni_step S m mB mC); [ | rewrite BC; apply Ple_refl | exact NC ].
      refine (mid_val S m _ _ mA _ _ mB _ (proj1 HS) (HRC S HS) _ Of X1).
      apply (ni_step S m m mA); [ apply SpawnNv.NI_refl | rewrite BA; apply Ple_refl | exact NA ].
    - rewrite BC. refine (Ple_trans _ _ _ _ (Mem.unchanged_on_nextblock _ _ _ UB)). rewrite BA. apply Ple_refl.
    - rewrite F4. unfold SlotHole.fb0.
      rewrite (un_ld pool oc _ mA mB Mint16signed OW.O_FLAGS UB VA) by (unfold OW.O_FLAGS; cbn [size_chunk]; intros i Hi; apply xbg_fl; lia).
      rewrite (un_ld pool oc _ m mA Mint16signed OW.O_FLAGS UA V0) by (unfold OW.O_FLAGS, PO.TH; cbn [size_chunk]; intros; lia). reflexivity.
    - intros a p t0 HA. apply (apt_un PO.LH mB mC _ _ _ UC VB); [ unfold PO.LH; intros; lia | ].
      apply (apt_un _ mA mB _ _ _ UB VA xbg_apt). pose proof (A2 _ _ _ (A1 _ _ _ HA)) as K.
      unfold ObjInv.post_apt. cbv zeta. destruct (Int.eq a p); cbn [fst snd]; exact K.
    - intros kb XB T Hck KB. destruct (mid_frame _ _ _ _ _ _ _ _ _ _ Hck R2 Of KB X1) as (UB' & _).
      apply (un_trans pool oc _ m mA mC); [ exact (un_mono _ _ _ _ _ _ (fun i Hi => or_introl Hi) UA) | ].
      apply (un_trans pool oc _ mA mB mC); [ exact (un_mono _ _ _ _ _ _ (fun i Hi => or_intror (or_intror Hi)) UB') | ].
      exact (un_mono _ _ _ _ _ _ (fun i Hi => or_intror (or_introl Hi)) UC).
  Qed.
End RUN.
