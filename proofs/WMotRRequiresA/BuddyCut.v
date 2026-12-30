(* BuddyCut.v -- Pobjc after the buddy's whole update (cut_pc), from what the update leaves of the old blocks.                *)
(* CT   the memory after, cut at the old nextblock (ObjExit.cut): NewKeep.new_pcS carries Pobjc from it to the real one.      *)
(* X1   CT with Mario's old bytes 4..132: SpawnPc.pobjc_core gives Pobjc there; BuddyTalk.talk_pc puts the talk back.         *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Memory Maps Globalenvs Errors.
From SM64.Generated Require level_update mario object_list_processor camera area behavior_script.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld NoAImpliesNoFlyLinked.
From SM64.Proofs Require Import Generic.ClosedMem Generic.PermTab.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld RenderKeep BuddyPhi SurfXf.
From SM64.Proofs.WMotRRequiresA Require BhvStep BhvVM ClearKeep ObjWorld ObjAlloc ObjCreate PlatformKeep LidHold SpawnPc StHole ObjExit HoleX MarioSplice NvTab NewKeep StarKeep UnloadRows BuddyReal BuddyTalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module SK := StarKeep.
Definition WS : list ident := BuddyReal.BQ ++ BuddyReal.BV.
Lemma ws1 : SpawnPc.ws_ok1 WS = true. Proof. vm_compute. reflexivity. Qed.
(* of what lvl_w reads his update writes sObjectCutscene only *)
Lemma ws_l : forallb (fun id => orb (SpawnPc.notin lvl_rd_ids id) (Pos.eqb id camera._sObjectCutscene)) WS = true. Proof. vm_compute. reflexivity. Qed.
Lemma scr_bd : forallb (fun s => mem_id s SpawnInit.bhv_data_syms) (map BhvVM.v_s BhvVM.vm_tab) = true. Proof. vm_compute. reflexivity. Qed.

Section CUT.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SpawnInit.SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Variables (pool : block) (k0 : Z) (m0 m' : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Hypothesis A : An m0.
Variable bco : block.
Hypothesis Hco : Genv.find_symbol G behavior_script._gCurrentObject = Some bco.
Hypothesis Cur : Mem.load Mint32 m0 bco 0 = Some (OW.slot_v pool k0).
Hypothesis Fr : fr (BuddyReal.WB lp pool bm k0) m0 m'.
Hypothesis NV : BhvStep.nvB (NvTab.PVr lp m0) m0 m'.
Hypothesis Rx0 : forall s, In s SK.mpc -> OW.runs G pool m0 k0 s = false.
Hypothesis Cut : cut_w G m'.
Hypothesis Hty : exists t, Mem.load Mint32 m' pool (oo + O_INTERACT_TYPE) = Some (Vint t)
    /\ In (Int.unsigned t) wmotr_interact_types /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE.
Notation CT := (ObjExit.cut (Mem.nextblock m0) m').
Notation X1 := (MarioSplice.splice CT m0 bm 4 128).
Hypothesis Msr : (forall ch z, Mem.load ch m' bm z = Mem.load ch m0 bm z)
  \/ (Mem.load Mint32 m0 bm 12 = Some (Vint (Int.repr LidHold.A_WAIT)) \/ Mem.load Mint32 m0 bm 12 = Some (Vint RD))
     /\ Mem.load Mint32 m' bm 12 = Some (Vint RD)
     /\ (exists s, Mem.load Mint16unsigned m' bm 24 = Some (Vint s)) /\ (exists t, Mem.load Mint16unsigned m' bm 26 = Some (Vint t))
     /\ (Mem.load Mint32 m' bm 128 = Mem.load Mint32 m0 bm 128 \/ Mem.load Mint32 m' bm 128 = Some (OW.slot_v pool k0)).
Hypothesis OwC : OW.obj_w G bm CT.
Hypothesis OwX : OW.obj_w G bm X1.

Let Le : Ple (Mem.nextblock m0) (Mem.nextblock m') := proj1 Fr.
Let HM : MWF m0 := proj2 (proj2 (proj1 A)).
Let vs : forall id b, Genv.find_symbol G id = Some b -> Plt b (Mem.nextblock m0)
  := fun id b S => Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (mwf_real_nextbound lp bm bc oc0 SafeB m0 HM).
Lemma ctl : forall ch b z, Plt b (Mem.nextblock m0) -> Mem.load ch CT b z = Mem.load ch m' b z.
Proof. intros. apply ObjExit.cut_load_old; assumption. Qed.
Lemma wb_ms : forall z, BuddyReal.WB lp pool bm k0 bm z -> tkc z.
Proof.
  intros z [(E & _) | [(id & I & S) | [(id & I & S) | (_ & M)]]].
  - pose proof E as E1. rewrite E1 in Hbm. pose proof (Genv.genv_vars_inj _ _ _ Hbm Hp) as X. vm_compute in X. discriminate X.
  - rewrite (Genv.genv_vars_inj _ _ _ S Hbm) in I. exfalso. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - rewrite (Genv.genv_vars_inj _ _ _ S Hbm) in I. exfalso. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I.
  - exact M.
Qed.
Lemma wb_bm : forall z, BuddyReal.WB lp pool bm k0 bm z -> 4 <= z < 132.
Proof. intros z W. pose proof (wb_ms z W) as M. unfold tkc in M. lia. Qed.
Lemma nv_ct : BhvStep.nvB (NvTab.PVr lp m0) m0 CT.
Proof.
  destruct NV as (PB & NC). split.
  - intros b o k p Hb. rewrite ObjExit.cut_perm. split; [ intros (_ & H); exact (proj1 (PB b o k p Hb) H) | intros H; exact (conj Hb (proj2 (PB b o k p Hb) H)) ].
  - intros b o Hb Hr Hne. exact (NC b o Hb (proj2 (proj1 (ObjExit.cut_perm _ _ _ _ _ _) Hr)) Hne).
Qed.
Lemma x_bytes : forall z, ZMap.get z ((Mem.mem_contents X1) !! bm) = ZMap.get z ((Mem.mem_contents m0) !! bm) \/ ~ 4 <= z < 132 /\ ZMap.get z ((Mem.mem_contents X1) !! bm) = ZMap.get z ((Mem.mem_contents m') !! bm).
Proof.
  intros z. destruct (Z_le_dec 4 z) as [L | L]; [ destruct (Z_lt_dec z 132) as [R | R] | ].
  - left. exact (MarioSplice.spl_in CT m0 bm 4 128 z ltac:(change (Z.of_nat 128) with 128; lia)).
  - right. split; [ lia | ]. cbn [MarioSplice.splice Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_outside. rewrite Mem.getN_length. right. change (Z.of_nat 128) with 128. lia.
  - right. split; [ lia | ]. cbn [MarioSplice.splice Mem.mem_contents]. rewrite PMap.gss. apply Mem.setN_outside. lia.
Qed.
Lemma x_oth : forall b z, b <> bm -> ZMap.get z ((Mem.mem_contents X1) !! b) = ZMap.get z ((Mem.mem_contents m') !! b).
Proof. intros b z N. cbn [MarioSplice.splice Mem.mem_contents]. rewrite PMap.gso by exact N. reflexivity. Qed.
Lemma nv_x : BhvStep.nvB (NvTab.PVr lp m0) m0 X1.
Proof.
  destruct nv_ct as (PB & NC). split; [ exact PB | ]. intros b o Hb Hr Hne. destruct (eq_block b bm) as [-> | N].
  - destruct (x_bytes o) as [E | (_ & E)]; [ destruct (Hne E) | ]. rewrite E in Hne |- *. exact (NC bm o Hb Hr Hne).
  - rewrite (x_oth b o N) in Hne |- *. exact (NC b o Hb Hr Hne).
Qed.
(* off the bytes his update writes X1 is the old memory, Mario's whole block included *)
Lemma x_un : Mem.unchanged_on (fun b z => b = bm \/ ~ BuddyReal.WB lp pool bm k0 b z) m0 X1.
Proof.
  constructor.
  - cbn [MarioSplice.splice Mem.nextblock]. apply Ple_refl.
  - intros b o k p _ V. exact (iff_sym (proj1 nv_x b o k p V)).
  - intros b o H Pr. assert (V : Mem.valid_block m0 b) by exact (Mem.perm_valid_block _ _ _ _ _ Pr).
    assert (K : ~ BuddyReal.WB lp pool bm k0 b o -> ZMap.get o ((Mem.mem_contents m') !! b) = ZMap.get o ((Mem.mem_contents m0) !! b)).
    { intros N. exact (Mem.unchanged_on_contents _ _ _ (proj2 Fr) b o (conj V N) Pr). }
    destruct (eq_block b bm) as [-> | N].
    + destruct (x_bytes o) as [E | (N1 & E)]; [ exact E | ]. rewrite E. apply K. intros W. exact (N1 (wb_bm o W)).
    + rewrite (x_oth b o N). destruct H as [-> | H]; [ destruct (N eq_refl) | exact (K H) ].
Qed.
Lemma LCS : NvTab.LC lp m0 SafeB.
Proof.
  split; [ | split; [ | split ] ].
  - intros x b Hx S. unfold NvTab.gsv in Hx. unfold mem_id in Hx. rewrite existsb_app in Hx. apply orb_prop in Hx as [Hx | Hx]; [ exact (proj1 (proj2 (proj2 Hsyms)) x b Hx S) | exact (SpawnInit.sbs_bhv lp SafeB Hsyms x b Hx S) ].
  - intros b (s & Hs & S). exact (SpawnInit.sbs_bhv lp SafeB Hsyms s b (proj1 (forallb_forall _ _) scr_bd s Hs) S).
  - exact (mwf_real_safe_valid lp bm bc oc0 SafeB m0 HM).
  - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc oc0 SafeB m0 b ofs b' o' HM Hb L).
Qed.
(* gCurrentObject holds a slot, so every closed set of blocks has the pool *)
Lemma pv_pool : NvTab.PVr lp m0 pool.
Proof.
  intros S (H1 & _ & _ & H4). apply (H4 bco Ptrofs.zero pool (Ptrofs.repr oo)); [ exact (H1 behavior_script._gCurrentObject bco ltac:(vm_compute; reflexivity) Hco) | exact Cur ].
Qed.
Lemma closed_at : forall m1, BhvStep.nvB (NvTab.PVr lp m0) m0 m1 -> forall b ofs b' o', SafeB b -> Mem.loadv Mptr m1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b'.
Proof.
  intros m1 N. exact (BhvStep.closed_nvB SafeB SafeB m0 m1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB LCS) N) (fun b H => H) (proj1 (proj2 (proj2 LCS))) (proj2 (proj2 (proj2 LCS)))).
Qed.
(* a map closed on m0 that knows the globals is closed on m1 *)
Lemma cl_at : forall m1, BhvStep.nvB (NvTab.PVr lp m0) m0 m1 -> Mem.nextblock m1 = Mem.nextblock m0 ->
  forall gp, closed_by gp m0 -> (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) -> closed_by gp m1.
Proof.
  intros m1 N Nb gp Hcl Hsy. pose (S := fun b : block => gp b <> None).
  assert (HS : NvTab.LC lp m0 S).
  { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
    - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ Hcl E).
    - intros b ofs b' o' Hb' L. exact (closed_load gp m0 Mptr b _ _ Hcl Hb' L). }
  exact (ObjExit.nvB_closed S gp m0 m1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) N) Nb (fun b H => H)).
Qed.

Lemma x_pc : An X1.
Proof.
  pose proof A as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
  rewrite Hp in S1. injection S1 as <-. pose proof A as (_ & P0 & _).
  pose proof P0 as (_ & _ & _ & Hf0 & _ & _ & Lv).
  destruct UnloadRows.dm_bpg as (gd & Hdm).
  destruct (SpawnInit.linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
  assert (sv : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
  { intros k Hk E. unfold OW.slot_v, OW.OSZ, OW.NSLOT in *. apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E. cbv beta iota in E.
    rewrite !Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
  pose proof nv_x as NX. pose proof x_un as UX.
  assert (UW : Mem.unchanged_on (fun b z => ObjCreate.KP pool oo b z /\ ~ rgb lp WS b) m0 X1).
  { refine (Mem.unchanged_on_implies _ _ _ _ UX _). intros b z (K & R) _. destruct (eq_block b bm) as [E | N]; [ left; exact E | right ].
    intros [(-> & d & D & ->) | [(id & I & S) | [(id & I & S) | (E & _)]]].
    - unfold BuddyReal.ownw, BuddyReal.ownb in D. unfold ObjCreate.KP, OW.OSZ in *. destruct K as [K | K]; [ exact (K eq_refl) | lia ].
    - apply R. exists id. split; [ unfold WS; apply in_or_app; left; exact I | exact S ].
    - apply R. exists id. split; [ unfold WS; apply in_or_app; right; exact I | exact S ].
    - exact (N E). }
  assert (LX : forall ch b z, b <> pool -> ~ rgb lp WS b -> Mem.load ch X1 b z = Mem.load ch m0 b z).
  { intros ch b z N1 N2. destruct (plt b (Mem.nextblock m0)) as [V | V].
    - apply (Mem.load_unchanged_on_1 _ _ _ ch b z UW V). intros i _. split; [ left; exact N1 | exact N2 ].
    - destruct (Mem.load ch X1 b z) eqn:E1; [ exfalso; apply V; exact (load_valid _ _ _ _ _ E1) | ]. destruct (Mem.load ch m0 b z) eqn:E2; [ exfalso; apply V; exact (load_valid _ _ _ _ _ E2) | reflexivity ]. }
  assert (LB : forall id b, Genv.find_symbol G id = Some b -> In id lvl_rd_ids -> id <> camera._sObjectCutscene -> ~ rgb lp WS b).
  { intros id b S I N (x & Ix & Sx). pose proof (Genv.genv_vars_inj _ _ _ S Sx) as <-. pose proof (proj1 (forallb_forall _ _) ws_l id Ix) as Q. cbv beta in Q.
    apply orb_prop in Q as [Q | Q]; [ | exact (N (proj1 (Pos.eqb_eq _ _) Q)) ]. unfold SpawnPc.notin in Q. apply negb_true_iff in Q.
    assert (T : existsb (Pos.eqb id) lvl_rd_ids = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  assert (PL : forall id b, Genv.find_symbol G id = Some b -> In id lvl_rd_ids -> b <> pool).
  { intros id b S I ->. rewrite (Genv.genv_vars_inj _ _ _ S Hp) in I. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I. }
  assert (Nbo : forall bo, Genv.find_symbol G camera._sObjectCutscene = Some bo -> bo <> bm).
  { intros bo S ->. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X. vm_compute in X. discriminate X. }
  assert (LV : lvl_w G X1).
  { assert (Au : aud_w G X1).
    { apply (aud_w_unch G m0 X1); [ | exact (lvl_w_aud G m0 Lv) ]. intros b ch z (id & I & S).
      assert (I2 : In id lvl_rd_ids) by (unfold lvl_rd_ids; apply in_or_app; right; apply in_or_app; right; exact I).
      apply LX; [ exact (PL id b S I2) | apply (LB id b S I2) ]. intros ->. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I. }
    assert (K : forall b ch z, lw_blk G m0 b -> ~ ablk G [camera._sObjectCutscene] b -> Mem.load ch X1 b z = Mem.load ch m0 b z).
    { intros b ch z Hb' N. destruct (lvl_rd_cases G m0 b Lv (or_introl Hb')) as [(id & I & S) | NS].
      - apply LX; [ exact (PL id b S I) | apply (LB id b S I) ]. intros ->. apply N. exists camera._sObjectCutscene. split; [ left; reflexivity | exact S ].
      - apply LX; [ intros ->; exact (NS _ Hp) | intros (id & _ & S); exact (NS _ S) ]. }
    assert (Ko : forall id b ch z, In id lvl_ids -> Genv.find_symbol G id = Some b -> Mem.load ch X1 b z = Mem.load ch m0 b z).
    { intros id b ch z I S. assert (I2 : In id lvl_rd_ids) by (unfold lvl_rd_ids; apply in_or_app; left; exact I).
      apply LX; [ exact (PL id b S I2) | apply (LB id b S I2) ]. intros ->. vm_compute in I. repeat (destruct I as [I | I]; [ discriminate I | ]). exact I. }
    apply (HoleX.lvl_w_unch_ww G m0 X1); [ | | exact Au | | | exact Lv ].
    - intros b ch z Hb' _ Nw. apply (K b ch z Hb'). intros (id & [<- | []] & S). apply Nw. exists camera._sObjectCutscene. split; [ right; right; left; reflexivity | exact S ].
    - intros ab S z _. assert (I2 : In mario._gMarioAnimsBuf lvl_rd_ids) by (unfold lvl_rd_ids, cam_rd_ids; apply in_or_app; right; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
      apply LX; [ exact (PL _ ab S I2) | apply (LB _ ab S I2); vm_compute; discriminate ].
    - destruct Lv as (_ & _ & (W1 & W2 & W3 & W4 & W5) & _). split; [ | split; [ | split; [ | split ] ] ].
      + intros bp bw Sp Sw. rewrite (fun ch z I => Ko _ bp ch z I Sp), (fun ch z I => Ko _ bw ch z I Sw) by (apply Generic.PermWalk.inl_id_In; vm_compute; reflexivity). exact (W1 bp bw Sp Sw).
      + intros b S. rewrite (fun ch z I => Ko _ b ch z I S) by (apply Generic.PermWalk.inl_id_In; vm_compute; reflexivity). exact (W2 b S).
      + intros b S. rewrite (fun ch z I => Ko _ b ch z I S) by (apply Generic.PermWalk.inl_id_In; vm_compute; reflexivity). exact (W3 b S).
      + intros b1 b2 S9 S8. rewrite (fun ch z I => Ko _ b1 ch z I S9), (fun ch z I => Ko _ b2 ch z I S8) by (apply Generic.PermWalk.inl_id_In; vm_compute; reflexivity). exact (W4 b1 b2 S9 S8).
      + intros b S. rewrite (fun ch z I => Ko _ b ch z I S) by (apply Generic.PermWalk.inl_id_In; vm_compute; reflexivity). exact (W5 b S).
    - intros b S. destruct (Cut b S) as (n & L & Cn). exists n. split; [ | exact Cn ]. rewrite <- L.
      rewrite <- (ctl Mint8unsigned b 0 (vs _ _ S)).
      apply (fr_load _ CT X1 _ b 0 (MarioSplice.spl_fr CT m0 bm 4 128)); [ unfold Mem.valid_block; rewrite ObjExit.cut_nb; exact (vs _ _ S) | ]. intros i _ (E & _). exact (Nbo b S E). }
  destruct Hty as (t & Lt & It).
  assert (Npb : pool <> bm). { intros E. rewrite E in Hp. pose proof (Genv.genv_vars_inj _ _ _ Hp Hbm) as X. vm_compute in X. discriminate X. }
  refine (SpawnPc.pobjc_core lp bm Hbm bc oc0 SafeB Hbc pool la fl bpg Hp S2 S3 Hb WS ws1 m0 X1 k0 A eq_refl (proj1 NX)
    (Mem.unchanged_on_implies _ _ _ _ UW (fun b z H _ => proj2 H)) _ (closed_at X1 NX) Hk0 _ _ _ _ OwX LV).
  - intros gp Hc _ Hs. exists gp. split; [ exact (fun b H => H) | exact (cl_at X1 NX eq_refl gp Hc Hs) ].
  - exists t. split; [ | exact It ]. rewrite <- Lt, <- (ctl Mint32 pool _ (vs _ _ Hp)).
    apply (fr_load _ CT X1 _ pool _ (MarioSplice.spl_fr CT m0 bm 4 128)); [ unfold Mem.valid_block; rewrite ObjExit.cut_nb; exact (vs _ _ Hp) | ]. intros i _ (E & _). exact (Npb E).
  - intros X. discriminate X.
  - intros gmo' S L. rewrite S5 in S. injection S as <-. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
    pose proof (Rx0 OW.MARIOS ltac:(left; reflexivity)) as R. unfold OW.runs, OW.ld32 in R. rewrite SK.CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
    rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R.
  - intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & _ & _ & Pk).
    rewrite L in Lu. rewrite (sv k Rk ltac:(congruence)) in Pk.
    destruct Pk as [Pk | Pk]; [ rewrite (Rx0 OW.POLES ltac:(right; left; reflexivity)) in Pk | rewrite (Rx0 OW.CANS ltac:(do 2 right; left; reflexivity)) in Pk ]; discriminate Pk.
Qed.

Theorem ct_pc : An CT.
Proof.
  assert (XL : forall ch b z, (b <> bm \/ (forall i, z <= i < z + size_chunk ch -> ~ 4 <= i < 132)) -> Mem.load ch X1 b z = Mem.load ch CT b z).
  { intros ch b z H. destruct (plt b (Mem.nextblock m0)) as [V | V].
    - apply (fr_load _ CT X1 ch b z (MarioSplice.spl_fr CT m0 bm 4 128)); [ unfold Mem.valid_block; rewrite ObjExit.cut_nb; exact V | ].
      change (Z.of_nat 128) with 128. intros i Hi (E & R). destruct H as [H | H]; [ exact (H E) | exact (H i Hi ltac:(lia)) ].
    - assert (N : forall m1, Mem.nextblock m1 = Mem.nextblock m0 -> Mem.load ch m1 b z = None).
      { intros m1 E. destruct (Mem.load ch m1 b z) eqn:L; [ exfalso; apply V; rewrite <- E; exact (load_valid _ _ _ _ _ L) | reflexivity ]. }
      rewrite (N X1 eq_refl), (N CT eq_refl). reflexivity. }
  assert (Xm : forall ch z, Mem.load ch X1 bm z = Mem.load ch m0 bm z).
  { intros ch z. apply (Mem.load_unchanged_on_1 _ _ _ ch bm z x_un (vs _ _ Hbm)). intros i _. left. reflexivity. }
  assert (Cm : forall ch z, Mem.load ch CT bm z = Mem.load ch m' bm z) by (intros ch z; exact (ctl ch bm z (vs _ _ Hbm))).
  refine (BuddyTalk.talk_pc lp bm bc oc0 SafeB Hbm Hbc pool X1 CT Hp (fun ch b z N => eq_sym (XL ch b z (or_introl N))) eq_refl _ _ (closed_at CT nv_ct) _ OwC _ x_pc).
  - split; [ apply Ple_refl | intros; apply iff_refl ].
  - intros g Hg _. pose proof A as (_ & (_ & _ & _ & (_ & (d & F) & _) & _) & _).
    set (S := fun b : block => fw_gp d b <> None).
    assert (H1 : closed_by (fw_gp d) X1) by exact (cl_at X1 nv_x eq_refl _ (ff_HC _ _ _ _ F) (ff_HS _ _ _ _ F)).
    exists (StHole.junion g (fw_gp d)).
    assert (Jl : forall b, g b <> None -> StHole.junion g (fw_gp d) b <> None).
    { intros b Hb. destruct (g b) as [(b1 & d1) |] eqn:Eb; [ | destruct (Hb eq_refl) ]. rewrite (StHole.junion_l _ _ _ _ _ Eb). discriminate. }
    split; [ exact Jl | ].
    refine (ObjExit.nvB_closed S _ X1 CT (StHole.closed_union _ _ _ Hg H1) _ eq_refl _).
    + assert (LS : NvTab.LC lp m0 S).
      { split; [ intros x b _ Hs; exact (ff_HS _ _ _ _ F x b Hs) | split; [ intros b (id & _ & Hs); exact (ff_HS _ _ _ _ F id b Hs) | split ] ].
        - intros b Hb'. unfold S in Hb'. destruct (fw_gp d b) as [[b1 e] |] eqn:E; [ | contradiction ]. exact (closed_valid_mapped _ _ _ _ _ (ff_HC _ _ _ _ F) E).
        - intros b ofs b' o' Hb' L. exact (closed_load (fw_gp d) m0 Mptr b _ _ (ff_HC _ _ _ _ F) Hb' L). }
      destruct (NvTab.nvB_mono _ _ _ _ (fun b H => H S LS) nv_ct) as (PB & NC). split; [ intros b o k p _; apply iff_refl | ].
      intros b o Hb Hr Hne. apply (NC b o Hb Hr). destruct (eq_block b bm) as [-> | N].
      * destruct (x_bytes o) as [E | (_ & E)]; [ rewrite <- E; exact Hne | destruct (Hne (eq_sym E)) ].
      * destruct (Hne (eq_sym (x_oth b o N))).
    + intros b Hb. unfold S in Hb. destruct (fw_gp d b) as [(b1 & d1) |] eqn:Eb; [ | destruct (Hb eq_refl) ].
      intros X. pose proof (StHole.junion_r _ _ (proj1 Hg) (proj1 H1) _ _ _ Eb). congruence.
  - exact (pv_pool SafeB LCS).
  - destruct Msr as [S | (A0 & A2 & S2 & T2 & U)]; [ left; intros ch z; rewrite Cm, Xm; exact (S ch z) | right ].
    split; [ | rewrite !Xm, !Cm; split; [ exact A0 | split; [ exact A2 | split; [ exact S2 | split; [ exact T2 | ] ] ] ] ].
    + intros ch z N. rewrite Cm, Xm. apply (fr_load _ m0 m' ch bm z Fr (vs _ _ Hbm)). intros i Hi W.
      exact (N i Hi (wb_ms i W)).
    + destruct U as [U | U]; [ left; exact U | right; eexists; exact U ].
Qed.

Theorem cut_pc : An m'.
Proof.
  pose proof ct_pc as P. pose proof P as (_ & (_ & _ & _ & (_ & (d & F) & _) & _) & _).
  destruct P as (P1 & P2 & P3 & _ & _ & P6).
  destruct (NewKeep.new_pcS lp bm Hbm bc oc0 SafeB Hbc (fw_gp d) CT m' (ff_HC _ _ _ _ F) (ff_HS _ _ _ _ F) (ObjExit.cut_unch _ _ Le) True True (fun _ _ => I)
    (conj P1 (conj P2 (conj P3 (conj I P6))))) as (Q1 & Q2 & Q3 & _ & Q6).
  exact (conj Q1 (conj Q2 (conj Q3 (conj I (conj (phiw_surf_apart lp bm _ m' Q2) Q6))))).
Qed.
End CUT.
