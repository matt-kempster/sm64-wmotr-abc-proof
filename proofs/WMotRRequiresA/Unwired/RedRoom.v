(* ======================================================================= *)
(* RedRoom.v -- bhvRedCoin@5, bhv_init_room (GOAL 2 objects).               *)
(*   glob_pc    Pobjc across a change of ObjFrame.allow_n's globals only     *)
(*   hg_pc      ... and of a hole of ONE slot (PreKeep.hole_pc), whatever    *)
(*              script the slot runs, in one step                            *)
(*   hole_exit  INVk across a native whose whole effect is such a change     *)
(*   room_keep  native_res_on at bhvRedCoin@5: it stores oRoom, and          *)
(*              find_floor stores its counters                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_data surface_collision area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab NativeVals
  ObjInv ObjRows ObjExit SpawnPc SpawnRow UnloadRows StepFree GsfrKeep PreKeep SlotHole PostKeep NativeSweep.
From SM64.Proofs Require SpawnBodies FpuFloor.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SCO := SM64.Generated.surface_collision.

(* the running slot but oRoom, raw word 70 *)
Definition XR : list (Z * Z) := [(0, 416); (420, 608)].
Definition room_ids : list ident :=
  [OH._is_item_in_array; SCO._find_floor_from_list; SCO._find_floor; OH._bhv_init_room].
Definition room_tab : list ObjFrame.s_cand := Eval vm_compute in
  ObjFrame.s_rounds (Some ObjFrame.allow_n) XR 6
    (filter (fun c => let '(f, _, _) := c in ObjSelf.mem_i f room_ids) ObjFrame.s_start).
Lemma room_tab_ok : forallb (ObjFrame.s_ent_ok (Some ObjFrame.allow_n) XR (ObjFrame.s_tab_of room_tab)) room_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma room_null : BhvStep.has_null OH._bhv_init_room room_tab = true.
Proof. vm_compute. reflexivity. Qed.

Section SLOT.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation rg := (rgb lp ObjFrame.allow_n).
  Variables (pool : block) (k0 : Z).
  Hypothesis Hpool : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.

  (* ---- 1. everything of Pobjc but obj_w: GsfrKeep.gsfr_pc's proof ---- *)
  Section PC.
  Variables g g1 : mem.
  Hypothesis HP : Pobjc g.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Rx0 : forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false.
  Hypothesis U : Mem.unchanged_on (fun b z => ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis Hty : exists t, Mem.load Mint32 g1 pool (k0 * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
    /\ In (Int.unsigned t) wmotr_interact_types /\ Int.unsigned t <> INTERACT_POLE /\ Int.unsigned t <> INTERACT_CANNON_BASE.
  Hypothesis Av : ClearKeep.pflag = true -> forall a, In a OW.ANGV ->
    Mem.load Mint32 g1 pool (k0 * OW.OSZ + (136 + 4 * a)) = Mem.load Mint32 g pool (k0 * OW.OSZ + (136 + 4 * a)).
  Hypothesis How1 : OW.obj_w G bm g1.

  Theorem slot_pc : Pobjc g1.
  Proof.
    pose proof HP as ((_ & _ & HM) & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (Hring la rs S2 Hr) as Hin.
    assert (sp_ne0 : forall k, OW.sp_vm G pool g k -> k <> k0) by exact (GsfrKeep.sp_ne g G pool k0 Rx0).
    assert (sv_inj : forall k, 0 <= k < OW.NSLOT -> OW.slot_v pool k = OW.slot_v pool k0 -> k = k0).
    { intros k Hk E. assert (Eo : Ptrofs.repr (k * OW.OSZ) = Ptrofs.repr (k0 * OW.OSZ)) by (unfold OW.slot_v in E; congruence).
      pose proof (PreKeep.Uj k Hk) as U1. rewrite Eo, (PreKeep.Uj k0 Hk0) in U1. unfold OW.OSZ in U1. lia. }
    assert (Mne : forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 g gmo 0 = Some (OW.slot_v pool k) -> k <> k0).
    { intros k Hk L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
      intros ->. pose proof (Rx0 OW.MARIOS ltac:(apply GsfrKeep.ex_in; vm_compute; reflexivity)) as R.
      unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
      rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
    assert (LCS : NvTab.LC lp g SafeB).
    { split; [ exact HSafeB_gsv | split; [ exact HSafeB_scr | split ] ].
      - exact (mwf_real_safe_valid lp bm bc0 oc0 SafeB g HM).
      - intros b ofs b' o' Hb L. exact (mwf_real_chase_step lp bm bc0 oc0 SafeB g b ofs b' o' HM Hb L). }
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp UnloadRows.SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    destruct GsfrKeep.aw_ok as (W1 & W2 & W3).
    assert (U' : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z
                   /\ ObjCreate.KP pool (k0 * OW.OSZ) b z /\ ~ rg b) g g1).
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (_ & HK & Na) _. exact (conj HK Na). }
    assert (R7' : forall b ofs b' o', SafeB b -> Mem.loadv Mptr g1 (Vptr b ofs) = Some (Vptr b' o') -> SafeB b').
    { apply (BhvStep.closed_nvB SafeB SafeB g g1 (NvTab.nvB_mono _ _ _ _ (fun b H => H SafeB LCS) NV) (fun b H => H)).
      - exact (proj1 (proj2 (proj2 LCS))).
      - exact (proj2 (proj2 (proj2 LCS))). }
    assert (CL : forall gp, closed_by gp g -> gp pool <> None ->
              (forall id b, Genv.find_symbol G id = Some b -> gp b <> None) ->
              exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' g1).
    { intros gp Hcl _ Hsy. exists gp. split; [ intros b H; exact H | ].
      pose (S := fun b : block => gp b <> None).
      assert (HS : NvTab.LC lp g S).
      { split; [ intros x b _ Hs; exact (Hsy x b Hs) | split; [ intros b (id & _ & Hs); exact (Hsy id b Hs) | split ] ].
        - intros b Hb'. unfold S in Hb'. destruct (gp b) as [[b1 d] |] eqn:E; [ | contradiction ].
          exact (closed_valid_mapped _ _ _ _ _ Hcl E).
        - intros b ofs b' o' Hb' L. exact (closed_load gp g Mptr b _ _ Hcl Hb' L). }
      exact (ObjExit.nvB_closed S gp g g1 Hcl (NvTab.nvB_mono _ _ _ _ (fun b H => H S HS) NV) NB (fun b H => H)). }
    refine (SpawnPc.pobjc_core lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym pool la fl bpg Hpool S2 S3 Hb ObjFrame.allow_n W1
              g g1 k0 HP NB (proj1 NV) U' CL R7' Hk0 Hty (fun Pf => or_intror (or_intror (Av Pf))) _ _ How1 _).
    - intros gmo' Hs. rewrite S5 in Hs. injection Hs as <-. intros L. exact (Mne k0 Hk0 L eq_refl).
    - intros a La Ha L. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (k & Rk & Lu & Sk & _).
      rewrite L in Lu. exact (sp_ne0 k Sk (sv_inj k Rk ltac:(congruence))).
    - eapply SpawnPc.lvl1; try eassumption.
      eapply SpawnPc.aud1; eassumption.
  Qed.
  End PC.

  (* ---- 2. obj_w, the rings, the cursors across a change of allow_n's globals ---- *)
  Section GL.
  Variables g g1 : mem.
  Hypothesis LG : forall b, ~ rg b -> forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Lemma gl_sym : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ObjFrame.allow_n = false ->
    forall ch z, Mem.load ch g1 b z = Mem.load ch g b z.
  Proof using LG.
    intros id b Hs N. apply LG. intros (x & Hx & Hs'). pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as ->.
    assert (E : existsb (Pos.eqb x) ObjFrame.allow_n = true) by (apply existsb_exists; exists x; exact (conj Hx (Pos.eqb_refl x))).
    congruence.
  Qed.
  Lemma gl_pool : forall ch z, Mem.load ch g1 pool z = Mem.load ch g pool z.
  Proof using LG Hpool. exact (gl_sym _ pool Hpool ltac:(vm_compute; reflexivity)). Qed.
  Lemma gl_cl : forallb (fun id => negb (existsb (Pos.eqb id) ObjFrame.allow_n))
    (PK.ow_ids ++ map v_s vm_tab ++ OW.BH3) = true.
  Proof using Type. vm_compute. reflexivity. Qed.
  Lemma gl_ow : OW.obj_w G bm g -> OW.obj_w G bm g1.
  Proof using LG Hbm_sym.
    assert (K : forall id, In id (PK.ow_ids ++ map v_s vm_tab ++ OW.BH3) -> existsb (Pos.eqb id) ObjFrame.allow_n = false).
    { intros id H. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) gl_cl id H)). }
    apply (PK.obj_w_unch g g1 G bm).
    - intros id b Hin Hs. exact (gl_sym id b Hs (K id (in_or_app _ _ _ (or_introl Hin)))).
    - intros b Hb. apply LG. intros (id & _ & Hs). pose proof (Genv.genv_symb_range _ _ Hs). unfold Plt, Ple in *. lia.
    - intros z _. exact (gl_sym _ bm Hbm_sym ltac:(vm_compute; reflexivity) Mint32 z).
    - intros s b Hin Hs. exact (gl_sym s b Hs (K s (in_or_app _ _ _ (or_intror Hin)))).
  Qed.
  Lemma gl_rings : forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la.
  Proof using LG Hpool.
    intros la Sl. apply (PK.rings_eq g g1).
    - intros ch' k off _ _ _ _ _. exact (gl_pool _ _).
    - intros z'. apply PK.ld32_eq. exact (gl_sym _ la Sl ltac:(vm_compute; reflexivity)).
  Qed.
  Lemma gl_cmd : forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD).
  Proof using LG Hpool. intros j. apply PK.ld32_eq. exact gl_pool. Qed.
  Lemma gl_tsa : OW.tsa G g1 = OW.tsa G g.
  Proof using LG.
    unfold OW.tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [b |] eqn:Hs; [ | reflexivity ].
    rewrite (gl_sym _ b Hs ltac:(vm_compute; reflexivity)). reflexivity.
  Qed.
  End GL.

  (* ---- 3. a hole of slot k0 and the globals, together ---- *)
  Variable Hole : Z -> Prop.
  Hypothesis HB : forall i, Hole i -> 0 <= i < OW.OSZ.
  Hypothesis HR : forall a b i, SlotHole.RDn a b -> a <= i < b -> ~ Hole i.
  Hypothesis HS : forall a b i, SlotHole.SPW a b -> a <= i < b -> ~ Hole i.
  Definition KH (g : mem) (b : block) (z : Z) : Prop :=
    (b = pool /\ ~ Hole (z - k0 * OW.OSZ)) \/ (b <> pool /\ ~ rg b).

  Section HG.
  Variables g g1 : mem.
  Hypothesis U : Mem.unchanged_on (KH g) g g1.
  Hypothesis PB : BhvStep.pback g g1.
  Hypothesis NB : Mem.nextblock g1 = Mem.nextblock g.
  Hypothesis Vp : Mem.valid_block g pool.
  Variable bcc : block.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Vb : Mem.valid_block g bcc.

  Definition gh : mem := ObjRows.fol g1 g pool bcc (k0 * OW.OSZ) 608.
  Lemma Hpb : pool <> bcc.
  Proof using Hpool Hbcc. exact (ClearKeep.symne_b _ _ _ _ _ Hbcc Hpool ltac:(vm_compute; reflexivity)). Qed.
  Lemma rg_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ObjFrame.allow_n = false -> ~ rg b.
  Proof using Type.
    intros id b Hs N (x & Hx & Hs'). pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as ->.
    assert (E : existsb (Pos.eqb x) ObjFrame.allow_n = true) by (apply existsb_exists; exists x; exact (conj Hx (Pos.eqb_refl x))).
    congruence.
  Qed.
  Lemma gh_perm : forall b o k p, Mem.perm gh b o k p <-> Mem.perm g b o k p.
  Proof using NB.
    intros b o k p. unfold gh. rewrite ObjRows.fol_perm, NB. split; [ intros (_ & H); exact H | ].
    intros H. split; [ exact (Mem.perm_valid_block _ _ _ _ _ H) | exact H ].
  Qed.
  Lemma gh_in : forall o, k0 * OW.OSZ <= o < k0 * OW.OSZ + 608 ->
    ZMap.get o ((Mem.mem_contents gh) !! pool) = ZMap.get o ((Mem.mem_contents g1) !! pool).
  Proof using Type. intros o H. assert (E : Z.of_nat 608 = 608) by reflexivity. apply (ObjRows.fol_pool_in g1 g pool bcc _ 608 o). rewrite E. exact H. Qed.
  Lemma gh_out : forall o, ~ (k0 * OW.OSZ <= o < k0 * OW.OSZ + 608) ->
    ZMap.get o ((Mem.mem_contents gh) !! pool) = ZMap.get o ((Mem.mem_contents g) !! pool).
  Proof using Type. intros o H. assert (E : Z.of_nat 608 = 608) by reflexivity. apply (ObjRows.fol_pool_out g1 g pool bcc _ 608 o). rewrite E. exact H. Qed.
  Lemma cp : forall o, ~ Hole (o - k0 * OW.OSZ) -> Mem.perm g pool o Cur Readable ->
    ZMap.get o ((Mem.mem_contents g1) !! pool) = ZMap.get o ((Mem.mem_contents g) !! pool).
  Proof using U. intros o H P. exact (Mem.unchanged_on_contents _ _ _ U pool o (or_introl (conj eq_refl H)) P). Qed.
  Lemma cb : forall b o, b <> pool -> ~ rg b -> Mem.perm g b o Cur Readable ->
    ZMap.get o ((Mem.mem_contents g1) !! b) = ZMap.get o ((Mem.mem_contents g) !! b).
  Proof using U. intros b o N H P. exact (Mem.unchanged_on_contents _ _ _ U b o (or_intror (conj N H)) P). Qed.
  Lemma nbcc : ~ rg bcc.
  Proof using Hbcc. exact (rg_ne _ _ Hbcc BhvStep.bc_not_allow). Qed.

  Lemma gh_ch : PreKeep.CH pool k0 Hole (fun _ => True) g gh.
  Proof using U NB Hpool Hbcc HB.
    split; [ | split ].
    - constructor.
      + unfold gh. rewrite ObjRows.fol_nb, NB. apply Ple_refl.
      + intros b o k p _ _. symmetry. apply gh_perm.
      + intros b o Hn Hr. destruct (peq b pool) as [-> | Np].
        * assert (Nh : ~ Hole (o - k0 * OW.OSZ)) by (intros H; exact (Hn (conj eq_refl H))).
          destruct (zle (k0 * OW.OSZ) o) as [L1 | L1]; [ destruct (zlt o (k0 * OW.OSZ + 608)) as [L2 | L2] | ];
            [ rewrite gh_in by lia; exact (cp o Nh Hr) | apply gh_out; lia .. ].
        * destruct (peq b bcc) as [-> | Nb].
          -- unfold gh. rewrite (ObjRows.fol_bc g1 g pool bcc _ 608 Hpb). exact (cb bcc o Np nbcc Hr).
          -- unfold gh. exact (ObjRows.fol_other g1 g pool bcc _ 608 b o Np Nb).
    - split; [ intros b o k p _; apply gh_perm | ]. intros b o _ _ _.
      destruct (ZMap.get o (Mem.mem_contents gh) !! b) as [ | | v q n ]; try exact I. destruct v; exact I.
    - unfold gh. rewrite ObjRows.fol_nb. exact NB.
  Qed.
  Lemma gh_gl : forall b, ~ rg b -> forall ch z, Mem.load ch g1 b z = Mem.load ch gh b z.
  Proof using U NB PB Hpool Hbcc HB.
    assert (NBh : Mem.nextblock gh = Mem.nextblock g1) by (unfold gh; apply ObjRows.fol_nb).
    assert (U1 : Mem.unchanged_on (fun b _ => ~ rg b) gh g1).
    { constructor.
      - rewrite NBh. apply Ple_refl.
      - intros b o k p _ Hv. unfold Mem.valid_block in Hv. rewrite NBh, NB in Hv. rewrite gh_perm. symmetry. exact (PB b o k p Hv).
      - intros b o Hn Hr. apply gh_perm in Hr. destruct (peq b pool) as [-> | Np].
        + destruct (zle (k0 * OW.OSZ) o) as [L1 | L1]; [ destruct (zlt o (k0 * OW.OSZ + 608)) as [L2 | L2] | ];
            [ symmetry; apply gh_in; lia | rewrite gh_out by lia; apply cp; [ intros H; apply HB in H; unfold OW.OSZ in *; lia | exact Hr ] .. ].
        + rewrite (cb b o Np Hn Hr). destruct (peq b bcc) as [-> | Nb]; symmetry; unfold gh.
          * rewrite (ObjRows.fol_bc g1 g pool bcc _ 608 Hpb). exact (cb bcc o Np nbcc Hr).
          * exact (ObjRows.fol_other g1 g pool bcc _ 608 b o Np Nb). }
    intros b Hn ch z. destruct (plt b (Mem.nextblock gh)) as [V | V].
    - apply (Mem.load_unchanged_on_1 _ gh g1 ch b z U1 V). intros i _. exact Hn.
    - assert (A : forall m, Mem.nextblock m = Mem.nextblock gh -> Mem.load ch m b z = None).
      { intros m E. destruct (Mem.load ch m b z) eqn:L; [ exfalso | reflexivity ]. apply V. rewrite <- E.
        exact (BhvStep.valid_of_load _ _ _ _ _ L). }
      rewrite (A g1 (eq_sym NBh)), (A gh eq_refl). reflexivity.
  Qed.

  Hypothesis HP : Pobjc g.
  Hypothesis NV : BhvStep.nvB (NvTab.PVr lp g) g g1.
  Hypothesis Hring : forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k0 (concat rs).
  Hypothesis Rx0 : forall s, In s OW.sp_scripts -> OW.runs G pool g k0 s = false.
  Hypothesis Rw : OW.runs G pool g k0 OW.WSPL = false.
  Hypothesis HF : forall i, 116 <= i < 118 \/ 140 <= i < 144 -> ~ Hole i.

  Theorem hg_pc : Pobjc g1
    /\ (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la)
    /\ (forall i, OW.ld32 g1 pool (i * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (i * OW.OSZ + OW.O_CMD))
    /\ OW.tsa G g1 = OW.tsa G g /\ StepFree.sfr G g g1.
  Proof.
    pose proof gh_ch as C1. pose proof gh_gl as C2.
    assert (LP : forall ch z, Mem.load ch g1 pool z = Mem.load ch gh pool z) by exact (C2 pool (rg_ne _ _ Hpool ltac:(vm_compute; reflexivity))).
    assert (LK : forall ch off, 0 <= off -> off + size_chunk ch <= OW.OSZ -> SlotHole.SPW off (off + size_chunk ch) ->
       Mem.load ch g1 pool (k0 * OW.OSZ + off) = Mem.load ch g pool (k0 * OW.OSZ + off)).
    { intros ch off A B C. rewrite LP. exact (PreKeep.h_k pool k0 Hole _ HB HS g gh C1 ch k0 off A B (or_intror C)). }
    assert (Cmd0 : forall j, OW.ld32 gh pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD))
      by exact (PreKeep.h_cmd pool k0 Hole _ HB HS g gh C1).
    pose proof HP as (_ & Hphi & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C)).
    rewrite Hpool in S1. injection S1 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Hr.
    pose proof (Hring la rs S2 Hr) as Hin.
    assert (Mne : Mem.load Mint32 g gmo 0 <> Some (OW.slot_v pool k0)).
    { intros L. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k0 Hk0 L) as (sm & _ & Es & ((b & Sb & Lc) & _)).
      pose proof (Rx0 OW.MARIOS ltac:(apply GsfrKeep.ex_in; vm_compute; reflexivity)) as R.
      unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, Lc in R. unfold OW.sym_is, OW.MARIOS in R.
      rewrite <- Es, Sb, Pos.eqb_refl in R. discriminate R. }
    assert (Owh : OW.obj_w G bm gh).
    { eapply PreKeep.h_ow; try eassumption.
      - intros _ b o Hs L. exfalso. rewrite Cmd0 in L. pose proof (Rx0 OW.CANS ltac:(apply GsfrKeep.ex_in; vm_compute; reflexivity)) as R.
        unfold OW.runs in R. rewrite L in R. unfold OW.sym_is in R. rewrite Hs, Pos.eqb_refl in R. discriminate R.
      - apply (PreKeep.h_flg lp pool k0 Hole _ HB HS g gh C1). intros i Hi. apply HF. right. exact Hi.
      - intros R. rewrite Rw in R. discriminate R.
      - unfold SlotHole.fb0. rewrite (PreKeep.h_ld pool k0 Hole _ g gh C1); [ reflexivity | ].
        intros _ i Hi. apply HF. left. unfold OW.O_FLAGS in Hi. cbn [size_chunk] in Hi. lia. }
    pose proof (gl_ow gh g1 C2 Owh) as How1.
    split; [ | split; [ | split; [ | split ] ] ].
    - refine (slot_pc g g1 HP Hring Rx0 _ NV NB _ _ How1).
      + refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (HK & Nr) _. unfold KH. destruct (peq b pool) as [-> | Np]; [ left | right; exact (conj Np Nr) ].
        split; [ reflexivity | ]. intros Hh. pose proof (HB _ Hh) as B. unfold ObjCreate.KP in HK. unfold OW.OSZ in *.
        destruct HK as [HK | [HK | [HK | [HK | [HK | HK]]]]]; [ exact (HK eq_refl) | lia | lia | | | ].
        * refine (HS 4 20 (z - k0 * 608) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | lia ].
        * refine (HS 96 108 (z - k0 * 608) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | lia ].
        * refine (HS 0 2 (z - k0 * 608) _ _ Hh); [ unfold SlotHole.SPW; clear; lia | lia ].
      + destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & Hkm & Lg & _ & Kd0).
        destruct (Kd0 k0 Hin (fun E => Mne ltac:(rewrite E; exact Lg))) as (t & Lt & It & _). exists t.
        split; [ rewrite LK; [ exact Lt | .. ]; unfold SlotHole.SPW, O_INTERACT_TYPE, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia | ].
        split; [ exact It | ].
        split; intros E; apply (GsfrKeep.sp_ne g G pool k0 Rx0 k0); try reflexivity;
          [ exact (proj1 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C) k0 t Hin Lt (or_introl E))
          | exact (proj1 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C) k0 t Hin Lt (or_intror E)) ].
      + intros _ a Ha.
        assert (Ha' : 35 <= a <= 37)
          by (unfold OW.ANGV in Ha; cbn [In] in Ha; destruct Ha as [<- | [<- | [<- | []]]]; lia).
        apply LK; unfold SlotHole.SPW, OW.OSZ; cbn [size_chunk]; lia.
    - intros la' Sl. rewrite (gl_rings gh g1 C2 la' Sl). exact (PreKeep.h_rings lp pool k0 Hpool Hole _ HB HS g gh C1 la' Sl).
    - intros i. rewrite (gl_cmd gh g1 C2 i). exact (Cmd0 i).
    - rewrite (gl_tsa gh g1 C2). exact (PreKeep.h_tsa lp pool k0 Hpool Hole _ g gh C1).
    - apply (StepFree.sfr_ld lp bm g g1 Hphi). intros b z _ K.
      assert (Np : b <> pool) by exact (StepFree.kb_ne G _ pool Hpool eq_refl b K).
      assert (Nr : ~ rg b).
      { intros (id & Hid & Hs). refine (StepFree.kb_ne G id b Hs _ b K eq_refl).
        assert (A : forallb (fun x => negb (existsb (Pos.eqb x) StepFree.sfr_ids)) ObjFrame.allow_n = true) by (vm_compute; reflexivity).
        exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) A id Hid)). }
      rewrite (C2 b Nr). exact (PreKeep.h_off pool k0 Hole _ g gh C1 Mint32 b z Np).
  Qed.
  End HG.
End SLOT.
