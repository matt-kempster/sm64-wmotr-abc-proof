(* ======================================================================= *)
(* EmaPost.v -- the frame half of MarioEnd.EMB: what a memory m' has from m *)
(* when the globals MarioFoot.mf_ids, every other slot but its              *)
(* oInteractStatus, and the cells hc of his own slot k0 are kept.           *)
(*   k_rings k_free k_run  the rings, the free list, whose script runs       *)
(*   k_kb k_place k_lists  KB, bplace, lists_ok                              *)
(*   k_bw k_opt k_pin      BW, OPT, PIN (GFP); k_spw SpW, given the audio    *)
(*                         and the tables' clauses after                     *)
(* RUN: his cursor cell (460) still points into his script at m'.            *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_script memory area debug behavior_data level_update mario surface_load.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop ObjStep BhvVM MarioFoot FfWorld TabDef.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace BuddyPlace ObjLists NonTerTurn OtherKeep SpawnWalk SpawnHold SlotUpd.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module OW := ObjWorld.
Module MF := MarioFoot.
Module OLP := object_list_processor.
Module BP := BuddyPlace.
Module OL := ObjLists.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 60.

Definition hc : list (Z * memory_chunk) := [(4, Mint32); (8, Mint32); (12, Mint32); (96, Mint32); (100, Mint32); (104, Mint32); (116, Mint16signed); (524, Mint32)].

Section EP.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (pool la fl gol gmo bco : block) (k0 : Z) (m m' : mem).
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Rk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Kn : Ple (Mem.nextblock m) (Mem.nextblock m').
Definition gk_ok (id : ident) : bool := existsb (Pos.eqb id) MF.mf_ids && negb (Pos.eqb id behavior_script._gCurBhvCommand).
Hypothesis Kg : forall id b ch z, gk_ok id = true -> Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m b z.
Hypothesis Ko : forall k d ch, 0 <= k < OW.NSLOT -> k <> k0 -> MF.offist d ch -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Hypothesis Kh : forall d ch, In (d, ch) hc -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Mem.load ch m pool (k0 * OW.OSZ + d).
Hypothesis RUN : OW.runs G pool m' k0 bhvM = true.
Hypothesis RUN0 : OW.runs G pool m k0 bhvM = true.

Ltac gkc := vm_compute; reflexivity.
Lemma ka : forall k d ch, 0 <= k < OW.NSLOT -> In (d, ch) hc -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d).
Proof.
  intros k d ch R I. destruct (Z.eq_dec k k0) as [-> | N]; [ exact (Kh d ch I) | ]. apply (Ko k d ch R N).
  unfold hc in I. cbn [In] in I. unfold MF.offist, MF.MF_IST.
  repeat (destruct I as [I | I]; [ injection I as <- <-; cbn [size_chunk]; lia | ]). destruct I.
Qed.
Ltac inl := unfold hc; repeat (first [ left; reflexivity | right ]).
Lemma k_rings : OW.rings m' pool la = OW.rings m pool la.
Proof.
  apply ObjStep.rings_link.
  - intros k R. unfold OW.ld32, OW.O_PREV, OW.O_NEXT. rewrite !CM.load_eq. split; [ exact (ka k 100 Mint32 R ltac:(inl)) | exact (ka k 96 Mint32 R ltac:(inl)) ].
  - intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (Kg OLP._gObjectListArray la Mint32 z ltac:(gkc) Hl).
Qed.
Lemma k_free : OW.free_list m' pool fl = OW.free_list m pool fl.
Proof.
  apply ObjStep.free_link.
  - intros k R. unfold OW.ld32. rewrite !CM.load_eq. exact (ka k 96 Mint32 R ltac:(inl)).
  - intros z. unfold OW.ld32. rewrite !CM.load_eq. exact (Kg OLP._gFreeObjectList fl Mint32 z ltac:(gkc) Hf).
Qed.
Lemma k_cmd : forall k, 0 <= k < OW.NSLOT -> k <> k0 -> Mem.load Mint32 m' pool (k * OW.OSZ + 460) = Mem.load Mint32 m pool (k * OW.OSZ + 460).
Proof. intros k R N. apply (Ko k 460 Mint32 R N). unfold MF.offist, MF.MF_IST. cbn [size_chunk]. lia. Qed.
Lemma run_word : forall x, OW.runs G pool x k0 bhvM = true -> exists b o, Genv.find_symbol G bhvM = Some b /\ Mem.load Mint32 x pool (k0 * OW.OSZ + 460) = Some (Vptr b o).
Proof. intros x R. exact (OL.runs_load G pool x k0 bhvM R). Qed.
(* the same scripts run in the same slots *)
Lemma k_run : forall k id, 0 <= k < OW.NSLOT -> OW.runs G pool m' k id = OW.runs G pool m k id.
Proof.
  intros k id R. destruct (Z.eq_dec k k0) as [-> | N].
  - destruct (run_word m RUN0) as (b & o & S & L). destruct (run_word m' RUN) as (b' & o' & S' & L'). rewrite S in S'. injection S' as <-.
    change OW.O_CMD with 460 in *. unfold OW.runs, OW.ld32. change OW.O_CMD with 460. rewrite !CM.load_eq, L, L'. reflexivity.
  - unfold OW.runs, OW.ld32. change OW.O_CMD with 460. rewrite !CM.load_eq, (k_cmd k R N). reflexivity.
Qed.
Lemma k_rr : forall rs i id, OW.rings m pool la = Some rs -> (i < OW.NLIST)%nat -> ring_runs G m' pool la i id = ring_runs G m pool la i id.
Proof.
  intros rs i id Vr Hi. pose proof k_rings as E. rewrite Vr in E. unfold ring_runs. rewrite (ObjLoop.rings_nth _ _ _ _ Vr i Hi), (ObjLoop.rings_nth _ _ _ _ E i Hi).
  cbv beta iota. f_equal. apply filter_ext_in. intros k I. apply k_run. exact (ObjLoop.ring_k _ _ _ _ i _ Vr Hi I).
Qed.
Lemma all_len : forall x rs, OW.rings x pool la = Some rs -> List.length rs = OW.NLIST.
Proof.
  intros x rs E. refine (proj1 (proj1 (ObjRing.rings_iff pool x la rs _) E)). intros X. subst la. pose proof (Genv.genv_vars_inj G _ _ Hl Hp) as Y. discriminate Y.
Qed.
Lemma k_mo : Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0.
Proof. exact (Kg OLP._gMarioObject gmo Mint32 0 ltac:(gkc) Hmo). Qed.
Lemma k_scr : OW.scr_ok G m -> OW.scr_ok G m'.
Proof.
  apply OW.scr_ok_ext. intros s b I S ch z. apply (Kg s b ch z); [ | exact S ].
  assert (C : forallb (fun s => gk_ok s) (map BhvVM.v_s BhvVM.vm_tab) = true) by (vm_compute; reflexivity).
  exact (proj1 (forallb_forall _ _) C s I).
Qed.
Notation KB := (NonTerTurn.KB lp pool la gmo).
Theorem k_kb : forall rs, KB m rs -> KB m' rs.
Proof.
  intros rs [A B (k & I & L) D E]. constructor.
  - rewrite k_rings. exact A.
  - exact B.
  - exists k. split; [ exact I | rewrite k_mo; exact L ].
  - intros j Ij. change OW.O_CMD with 460. destruct (Z.eq_dec j k0) as [-> | N].
    + destruct (run_word m' RUN) as (b & o & _ & L'). exists b, o. exact L'.
    + destruct (D j Ij) as (b & o & L'). exists b, o. rewrite (k_cmd j); [ exact L' | | exact N ].
      apply in_concat in Ij as (l & Il & Ik). destruct (In_nth _ _ [] Il) as (i & Hi & <-). refine (ObjLoop.ring_k m pool la rs i _ A _ Ik).
      pose proof (all_len m rs A) as El. lia.
  - exact (k_scr E).
Qed.
Theorem k_lists : OL.lists_ok G m -> OL.lists_ok G m'.
Proof.
  intros (p & l & g & rs & S1 & S2 & S3 & R & (k & Ek & L) & W). rewrite Hp in S1. injection S1 as <-. rewrite Hl in S2. injection S2 as <-. rewrite Hmo in S3. injection S3 as <-.
  exists pool, la, gmo, rs. do 3 (split; [ assumption | ]). split; [ rewrite k_rings; exact R | split; [ exists k; split; [ exact Ek | rewrite k_mo; exact L ] | ] ].
  intros i j Hi Ij. pose proof (W i j Hi Ij) as (id & b & o & I1 & I2 & I3 & I4). change OW.O_CMD with 460 in I4.
  destruct (Z.eq_dec j k0) as [-> | N].
  - destruct (run_word m RUN0) as (b1 & o1 & S & L1). destruct (run_word m' RUN) as (b2 & o2 & S' & L2). rewrite S in S'. injection S' as <-.
    rewrite L1 in I4. injection I4 as -> ->. exists id, b, o2. exact (conj I1 (conj I2 (conj I3 L2))).
  - exists id, b, o. split; [ exact I1 | split; [ exact I2 | split; [ exact I3 | ] ] ]. change OW.O_CMD with 460. rewrite (k_cmd j); [ exact I4 | | exact N ].
    refine (ObjLoop.ring_k _ _ _ _ i _ R _ Ij). unfold OL.nt_rings in Hi. cbn [In] in Hi. change OW.NLIST with 13%nat. lia.
Qed.
(* the lids and the buddy *)
Theorem k_place : BP.bplace G m -> OL.lists_ok G m -> (forall k, In k (match OW.rings m pool la with Some rs => nth 4 rs [] ++ nth 9 rs [] | None => [] end) -> k <> k0) -> BP.bplace G m'.
Proof.
  intros (p1 & l1 & lk & bk & S1 & S2 & R9 & R4 & A & B) (p & l & g & rs & T1 & T2 & _ & R & _) Ne. rewrite Hp in S1, T1. injection S1 as <-. injection T1 as <-. rewrite Hl in S2, T2. injection S2 as <-. injection T2 as <-.
  rewrite R in Ne. exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | ] ].
  split; [ rewrite (k_rr rs 9%nat _ R ltac:(change OW.NLIST with 13%nat; lia)); exact R9 | split; [ rewrite (k_rr rs 4%nat _ R ltac:(change OW.NLIST with 13%nat; lia)); exact R4 | ] ].
  assert (In_ : forall i id js j, (i = 4 \/ i = 9)%nat -> ring_runs G m pool la i id = Some js -> In j js -> 0 <= j < OW.NSLOT /\ j <> k0).
  { intros i id js j Hi Rr I. unfold ring_runs in Rr. assert (Hn : (i < OW.NLIST)%nat) by (change OW.NLIST with 13%nat; lia).
    rewrite (ObjLoop.rings_nth _ _ _ _ R i Hn) in Rr. injection Rr as <-. apply filter_In in I as (I & _). split; [ exact (ObjLoop.ring_k _ _ _ _ i _ R Hn I) | ].
    apply Ne. apply in_or_app. destruct Hi as [-> | ->]; [ left | right ]; exact I. }
  split.
  - intros k I. destruct (In_ 9%nat _ lk k (or_intror eq_refl) R9 I) as (Hk & _). destruct (A k I) as (b & Sb & L). exists b. split; [ exact Sb | ]. change OW.O_BHV with 524 in *. rewrite (ka k 524 Mint32 Hk ltac:(inl)). exact L.
  - intros k I. destruct (In_ 4%nat _ bk k (or_introl eq_refl) R4 I) as (Hk & N).
    assert (Kc : forall ch d, d + size_chunk ch <= 308 /\ 0 <= d \/ 312 <= d /\ d + size_chunk ch <= 608 -> Mem.load ch m' pool (k * OW.OSZ + d) = Mem.load ch m pool (k * OW.OSZ + d))
      by (intros ch d D; apply (Ko k d ch Hk N); pose proof (size_chunk_pos ch); unfold MF.offist, MF.MF_IST; lia).
    destruct (B k I) as (b & w & L & D). exists b, w. unfold BP.fresh, BP.settled, BP.ldfl, LidPlace.bstill in *. change OW.O_CMD with 460 in *.
    repeat rewrite <- !Z.add_assoc in *. repeat rewrite Kc by (cbn [size_chunk]; lia). exact (conj L D).
Qed.
Lemma k_gfp : SpawnWalk.GFP lp m -> SpawnWalk.GFP lp m'.
Proof. intros H bpe bg S1 S2. destruct (H bpe bg S1 S2) as (o & L). exists o. rewrite (Kg memory._gGfxPoolEnd bpe Mint32 0 ltac:(gkc) S1). exact L. Qed.
Lemma k_pin : SpawnWalk.PIN lp m -> SpawnWalk.PIN lp m'.
Proof.
  intros (A & B & C). split; [ | split; [ | exact (k_gfp C) ] ].
  - intros bp bs S1 S2. rewrite (Kg mario._gMarioState bp Mint32 0 ltac:(gkc) S1). exact (A bp bs S1 S2).
  - intros b S. rewrite (Kg behavior_data._bhvBowserCourseRedCoinStar b Mint32 0 ltac:(gkc) S). exact (B b S).
Qed.
Lemma k_at : OW.bhv_at G pool m k0 -> OW.bhv_at G pool m' k0.
Proof.
  intros (id & I & b & S & L). exists id. split; [ exact I | exists b; split; [ exact S | ] ]. change OW.O_BHV with 524 in *. rewrite (ka k0 524 Mint32 Rk0 ltac:(inl)). exact L.
Qed.
Notation BW := (SlotUpd.BW lp pool bco k0).
Theorem k_bw : BW m -> BW m'.
Proof.
  intros [A (b & S & T) C D E]. constructor.
  - exact (k_scr A).
  - exists b. split; [ exact S | ]. intros j id N. destruct (T j id N) as (hb & Sh & L). exists hb. split; [ exact Sh | ]. rewrite (Kg behavior_script._BehaviorCmdTable b Mint32 _ ltac:(gkc) S). exact L.
  - rewrite (Kg OLP._gCurrentObject bco Mint32 0 ltac:(gkc) Hco). exact C.
  - exact (k_at D).
  - assert (C3 : forallb gk_ok OW.BH3 = true) by (vm_compute; reflexivity).
    intros id I. destruct (E id I) as (b1 & v & S1 & L). exists b1, v. split; [ exact S1 | ]. rewrite (Kg id b1 Mint32 0 (proj1 (forallb_forall _ _) C3 id I) S1). exact L.
Qed.
Lemma k_opt : SpawnWalk.OPT lp pool k0 m -> SpawnWalk.OPT lp pool k0 m'.
Proof.
  intros (A & B & C). split; [ | split; [ | exact (k_at C) ] ].
  - intros b o L. rewrite (ka k0 104 Mint32 Rk0 ltac:(inl)) in L. exact (A b o L).
  - intros g b o S L. rewrite (Kg OLP._gMarioObject g Mint32 0 ltac:(gkc) S) in L. exact (B g b o S L).
Qed.
End EP.
