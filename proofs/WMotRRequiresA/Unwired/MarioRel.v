(* ======================================================================= *)
(* MarioRel.v -- one memory g of Mario's turn, and every later one.          *)
(*   LC D    what is kept from g: the other slots and the globals (Hk), the  *)
(*           surfaces (LK), the script lists (LSR), the display-list pool's  *)
(*           end, sDebugPage = 0, his own cells in D                         *)
(*   LS D    LC and the script's cells (SlotUpd.BW)                          *)
(*   ls_own  through a step inside his own slot; ls_new through a fresh      *)
(*           local; lc_free, hk_free the free of cur_obj_update's local         *)
(*   PSTEP   what one particle spawn keeps (ps_bset: every row whose script  *)
(*           is in LinkWalk.bset); ps_ls: so LS and SpW stay                 *)
(*   rel_h5  GS at g and LC at the end, his script's base kept: H5 Sn1       *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_list_processor behavior_script memory area level_update camera surface_load behavior_data debug.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjLoop ObjSelf ObjFrame ObjSpawn LinkWalk SurfObj SurfXf.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd LidView NonTerWalk NonTerTurn OtherKeep SpawnWalk SpawnHold SlotUpd BoxHold CoinHold ScriptHold SurfSame ListRel.
From SM64.Proofs.WMotRRequiresA.Unwired Require MarioKeep SurfSo MarioStage MarioRaw MarioPart.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Module NW := NonTerWalk.
Module NT := NonTerTurn.
Module CH := CoinHold.
Module MR := MarioRaw.
Notation fr := SurfXf.fr.
Set Default Timeout 120.

(* the cells of his slot no part of cur_obj_update around his native writes *)
Definition DL (d : Z) : Prop := 140 <= d < 144 \/ 160 <= d < 172 \/ 504 <= d < 512 \/ 524 <= d < 528.
Lemma oids_off : forall id, In id CH.oids -> id <> memory._gGfxPoolEnd /\ id <> debug._sDebugPage /\ id <> OLP._gCurrentObject.
Proof.
  assert (C : forallb (fun id => negb (Pos.eqb id memory._gGfxPoolEnd) && negb (Pos.eqb id debug._sDebugPage) && negb (Pos.eqb id OLP._gCurrentObject)) CH.oids = true) by (vm_compute; reflexivity).
  intros id I. pose proof (proj1 (forallb_forall _ _) C id I) as Q. cbv beta in Q. apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & Q2).
  apply negb_true_iff in Q1, Q2, Q3. apply Pos.eqb_neq in Q1, Q2, Q3. exact (conj Q1 (conj Q2 Q3)).
Qed.

Section REL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol gmo bco PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OLP._gCurrentObject = Some bco.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Notation oo := (k0 * OW.OSZ).
Notation SPW := (SpawnHold.SpW lp pool bco la fl gol k0).
Notation BW := (SlotUpd.BW lp pool bco k0).
Notation HK rs := (OtherKeep.Hk lp pool la PB no so rs k0).
Notation LK := (SurfSame.LK lp PB no).
Notation LSR := (ListRel.LSR G k0).
Notation GFP := (SpawnWalk.GFP lp).
Notation KD := (LidUpd.KDg pool k0).
(* sDebugPage is 0: the two debug natives of his script do nothing *)
Definition DBG (m : mem) : Prop := forall b, Genv.find_symbol G debug._sDebugPage = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k0)).

Record LC (rs : list (list Z)) (g : mem) (D : Z -> Prop) (m : mem) : Prop := {
  l_n : Ple (Mem.nextblock g) (Mem.nextblock m);
  l_k : HK rs g m;
  l_l : LK g m;
  l_r : LSR g m;
  l_g : GFP m;
  l_p : DBG m;
  l_d : KD D g m }.
Definition LS rs g D m : Prop := LC rs g D m /\ BW m.

Section BASE.
Variables (rs : list (list Z)) (g : mem).
Hypothesis Vr : OW.rings g pool la = Some rs.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock g).
Hypothesis PBv : Mem.valid_block g PB.
Lemma ls_0 : forall D, GFP g -> DBG g -> BW g -> LS rs g D g.
Proof.
  intros D A B C. split; [ constructor | exact C ].
  - apply Ple_refl.
  - exact (OtherKeep.hk_refl lp pool la PB no so rs k0 g Vr).
  - apply SurfSame.lk_r.
  - apply ListRel.lsr_refl.
  - exact A.
  - exact B.
  - intros ch d v _ L. exact L.
Qed.
Lemma lc_dn : forall (D D' : Z -> Prop) m, (forall d, D' d -> D d) -> LC rs g D m -> LC rs g D' m.
Proof. intros D D' m S [A1 A2 A3 A4 A5 A6 A7]. constructor; try assumption. intros ch d v W L. exact (A7 ch d v (fun i Hi => S i (W i Hi)) L). Qed.
(* the script's cells, from any later memory *)
Lemma bw_own : forall D F m m', LS rs g D m -> CH.ownr lp pool k0 F -> (forall q, 524 <= q - oo < 528 -> ~ F pool q) -> fr F m m' -> BW m'.
Proof.
  intros D F m m' (A & B) O N R. destruct (OtherKeep.hk_r _ _ _ _ _ _ _ _ _ _ (l_k _ _ _ _ A)) as (rs1 & R1 & _). pose proof (Ple_trans _ _ _ N0 (l_n _ _ _ _ A)) as N1.
  refine (BoxHold.bw_ow lp pool la bco PB no so Gl k0 rs1 m m' (CH.own_hk lp pool la PB no so Hp Hl k0 rs1 m R1 N1 F m m' O (Ple_refl _) R (OtherKeep.hk_refl lp pool la PB no so rs1 k0 m R1)) _ _ B).
  - apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (SlotUpd.bw_o _ _ _ _ _ B)). intros i _ Q. destruct (O _ _ Q) as [(E & _) | (id & I & S)].
    + subst bco. discriminate (Genv.genv_vars_inj G _ _ Hco Hp).
    + exact (proj2 (proj2 (oids_off id I)) (Genv.genv_vars_inj G _ _ S Hco)).
  - intros ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply N. pose proof (W (i - oo) ltac:(lia)) as X. cbv beta in X. exact X.
Qed.
Lemma lc_own : forall D F m m', CH.ownr lp pool k0 F -> (forall q, D (q - oo) -> ~ F pool q) -> fr F m m' -> LC rs g D m -> LC rs g D m'.
Proof.
  intros D F m m' O N R [A1 A2 A3 A4 A5 A6 A7]. constructor.
  - exact (Ple_trans _ _ _ A1 (proj1 R)).
  - exact (OtherKeep.hk_t _ _ _ _ _ _ _ _ _ _ _ A2 (CH.own_hk lp pool la PB no so Hp Hl k0 rs g Vr N0 F m m' O A1 R A2)).
  - exact (SurfSame.lk_t _ _ _ _ _ _ A3 (CH.own_lk lp pool PB no Hp Gl k0 g N0 PBv F m m' O A1 R)).
  - exact (ListRel.lsr_trans _ _ _ _ _ A4 (ScriptHold.own_lsr (LM := 12%nat) lp pool la Hp Hl 1%positive (fun _ => eq_refl) k0 g N0 F m m' O A1 R)).
  - apply (ScriptHold.gx_fr lp F m m' R); [ | exact A5 ]. intros b Sb z Q. destruct (O _ _ Q) as [(E & _) | (id & I & S)].
    + subst b. discriminate (Genv.genv_vars_inj G _ _ Sb Hp).
    + exact (proj1 (oids_off id I) (Genv.genv_vars_inj G _ _ S Sb)).
  - intros b Sb. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A6 b Sb)). intros z _ Q. destruct (O _ _ Q) as [(E & _) | (id & I & S)].
    + subst b. discriminate (Genv.genv_vars_inj G _ _ Sb Hp).
    + exact (proj1 (proj2 (oids_off id I)) (Genv.genv_vars_inj G _ _ S Sb)).
  - intros ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A7 ch d v W L)). intros i Hi. apply N. exact (W (i - oo) ltac:(lia)).
Qed.
Lemma ls_own : forall D F m m', CH.ownr lp pool k0 F -> (forall q, D (q - oo) -> ~ F pool q) -> (forall q, 524 <= q - oo < 528 -> ~ F pool q) -> fr F m m' -> LS rs g D m -> LS rs g D m'.
Proof. intros D F m m' O N N1 R A. split; [ exact (lc_own D F m m' O N R (proj1 A)) | exact (bw_own D F m m' A O N1 R) ]. Qed.
(* the free of a local that m0 (g, or a memory before it) had not *)
Lemma lc_free : forall D m0 bF m m', Ple (Genv.genv_next G) (Mem.nextblock m0) -> Mem.valid_block m0 PB -> Ple (Mem.nextblock m0) (Mem.nextblock g) ->
  ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> HK rs g m' -> LC rs g D m -> LC rs g D m'.
Proof.
  intros D m0 bF m m' M0 P0 Le N R K' [A1 A2 A3 A4 A5 A6 A7]. pose proof (Ple_trans _ _ _ Le A1) as A0.
  assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (N (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) M0))).
  constructor.
  - exact (Ple_trans _ _ _ A1 (proj1 R)).
  - exact K'.
  - exact (SurfSame.lk_t _ _ _ _ _ _ A3 (CH.free_lk lp PB no m0 M0 P0 bF m m' N R A0)).
  - exact (ListRel.lsr_trans _ _ _ _ _ A4 (ScriptHold.free_lsr lp pool la Hp Hl k0 m0 M0 bF m m' N R A0)).
  - apply (ScriptHold.gx_fr lp _ m m' R); [ | exact A5 ]. intros b Sb z E. exact (NG _ _ Sb E).
  - intros b Sb. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A6 b Sb)). intros z _ E. exact (NG _ _ Sb E).
  - intros ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (A7 ch d v W L)). intros i _ E. exact (NG _ _ Hp E).
Qed.
(* hk_g asks a global's block or the camera's, so not bF, live at g or not *)
Lemma hk_free : forall bF m m', (forall id b, Genv.find_symbol G id = Some b -> b <> bF) -> (forall b w, gl G g Mint32 camera._gCamera 0 = Some (Vptr b w) -> b <> bF) ->
  fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock g) (Mem.nextblock m) -> HK rs g m -> HK rs g m'.
Proof.
  intros bF m m' NG NC R P [K1 K2 K3]. constructor.
  - intros i j Hi I Nj ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (K1 i j Hi I Nj ch d v W L)). intros q _ E. exact (NG _ _ Hp E).
  - intros ch b q v N1 N2 N3 N4 L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (K2 ch b q v N1 N2 N3 N4 L)). intros i _.
    destruct N4 as [(id & S) | C]; [ exact (NG _ _ S) | destruct (C Gl) as (o & E); exact (NC _ _ E) ].
  - apply (CH.rgs_ex lp pool la Hp Hl rs g N0 _ m m' P R); [ intros j i _ _ E; exact (NG _ _ Hp E) | intros i E; exact (NG _ _ Hl E) | exact K3 ].
Qed.
Lemma ls_new : forall D b m m', ~ Mem.valid_block m b -> fr (fun b' _ => b' = b) m m' -> LS rs g D m -> LS rs g D m'.
Proof.
  intros D b m m' N R (A & B). assert (Ng : ~ Mem.valid_block g b) by (intros V; exact (N (Plt_Ple_trans _ _ _ V (l_n _ _ _ _ A)))).
  split; [ exact (lc_free D g b m m' N0 PBv (Ple_refl _) Ng R (CH.free_hk lp pool la PB no so Hp Hl k0 rs g N0 b m m' Ng R (l_n _ _ _ _ A) (l_k _ _ _ _ A)) A) | ].
  destruct (OtherKeep.hk_r _ _ _ _ _ _ _ _ _ _ (l_k _ _ _ _ A)) as (rs1 & R1 & _). pose proof (Ple_trans _ _ _ N0 (l_n _ _ _ _ A)) as N1.
  assert (NG : forall id b1, Genv.find_symbol G id = Some b1 -> b1 <> b) by (intros id b1 S ->; exact (N (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N1))).
  refine (BoxHold.bw_ow lp pool la bco PB no so Gl k0 rs1 m m' (CH.free_hk lp pool la PB no so Hp Hl k0 rs1 m N1 b m m' N R (Ple_refl _) (OtherKeep.hk_refl lp pool la PB no so rs1 k0 m R1)) _ _ B).
  - apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (SlotUpd.bw_o _ _ _ _ _ B)). intros i _ E. exact (NG _ _ Hco E).
  - intros ch d v _ L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i _ E. exact (NG _ _ Hp E).
Qed.

(* ---- one particle spawn ---- *)
Definition PSTEP (m m' : mem) : Prop := SPW rs m' /\ HK rs m m' /\ LSR m m' /\ GFP m'
  /\ (forall ch d v, (exists r, In r MarioPart.PW /\ fst r <= d /\ d + size_chunk ch <= snd r) -> Mem.load ch m pool (k0 * OW.OSZ + d) = Some v -> Mem.load ch m' pool (k0 * OW.OSZ + d) = Some v)
  /\ (forall ch id b z v, Genv.find_symbol G id = Some b -> ObjSelf.mem_i id (level_update._gMarioStates :: LinkWalk.xgl ++ LinkWalk.skipl) = false -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v)
  /\ LK m m'.
Lemma ps_bset : forall bf fd m vs t m' vr, Genv.find_symbol G MarioPart.SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SPW rs m -> Mem.valid_block m PB -> MarioPart.ROWA lp vs -> eval_funcall function_entry2 G m fd vs t m' vr -> PSTEP m m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff P V R Ev.
  destruct (MarioPart.part_step lp H12 Hsq pool bco la fl bpg gol PB no so Hp Hco Hl Hf Hb Hgl k0 Hk0 rs g bf fd m vs t m' vr Vr Sf Ff P R Ev) as (A & B & C & D & E & F).
  split; [ exact A | split; [ exact B | split; [ exact C | split; [ exact D | split; [ exact E | split; [ exact F | ] ] ] ] ] ].
  exact (MarioStage.part_lk lp H12 Hsq pool bco la fl bpg gol PB no Hp Hco Hl Hf Hb Hgl Gl k0 Hk0 rs bf fd m vs t m' vr Sf Ff P V R Ev).
Qed.
Lemma ps_ls : forall m m', LS rs g DL m -> PSTEP m m' -> LS rs g DL m' /\ SPW rs m'.
Proof.
  intros m m' ([A1 A2 A3 A4 A5 A6 A7] & B) (W & K & L & P & C & X & S). split; [ | exact W ].
  assert (KP : KD DL m m').
  { intros ch d v Wd Ld. apply C; [ | exact Ld ]. pose proof (size_chunk_pos ch) as Sz. pose proof (Wd d ltac:(lia)) as E0. pose proof (Wd (d + size_chunk ch - 1) ltac:(lia)) as E1.
    assert (E2 : ~ (d <= 200 < d + size_chunk ch)) by (intros Q; pose proof (Wd 200 Q) as X9; unfold DL in X9; lia).
    unfold DL in E0, E1. destruct (Z_lt_le_dec d 224) as [Lt | Ge].
    - exists (104, 224). split; [ right; left; reflexivity | cbn [fst snd]; lia ].
    - exists (228, 608). split; [ right; right; left; reflexivity | cbn [fst snd]; lia ]. }
  split; [ constructor | ].
  - exact (Ple_trans _ _ _ A1 (proj1 S)).
  - exact (OtherKeep.hk_t _ _ _ _ _ _ _ _ _ _ _ A2 K).
  - exact (SurfSame.lk_t _ _ _ _ _ _ A3 S).
  - exact (ListRel.lsr_trans _ _ _ _ _ A4 L).
  - exact P.
  - intros b Sb. exact (X _ debug._sDebugPage b 0 _ Sb ltac:(vm_compute; reflexivity) (A6 b Sb)).
  - intros ch d v Wd Ld. exact (KP ch d v Wd (A7 ch d v Wd Ld)).
  - refine (BoxHold.bw_ow lp pool la bco PB no so Gl k0 rs m m' K _ _ B).
    + exact (X _ OLP._gCurrentObject bco 0 _ Hco ltac:(vm_compute; reflexivity) (SlotUpd.bw_o _ _ _ _ _ B)).
    + intros ch d v Wd Ld. apply (KP ch d v); [ | exact Ld ]. intros i Hi. pose proof (Wd i Hi) as Q. cbv beta in Q. unfold DL. lia.
Qed.
End BASE.

(* ---- the end: H5 at the turn's last memory ---- *)
Variables (bm bc bnp : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Notation GS := (MR.GS lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0).
Theorem rel_h5 : forall rs g m', GS rs g -> LC rs g DL m' -> OtherKeep.same_scr pool k0 g m' -> OW.obj_w G bm m' -> NW.H5 lp bm bc oc0 SafeB pool la HF.Sn1 m'.
Proof.
  intros rs g m' Q [A1 A2 A3 A4 A5 A6 A7] S O'. pose proof Q as [H K0 Mi Ml _ _ _ So Ln _ _ Vk _].
  pose proof (NT.kb_r _ _ _ _ _ _ K0) as Vr.
  pose proof (MR.g_vc lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs g Q) as Vc.
  pose proof (MR.g_9 lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs g Q) as N9.
  pose proof (MR.g_nr lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs g Q OW.LIDS ltac:(discriminate)) as Nl.
  pose proof (MR.g_nr lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k0 rs g Q LidHold.BUDS ltac:(discriminate)) as Nb.
  assert (KM : KD MarioKeep.DM g m') by (intros ch d v W L; apply (A7 ch d v); [ intros i Hi; pose proof (W i Hi) as E; unfold MarioKeep.DM in E; unfold DL; lia | exact L ]).
  assert (KH : KD NT.DH g m') by (intros ch d v W L; apply (A7 ch d v); [ intros i Hi; pose proof (W i Hi) as E; unfold NT.DH in E; unfold DL; lia | exact L ]).
  assert (KY : KD (fun d => 164 <= d < 168) g m') by (intros ch d v W L; apply (A7 ch d v); [ intros i Hi; pose proof (W i Hi) as E; cbv beta in E; unfold DL; lia | exact L ]).
  assert (Vw : forall v, rd_view G g = Some v -> rd_view G m' = Some v)
    by (intros v; exact (MarioKeep.view_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 g Vr Vc Mi Ml Vk Nl Nb m' v A2 KM S)).
  assert (SDg : OtherKeep.SDk lp pool k0 g m') by (eapply MR.so_sd; eassumption).
  refine (NT.keep_h5 lp bm bc oc0 SafeB Hbm_sym pool la Hp Hl g m' k0 gmo PB no so rs 0%nat K0 Hmo Gl Mi _ (conj (or_intror KH) (conj (O_S 3) (O_S 8))) A2 S
    (SurfSo.so_sf lp PB no bnp Snp g m' So Ln A3) A4 Vw A5 O' (or_intror KY) HF.Sn1 (or_intror eq_refl) (fun X => ltac:(discriminate X)) _ H).
  - unfold ObjLists.nt_rings. cbn [In]. tauto.
  - exact (MarioKeep.hold_same_m lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 g Vr Vc Mi Ml Vk N9 Nl Nb m' A2 KM S SDg (proj1 (proj1 (proj1 H)))).
Qed.
End REL.
