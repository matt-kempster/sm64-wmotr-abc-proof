(* ======================================================================= *)
(* BuddyUpd.v -- ONE REAL UPDATE OF THE CANNON BUDDY keeps clause H, his     *)
(* place, and the entry facts of the next one, from either place his script  *)
(* can stand: its first word (his first update) or its loop's body, word 15. *)
(*   PI      words 0 .. 14: the cells the script and bhv_bobomb_buddy_init   *)
(*           have set by word i (Cl)                                          *)
(*   RDY, DN words 15, 16 and 18: BuddyReal's state before / after the loop  *)
(*           native (BuddyStand.buddy_run1)                                  *)
(*   buddy_upd   the theorem; its premises are listed there                  *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera mario surface_collision object_helpers.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing FloorList FloorHeight FpuValue.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjLoop UnloadObj LsContract BhvStep FpuFloor ObjFloorH MplatKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BuddyRange BuddyStep BuddyPlace BuddyReal BuddyCalls BuddyFeet BuddyStand BuddyDrop SlotUpd SlotMore.
From SM64.Proofs.WMotRRequiresA Require OtherKeep LidPlace LidUpd BuddyFloat PollKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

(* ---- 1. the script ---- *)
Definition wt : list (nat * nat) := [(0,1);(1,2);(2,4);(4,6);(6,7);(7,9);(9,10);(10,11);(11,12);(12,14);(14,15);(15,16);(16,18);(18,15)]%nat.
Lemma bud_ops : forallb (fun st => negb (Pos.eqb (v_s st) BUDS) || op_b2 BUDS st) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bud_tab : forallb (fun st => negb (Pos.eqb (v_s st) BUDS) || existsb (fun p => Nat.eqb (v_i st) (fst p)
  && match succs st with Some l => forallb (fun s' => Nat.eqb (v_i s') (snd p)) l | None => true end) wt) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bud_word : forall st l st', In st vm_tab -> v_s st = BUDS -> succs st = Some l -> In st' l -> In (v_i st, v_i st') wt.
Proof.
  intros st l st' I E Hs Hin. pose proof (proj1 (forallb_forall _ _) bud_tab st I) as A. cbv beta in A. rewrite E, Pos.eqb_refl in A. cbn [negb orb] in A.
  apply existsb_exists in A as ((i & j) & I1 & R). cbn [fst snd] in R. rewrite Hs in R. apply andb_prop in R as (R1 & R2). apply Nat.eqb_eq in R1.
  pose proof (proj1 (forallb_forall _ _) R2 st' Hin) as Q. apply Nat.eqb_eq in Q. rewrite R1, Q. exact I1.
Qed.
Lemma bud_i : forall st, In st vm_tab -> v_s st = BUDS -> (v_i st <= 18)%nat.
Proof.
  intros st I E. pose proof (proj1 (forallb_forall _ _) bud_tab st I) as A. cbv beta in A. rewrite E, Pos.eqb_refl in A. cbn [negb orb] in A.
  apply existsb_exists in A as ((i & j) & I1 & R). cbn [fst] in R. apply andb_prop in R as (R1 & _). apply Nat.eqb_eq in R1. rewrite R1. clear - I1.
  cbn [wt In] in I1. repeat (destruct I1 as [K | I1]; [ injection K as <- _; lia | ]). destruct I1.
Qed.
Lemma dm_ini : (prog_defmap OB.prog) ! OB._bhv_bobomb_buddy_init = Some (Gfun (Internal OB.f_bhv_bobomb_buddy_init)). Proof. vm_compute. reflexivity. Qed.
Lemma dm_lop : (prog_defmap OB.prog) ! OB._bhv_bobomb_buddy_loop = Some (Gfun (Internal OB.f_bhv_bobomb_buddy_loop)). Proof. vm_compute. reflexivity. Qed.
Lemma off_scr : forallb offid (map v_s vm_tab) = true. Proof. vm_compute. reflexivity. Qed.
Lemma off_bh3 : forallb offid BH3 = true. Proof. vm_compute. reflexivity. Qed.

(* ---- 2. the view with him as his script's first words leave him ---- *)
Definition b_new (b : bud) : bud := {| b_a := b_a b; b_s := b_s b; b_i := b_i b; b_r := 1; b_x := b_x b; b_z := b_z b; b_v := b_v b; b_h := fi 100 |}.
Definition vb (v : view) (b : bud) : view := vw v (v_unl v) (v_act v) (v_st v) (v_obj v) (v_rec v) b.
Definition V1 (v : view) (b : bud) : Prop := holdv (vb v b) = true /\ (held v = true -> held (vb v b) = true).
Lemma v1_same : forall v b, v_buds v = [b] -> holdv v = true -> V1 v b.
Proof. intros v b B H. unfold V1, vb. rewrite <- (vw_eta v b B). auto. Qed.
Lemma held_new : forall v b, v_buds v = [b] -> held v = true -> held (vb v (b_new b)) = true.
Proof.
  intros v b B H. unfold held in *. rewrite B in H. cbn [vb vw v_act v_st v_sx v_sz v_ox v_oz v_time v_buds v_cut v_obj forallb b_new b_a b_s b_r] in *.
  repeat rewrite andb_true_iff in *. tauto.
Qed.
Lemma v1_new : forall v b, v_buds v = [b] -> holdv v = true -> V1 v (b_new b).
Proof.
  intros v b B H. pose proof (held_new v b B) as HN. split; [ | exact HN ].
  assert (LK : forall l, lid_ok v l = true -> lid_ok (vb v (b_new b)) l = true).
  { intros l K. unfold lid_ok in *. change (v_unl (vb v (b_new b))) with (v_unl v). destruct (v_unl v); [ | exact K ].
    change (d0 (vb v (b_new b)) l) with (d0 v l). change (box (vb v (b_new b))) with (box v).
    apply orb_prop in K as [K | K]; [ rewrite K; reflexivity | ]. apply orb_true_iff. right. unfold d2 in *. apply andb_prop in K as (K1 & K2).
    rewrite (HN K1). exact K2. }
  unfold holdv in *. rewrite B in H. cbn [vb vw v_cut v_ctm v_shot v_time v_act v_buds v_lids forallb length] in *.
  repeat rewrite andb_true_iff in *. decompose [and] H. clear H.
  repeat match goal with |- _ /\ _ => split end; try assumption; try reflexivity;
    try (match goal with K : forallb (lid_ok v) _ = true |- _ => rewrite forallb_forall in K |- *; intros l I; exact (LK l (K l I)) end).
  match goal with K : placed b = true |- _ => unfold placed in K |- *; cbn [b_new b_x b_z b_v b_h]; repeat rewrite andb_true_iff in *; split; [ tauto | vm_compute; reflexivity ] end.
Qed.

(* ---- 3. the states ---- *)
Lemma fdec : forall a b : float32, (if Float32.eq_dec a b then true else false) = true -> a = b.
Proof. intros a b H. destruct (Float32.eq_dec a b) as [E |]; [ exact E | discriminate H ]. Qed.
Section UPD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 G).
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
Context {PL : Prop}.
Hypothesis E : entq (PL := PL) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Hypothesis Hv : holdv v0 = true.
Notation Stv := (Stv lp pool bms bob brc m0 k0 v0).
Notation WQ := (WQ lp pool k0).
Notation WB := (WB lp pool bms k0).
Notation WS := (WS lp pool k0).
Notation BWk := (SlotUpd.BW lp pool bco k0).
Notation VM := (BX.vmc G bcc pool oo).
Hypothesis Bw0 : BWk m0.
Let Hk0 : 0 <= k0 < NSLOT := k0r lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E.
Let B0 : v_buds v0 = [b0] := e_buds _ _ _ _ _ _ _ _ _ _ _ _ E.
Lemma gvu : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. eapply gv; eassumption. Qed.
Lemma kg : forall m ch id b z, fr WB m0 m -> Genv.find_symbol G id = Some b -> offid id = true -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros m ch id b z F S N. apply (fr_load WB m0 m ch b z F (gvu _ _ S)). intros i _. eapply wb_gl; eassumption. Qed.
Lemma bw_wb : forall m, fr WB m0 m -> BWk m.
Proof.
  intros m F. destruct Bw0 as [B1 (bt & St & B2) B3 (id & I & b & Sb & L) B5]. constructor.
  - intros s bs i d S Is N. destruct (B1 s bs i d S Is N) as (v & Lv & Q). exists v. split; [ | exact Q ].
    rewrite (kg m _ s _ _ F S (proj1 (forallb_forall _ _) off_scr s Is)). exact Lv.
  - exists bt. split; [ exact St | ]. intros j id1 Hj. destruct (B2 j id1 Hj) as (hb & Sh & Lh). exists hb. split; [ exact Sh | ].
    rewrite (kg m _ _ _ _ F St) by (vm_compute; reflexivity). exact Lh.
  - rewrite (kg m _ _ _ _ F Hco) by (vm_compute; reflexivity). exact B3.
  - exists id. split; [ exact I | exists b ]. split; [ exact Sb | ]. rewrite <- L. apply (fr_load WB m0 m _ _ _ F (gvu _ _ Hp)). intros i Hi.
    apply (wb_slot lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E k0 (i - oo)); [ exact Hk0 | unfold O_BHV in Hi; cbn [size_chunk] in Hi; lia | lia | right ].
    unfold ownw, ownb. unfold O_BHV in Hi. cbn [size_chunk] in Hi. lia.
  - intros id3 I3. destruct (B5 id3 I3) as (b3 & v3 & S3 & L3 & V3). exists b3, v3. split; [ exact S3 | split; [ | exact V3 ] ].
    rewrite (kg m _ id3 _ _ F S3 (proj1 (forallb_forall _ _) off_bh3 id3 I3)). exact L3.
Qed.

(* words 0 .. 14 *)
Definition WI : reg := fun b z => (b = pool /\ exists d, ownw d /\ z = oo + d) \/ LsContract.gblk G (BS._gCurBhvCommand :: BQ) b.
Lemma wi_wb : forall m m', fr WI m m' -> fr WB m m'.
Proof.
  intros m m'. apply fr_impl. intros b z _ [W | (id & [<- | I] & S)]; [ left; exact W | right; right; left; exists BS._gCurBhvCommand; split; [ left; reflexivity | exact S ] | ].
  right. left. exists id. auto.
Qed.
Fixpoint all (m : mem) (l : list (memory_chunk * Z * val)) : Prop :=
  match l with [] => True | (ch, d, v) :: r => Mem.load ch m pool (oo + d) = Some v /\ all m r end.
Definition Cl (i : nat) (y : float32) (f : int) : list (memory_chunk * Z * val) :=
  [(Mint32, 332, Vint (Int.repr (b_a b0))); (Mint32, 256, Vint (Int.repr (b_s b0))); (Mint32, 308, Vint (Int.repr (b_i b0)));
   (Mfloat32, 160, Vsingle (b_x b0)); (Mfloat32, 168, Vsingle (b_z b0)); (Mfloat32, 184, Vsingle (b_v b0)); (Mfloat32, 176, Vsingle Float32.zero);
   (Mfloat32, 164, Vsingle y); (Mint32, 140, Vint f); (Mint32, 252, Vint (Int.repr (if Nat.leb i 10 then b_r b0 else 1)));
   (Mfloat32, 504, Vsingle (if Nat.leb i 7 then b_h b0 else fi 100))]
  ++ (if Nat.leb i 7 then [] else [(Mfloat32, 508, Vsingle f_hbh)])
  ++ (if Nat.leb i 12 then [] else [(Mfloat32, 228, Vsingle f_grav); (Mfloat32, 368, Vsingle f_fric)]).
Definition PI (i : nat) (m : mem) : Prop := dpw G m0 /\ fr WI m0 m /\ exists y f, (if Nat.leb i 6 then y = f_hi else yr y Float32.zero)
  /\ Int.and f (Int.repr 2582) = Int.zero /\ all m (Cl i y f).
(* words 15, 16 *)
Definition RDY (m : mem) : Prop := exists b1, V1 v0 b1 /\ Stv m m (v_unl v0) (v_act v0) (v_st v0) (v_obj v0) (v_rec v0) b1.
(* word 18 *)
Definition DN (m : mem) : Prop := exists u act st ob rc b, Stv m m u act st ob rc b /\ Fin v0 u act st ob rc b.
Definition IST (i : nat) (m : mem) : Prop := if Nat.leb i 14 then PI i m else if Nat.leb i 16 then RDY m else DN m.
Definition ISTx (i : nat) (m : mem) : Prop := i = 15%nat /\ DN m.

Lemma st_re : forall mV m m' u act st ob rc b, Stv mV m u act st ob rc b -> fr (fun bl z => WQ bl z \/ WS bl z) m m' -> Stv m' m' u act st ob rc b.
Proof. intros mV m m' u act st ob rc b T F. eapply st_gen; [ eassumption .. | split; reflexivity | intros ? ? _; reflexivity ]. Qed.
Lemma cu_ws : forall m m', fr (CU pool bcc k0) m m' -> fr (fun bl z => WQ bl z \/ WS bl z) m m'.
Proof.
  intros m m'. apply fr_impl. intros b z _ [-> | (-> & D)]; right; [ right; exists BS._gCurBhvCommand; split; [ left; reflexivity | exact Hcc ] | left; split; [ reflexivity | lia ] ].
Qed.
Lemma cu_wi : forall m m', fr (CU pool bcc k0) m m' -> fr WI m m'.
Proof.
  intros m m'. apply fr_impl. intros b z _ [-> | (-> & D)]; [ right; exists BS._gCurBhvCommand; split; [ left; reflexivity | exact Hcc ] | left ].
  split; [ reflexivity | exists (z - oo); split; [ right; left; exact D | lia ] ].
Qed.
(* a step off the cells *)
Lemma all_fr : forall (F : reg) m m' l, fr F m m' -> Mem.valid_block m pool ->
  (forall ch d v, In (ch, d, v) l -> forall i, oo + d <= i < oo + d + size_chunk ch -> ~ F pool i) -> all m l -> all m' l.
Proof.
  intros F m m' l R V. induction l as [| ((ch, d), v) l IH]; intros N A; [ exact I | ]. destruct A as (L & A). split.
  - rewrite <- L. exact (fr_load F m m' ch pool _ R V (N ch d v (or_introl eq_refl))).
  - apply IH; [ intros c e w I0; exact (N c e w (or_intror I0)) | exact A ].
Qed.
Definition rds (d : Z) : Prop := 332 <= d < 336 \/ 252 <= d < 260 \/ 308 <= d < 312 \/ 160 <= d < 172 \/ 176 <= d < 180 \/ 184 <= d < 188 \/ 140 <= d < 144
  \/ 504 <= d < 512 \/ 228 <= d < 232 \/ 368 <= d < 372.
Lemma cl_rds : forall i y f ch d v, In (ch, d, v) (Cl i y f) -> forall x, d <= x < d + size_chunk ch -> rds x.
Proof.
  intros i y f ch d v I0. unfold Cl in I0. destruct (Nat.leb i 7), (Nat.leb i 12); cbn [app In] in I0;
    repeat (destruct I0 as [Q | I0]; [ injection Q as <- <- _; cbn [size_chunk]; unfold rds; intros; lia | ]); destruct I0.
Qed.
Lemma pi_fr : forall i (F : reg) m m', fr F m m' -> (forall b z, F b z -> WI b z) -> (forall x, rds x -> ~ F pool (oo + x)) -> PI i m -> PI i m'.
Proof.
  intros i F m m' R N1 N2 (Dw & F0 & y & f & Y & Z0 & A). split; [ exact Dw | ]. split; [ eapply fr_trans; [ exact F0 | eapply fr_impl; [ | exact R ]; auto ] | ].
  exists y, f. split; [ exact Y | split; [ exact Z0 | ] ]. apply (all_fr F m m' _ R (fr_valid _ _ _ _ F0 (gvu _ _ Hp))); [ | exact A ].
  intros ch d v I0 j Hj. replace j with (oo + (j - oo)) by lia. apply N2. apply (cl_rds i y f ch d v I0). lia.
Qed.
Lemma ist_cu : forall i m m', fr (CU pool bcc k0) m m' -> IST i m -> IST i m'.
Proof.
  intros i m m' R. unfold IST. destruct (Nat.leb i 14); [ | destruct (Nat.leb i 16) ].
  - apply (pi_fr i _ m m' R).
    + intros b z [-> | (-> & D)]; [ right; exists BS._gCurBhvCommand; split; [ left; reflexivity | exact Hcc ] | left; split; [ reflexivity | exists (z - oo); split; [ right; left; exact D | lia ] ] ].
    + intros x X [Q | (_ & D)]; [ exact (sNbp lp pool bcc Hp Hcc (eq_sym Q)) | unfold rds in X; lia ].
  - intros (b1 & V & T). exists b1. split; [ exact V | exact (st_re _ _ _ _ _ _ _ _ _ T (cu_ws _ _ R)) ].
  - intros (u & act & st & ob & rc & b & T & Q). do 6 eexists. split; [ exact (st_re _ _ _ _ _ _ _ _ _ T (cu_ws _ _ R)) | exact Q ].
Qed.
Lemma istx_cu : forall i m m', fr (CU pool bcc k0) m m' -> ISTx i m -> ISTx i m'.
Proof. intros i m m' R (-> & D). split; [ reflexivity | exact (ist_cu 18 m m' R D) ]. Qed.
Lemma ist_wb : forall i m, IST i m -> fr WB m0 m.
Proof.
  intros i m. unfold IST. destruct (Nat.leb i 14); [ | destruct (Nat.leb i 16) ].
  - intros (_ & F & _). exact (wi_wb _ _ F).
  - intros (b1 & _ & T). exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T).
  - intros (u & act & st & ob & rc & b & T & _). exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T).
Qed.
Lemma ist_bw : forall i m, IST i m -> BWk m.
Proof. intros i m H. exact (bw_wb m (ist_wb i m H)). Qed.
Lemma istx_cur : forall i m, ISTx i m -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Proof. intros i m (_ & D). exact (bw_o _ _ _ _ _ (ist_bw 18 m D)). Qed.

(* the loop's state, from word 14 *)
Lemma pi_rdy : forall m, PI 14 m -> RDY m.
Proof.
  intros m (_ & F & y & f & Y & Z0 & A). cbn [Nat.leb] in Y. cbn [Cl Nat.leb app all] in A.
  destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & _).
  destruct (st_core lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E) as (S1 & (S2 & R2') & (S3 & R3) & (S4 & R4) & (S5 & R5) & Bc & _).
  exists (b_new b0). split; [ exact (v1_new v0 b0 B0 Hv) | ].
  assert (N : forall id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: BS._gCurBhvCommand :: BQ) = false -> ~ WI bl z).
  { intros id bl z S0 X W. cbn [existsb] in X. apply orb_false_elim in X as (X1 & X2). apply Pos.eqb_neq in X1.
    destruct W as [(-> & _) | W]; [ exact (sne lp _ _ _ _ S0 Hp X1 eq_refl) | exact (UnloadObj.gblk_not G (BS._gCurBhvCommand :: BQ) id bl S0 X2 W) ]. }
  assert (K : forall ch id bl z, Genv.find_symbol G id = Some bl -> existsb (Pos.eqb id) (object_list_processor._gObjectPool :: BS._gCurBhvCommand :: BQ) = false ->
    Mem.load ch m bl z = Mem.load ch m0 bl z) by (intros ch id bl z S0 X; exact (fr_load WI m0 m ch bl z F (gvu _ _ S0) (fun i _ => N id bl i S0 X))).
  constructor.
  - exact (wi_wb _ _ F).
  - rewrite (unl_eq lp WI m0 m F gvu); [ exact S1 | ]. intros id bl z I0 S0. apply (N id bl z S0). destruct I0 as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact S2 | exact R2' ].
  - split; [ rewrite (K _ _ _ _ Hms) by (vm_compute; reflexivity); exact S3 | exact R3 ].
  - split; [ rewrite (K _ _ _ _ Hob) by (vm_compute; reflexivity); exact S4 | exact R4 ].
  - split; [ rewrite (K _ _ _ _ Hrc) by (vm_compute; reflexivity); exact S5 | exact R5 ].
  - destruct Bc as (_ & _ & _ & _ & _ & _ & _ & _ & Q1 & Q2 & Q3 & Q4). unfold budc, b_new. cbn [b_a b_s b_i b_r b_x b_z b_v b_h]. repeat (split; [ first [ assumption | lia ] | ]). lia.
  - unfold settled, ldfl. split; [ exists y, Float32.zero; auto | repeat (split; [ assumption | ]); exists f; auto ].
  - apply (gfx_eq lp WI m0 m F gvu); [ | exact (e_gfx _ _ _ _ _ _ _ _ _ _ _ _ E) ]. intros bl z S0. apply (N _ bl z S0). vm_compute. reflexivity.
  - split; reflexivity.
  - intros ? ? _. reflexivity.
  - left. intros ch z. exact (K ch _ _ z Hms ltac:(vm_compute; reflexivity)).
Qed.

(* ---- 4. the init native ---- *)
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Lemma ini_run : forall m t m' vr, Mem.load Mint32 m bco 0 = Some (slot_v pool k0) -> evf m (Internal OB.f_bhv_bobomb_buddy_init) [] t m' vr ->
  exists a b c x, Mem.store Mfloat32 m pool (oo + 228) (Vsingle f_grav) = Some a /\ Mem.store Mfloat32 a pool (oo + 368) (Vsingle f_fric) = Some b
    /\ Mem.store Mfloat32 b pool (oo + 372) x = Some c /\ Mem.store Mint32 c pool (oo + 400) (Vint (Int.repr 16384)) = Some m'.
Proof.
  intros m t m' vr Cu H. unfold slot_v in Cu. assert (Nc : bco <> pool) by (apply (sne lp _ _ _ _ Hco Hp); RenderAnim.neq).
  pose proof Hk0 as K0. unfold NSLOT, OSZ in K0. assert (Ro : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OSZ; lia).
  fstart OB.f_bhv_bobomb_buddy_init. repeat first [ auto1 | o1 ]. intros a Sa. ofs Sa. carry Sa. repeat first [ auto1 | o1 ]. intros b Sb. ofs Sb. carry Sb. repeat first [ auto1 | o1 ]. intros c Sc. ofs Sc. carry Sc. repeat first [ auto1 | o1 ]. intros d Sd. ofs Sd. unfold Post. evs.
  do 4 eexists. repeat split; match goal with X : Mem.store _ ?m _ _ _ = Some _ |- Mem.store _ ?m _ _ _ = Some _ => refine (eq_trans _ X) end; f_equal; try lia; reflexivity.
Qed.

(* ---- 5. the words ---- *)
Lemma cur_i : forall i m, IST i m -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Proof. intros i m H. exact (bw_o _ _ _ _ _ (ist_bw i m H)). Qed.
Lemma wi_st : forall ch m d v m1, Mem.store ch m pool (oo + d) v = Some m1 -> (forall x, d <= x < d + size_chunk ch -> ownw x) -> fr WI m m1.
Proof.
  intros ch m d v m1 Q H. apply (fr_store _ _ _ _ _ _ _ Q). intros i Hi. left. split; [ reflexivity | exists (i - oo) ]. split; [ apply H; lia | lia ].
Qed.
Lemma pi_st : forall i ch m d v m1, Mem.store ch m pool (oo + d) v = Some m1 -> (forall x, d <= x < d + size_chunk ch -> ownw x /\ ~ rds x) -> PI i m -> PI i m1.
Proof.
  intros i ch m d v m1 Q H P. assert (R : fr (fun b z => b = pool /\ d <= z - oo < d + size_chunk ch) m m1) by (apply (fr_store _ _ _ _ _ _ _ Q); intros j Hj; split; [ reflexivity | lia ]).
  apply (pi_fr i _ m m1 R); [ | | exact P ].
  - intros b z (-> & D). left. split; [ reflexivity | exists (z - oo); split; [ exact (proj1 (H _ D)) | lia ] ].
  - intros x X (_ & D). apply (proj2 (H (oo + x - oo) D)). replace (oo + x - oo) with x by lia. exact X.
Qed.
(* a cell after some stores in the slot *)
Ltac at_ d := match goal with Q : Mem.store _ _ pool ?z _ = Some _ |- _ => progress (replace z with (oo + d) in Q by lia) end.
Ltac cells := repeat match goal with |- _ /\ _ => split end; try exact I;
  repeat (match goal with |- Mem.load ?c ?mm pool ?z = Some ?v => first [ assumption
    | match goal with Q : Mem.store ?ch ?ma pool ?z1 ?w = Some mm |- _ =>
        first [ rewrite (Mem.load_store_other _ _ _ _ _ _ Q) by (right; cbn [size_chunk]; lia) | rewrite (Mem.load_store_same _ _ _ _ _ _ Q); reflexivity ] end ] end).
Lemma w_1 : forall m m1 old, Mem.load Mint32 m pool (oo + 140) = Some (Vint old) -> Mem.store Mint32 m pool (oo + 140) (Vint (Int.or old (Int.repr 25673))) = Some m1 ->
  PI 1 m -> PI 2 m1.
Proof.
  intros m m1 old L Q (Dw & F & y & f & Y & Z0 & A). split; [ exact Dw | split ].
  { eapply fr_trans; [ exact F | ]. apply (wi_st _ _ _ _ _ Q). cbn [size_chunk]. unfold ownw, ownb. lia. }
  cbn [Nat.leb Cl app all] in *. destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & _).
  rewrite C9 in L. injection L as <-. exists y, (Int.or f (Int.repr 25673)). split; [ exact Y | split ].
  { rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut _ f), Z0. vm_compute. reflexivity. }
  cells.
Qed.
Lemma w_7 : forall m a m1, Mem.store Mfloat32 m pool (oo + 504) (Vsingle (fi 100)) = Some a -> Mem.store Mfloat32 a pool (oo + 508) (Vsingle f_hbh) = Some m1 -> PI 7 m -> PI 9 m1.
Proof.
  intros m a m1 Q1 Q2 (Dw & F & y & f & Y & Z0 & A). split; [ exact Dw | split ].
  { eapply fr_trans; [ exact F | ]. eapply fr_trans; [ apply (wi_st _ _ _ _ _ Q1) | apply (wi_st _ _ _ _ _ Q2) ]; cbn [size_chunk]; unfold ownw, ownb; lia. }
  cbn [Nat.leb Cl app all] in *. destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & _).
  exists y, f. split; [ exact Y | split; [ exact Z0 | ] ]. cells.
Qed.
Lemma w_10 : forall m m1, Mem.store Mint32 m pool (oo + 252) (Vint (Int.repr 1)) = Some m1 -> PI 10 m -> PI 11 m1.
Proof.
  intros m m1 Q (Dw & F & y & f & Y & Z0 & A). split; [ exact Dw | split ].
  { eapply fr_trans; [ exact F | ]. apply (wi_st _ _ _ _ _ Q). cbn [size_chunk]. unfold ownw, ownb. lia. }
  cbn [Nat.leb Cl app all] in *. destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & _).
  exists y, f. split; [ exact Y | split; [ exact Z0 | ] ]. cells.
Qed.
Lemma w_12 : forall m t m1 vr, evf m (Internal OB.f_bhv_bobomb_buddy_init) [] t m1 vr -> PI 12 m -> PI 14 m1.
Proof.
  intros m t m1 vr Ev P. destruct (ini_run _ _ _ _ (cur_i 12 m P) Ev) as (a & b & c & x & Q1 & Q2 & Q3 & Q4).
  destruct P as (Dw & F & y & f & Y & Z0 & A). split; [ exact Dw | split ].
  { eapply fr_trans; [ exact F | ]. eapply fr_trans; [ apply (wi_st _ _ _ _ _ Q1); cbn [size_chunk]; unfold ownw, ownb; lia | ].
    eapply fr_trans; [ apply (wi_st _ _ _ _ _ Q2); cbn [size_chunk]; unfold ownw, ownb; lia | ].
    eapply fr_trans; [ apply (wi_st _ _ _ _ _ Q3) | apply (wi_st _ _ _ _ _ Q4) ]; cbn [size_chunk]; unfold ownw, ownb; lia. }
  cbn [Nat.leb Cl app all] in *. destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & _).
  exists y, f. split; [ exact Y | split; [ exact Z0 | ] ]. cells.
Qed.
(* the drop to the floor *)
Lemma w_6 : forall m m1, BX.dtf_post lp pool oo m m1 -> PI 6 m -> PI 7 m1.
Proof.
  intros m m1 (fx & fy & fz & tc & mA & h & mB & fl & Lx & Ly & Lz & Ev & U & _ & Q1 & Lf & Q2) (Dw & F & y & f & Y & Z0 & A).
  replace (oo + 136 + 4 * 6) with (oo + 160) in Lx by lia. replace (oo + 136 + 4 * 7) with (oo + 164) in Ly, Q1 by lia.
  replace (oo + 136 + 4 * 8) with (oo + 168) in Lz by lia. replace (oo + 136 + 4 * 25) with (oo + 236) in Lf, Q2 by lia.
  cbn [Nat.leb Cl app all] in A, Y. destruct A as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & _).
  rewrite C4 in Lx. rewrite C8 in Ly. rewrite C5 in Lz. injection Lx as <-. injection Ly as <-. injection Lz as <-. subst y.
  assert (Pb : placed b0 = true).
  { pose proof Hv as K. unfold holdv in K. rewrite B0 in K. cbn [forallb] in K. repeat rewrite andb_true_iff in K. tauto. }
  unfold placed in Pb. repeat rewrite andb_true_iff in Pb. destruct Pb as (((P1 & P2) & _) & _).
  apply BuddyFloat.feq_eq in P1; [ | lia .. ]. apply BuddyFloat.feq_eq in P2; [ | lia .. ]. rewrite P1, P2 in Ev.
  pose proof (drop_real lp H12 pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E Dw m tc mA h (wi_wb _ _ F) Ev) as Rh.
  assert (FA : fr WI m mA).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (_ & N) V. split; [ exact V | ].
    intros (id & I & Sb). apply N. right. exists id. split; [ right; unfold BQ; apply in_or_app; right; apply in_or_app; right; exact I | exact Sb ]. }
  assert (Vp : Mem.valid_block m pool) by exact (load_valid _ _ _ _ _ C1).
  assert (Nst : ~ is_static G pool).
  { intros (id & I & Sb). refine (sne lp _ _ _ _ Hp Sb _ eq_refl). intros <-. revert I. cbn [ff_statics In]. intros I. repeat (destruct I as [I | I]; [ vm_compute in I; discriminate I | ]). destruct I. }
  assert (KA : forall ch z v, Mem.load ch m pool z = Some v -> Mem.load ch mA pool z = Some v)
    by (intros ch z v L; exact (Mem.load_unchanged_on _ _ _ _ _ _ _ U (fun i _ => conj Vp Nst) L)).
  split; [ exact Dw | split ].
  { eapply fr_trans; [ exact F | ]. eapply fr_trans; [ exact FA | ]. eapply fr_trans; [ apply (wi_st _ _ _ _ _ Q1) | apply (wi_st _ _ _ _ _ Q2) ]; cbn [size_chunk]; unfold ownw, ownb; lia. }
  exists h, f. split; [ | split; [ exact Z0 | ] ].
  { cbn [Nat.leb]. split; [ exact Rh | reflexivity ]. }
  apply KA in C1, C2, C3, C4, C5, C6, C7, C9, C10, C11. cbn [Nat.leb Cl app all]. cells.
Qed.

Lemma w_16 : forall m t m1 vr, evf m (Internal OB.f_bhv_bobomb_buddy_loop) [] t m1 vr -> RDY m -> DN m1 /\ vcells lp pool k0 m m1 /\ tcells pool k0 m m1.
Proof.
  intros m t m1 vr Ev (b1 & (V1a & V1b) & T).
  destruct (buddy_run1 lp H12 SV Hsq pool la bco gmo bms bmp bob brc bsv Hp Hl Hco Hms Hmp Hob Hrc Hsv m0 k0 v0 b0 rs E m (vb v0 b1) b1 V1a eq_refl eq_refl eq_refl m T _ _ _ Ev)
    as (u & act & st & ob & rc & b & T1 & (F1 & F2 & F3)).
  split; [ | exact (conj (s_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1) (s_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T1)) ].
  exists u, act, st, ob, rc, b. split; [ eapply st_re; [ exact T1 | apply fr_refl ] | ]. split; [ exact F1 | ].
  split; [ | exact F3 ]. intros l I U N. destruct (F2 l I U N) as (A1 & A2). split; [ exact A1 | ].
  destruct (held v0) eqn:Hh; [ rewrite (V1b eq_refl) in A2; discriminate A2 | reflexivity ].
Qed.
Let LOB := linked12_LO_obj_behaviors lp H12.
Ltac ef X := unfold EFF2, EFF in X; cbv zeta in X;
  repeat match type of X with _ \/ _ => destruct X as [X | X] end;
  let O := fresh "O" in destruct X as (O & X); try (exfalso; vm_compute in O; repeat (destruct O as [O | O]); discriminate O); clear O.
Ltac b2 X := match type of X with context [byte2 ?w] => let v := eval vm_compute in (byte2 w) in change (byte2 w) with v in X end.
Ltac slots := unfold ownw, ownb, rds; cbn [size_chunk]; intros; lia.
Theorem word_step : forall i j w m m1, In (i, j) wt -> word_at BUDS i = Some w -> EFF2 lp pool k0 BUDS i w m m1 -> IST i m ->
  if Z.shiftr w 24 =? 9 then ISTx j m1 else IST j m1.
Proof.
  intros i j w m m1 I Hw X P. cbn [wt In] in I.
  repeat (destruct I as [Q | I]; [ injection Q as <- <-; vm_compute in Hw; injection Hw as <-; ef X;
    match goal with |- if ?c then _ else _ => let v := eval vm_compute in c in change c with v end; cbv iota | ]); [ .. | destruct I ].
  - subst m1. exact P.
  - destruct X as (old & L & Q). b2 L. b2 Q. replace (oo + 136 + 4 * 1) with (oo + 140) in L, Q by lia. exact (w_1 m m1 old L Q P).
  - destruct X as (ta & oa & bt & _ & _ & Q). b2 Q. replace (oo + 136 + 4 * 38) with (oo + 288) in Q by lia. exact (pi_st 2 _ _ _ _ _ Q ltac:(slots) P).
  - destruct X as (a & _ & Q). replace (oo + 136 + 4 * 42) with (oo + 304) in Q by lia. exact (pi_st 4 _ _ _ _ _ Q ltac:(slots) P).
  - exact (w_6 m m1 X P).
  - destruct X as (z & m2 & Wz & Q1 & Q2). vm_compute in Wz. injection Wz as <-.
    refine (w_7 m m2 m1 _ _ P); [ refine (eq_trans _ Q1) | refine (eq_trans _ Q2) ]; do 2 f_equal; apply fdec; vm_compute; reflexivity.
  - destruct X as [-> | (bt & ot & va & v1 & v3 & ma & mb & mc & _ & _ & Q1 & Q2 & Q3 & Q4)]; [ exact P | ].
    replace (oo + 56 + 4) with (oo + 60) in Q1 by lia. replace (oo + 56 + 8) with (oo + 64) in Q2 by lia. replace (oo + 56 + 16) with (oo + 72) in Q3 by lia. replace (oo + 56 + 2) with (oo + 58) in Q4 by lia.
    exact (pi_st 9 _ _ _ _ _ Q4 ltac:(slots) (pi_st 9 _ _ _ _ _ Q3 ltac:(slots) (pi_st 9 _ _ _ _ _ Q2 ltac:(slots) (pi_st 9 _ _ _ _ _ Q1 ltac:(slots) P)))).
  - b2 X. replace (oo + 136 + 4 * 29) with (oo + 252) in X by lia. refine (w_10 m m1 _ P). refine (eq_trans _ X). f_equal; vm_compute; reflexivity.
  - destruct X as (f1 & f2 & f3 & a1 & a2 & _ & Q1 & _ & Q2 & _ & Q3).
    exact (pi_st 11 _ _ _ _ _ Q3 ltac:(slots) (pi_st 11 _ _ _ _ _ Q2 ltac:(slots) (pi_st 11 _ _ _ _ _ Q1 ltac:(slots) P))).
  - destruct X as (fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev). change (Some (Init_addrof OB._bhv_bobomb_buddy_init Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_ini _ _ Sf Ff) in Ev. exact (w_12 m t m1 vr Ev P).
  - subst m1. exact (pi_rdy m P).
  - b2 X. replace (oo + 136 + 4 * 5) with (oo + 156) in X by lia. destruct P as (b1 & V & T). exists b1. split; [ exact V | ].
    eapply st_re; [ eapply st_store; [ .. | exact T | | exact X ]; try eassumption; unfold ownb, rdc; cbn [size_chunk]; intros; lia | apply fr_refl ].
  - destruct X as (fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev). change (Some (Init_addrof OB._bhv_bobomb_buddy_loop Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_lop _ _ Sf Ff) in Ev. exact (proj1 (w_16 m t m1 vr Ev P)).
  - subst m1. exact (conj eq_refl P).
Qed.
Lemma vm_vc : forall m m1 st, vcells lp pool k0 m m1 -> In st vm_tab -> VM m st -> VM m1 st.
Proof.
  intros m m1 st (K1 & K2) Ist V. destruct (BX.st_facts st Ist) as (_ & _ & Hd & _). destruct V as ((b & Sb & Lb) & Li & Lk). split; [ | split ].
  - exists b. split; [ exact Sb | ]. rewrite (K2 _ _ _ Hcc). exact Lb.
  - rewrite K1; [ exact Li | unfold OW.O_SIDX; cbn [size_chunk]; lia .. ].
  - intros n f Hf. assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hf; discriminate).
    rewrite K1; [ exact (Lk n f Hf) | unfold OW.O_STK; cbn [size_chunk]; lia .. ].
Qed.
Lemma word_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = BUDS -> word_at BUDS (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m ->
  nth_error (words BUDS) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> evf m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof.
  intros s0 w m fid bfn fd t m1 vr I Es Hw Ho P Hn Sf Ff Ev st Ist V.
  assert (C : v_i s0 = 12%nat \/ v_i s0 = 16%nat).
  { pose proof (bud_i s0 I Es) as Bi. clear - Hw Ho Bi. destruct s0 as [ss ii kk]. cbn [v_i] in *.
    do 19 (destruct ii as [| ii]; [ vm_compute in Hw; first [ discriminate Hw | injection Hw as <-; first [ discriminate Ho | auto ] ] | ]). lia. }
  destruct C as [C | C]; rewrite C in P, Hn.
  - change (Some (Init_addrof OB._bhv_bobomb_buddy_init Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_ini _ _ Sf Ff) in Ev. destruct (ini_run _ _ _ _ (cur_i 12 m P) Ev) as (a & b & c & x & Q1 & Q2 & Q3 & Q4).
    assert (R : fr (fun b z => b = pool /\ z < oo + 460) m m1).
    { eapply fr_trans; [ apply (fr_store _ _ _ _ _ _ _ Q1) | eapply fr_trans; [ apply (fr_store _ _ _ _ _ _ _ Q2) | eapply fr_trans; [ apply (fr_store _ _ _ _ _ _ _ Q3) | apply (fr_store _ _ _ _ _ _ _ Q4) ] ] ];
        cbn [size_chunk]; intros; (split; [ reflexivity | lia ]). }
    apply (vm_vc m m1 st); [ | exact Ist | exact V ]. pose proof (ist_wb 12 m P) as F.
    apply (vc_fr lp pool Hp k0 m _ m m1 R); [ intros id q Sq; exact (fr_valid _ _ _ _ F (gvu _ _ Sq)) | intros q (_ & D); lia | | split; reflexivity ].
    intros bl q Sq (Q & _). exact (sne lp _ _ _ _ Sq Hp ltac:(RenderAnim.neq) Q).
  - change (Some (Init_addrof OB._bhv_bobomb_buddy_loop Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_lop _ _ Sf Ff) in Ev. exact (vm_vc m m1 st (proj1 (proj2 (w_16 m t m1 vr Ev P))) Ist V).
Qed.
Lemma word_ff : forall i m, IST i m -> ObjFloorH.ff_ok G m.
Proof.
  intros i m P. pose proof (ist_wb i m P) as F. destruct (sfs lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E) as (P1 & NS & _ & K). split; [ | split ].
  - intros b (id & _ & Sb). exact (fr_valid _ _ _ _ F (gvu _ _ Sb)).
  - intros id bp _ Sb. exact (fr_valid _ _ _ _ F (gvu _ _ Sb)).
  - intros hd (id & bp & o & I & Sb & L). apply (proj1 (K m F id bp _ hd I Sb L)). intros (id' & _ & S'). exact (NS _ S').
Qed.

(* ---- 5b. his interact type and subtype: the entry's, or what the first
   words set (INTERACT_TEXT, INT_SUBTYPE_NPC) ---- *)
Definition T3 (m : mem) : Prop := Mem.load Mint32 m pool (oo + 304) = Some (Vint (Int.repr 8388608)).
Definition T4 (m : mem) : Prop := Mem.load Mint32 m pool (oo + 400) = Some (Vint (Int.repr 16384)).
Definition TYI (i : nat) (m : mem) : Prop := (15 <= i)%nat /\ tcells pool k0 m0 m \/ ((5 <= i)%nat -> T3 m) /\ ((13 <= i)%nat -> T4 m).
Lemma tyi_keep : forall i j m m', TYI i m -> tcells pool k0 m m' -> ((5 <= j)%nat -> (5 <= i)%nat) -> ((13 <= j)%nat -> (13 <= i)%nat) -> ((15 <= i)%nat -> (15 <= j)%nat) -> TYI j m'.
Proof.
  intros i j m m' [(A & T) | (A & B)] K L5 L13 L15; [ left | right ].
  - split; [ exact (L15 A) | ]. intros ch z Z0. rewrite (K ch z Z0). exact (T ch z Z0).
  - unfold T3, T4 in *. split; intros Hj; rewrite K by (cbn [size_chunk]; lia); auto.
Qed.
Lemma tc_st : forall ch m d v m1, Mem.store ch m pool (oo + d) v = Some m1 -> (forall x, d <= x < d + size_chunk ch -> ~ 304 <= x < 308 /\ ~ 400 <= x < 404) -> tcells pool k0 m m1.
Proof.
  intros ch m d v m1 Q H c z Z0. apply (Mem.load_store_other _ _ _ _ _ _ Q). right. pose proof (size_chunk_pos ch) as P1. pose proof (size_chunk_pos c) as P2.
  destruct (Z_le_dec (z + size_chunk c) (oo + d)) as [L | L]; [ left; exact L | ]. destruct (Z_le_dec (oo + d + size_chunk ch) z) as [R | R]; [ right; exact R | exfalso ].
  destruct (Z_le_dec z (oo + d)) as [M | M]; [ pose proof (H d ltac:(lia)) | pose proof (H (z - oo) ltac:(lia)) ]; lia.
Qed.
Lemma tc_t : forall a b c, tcells pool k0 a b -> tcells pool k0 b c -> tcells pool k0 a c.
Proof. intros a b c A B ch z Z0. rewrite (B ch z Z0). exact (A ch z Z0). Qed.
Lemma tc_same : forall a, tcells pool k0 a a.
Proof. intros a ch z _. reflexivity. Qed.
Ltac tslots := cbn [size_chunk]; intros; lia.
Theorem word_ty : forall i j w m m1, In (i, j) wt -> word_at BUDS i = Some w -> EFF2 lp pool k0 BUDS i w m m1 -> IST i m -> TYI i m -> TYI j m1.
Proof.
  intros i j w m m1 I Hw X P Y. cbn [wt In] in I.
  repeat (destruct I as [Q | I]; [ injection Q as <- <-; vm_compute in Hw; injection Hw as <-; ef X | ]); [ .. | destruct I ];
    try (match goal with Y0 : TYI ?i0 ?a |- TYI ?j0 ?b => refine (tyi_keep i0 j0 a b Y0 _ ltac:(lia) ltac:(lia) ltac:(lia)) end).
  - subst m1. apply tc_same.
  - destruct X as (old & L & Q). b2 Q. replace (oo + 136 + 4 * 1) with (oo + 140) in Q by lia. exact (tc_st _ _ _ _ _ Q ltac:(tslots)).
  - destruct X as (ta & oa & bt & _ & _ & Q). b2 Q. replace (oo + 136 + 4 * 38) with (oo + 288) in Q by lia. exact (tc_st _ _ _ _ _ Q ltac:(tslots)).
  - destruct X as (a & Wa & Q). replace (oo + 136 + 4 * 42) with (oo + 304) in Q by lia. right. split; [ intros _ | intros Hj; lia ].
    change (Some 8388608 = Some (Int.unsigned a)) in Wa. injection Wa as Wa. unfold T3. rewrite (Mem.load_store_same _ _ _ _ _ _ Q). cbn [Val.load_result].
    rewrite Wa, Int.repr_unsigned. reflexivity.
  - destruct X as (fx & fy & fz & tc & mA & h & mB & fl & Lx & _ & _ & _ & U & _ & Q1 & _ & Q2).
    replace (oo + 136 + 4 * 7) with (oo + 164) in Q1 by lia. replace (oo + 136 + 4 * 25) with (oo + 236) in Q2 by lia.
    assert (Nst : ~ is_static G pool).
    { intros (id & I & Sb). refine (sne lp _ _ _ _ Hp Sb _ eq_refl). intros <-. revert I. cbn [ff_statics In]. intros I. repeat (destruct I as [I | I]; [ vm_compute in I; discriminate I | ]). destruct I. }
    apply (tc_t _ mA); [ | apply (tc_t _ mB); [ exact (tc_st _ _ _ _ _ Q1 ltac:(tslots)) | exact (tc_st _ _ _ _ _ Q2 ltac:(tslots)) ] ].
    intros ch z _. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (load_valid _ _ _ _ _ Lx)). intros q _. exact (conj (load_valid _ _ _ _ _ Lx) Nst).
  - destruct X as (z & m2 & _ & Q1 & Q2). exact (tc_t _ _ _ (tc_st _ _ _ _ _ Q1 ltac:(tslots)) (tc_st _ _ _ _ _ Q2 ltac:(tslots))).
  - destruct X as [-> | (bt & ot & va & v1 & v3 & ma & mb & mc & _ & _ & Q1 & Q2 & Q3 & Q4)]; [ apply tc_same | ].
    replace (oo + 56 + 4) with (oo + 60) in Q1 by lia. replace (oo + 56 + 8) with (oo + 64) in Q2 by lia. replace (oo + 56 + 16) with (oo + 72) in Q3 by lia. replace (oo + 56 + 2) with (oo + 58) in Q4 by lia.
    exact (tc_t _ _ _ (tc_st _ _ _ _ _ Q1 ltac:(tslots)) (tc_t _ _ _ (tc_st _ _ _ _ _ Q2 ltac:(tslots)) (tc_t _ _ _ (tc_st _ _ _ _ _ Q3 ltac:(tslots)) (tc_st _ _ _ _ _ Q4 ltac:(tslots))))).
  - b2 X. replace (oo + 136 + 4 * 29) with (oo + 252) in X by lia. exact (tc_st _ _ _ _ _ X ltac:(tslots)).
  - destruct X as (f1 & f2 & f3 & a1 & a2 & _ & Q1 & _ & Q2 & _ & Q3).
    exact (tc_t _ _ _ (tc_st _ _ _ _ _ Q1 ltac:(tslots)) (tc_t _ _ _ (tc_st _ _ _ _ _ Q2 ltac:(tslots)) (tc_st _ _ _ _ _ Q3 ltac:(tslots)))).
  - destruct X as (fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev). change (Some (Init_addrof OB._bhv_bobomb_buddy_init Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_ini _ _ Sf Ff) in Ev. destruct (ini_run _ _ _ _ (cur_i 12 m P) Ev) as (a & b & c & x & Q1 & Q2 & Q3 & Q4).
    destruct Y as [(Y & _) | (Y & _)]; [ lia | ]. pose proof (Y ltac:(lia)) as Y3. right. split; intros _; unfold T3, T4 in *.
    + rewrite (Mem.load_store_other _ _ _ _ _ _ Q4) by (right; cbn [size_chunk]; lia). rewrite (Mem.load_store_other _ _ _ _ _ _ Q3) by (right; cbn [size_chunk]; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Q2) by (right; cbn [size_chunk]; lia). rewrite (Mem.load_store_other _ _ _ _ _ _ Q1) by (right; cbn [size_chunk]; lia). exact Y3.
    + rewrite (Mem.load_store_same _ _ _ _ _ _ Q4). reflexivity.
  - subst m1. apply tc_same.
  - b2 X. replace (oo + 136 + 4 * 5) with (oo + 156) in X by lia. exact (tc_st _ _ _ _ _ X ltac:(tslots)).
  - destruct X as (fid & bfn & fd & t & vr & Hn & Sf & Ff & Ev). change (Some (Init_addrof OB._bhv_bobomb_buddy_loop Ptrofs.zero) = Some (Init_addrof fid Ptrofs.zero)) in Hn. injection Hn as <-.
    rewrite (is_fn_of lp _ _ _ LOB dm_lop _ _ Sf Ff) in Ev. exact (proj2 (proj2 (w_16 m t m1 vr Ev P))).
  - subst m1. apply tc_same.
Qed.
(* the states, with it *)
Definition IS2 (i : nat) (m : mem) : Prop := IST i m /\ TYI i m.
Definition IX2 (i : nat) (m : mem) : Prop := ISTx i m /\ TYI i m.
Lemma cu_tc : forall m m', Mem.valid_block m pool -> fr (CU pool bcc k0) m m' -> tcells pool k0 m m'.
Proof.
  intros m m' V R ch z Z0. apply (fr_load _ m m' ch _ _ R V). intros i Hi [Q | (_ & D)]; [ exact (sNbp lp pool bcc Hp Hcc (eq_sym Q)) | lia ].
Qed.
Lemma ist_vp : forall i m, IST i m -> Mem.valid_block m pool.
Proof. intros i m P. exact (fr_valid _ _ _ _ (ist_wb i m P) (gvu _ _ Hp)). Qed.
Lemma is2_cu : forall i m m', fr (CU pool bcc k0) m m' -> IS2 i m -> IS2 i m'.
Proof. intros i m m' R (A & B). split; [ exact (ist_cu i m m' R A) | ]. apply (tyi_keep i i m m' B (cu_tc m m' (ist_vp i m A) R)); auto. Qed.
Lemma ix2_cu : forall i m m', fr (CU pool bcc k0) m m' -> IX2 i m -> IX2 i m'.
Proof.
  intros i m m' R (A & B). split; [ exact (istx_cu i m m' R A) | ]. apply (tyi_keep i i m m' B (cu_tc m m' (ist_vp 18 m (proj2 A)) R)); auto.
Qed.
Lemma word_step2 : forall i j w m m1, In (i, j) wt -> word_at BUDS i = Some w -> EFF2 lp pool k0 BUDS i w m m1 -> IS2 i m ->
  if Z.shiftr w 24 =? 9 then IX2 j m1 else IS2 j m1.
Proof.
  intros i j w m m1 I Hw X (P & Y). pose proof (word_step i j w m m1 I Hw X P) as A. pose proof (word_ty i j w m m1 I Hw X P Y) as B.
  destruct (Z.shiftr w 24 =? 9); exact (conj A B).
Qed.

(* ---- 6. the update ---- *)
Lemma start_st : vm_ok G pool m0 k0 -> buddy_at_home m0 pool k0 ->
  exists st, In st vm_tab /\ v_s st = BUDS /\ BX.Vo lp pool oo m0 st /\ (v_i st = 0%nat /\ fresh m0 pool oo \/ v_i st = 15%nat /\ settled m0 pool oo).
Proof.
  intros Vk (b' & w & C1 & C2). destruct (BX.vm_ok_Vo lp pool oo m0 k0 eq_refl Vk) as (st & Hst & HV). exists st. pose proof HV as ((b & Sb & Lb) & _).
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in Lb.
  change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b' w)) in C1. rewrite Lb in C1.
  assert (Ew : w = Ptrofs.repr (4 * Z.of_nat (v_i st))) by congruence. rewrite Ew in C2. clear C1 Ew.
  assert (Q : v_s st = BUDS).
  { pose proof (e_run _ _ _ _ _ _ _ _ _ _ _ _ E) as R. unfold runs, ld32 in R. rewrite CM.load_eq in R.
    change (oo + O_CMD) with (oo + 460) in R. rewrite Lb in R. unfold sym_is in R. destruct (Genv.find_symbol G BUDS) as [bl|] eqn:SL0; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst bl. exact (Genv.genv_vars_inj G _ _ Sb SL0). }
  pose proof (bud_i st Hst Q) as B.
  assert (Uw : Ptrofs.unsigned (Ptrofs.repr (4 * Z.of_nat (v_i st))) = 4 * Z.of_nat (v_i st)) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; clear - B; lia).
  rewrite Uw in C2.
  split; [ exact Hst | split; [ exact Q | split; [ exact HV | ] ] ]. destruct C2 as [(C2 & F) | (C2 & F)]; [ left | right ]; (split; [ clear - C2; lia | exact F ]).
Qed.
Lemma start_0 : dpw G m0 -> fresh m0 pool oo -> forall m, fr (PRg pool k0) m0 m -> PI 0 m.
Proof.
  intros Dw (Y & Z1 & _ & (f & Lf & Zf)) m R.
  destruct (st_core lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E) as (_ & _ & _ & _ & _ & (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & _) & _).
  apply (pi_fr 0 _ m0 m R).
  - intros b z (-> & D). cbv beta in D. left. split; [ reflexivity | exists (z - oo); split; [ unfold ownw, ownb; lia | lia ] ].
  - intros x X (_ & D). cbv beta in D. unfold rds in X. lia.
  - split; [ exact Dw | split; [ apply fr_refl | ] ]. exists f_hi, f. split; [ reflexivity | split; [ exact Zf | ] ]. unfold ldfl in *. cbn [Nat.leb Cl app all]. cells.
Qed.
Lemma start_15 : settled m0 pool oo -> forall m, fr (PRg pool k0) m0 m -> RDY m.
Proof.
  intros Pc m R. exists b0. split; [ exact (v1_same v0 b0 B0 Hv) | ].
  eapply st_re; [ eapply (st_0 lp pool la bco gmo bms bmp bob brc) with (mV := m0); try eassumption; first [ split; reflexivity | intros ? ? _; reflexivity ] | ].
  eapply fr_impl; [ | exact R ]. intros b z _ (-> & D). cbv beta in D. left. left. split; [ reflexivity | exists (z - oo) ]. unfold ownb, rdc. lia.
Qed.
Lemma tq_wq : forall b z, TQr lp pool k0 b z -> WQ b z.
Proof.
  intros b z [(-> & D) | (id & I & Sb)].
  - left. split; [ reflexivity | exists (z - oo) ]. unfold Tq in D. unfold ownb, rdc. lia.
  - right. exists id. split; [ apply in_eqb; destruct I as [<- | [<- | []]]; vm_compute; reflexivity | exact Sb ].
Qed.
Lemma vo_cells : forall m m' st, In st vm_tab -> (forall ch z, oo + 460 <= z -> z + size_chunk ch <= oo + 502 -> Mem.load ch m' pool z = Mem.load ch m pool z) ->
  BX.Vo lp pool oo m st -> BX.Vo lp pool oo m' st.
Proof.
  intros m m' st I K ((b & Sb & Lb) & Li & Lk). pose proof (PollKeep.vm_depth st I) as D. split; [ exists b; split; [ exact Sb | ] | split ].
  - rewrite K by (change O_CMD with 460; cbn [size_chunk]; lia). exact Lb.
  - rewrite K by (change O_SIDX with 464; cbn [size_chunk]; lia). exact Li.
  - intros n f E1. assert (Hn : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite E1; discriminate).
    rewrite K by (change O_STK with 468; cbn [size_chunk]; lia). exact (Lk n f E1).
Qed.
Theorem buddy_core : forall t m' vr, evf m0 (Internal BS.f_cur_obj_update) [] t m' vr -> vm_ok G pool m0 k0 -> buddy_at_home m0 pool k0 -> (fresh m0 pool oo -> dpw G m0) ->
  exists u act st ob rc b, ent lp pool la bco gmo bms bmp m' k0 (vw v0 u act st ob rc b) b rs /\ Fin v0 u act st ob rc b /\ fr WB m0 m'
    /\ (tcells pool k0 m0 m' \/ T3 m' /\ T4 m')
    /\ (exists bs, Genv.find_symbol G BUDS = Some bs /\ Mem.load Mint32 m' pool (oo + 460) = Some (Vptr bs (Ptrofs.repr 60)))
    /\ msr pool bms m0 k0 v0 m' act /\ exists st', In st' vm_tab /\ v_s st' = BUDS /\ BX.Vo lp pool oo m' st'.
Proof.
  intros t m' vr Ev Vk Hm Dw. destruct (start_st Vk Hm) as (st & Hst & Es & HV & Start).
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> IS2 (v_i st) m).
  { intros m R _. destruct Start as [(-> & Fr) | (-> & Pc)]; [ split; [ exact (start_0 (Dw Fr) Fr m R) | right; split; intros; lia ] | split; [ exact (start_15 Pc m R) | left; split; [ lia | ] ] ].
    intros ch z Z0. apply (fr_load _ m0 m ch _ _ R (gvu _ _ Hp)). intros i Hi (_ & D). cbv beta in D. lia. }
  destruct (slot_run lp H12 SS pool bco bcc Hp Hco Hcc k0 Hk0 BUDS IS2 IX2 (fun i m m' R => is2_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) ix2_cu (fun i m P => istx_cur i m (proj1 P)) (fun i m P => ist_bw i m (proj1 P)) (tab_s2 BUDS bud_ops)
     (srows2 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 BUDS IS2 IX2 (fun i m m' R => is2_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) ix2_cu (fun i m P => ist_bw i m (proj1 P)) bud_ops
       (fun st w m m1 l st' I Q Hw Hs Hin X P => word_step2 _ _ w m m1 (bud_word st l st' I Q Hs Hin) Hw X P)
       (fun s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 P => word_nat s0 w m fid bfn fd t m1 vr A1 A2 A3 A4 (proj1 P)) (fun i _ m _ _ P => word_ff i m (proj1 P)))
     m0 t m' vr st Ev Hst Es HV (bw_o _ _ _ _ _ Bw0) gvu I0) as (st' & bF & le & m3 & t3 & le3 & m6 & out & Hst' & Es' & X3 & HV' & XT & NF & RF).
  destruct X3 as (X3 & Ty3). pose proof (istx_cur _ _ X3) as Cu3. destruct X3 as (E15 & u & act & s1 & ob & rc & b & T & Fi).
  pose proof (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as F3. pose proof (fr_valid _ _ _ _ F3 (gvu _ _ Hp)) as V3.
  assert (Bst : LidPlace.bstill m3 pool oo) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (s_plc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)))))).
  pose proof (tail_cells lp H12 SS pool bco bcc Hp Hco Hcc k0 Hk0 le m3 t3 le3 m6 out Cu3 V3 Bst XT) as R6.
  assert (T6 : Stv m3 m6 u act s1 ob rc b) by exact (st_quiet lp pool la bco gmo bms bmp bob brc Hp Hms Hob Hrc m0 k0 v0 b0 rs E m3 m3 m6 u act s1 ob rc b T (fr_impl _ _ _ _ (fun bl z _ => tq_wq bl z) R6)).
  assert (T7 : Stv m3 m' u act s1 ob rc b) by exact (st_loc lp pool la bco gmo bms bmp bob brc Hp Hms Hob Hrc m0 k0 v0 b0 rs E m3 bF m6 m' u act s1 ob rc b NF T6 RF).
  assert (Ty7 : tcells pool k0 m0 m' \/ T3 m' /\ T4 m').
  { pose proof (tyi_keep _ 15 m3 m' Ty3 (s_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T7) ltac:(lia) ltac:(lia) ltac:(lia)) as [(_ & K) | (K3 & K4)]; [ left; exact K | right; exact (conj (K3 ltac:(lia)) (K4 ltac:(lia))) ]. }
  pose proof (proj1 (s_vm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T7)) as K1.
  assert (HV7 : BX.Vo lp pool oo m' st').
  { exact (vo_cells m3 m' st' Hst' K1 HV'). }
  destruct HV' as ((bs & Sbs & Lbs) & _). rewrite Es' in Sbs. rewrite E15 in Lbs. change (Mem.load Mint32 m3 pool (oo + 460) = Some (Vptr bs (Ptrofs.repr 60))) in Lbs.
  rewrite <- (K1 Mint32 (oo + 460)) in Lbs by (cbn [size_chunk]; lia).
  assert (Rn : runs G pool m' k0 BUDS = true).
  { unfold runs, ld32. rewrite CM.load_eq. change (oo + O_CMD) with (oo + 460). rewrite Lbs. unfold sym_is. change (Genv.find_symbol (lp_ge lp) BUDS) with (Genv.find_symbol G BUDS). rewrite Sbs. apply Pos.eqb_refl. }
  exists u, act, s1, ob, rc, b. split; [ exact (st_ent lp pool la bco gmo bms bmp bob brc Hp Hl Hco Hmo Hms Hmp Hob Hrc m0 k0 v0 b0 rs E m3 m' u act s1 ob rc b T7 Rn (proj1 (proj2 Fi))) | ].
  split; [ exact Fi | split; [ exact (s_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T7) | split; [ exact Ty7 | split; [ exists bs; exact (conj Sbs Lbs) | split; [ exact (s_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T7) | exists st'; exact (conj Hst' (conj Es' HV7)) ] ] ] ] ].
Qed.
End UPD.

(* ---- 7. H and his place ---- *)
Section HOLD.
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
(* the entry (its place is bplace's), the script engine's tables, his script
   cursor, H, the places, and for his first update the static floors *)
Theorem buddy_upd : forall m0 k0 v0 b0 rs t m' vr,
  entq (PL := True) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs -> SlotUpd.BW lp pool bco k0 m0 -> vm_ok G pool m0 k0 ->
  LidPlace.holdp G m0 -> bplace G m0 -> (fresh m0 pool (k0 * OSZ) -> dpw G m0) ->
  eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  LidPlace.holdp G m' /\ bplace G m' /\ exists v b, ent lp pool la bco gmo bms bmp m' k0 v b rs.
Proof.
  intros m0 k0 v0 b0 rs t m' vr E Bw Vk ((D & v & p1 & Rv & Sp1 & Hv & O1) & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB))
    (p3 & la3 & lk3 & bk3 & Sp3 & Sl3 & RL3 & RB3 & HL3 & HB3) Dw Ev.
  pose proof (e_view _ _ _ _ _ _ _ _ _ _ _ _ E) as Rv0. rewrite Rv in Rv0. injection Rv0 as ->.
  rewrite Hp in Sp1, Sp2, Sp3. injection Sp1 as <-. injection Sp2 as <-. injection Sp3 as <-. rewrite Hl in Sl2, Sl3. injection Sl2 as <-. injection Sl3 as <-.
  destruct (st_core lp pool la bco gmo bms bmp bob brc Hp Hl Hms Hob Hrc m0 k0 v0 b0 rs E) as (_ & _ & _ & _ & _ & _ & Fk).
  pose proof (e_rings _ _ _ _ _ _ _ _ _ _ _ _ E) as Rg.
  assert (R4 : bk3 = [k0]).
  { unfold ring_runs in RB3. rewrite (ObjLoop.rings_nth _ _ _ _ Rg 4 ltac:(unfold NLIST; lia)) in RB3. injection RB3 as <-. exact Fk. }
  subst bk3. pose proof (k0r lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E) as K0.
  destruct (buddy_core lp H12 SV SS Hsq pool la bco bcc gmo bms bmp bob brc bsv Hp Hl Hco Hcc Hmo Hms Hmp Hob Hrc Hsv m0 k0 v0 b0 rs E Hv Bw t m' vr Ev Vk (HB3 k0 (or_introl eq_refl)) Dw)
    as (u & act & st & ob & rc & b & E' & (F1 & _) & F & _ & (bs & Sbs & Lbs) & _).
  pose proof (e_run _ _ _ _ _ _ _ _ _ _ _ _ E') as Rn.
  assert (KR : forall i id, (i < NLIST)%nat -> ring_runs G m' pool la i id = ring_runs G m0 pool la i id) by (intros i id Hi; exact (k_rr lp pool la bco gmo bms bmp Hp Hl Hms m0 k0 v0 b0 rs E m' F Rn i id Hi)).
  assert (N9 : forall id l, ring_runs G m0 pool la 9 id = Some l -> forall j, In j l -> 0 <= j < NSLOT /\ j <> k0).
  { intros id l R j I. unfold ring_runs in R. rewrite (ObjLoop.rings_nth _ _ _ _ Rg 9 ltac:(unfold NLIST; lia)) in R. injection R as <-. apply filter_In in I as (I & _). exact (r9 lp pool la bco gmo bms bmp m0 k0 v0 b0 rs E j I). }
  assert (KS : forall ch j d, 0 <= j < NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> j <> k0 -> Mem.load ch m' pool (j * OSZ + d) = Mem.load ch m0 pool (j * OSZ + d)).
  { intros ch j d Hj D1 D2 N. rewrite <- !CM.load_eq. exact (k_sl lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m' F ch j d Hj D1 D2 (or_introl N)). }
  assert (KD : forall j, 0 <= j < NSLOT -> j <> k0 -> OtherKeep.LU.KDg pool j OtherKeep.LU.Dk m0 m').
  { intros j Hj N ch d x W L. rewrite <- L. pose proof (size_chunk_pos ch). pose proof (W d ltac:(lia)) as W1. pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as W2. unfold OtherKeep.LU.Dk in W1, W2.
    apply KS; [ exact Hj | lia | lia | exact N ]. }
  split; [ split | split ].
  - split; [ exact (e_ds _ _ _ _ _ _ _ _ _ _ _ _ E') | ]. exists (vw v0 u act st ob rc b), pool.
    split; [ exact (e_view _ _ _ _ _ _ _ _ _ _ _ _ E') | split; [ exact Hp | split; [ exact F1 | ] ] ]. intros l I U N. exact (e_off _ _ _ _ _ _ _ _ _ _ _ _ E' U N l I).
  - exists pool, la, lk, bk. split; [ exact Hp | split; [ exact Hl | ] ]. rewrite !KR by (unfold NLIST; lia). split; [ exact RL | split; [ exact RB | split ] ].
    + intros j I. destruct (N9 _ _ RL j I) as (Hj & N). exact (OtherKeep.lid_kd pool m0 m' j (KD j Hj N) (HL j I)).
    + intros j I. destruct (N9 _ _ RB j I) as (Hj & N). exact (OtherKeep.box_kd pool m0 m' j (KD j Hj N) (HB j I)).
  - exists pool, la, lk3, [k0]. split; [ exact Hp | split; [ exact Hl | ] ]. rewrite !KR by (unfold NLIST; lia). split; [ exact RL3 | split; [ exact RB3 | split ] ].
    + intros j I. destruct (N9 _ _ RL3 j I) as (Hj & N). destruct (HL3 j I) as (bb & Sb & Lb). exists bb. split; [ exact Sb | ].
      rewrite (KS Mint32 j O_BHV Hj ltac:(unfold O_BHV; lia) ltac:(unfold O_BHV; cbn [size_chunk]; lia) N). exact Lb.
    + intros j [<- | []]. exists bs, (Ptrofs.repr 60). split; [ exact Lbs | right ]. split; [ reflexivity | exact (e_plc _ _ _ _ _ _ _ _ _ _ _ _ E') ].
  - eauto.
Qed.
End HOLD.
