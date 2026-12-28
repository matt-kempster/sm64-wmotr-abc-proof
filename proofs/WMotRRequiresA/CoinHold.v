(* ======================================================================= *)
(* CoinHold.v -- one real cur_obj_update of a coin formation keeps clause H, *)
(* in a time stop too: it asks SurfSame.LK, not SurfObj.lst.                 *)
(*   own_*      frames of own-slot steps, for a slot of ANY ring             *)
(*   tail_any   COU_POST for any slot: only its frame (no premise on oFlags) *)
(*   coin_hold  the update: H, the other slots (Hk), the surface pools (LK)  *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera behavior_actions area surface_load wmotr_level_data.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim UnloadObj LsContract ObjLoop BhvStep PreKeep PostWalk TailRun FpuFloor TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd SurfMore SurfSame SpawnWalk SpawnHold CoinNat ListRel.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LU := LidUpd.
Module LP := LidPlace.
Module BA := behavior_actions.
Module SW := SpawnWalk.
Module SH := SpawnHold.

(* ---- 1. the script: word, opcode, next word ---- *)
Definition cwt : list (nat * (Z * nat)) := [(0%nat, (0, 1%nat)); (1%nat, (17, 2%nat)); (2%nat, (12, 4%nat)); (4%nat, (8, 5%nat)); (5%nat, (12, 7%nat)); (7%nat, (9, 5%nat))].
Definition crb (st : BhvVM.vst) (r : nat * (Z * nat)) : bool :=
  Nat.eqb (v_i st) (fst r)
  && match word_at COINF (v_i st) with
     | Some w => (Z.shiftr w 24 =? fst (snd r)) && (negb (Z.shiftr w 24 =? 17) || (byte2 w =? 1))
     | None => false end
  && match succs st with Some l => forallb (fun x => Nat.eqb (v_i x) (snd (snd r))) l | None => false end.
Lemma coin_tab_ok : forallb (fun st => negb (Pos.eqb (v_s st) COINF) || existsb (crb st) cwt) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma coin_ops : forallb (fun st => negb (Pos.eqb (v_s st) COINF) || op_b COINF st) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma coin_word : forall st w l st', In st vm_tab -> v_s st = COINF -> word_at COINF (v_i st) = Some w -> succs st = Some l -> In st' l ->
  In (v_i st, (Z.shiftr w 24, v_i st')) cwt /\ (Z.shiftr w 24 = 17 -> byte2 w = 1).
Proof.
  intros st w l st' Hst El Hw Hs Hin. pose proof (proj1 (forallb_forall _ _) coin_tab_ok st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as ((i & op & j) & I & R).
  unfold crb in R. cbn [fst snd] in R. rewrite Hw, Hs in R. rewrite !andb_true_iff in R. destruct R as ((R1 & (R2 & R4)) & R3).
  apply Nat.eqb_eq in R1. apply Z.eqb_eq in R2. pose proof (proj1 (forallb_forall _ _) R3 st' Hin) as Q. apply Nat.eqb_eq in Q.
  split; [ rewrite R1, R2, Q; exact I | ]. intros E. rewrite E in R4. cbn [Z.eqb Pos.eqb negb orb] in R4. apply Z.eqb_eq. exact R4.
Qed.
Lemma coin_12 : forallb (fun st => negb (Pos.eqb (v_s st) COINF) || match word_at COINF (v_i st) with
  Some w => negb (Z.shiftr w 24 =? 12) || Nat.eqb (v_i st) 2 || Nat.eqb (v_i st) 5 | None => true end) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition cadb (i : nat) (f : ident) : bool := match nth_error (words COINF) i with Some (Init_addrof g o) => Pos.eqb g f | _ => false end.
Lemma coin_adr : cadb 3 BA._bhv_coin_formation_init && cadb 6 BA._bhv_coin_formation_loop = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cadb_of : forall i f g o, cadb i f = true -> nth_error (words COINF) i = Some (Init_addrof g o) -> g = f.
Proof. intros i f g o A E. unfold cadb in A. rewrite E in A. apply Pos.eqb_eq. exact A. Qed.
Lemma dm_cl : (prog_defmap BA.prog) ! BA._bhv_coin_formation_loop = Some (Gfun (Internal BA.f_bhv_coin_formation_loop)).
Proof. vm_compute. reflexivity. Qed.

Definition oids : list ident := BS._gCurBhvCommand :: rooms ++ LinkWalk.al4.
Lemma oids_ok : forallb (fun id => negb (Pos.eqb id OLP._gObjectPool) && negb (Pos.eqb id OLP._gObjectListArray) && existsb (Pos.eqb id) NBL && negb (existsb (Pos.eqb id) ldr)) oids = true.
Proof. vm_compute. reflexivity. Qed.

(* gGfxPoolEnd stays in gGfxPools over a frame off it *)
Lemma gfp_fr : forall lp (F : reg) m m', fr F m m' -> (forall b, Genv.find_symbol (lp_ge lp) SM64.Generated.memory._gGfxPoolEnd = Some b -> forall z, ~ F b z) -> SW.GFP lp m -> SW.GFP lp m'.
Proof. intros lp F m m' R N H bpe bg S1 S2. destruct (H bpe bg S1 S2) as (o & L). exists o. exact (fr_keep _ _ _ _ _ _ _ R L (fun i _ => N bpe S1 i)). Qed.
Lemma oids_gx : existsb (Pos.eqb SM64.Generated.memory._gGfxPoolEnd) oids = false. Proof. vm_compute. reflexivity. Qed.

Section COIN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol gmo bco bcc PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variable bnp : block.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Variables (k0 : Z) (rs : list (list Z)) (m0 : mem).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Notation HK := (Hk lp pool la PB no so rs k0).
Notation LK := (SurfSame.LK lp PB no).
Notation LSR := (ListRel.LSR G k0).
Notation SpW := (SH.SpW lp pool bco la fl gol k0 rs).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation VM := (BX.vmc G bcc pool oo).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Hypothesis PBv : Mem.valid_block m0 PB.
Hypothesis Lnp : Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no).
Lemma cgv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0). Qed.

(* ---- 2. frames that need no ring ---- *)
(* the globals an own-slot step may write: the VM's cursor, the room tests', and the walk's allowed ones *)
Definition ownr (F : reg) : Prop := forall b q, F b q ->
  (b = pool /\ 0 <= q - oo < 608 /\ ~ 96 <= q - oo < 104) \/ exists id, In id oids /\ Genv.find_symbol G id = Some b.
Lemma rgs_fr : forall (F : reg) m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' ->
  (forall j i, 0 <= j < NSLOT -> j * OSZ + 96 <= i < j * OSZ + 104 -> ~ F pool i) -> (forall i, ~ F la i) -> rings m pool la = Some rs -> rings m' pool la = Some rs.
Proof.
  intros F m m' N (_ & U) A B R. refine (rings_keep pool la _ _ _ m m' rs ltac:(ne Hp Hl) U R).
  - intros j i Hj Hi. unfold O_NEXT, O_PREV in Hi. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hp) N) | exact (A j i Hj ltac:(lia)) ].
  - intros i. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hl) N) | exact (B i) ].
Qed.
Lemma rgs_fr' : forall rs1 (F : reg) m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' ->
  (forall j i, 0 <= j < NSLOT -> j * OSZ + 96 <= i < j * OSZ + 104 -> ~ F pool i) -> (forall i, ~ F la i) -> rings m pool la = Some rs1 -> rings m' pool la = Some rs1.
Proof.
  intros rs1 F m m' N (_ & U) A B R. refine (rings_keep pool la _ _ _ m m' rs1 ltac:(ne Hp Hl) U R).
  - intros j i Hj Hi. unfold O_NEXT, O_PREV in Hi. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hp) N) | exact (A j i Hj ltac:(lia)) ].
  - intros i. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hl) N) | exact (B i) ].
Qed.
Lemma rgs_ex : forall (F : reg) m m', Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' ->
  (forall j i, 0 <= j < NSLOT -> j * OSZ + 96 <= i < j * OSZ + 104 -> ~ F pool i) -> (forall i, ~ F la i) ->
  (exists rs', rings m pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs []) ->
  exists rs', rings m' pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [].
Proof.
  intros F m m' N (_ & U) A B (rs' & R & Q). exists rs'. split; [ | exact Q ]. refine (rings_keep pool la _ _ _ m m' rs' ltac:(ne Hp Hl) U R).
  - intros j i Hj Hi. unfold O_NEXT, O_PREV in Hi. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hp) N) | exact (A j i Hj ltac:(lia)) ].
  - intros i. split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ Hl) N) | exact (B i) ].
Qed.
Lemma ow_ids : forall id, In id oids ->
  id <> OLP._gObjectPool /\ id <> OLP._gObjectListArray /\ In id NBL /\ existsb (Pos.eqb id) ldr = false.
Proof.
  intros id I. pose proof (proj1 (forallb_forall _ _) oids_ok id I) as Q. cbv beta in Q. apply andb_prop in Q as (Q & Q4). apply andb_prop in Q as (Q & Q3). apply andb_prop in Q as (Q1 & Q2).
  apply negb_true_iff in Q1, Q2, Q4. split; [ exact (proj1 (Pos.eqb_neq _ _) Q1) | split; [ exact (proj1 (Pos.eqb_neq _ _) Q2) | split; [ exact (in_nbl id Q3) | exact Q4 ] ] ].
Qed.
Lemma own_hk : forall F m m', ownr F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> HK m0 m -> HK m m'.
Proof.
  intros F m m' O N R K. apply (hk_fr lp pool la PB no so rs k0 m0 Vr F m m' R).
  - intros b q Q X. destruct (O b q Q) as [(-> & D & _) | (id & I & S)]; destruct X as [(E & j & d & Hj & Hd & Eq & _ & [M | []]) | (M & _)].
    + apply M. unfold OSZ in *. lia.
    + apply M. exists OLP._gObjectPool. split; [ left; reflexivity | exact Hp ].
    + subst b. exact (proj1 (ow_ids id I) (Genv.genv_vars_inj G _ _ S Hp)).
    + apply M. exists id. exact (conj (proj1 (proj2 (proj2 (ow_ids id I)))) S).
  - apply (rgs_ex F m m' N R); [ | | exact (hk_r _ _ _ _ _ _ _ _ _ _ K) ].
    + intros j i Hj Hi Q. destruct (O _ _ Q) as [(_ & D) | (id & I & S)]; [ unfold OSZ in *; lia | exact (proj1 (ow_ids id I) (Genv.genv_vars_inj G _ _ S Hp)) ].
    + intros i Q. destruct (O _ _ Q) as [(E & _) | (id & I & S)]; [ revert E; ne Hl Hp | exact (proj1 (proj2 (ow_ids id I)) (Genv.genv_vars_inj G _ _ S Hl)) ].
Qed.
(* a frame off the pools and the loader's globals *)
Lemma ap_lk : forall F m m', (forall b z, F b z -> b <> PB /\ forall g, In g ldr -> Genv.find_symbol G g <> Some b) -> Ple (Mem.nextblock m0) (Mem.nextblock m) ->
  fr F m m' -> LK m m'.
Proof.
  intros F m m' A N (N1 & U). split; [ exact N1 | split ].
  - intros g b ch z I S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Plt_Ple_trans _ _ _ (cgv _ _ S) N)). intros i _.
    split; [ exact (Plt_Ple_trans _ _ _ (cgv _ _ S) N) | intros Q; exact (proj2 (A b i Q) g I S) ].
  - intros ch z _. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Plt_Ple_trans _ _ _ PBv N)). intros i _.
    split; [ exact (Plt_Ple_trans _ _ _ PBv N) | intros Q; exact (proj1 (A PB i Q) eq_refl) ].
Qed.
Lemma pool_ldr : existsb (Pos.eqb OLP._gObjectPool) ldr = false. Proof. vm_compute. reflexivity. Qed.
Lemma not_ldr : forall id b g, existsb (Pos.eqb id) ldr = false -> Genv.find_symbol G id = Some b -> In g ldr -> Genv.find_symbol G g <> Some b.
Proof.
  intros id b g E S I S'. pose proof (Genv.genv_vars_inj G _ _ S S') as X. subst g.
  assert (Q : existsb (Pos.eqb id) ldr = true) by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.
Lemma own_lk : forall F m m', ownr F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> LK m m'.
Proof.
  intros F m m' O N R. apply (ap_lk F m m'); [ | exact N | exact R ]. intros b z Q. destruct (O b z Q) as [(-> & _) | (id & I & S)].
  - split; [ exact (Gl _ _ Hp) | intros g Ig; exact (not_ldr _ _ g pool_ldr Hp Ig) ].
  - split; [ exact (Gl _ _ S) | intros g Ig; exact (not_ldr _ _ g (proj2 (proj2 (proj2 (ow_ids id I)))) S Ig) ].
Qed.
Lemma own_gx : forall F m m', ownr F -> fr F m m' -> SW.GFP lp m -> SW.GFP lp m'.
Proof.
  intros F m m' O R. apply (gfp_fr lp F m m' R). intros b S z Q. destruct (O b z Q) as [(E & _) | (id & I & S')]; [ revert E; ne S Hp | ].
  pose proof (Genv.genv_vars_inj G _ _ S S') as X. subst id.
  assert (Y : existsb (Pos.eqb SM64.Generated.memory._gGfxPoolEnd) oids = true) by (apply existsb_exists; eexists; split; [ exact I | apply Pos.eqb_refl ]).
  rewrite oids_gx in Y. discriminate Y.
Qed.
Lemma ow_ownr : ownr (Ow pool bcc k0).
Proof. intros b q [-> | (-> & D)]; [ right; exists BS._gCurBhvCommand; split; [ left; reflexivity | exact Hcc ] | left; split; [ reflexivity | lia ] ]. Qed.
Lemma tl_ownr : ownr (TLr lp pool k0).
Proof. intros b q [(-> & D) | (id & I & S)]; [ left; split; [ reflexivity | lia ] | right; exists id; split; [ right; apply in_or_app; left; exact I | exact S ] ]. Qed.
(* the freed local is no old block *)
Lemma free_hk : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> HK m0 m -> HK m0 m'.
Proof.
  intros bF m m' N R P [K1 K2 K3]. assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (N (cgv _ _ S))).
  constructor.
  - intros i j Hi I Nj ch d v W L. apply (fr_keep _ _ _ _ _ _ _ R (K1 i j Hi I Nj ch d v W L)). intros q _ E. exact (NG _ _ Hp E).
  - intros ch b q v N1 N2 N3 N4 L. apply (fr_keep _ _ _ _ _ _ _ R (K2 ch b q v N1 N2 N3 N4 L)). intros i _ ->. exact (N (load_valid _ _ _ _ _ L)).
  - apply (rgs_ex _ m m' P R); [ intros j i _ _ E; exact (NG _ _ Hp E) | intros i E; exact (NG _ _ Hl E) | exact K3 ].
Qed.
Lemma free_lk : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> LK m m'.
Proof.
  intros bF m m' N R P. apply (ap_lk (fun b _ => b = bF) m m'); [ | exact P | exact R ]. intros b z ->. split; [ intros ->; exact (N PBv) | intros g _ S; exact (N (cgv _ _ S)) ].
Qed.

(* ---- 3. the tail, for any oFlags ---- *)
Theorem tail_any : forall le m t le' m' out, cur m -> Mem.valid_block m pool -> exec_stmt function_entry2 G empty_env le m BX.COU_POST t le' m' out -> fr (TLr lp pool k0) m m'.
Proof.
  intros le m t le' m' out A1 Vm H. pose proof (sNpg lp pool bco Hp Hco) as Npg. pose proof (sNbp lp pool bcc Hp Hcc) as Nbp.
  assert (HR : PostWalk.R0 bco pool k0 m) by (exact (conj A1 Vm)).
  rewrite PostWalk.post_shape in H.
  apply PreKeep.sq in H as (? & ? & m1 & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.tim_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U1 & _) & R1) & S1); [ | exact HR ].
  apply PreKeep.sq in H as (? & ? & mA & ? & X1 & H); [ | reflexivity ].
  apply (PostWalk.act_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp) in X1 as (((U2 & _) & R2) & S2); [ | exact R1 ].
  apply PreKeep.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
  apply (TailRun.setf_step lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp) in X1 as (-> & f & Lf & Of); [ | exact R2 ].
  apply (PostWalk.sqs_split lp _ _ _ _ _ _ _ _ PostWalk.mids_plain) in H as (? & ? & mB & ? & X1 & H).
  change (PostWalk.sqs PostWalk.MIDs Sskip) with PostWalk.MID in X1.
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ PostWalk.mid_any R2 Of (fun k b (E : None = Some b) => ltac:(discriminate E)) X1) as (UB & R3).
  apply (PostWalk.last_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp) in H as (mC & ((U4 & _) & R4 & F4) & Ct4); [ | exact R3 ].
  assert (Go : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, H0 i -> 0 <= i < 608 /\ ~ 96 <= i < 104 /\ ~ 460 <= i < 500) -> fr (TLr lp pool k0) x y).
  { intros H0 mx my U I. apply (fr_impl _ _ _ _) with (2 := un_rg pool k0 _ _ _ _ U I). intros b z _ Q. left. exact Q. }
  apply (fr_trans _ m m1); [ apply (Go _ _ _ U1); unfold PostWalk.TH; intros; lia | ]. apply (fr_trans _ m1 mA); [ apply (Go _ _ _ U2); unfold PostWalk.TH; intros; lia | ].
  apply (fr_trans _ mA mB); [ exact (Go _ _ _ UB (fun i H => match LU.xbg_in i H with conj A (conj B (conj _ D)) => conj A (conj B D) end)) | ]. apply (fr_trans _ mB mC); [ apply (Go _ _ _ U4); unfold PostWalk.LH; intros; lia | ].
  destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ apply fr_refl | ]. apply (fr_store _ _ _ _ _ _ _ St). intros q _. right. exists id. split; [ | exact S ].
  destruct I as [<- | [<- | []]]; [ left; reflexivity | right; left; reflexivity ].
Qed.

(* the lists (ListRel.LSR): the running slot's own cells and the VM's globals: no ring, no other slot's script word *)
Lemma ls_ids : forallb (fun g => negb (existsb (Pos.eqb g) (OLP._gObjectPool :: oids ++ [area._gPlayerSpawnInfos; wmotr_level_data._wmotr_seg7_macro_objs]))) (OLP._gMarioObject :: LinkWalk.bset) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ls_id : forall g x b, g = OLP._gMarioObject \/ In g LinkWalk.bset -> In x (OLP._gObjectPool :: oids ++ [area._gPlayerSpawnInfos; wmotr_level_data._wmotr_seg7_macro_objs]) -> Genv.find_symbol G g = Some b -> Genv.find_symbol G x = Some b -> False.
Proof.
  intros g x b I Ix S S'. pose proof (Genv.genv_vars_inj G _ _ S S') as E. subst x. assert (I' : In g (OLP._gMarioObject :: LinkWalk.bset)) by (destruct I as [-> | I]; [ left; reflexivity | right; exact I ]).
  pose proof (proj1 (forallb_forall _ _) ls_ids g I') as Q. cbv beta in Q. apply negb_true_iff in Q.
  assert (Y : existsb (Pos.eqb g) (OLP._gObjectPool :: oids ++ [area._gPlayerSpawnInfos; wmotr_level_data._wmotr_seg7_macro_objs]) = true) by (apply existsb_exists; exists g; split; [ exact Ix | apply Pos.eqb_refl ]). congruence.
Qed.
Lemma own_lsr : forall F m m', ownr F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> LSR m m'.
Proof.
  intros F m m' O N R. apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
  - intros rs1 R1. apply (rgs_fr' rs1 F m m' N R); [ | | exact R1 ].
    + intros j i Hj Hi Q. destruct (O _ _ Q) as [(_ & D) | (id & I & S)]; [ unfold OSZ in *; lia | exact (proj1 (ow_ids id I) (Genv.genv_vars_inj G _ _ S Hp)) ].
    + intros i Q. destruct (O _ _ Q) as [(E & _) | (id & I & S)]; [ revert E; ne Hl Hp | exact (proj1 (proj2 (ow_ids id I)) (Genv.genv_vars_inj G _ _ S Hl)) ].
  - intros g b v I S L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ Q. destruct (O _ _ Q) as [(-> & _) | (id & Ii & S')].
    + exact (ls_id g _ _ I (or_introl eq_refl) S Hp).
    + exact (ls_id g id _ I (in_cons _ _ _ (in_or_app _ _ _ (or_introl Ii))) S S').
  - intros j v Hj Nj L. apply (fr_keep _ _ _ _ _ _ _ R L). change ObjWorld.O_CMD with 460. change ObjWorld.OSZ with 608. cbn [size_chunk]. intros i Hi Q. destruct (O _ _ Q) as [(_ & D & _) | (id & Ii & S')].
    + unfold OSZ in D. lia.
    + exact (proj1 (ow_ids id Ii) (Genv.genv_vars_inj G _ _ S' Hp)).
  - intros j v Hj Nj _ L. apply (fr_keep _ _ _ _ _ _ _ R L). change ObjWorld.O_FLAGS with 116. change ObjWorld.OSZ with 608. cbn [size_chunk]. intros i Hi Q. destruct (O _ _ Q) as [(_ & D & _) | (id & Ii & S')].
    + unfold OSZ in D. lia.
    + exact (proj1 (ow_ids id Ii) (Genv.genv_vars_inj G _ _ S' Hp)).
Qed.
Lemma free_lsr : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> LSR m m'.
Proof.
  intros bF m m' N R P. assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (N (cgv _ _ S))).
  apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
  - intros rs1 R1. apply (rgs_fr' rs1 _ m m' P R); [ intros j i _ _ E; exact (NG _ _ Hp E) | intros i E; exact (NG _ _ Hl E) | exact R1 ].
  - intros g b v _ S L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ E. exact (NG _ _ S E).
  - intros j v _ _ L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ E. exact (NG _ _ Hp E).
  - intros j v _ _ _ L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ E. exact (NG _ _ Hp E).
Qed.

(* ---- 4. what is carried from the entry ---- *)
Record CO (m : mem) : Prop := {
  co_n : Ple (Mem.nextblock m0) (Mem.nextblock m);
  co_h : HK m0 m;
  co_l : LK m0 m;
  co_b : BW lp pool bco k0 m;
  co_g : SW.GFP lp m0 -> SW.GFP lp m }.
Definition CL (m : mem) : Prop := CO m /\ LSR m0 m.
Definition CST (i : nat) (m : mem) : Prop := CL m /\ ((i <= 5)%nat -> SpW m).
Definition CSTx (i : nat) (m : mem) : Prop := CL m.
Lemma co_ow : forall m m', fr (Ow pool bcc k0) m m' -> CO m -> CO m'.
Proof.
  intros m m' R [A B C D Gx]. pose proof (own_hk _ m m' ow_ownr A R B) as K. constructor.
  - exact (Ple_trans _ _ _ A (proj1 R)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - exact (SurfSame.lk_t _ _ _ _ _ _ C (own_lk _ m m' ow_ownr A R)).
  - apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
    + apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ D)). intros i _ [E | (E & _)]; revert E; [ ne Hco Hcc | ne Hco Hp ].
    + apply (kd_ow pool k0 _ _ m m' R). intros b q [-> | (_ & Q)] E; [ exfalso; revert E; ne Hcc Hp | lia ].
  - intros E. exact (own_gx _ m m' ow_ownr R (Gx E)).
Qed.
Lemma cl_ow : forall m m', fr (Ow pool bcc k0) m m' -> CL m -> CL m'.
Proof. intros m m' R (A & X). exact (conj (co_ow m m' R A) (ListRel.lsr_trans _ _ _ _ _ X (own_lsr _ m m' ow_ownr (co_n _ A) R))). Qed.
Lemma sp_ow : forall {lm : LinkWalk.RLim} m m', fr (Ow pool bcc k0) m m' -> SH.SpW (LM := lm) lp pool bco la fl gol k0 rs m -> SH.SpW (LM := lm) lp pool bco la fl gol k0 rs m'.
Proof.
  intros lm m m' R. apply (SH.spw_own lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc m m' Hcc). refine (fr_impl _ _ _ _ _ R).
  intros b z _ [-> | (-> & D)]; [ left; reflexivity | right ]. split; [ reflexivity | exists (z - oo); split; [ lia | lia ] ].
Qed.
Lemma cst_ow : forall i m m', fr (Ow pool bcc k0) m m' -> CST i m -> CST i m'.
Proof. intros i m m' R (A & B). exact (conj (cl_ow m m' R A) (fun L => sp_ow m m' R (B L))). Qed.
Lemma cst_cu : forall i m m', fr (CU pool bcc k0) m m' -> CST i m -> CST i m'.
Proof. intros i m m' R. apply cst_ow. exact (fr_impl _ _ _ _ (fun b z _ => cu_ow pool bcc k0 b z) R). Qed.
Lemma cstx_cu : forall i m m', fr (CU pool bcc k0) m m' -> CSTx i m -> CSTx i m'.
Proof. intros i m m' R. apply cl_ow. exact (fr_impl _ _ _ _ (fun b z _ => cu_ow pool bcc k0 b z) R). Qed.
Lemma cstx_cur : forall i m, CSTx i m -> cur m.
Proof. intros i m H. exact (bw_o _ _ _ _ _ (co_b _ (proj1 H))). Qed.
Lemma cst_bw : forall i m, CST i m -> BW lp pool bco k0 m.
Proof. intros i m H. exact (co_b _ (proj1 (proj1 H))). Qed.

(* ---- 5. the natives ---- *)
Notation WI nb := (SW.WInv lp pool bco la fl gol k0 nb (SH.trk k0 rs) (nth 9 rs []) (nth 4 rs [])).
Notation WR nb := (SW.WRel lp pool k0 nb (SH.trk k0 rs) CoinNat.Wc).
Notation KS := (KD (fun d => 460 <= d < 500 \/ 524 <= d < 528)).
Definition Bc (m m' : mem) : Prop := forall ch q v, Mem.load ch m bcc q = Some v -> Mem.load ch m' bcc q = Some v.
Lemma walk_co : forall m m', CO m -> SpW m -> WI (Mem.nextblock m) m' -> WR (Mem.nextblock m) m m' -> CO m' /\ KS m m' /\ Bc m m'.
Proof.
  intros m m' [A B C D Gx] P I R. pose proof (SH.keep_hk lp pool bco la fl gol PB no so Hp k0 rs m0 Vr CoinNat.Wc m m' P I R) as K.
  pose proof (SH.wrel_fr lp pool Hp k0 rs CoinNat.Wc m m' R) as F.
  assert (KW : KS m m').
  { intros ch d v W L. pose proof (size_chunk_pos ch) as Sz.
    apply (SH.keep_ld lp pool bco la fl gol Hp k0 rs CoinNat.Wc m m' ch d v P R); [ | exact L ]. exists (460, 532). cbn [fst snd].
    pose proof (W d ltac:(lia)). pose proof (W (d + size_chunk ch - 1) ltac:(lia)). split; [ left; reflexivity | lia ]. }
  split; [ | split; [ exact KW | ] ].
  - constructor.
    + exact (Ple_trans _ _ _ A (proj1 F)).
    + exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
    + exact (SurfSame.lk_t _ _ _ _ _ _ C (ap_lk _ m m' (SH.fsk_apart lp PB Gl) A F)).
    + apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
      * exact (LinkWalk.i_co _ _ _ _ _ _ _ _ _ (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ I)).
      * intros ch d v W L. apply (KW ch d v); [ | exact L ]. intros i Hi. right. exact (W i Hi).
    + intros _. exact (proj2 (proj2 (SW.j_m _ _ _ _ _ _ _ _ _ _ _ _ I))).
  - intros ch q v L. exact (SH.keep_gl lp pool Hp k0 rs CoinNat.Wc m m' ch _ bcc q v R Hcc eq_refl L).
Qed.
Lemma tgt_ids : forall id, id = area._gPlayerSpawnInfos \/ id = wmotr_level_data._wmotr_seg7_macro_objs ->
  In id NBL /\ existsb (Pos.eqb id) ldr = false /\ id <> OLP._gObjectPool /\ id <> OLP._gObjectListArray /\ id <> OB._gCurrentObject /\ id <> BS._gCurBhvCommand.
Proof.
  intros id [-> | ->]; (split; [ apply in_nbl; vm_compute; reflexivity | split; [ vm_compute; reflexivity | repeat split; discriminate ] ]).
Qed.
Lemma tgt_ne : forall b ch o id b1, CoinNat.rtg lp PB no b ch o -> Genv.find_symbol G id = Some b1 -> id = OLP._gObjectPool \/ id = OLP._gObjectListArray \/ id = OB._gCurrentObject \/ id = BS._gCurBhvCommand -> b1 <> b.
Proof.
  assert (X : forall t b id b1, t = area._gPlayerSpawnInfos \/ t = wmotr_level_data._wmotr_seg7_macro_objs -> Genv.find_symbol G t = Some b -> Genv.find_symbol G id = Some b1 ->
    id = OLP._gObjectPool \/ id = OLP._gObjectListArray \/ id = OB._gCurrentObject \/ id = BS._gCurBhvCommand -> b1 <> b).
  { intros t b id b1 Ht S S1 I ->. pose proof (Genv.genv_vars_inj G _ _ S S1) as E. subst id. destruct (tgt_ids t Ht) as (_ & _ & N1 & N2 & N3 & N4). tauto. }
  intros b ch o id b1 [S | [S | (-> & _)]] S1 I; [ exact (X _ b id b1 (or_introl eq_refl) S S1 I) | exact (X _ b id b1 (or_intror eq_refl) S S1 I) | exact (Gl _ _ S1) ].
Qed.
Lemma store_co : forall ch b o i m m', Mem.store ch m b o (Vint i) = Some m' -> CoinNat.rtg lp PB no b ch o -> CO m -> CO m' /\ KS m m' /\ Bc m m'.
Proof.
  intros ch b o i m m' St T [A B C D Gx].
  assert (Ot : forall c b1 q, b1 <> b -> Mem.load c m' b1 q = Mem.load c m b1 q) by (intros c b1 q N; exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ (or_introl N))).
  assert (Np : pool <> b) by exact (tgt_ne b ch o _ _ T Hp ltac:(auto)). assert (Nl : la <> b) by exact (tgt_ne b ch o _ _ T Hl ltac:(auto)).
  assert (Nc : bco <> b) by exact (tgt_ne b ch o _ _ T Hco ltac:(auto)). assert (Nb : bcc <> b) by exact (tgt_ne b ch o _ _ T Hcc ltac:(auto)).
  assert (KA : forall D j, LU.KDg pool j D m m') by (intros D0 j c d v _ L; rewrite Ot by exact Np; exact L).
  assert (F : fr (fun b1 _ => b1 = b) m m') by (apply (fr_store _ _ _ _ _ _ _ St); intros; reflexivity).
  assert (K : HK m m').
  { constructor.
    - intros i0 j _ _ _. apply KA.
    - intros c b1 z v N1 N2 _ _ L. destruct T as [S | [S | (-> & T1 & T2)]].
      3:{ rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | ]. destruct (peq b1 PB) as [-> | N]; [ right | left; exact N ].
          destruct (zle (z + size_chunk c) o) as [Q | Q]; [ left; exact Q | right ]. destruct (zle (o + size_chunk ch) z) as [Q1 | Q1]; [ exact Q1 | exfalso ].
          pose proof (size_chunk_pos c). pose proof (size_chunk_pos ch).
          refine (proj1 (N2 (Z.max z o) _) _); [ lia | ]. split; [ reflexivity | left; lia ]. }
      all: rewrite Ot; [ exact L | ]; intros ->; apply N1; eexists; (split; [ | exact S ]).
      + exact (proj1 (tgt_ids _ (or_introl eq_refl))).
      + exact (proj1 (tgt_ids _ (or_intror eq_refl))).
    - apply (rgs_ex _ m m' A F); [ intros j i0 _ _; exact Np | intros i0; exact Nl | exact (hk_r _ _ _ _ _ _ _ _ _ _ B) ]. }
  split; [ | split; [ apply KA | intros c q v L; rewrite Ot by exact Nb; exact L ] ]. constructor.
  - exact (Ple_trans _ _ _ A (proj1 F)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - refine (SurfSame.lk_t _ _ _ _ _ _ C _). split; [ exact (proj1 F) | split ].
    + intros g bg c z I S. apply Ot. intros ->. destruct T as [S1 | [S1 | (E & _)]].
      * exact (not_ldr _ _ g (proj1 (proj2 (tgt_ids _ (or_introl eq_refl)))) S1 I S).
      * exact (not_ldr _ _ g (proj1 (proj2 (tgt_ids _ (or_intror eq_refl)))) S1 I S).
      * exact (Gl _ _ S E).
    + intros c z Hz. destruct T as [S1 | [S1 | (E & T)]]; [ apply Ot; exact (not_eq_sym (Gl _ _ S1)) | apply Ot; exact (not_eq_sym (Gl _ _ S1)) | ].
      apply (Mem.load_store_other _ _ _ _ _ _ St). right. right. lia.
  - apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | apply KA | exact D ]. rewrite Ot by exact Nc. exact (bw_o _ _ _ _ _ D).
  - intros E. refine (gfp_fr lp _ m m' F _ (Gx E)). intros bx Sbx z E1. subst bx. destruct T as [S1 | [S1 | (E1 & _)]]; [ | | exact (Gl _ _ Sbx E1) ];
      pose proof (Genv.genv_vars_inj G _ _ Sbx S1) as X; discriminate X.
Qed.
Lemma store_ls : forall ch b o i m m', Mem.store ch m b o (Vint i) = Some m' -> CoinNat.rtg lp PB no b ch o -> CO m -> LSR m m'.
Proof.
  intros ch b o i m m' St T C.
  assert (Np : pool <> b) by exact (tgt_ne b ch o _ _ T Hp ltac:(auto)). assert (Nl : la <> b) by exact (tgt_ne b ch o _ _ T Hl ltac:(auto)).
  assert (F : fr (fun b1 _ => b1 = b) m m') by (apply (fr_store _ _ _ _ _ _ _ St); intros; reflexivity).
  apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
  - intros rs1 R1. apply (rgs_fr' rs1 _ m m' (co_n _ C) F); [ intros j i0 _ _; exact Np | intros i0; exact Nl | exact R1 ].
  - intros g b1 v I S L. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | left; intros -> ].
    destruct T as [S1 | [S1 | (E & _)]]; [ | | exact (Gl _ _ S E) ].
    + exact (ls_id g _ _ I ltac:(right; apply in_or_app; right; left; reflexivity) S S1).
    + exact (ls_id g _ _ I ltac:(right; apply in_or_app; right; right; left; reflexivity) S S1).
  - intros j v _ _ L. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | left; exact Np ].
  - intros j v _ _ _ L. rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | left; exact Np ].
Qed.
Lemma ks_t : forall a b c, KS a b /\ Bc a b -> KS b c /\ Bc b c -> KS a c /\ Bc a c.
Proof. intros a b c (A1 & A2) (B1 & B2). split; [ exact (LU.kd_t _ a b c A1 B1) | intros ch q v L; exact (B2 _ _ _ (A2 _ _ _ L)) ]. Qed.
Lemma init_co : forall m b fd t m' vr, CST 2 m -> Genv.find_symbol G BA._bhv_coin_formation_init = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> CST 4 m' /\ KS m m' /\ Bc m m'.
Proof.
  intros m b fd t m' vr ((C & Xl) & P) S F Ev. specialize (P ltac:(lia)).
  destruct (CoinNat.coin_init_w lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) b fd S F m t m' vr Ev (proj2 P)) as (I & R).
  destruct (walk_co m m' C P I R) as (C' & K). split; [ split; [ exact (conj C' (ListRel.lsr_trans _ _ _ _ _ Xl (proj2 (proj2 R)))) | intros _ ] | exact K ].
  exact (SH.spw_back lp pool bco la fl gol k0 rs m' _ I (proj1 P)).
Qed.
Lemma loop_co : forall m b fd t m' vr, CST 5 m -> Genv.find_symbol G BA._bhv_coin_formation_loop = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> CL m' /\ KS m m' /\ Bc m m'.
Proof.
  intros m b fd t m' vr ((C & Xl) & P) S F Ev. specialize (P ltac:(lia)).
  rewrite (is_fn_of lp _ _ _ (linked12_LO_beh lp H12) dm_cl _ _ S F) in Ev.
  assert (L1 : Mem.load Mint32 m bnp 0 = Some (Vptr PB no)).
  { rewrite (proj1 (proj2 (co_l _ C)) surface_load._sSurfaceNodePool bnp Mint32 0 ltac:(left; reflexivity) Snp). exact Lnp. }
  destruct (CoinNat.coin_loop_w lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) PB no bnp m t m' vr (proj2 P) Snp L1 Ev)
    as (m1 & I & R & D).
  destruct (walk_co m m1 C P I R) as (C1 & K). pose proof (ListRel.lsr_trans _ _ _ _ _ Xl (proj2 (proj2 R))) as X1.
  destruct D as [-> | (ch & b1 & o & i & St & T)]; [ exact (conj (conj C1 X1) K) | ].
  destruct (store_co ch b1 o i m1 m' St T C1) as (C2 & K2). exact (conj (conj C2 (ListRel.lsr_trans _ _ _ _ _ X1 (store_ls ch b1 o i m1 m' St T C1))) (ks_t _ _ _ K K2)).
Qed.

(* ---- 6. the script ---- *)
Theorem coin_step : forall st w m m1 l st', In st vm_tab -> v_s st = COINF -> word_at COINF (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 COINF (v_i st) w m m1 -> CST (v_i st) m -> if Z.shiftr w 24 =? 9 then CSTx (v_i st') m1 else CST (v_i st') m1.
Proof.
  intros st w m m1 l st' Hst HQ Hw Hs Hin E HI. destruct (coin_word st w l st' Hst HQ Hw Hs Hin) as (I & F17). clear Hs Hin Hw Hst HQ.
  unfold EFF in E. cbv zeta in E. remember (Z.shiftr w 24) as op eqn:Eo. clear Eo. remember (v_i st) as i eqn:Ei. clear Ei. remember (v_i st') as j eqn:Ej. clear Ej.
  pose proof coin_adr as AD. apply andb_prop in AD as (AD3 & AD6).
  cbn [cwt In] in I. repeat (destruct I as [I | I]; [ injection I as <- <- <- | ]); [ .. | destruct I ]; cbn [Z.eqb Pos.eqb] in *;
    destruct E as [([E | [E | E]] & E1) | [(E & E1) | [(E & E1) | [(E & E1) | [(E & E1) | (E & E1)]]]]]; try discriminate E; clear E.
  - subst m1. exact (conj (proj1 HI) (fun _ => proj2 HI ltac:(lia))).
  - destruct E1 as (old & _ & S). rewrite (F17 eq_refl) in S. replace (oo + 136 + 4 * 1) with (oo + 140) in S by lia.
    assert (HI2 : CST 2 m) by exact (conj (proj1 HI) (fun _ => proj2 HI ltac:(lia))). refine (cst_ow 2 m m1 _ HI2).
    apply (fr_store _ _ _ _ _ _ _ S). cbn [size_chunk]. intros q Hq. right. split; [ reflexivity | lia ].
  - destruct E1 as (fid & bfn & fd & t & vr & At & S & F & Ev). change (2 + 1)%nat with 3%nat in At. rewrite (cadb_of 3 _ _ _ AD3 At) in S.
    exact (proj1 (init_co m bfn fd t m1 vr HI S F Ev)).
  - subst m1. exact (conj (proj1 HI) (fun _ => proj2 HI ltac:(lia))).
  - destruct E1 as (fid & bfn & fd & t & vr & At & S & F & Ev). change (5 + 1)%nat with 6%nat in At. rewrite (cadb_of 6 _ _ _ AD6 At) in S.
    split; [ exact (proj1 (loop_co m bfn fd t m1 vr HI S F Ev)) | intros; lia ].
  - subst m1. exact (proj1 HI).
Qed.
Lemma coin_nat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = COINF -> word_at COINF (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> CST (v_i s0) m ->
  nth_error (words COINF) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof.
  intros s0 w m fid bfn fd t m1 vr I E Hw Ho HI At S F Ev st Hst HV. pose proof (proj1 (forallb_forall _ _) coin_12 s0 I) as Q. cbv beta in Q.
  rewrite E, Pos.eqb_refl, Hw, Ho in Q. cbn [negb orb Z.eqb Pos.eqb] in Q.
  pose proof coin_adr as AD. apply andb_prop in AD as (AD3 & AD6).
  assert (K : KS m m1 /\ Bc m m1).
  { apply orb_prop in Q as [Q | Q]; apply Nat.eqb_eq in Q; rewrite Q in HI, At.
    - change (2 + 1)%nat with 3%nat in At. rewrite (cadb_of 3 _ _ _ AD3 At) in S. exact (proj2 (init_co m bfn fd t m1 vr HI S F Ev)).
    - change (5 + 1)%nat with 6%nat in At. rewrite (cadb_of 6 _ _ _ AD6 At) in S. exact (proj2 (loop_co m bfn fd t m1 vr HI S F Ev)). }
  destruct K as (K & Kc). exact (vm_kd lp pool bcc k0 m m1 st Hst Kc (fun ch d v W L => K ch d v (fun i0 Hi => or_introl (W i0 Hi)) L) HV).
Qed.

(* ---- 7. the whole update ---- *)
Hypothesis Vk0 : vm_ok G pool m0 k0.
Hypothesis Rn0 : runs G pool m0 k0 COINF = true.
Hypothesis Bw0 : BW lp pool bco k0 m0.
Hypothesis Sp0 : SpW m0.
Theorem coin_core : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  HK m0 m' /\ LK m0 m' /\ (SW.GFP lp m0 -> SW.GFP lp m') /\ same_scr pool k0 m0 m' /\ LSR m0 m'.
Proof.
  intros t m' vr Ev. destruct (BX.vm_ok_Vo lp pool oo m0 k0 eq_refl Vk0) as (st & Hst & HV). pose proof HV as ((b0 & Sb0 & Lb0) & _).
  assert (Es : v_s st = COINF).
  { pose proof Rn0 as R. unfold runs, ld32 in R. rewrite CM.load_eq in R.
    change (oo + O_CMD) with (oo + 460) in R. change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b0 (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in Lb0.
    rewrite Lb0 in R. unfold sym_is in R. destruct (Genv.find_symbol G COINF) as [bl|] eqn:SL0; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst bl. exact (Genv.genv_vars_inj G _ _ Sb0 SL0). }
  assert (C0 : CO m0) by (constructor; [ apply Ple_refl | exact (hk_refl lp pool la PB no so rs k0 m0 Vr) | apply SurfSame.lk_r | exact Bw0 | exact (fun E => E) ]).
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> CST (v_i st) m).
  { intros m R _. apply (cst_ow _ m0 m); [ | exact (conj (conj C0 (ListRel.lsr_refl _ _ _)) (fun _ => Sp0)) ]. refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). right. split; [ exact E | lia ]. }
  destruct (slot_upd lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 COINF coin_ops CST CSTx (fun i m m' R => cst_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R)) cstx_cu cstx_cur cst_bw coin_step coin_nat
     m0 t m' vr st Ev Hst Es HV (bw_o _ _ _ _ _ Bw0) cgv I0) as (st' & bF & le & m3 & t3 & le3 & m6 & out & Hst' & Es' & PO & HV' & XT & NF & RF).
  destruct PO as ([P1 P2 P3 P4 P5] & X3).
  pose proof (ListRel.lsr_trans _ _ _ _ _ X3 (own_lsr _ m3 m6 tl_ownr P1 (tail_any le m3 t3 le3 m6 out (bw_o _ _ _ _ _ P4) (Plt_Ple_trans _ _ _ (cgv _ _ Hp) P1) XT))) as X6.
  assert (Vp : Mem.valid_block m3 pool) by exact (Plt_Ple_trans _ _ _ (cgv _ _ Hp) P1).
  pose proof (tail_any le m3 t3 le3 m6 out (bw_o _ _ _ _ _ P4) Vp XT) as R6. pose proof (Ple_trans _ _ _ P1 (proj1 R6)) as P6.
  pose proof (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 (own_hk _ m3 m6 tl_ownr P1 R6 P2)) as H6. pose proof (free_hk bF m6 m' NF RF P6 H6) as H7.
  pose proof (SurfSame.lk_t _ _ _ _ _ _ P3 (SurfSame.lk_t _ _ _ _ _ _ (own_lk _ m3 m6 tl_ownr P1 R6) (free_lk bF m6 m' NF RF P6))) as L7.
  pose proof (ListRel.lsr_trans _ _ _ _ _ X6 (free_lsr bF m6 m' NF RF P6)) as X7.
  split; [ exact H7 | split; [ exact L7 | split; [ | split; [ | exact X7 ] ] ] ].
  { intros E. apply (gfp_fr lp _ m6 m' RF); [ intros b Sb z Q; subst b; exact (NF (cgv _ _ Sb)) | exact (own_gx _ m3 m6 tl_ownr R6 (P5 E)) ]. }
  destruct HV' as ((b & Sb & Lc) & _). rewrite Es' in Sb. rewrite Es in Sb0. rewrite Sb in Sb0. injection Sb0 as <-.
  exists b. eexists. eexists. split; [ exact Lb0 | ]. apply (fr_keep _ _ _ _ _ _ _ RF); [ | intros i _ E; subst bF; exact (NF (cgv _ _ Hp)) ].
  apply (fr_keep _ _ _ _ _ _ _ R6 Lc). change O_CMD with 460. cbn [size_chunk]. intros i W [(_ & D) | (id & I & S)]; [ lia | ].
  pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [I | [I | []]]; discriminate I.
Qed.
Variable bm : block.
Hypothesis OBJ : obj_w G bm m0.
Hypothesis Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m0 pool (j * OSZ + O_CMD) = Some (Vptr b o).
Hypothesis Vm : exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km).
Hypothesis Vk : cam_ok lp PB no so m0.
Theorem coin_hold : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> LP.holdp G m0 ->
  LP.holdp G m' /\ HK m0 m' /\ LK m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v)
    /\ (SW.GFP lp m0 -> SW.GFP lp m') /\ same_scr pool k0 m0 m' /\ LSR m0 m'.
Proof.
  intros t m' vr Ev HH. destruct (coin_core t m' vr Ev) as (K & L & Gx & S & Xs).
  assert (NR : forall id, id <> COINF -> runs G pool m0 k0 id = false).
  { intros id N. destruct (runs G pool m0 k0 id) eqn:E; [ | reflexivity ]. destruct (N (LU.runs_inj lp pool m0 k0 _ _ E Rn0)). }
  assert (SD : SDk lp pool k0 m0 m') by (eapply SurfSame.lk_sd; eassumption).
  split; [ | split; [ exact K | split; [ exact L | split; [ exact SD | split; [ intros w; exact (view_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk (NR LIDS ltac:(discriminate)) (NR BUDS ltac:(discriminate)) m' w K S) | exact (conj Gx (conj S Xs)) ] ] ] ] ].
  refine (hold_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk (NR LIDS ltac:(discriminate)) (NR BUDS ltac:(discriminate)) m' K S SD _ HH).
  intros _ E. rewrite (NR BOXS ltac:(discriminate)) in E. discriminate E.
Qed.
End COIN.
