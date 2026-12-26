(* ======================================================================= *)
(* LidUpd.v -- one whole real cur_obj_update at a live cannon lid keeps the  *)
(* view half of clause H (LidHold.holdv).                                    *)
(*   lid_tab     the lid's script, word by word (from vm_tab)                *)
(*   Ist         what holds at each word: up to the init nothing happened to *)
(*               the lid (Am); then the init's result, then the loop's (Rend)*)
(*   upd_run     from the entry facts: rd_view after = put v l', upd1, and   *)
(*               holdv is kept.  Covers locked, waiting, opening, removal,   *)
(*               and unlocked at entry (script word 0)                       *)
(* The entry facts are the section's last hypotheses: clauses of ow_core,    *)
(* plus sav_ok, the camera's block (vst), the loader's state Kc, and, for an *)
(* update that starts at the loop, collisionData = the mesh.                 *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FullPool AudioInv RenderAnim SndXc UnloadObj LsContract ObjLoop ObjInv ObjPhase BhvStep PreKeep PostWalk TailRun TailFoot SlotHole EnvSwap FpuFloor WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfVerts Unwired.SurfRead Unwired.SurfObj Unwired.SurfLocm Unwired.CtrCell Unwired.CtrObj Unwired.CtrLocm.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView.
From SM64.Proofs Require MarioModel.MtxfBody.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.

(* ---- 1. the lid's script ---- *)
(* (word, (opcode, next word)) *)
Definition wtab : list (nat * (Z * nat)) :=
  [(0, (0%Z, 1)); (1, (17%Z, 2)); (2, (42%Z, 4)); (4, (45%Z, 5)); (5, (12%Z, 7)); (7, (8%Z, 8)); (8, (12%Z, 10)); (10, (12%Z, 12)); (12, (9%Z, 8))]%nat.
Definition row_b (st : BhvVM.vst) (r : nat * (Z * nat)) : bool :=
  Nat.eqb (v_i st) (fst r)
  && match word_at (v_s st) (v_i st) with
     | Some w => (Z.shiftr w 24 =? fst (snd r)) && (negb (Z.shiftr w 24 =? 17) || (byte2 w =? 1))
     | None => false end
  && match succs st with
     | Some l => forallb (fun x => Pos.eqb (v_s x) LIDS && Nat.eqb (v_i x) (snd (snd r))) l
     | None => false end.
Lemma lid_tab : forallb (fun st => negb (Pos.eqb (v_s st) LIDS) || existsb (row_b st) wtab) vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lid_word : forall st w, In st vm_tab -> v_s st = LIDS -> word_at (v_s st) (v_i st) = Some w ->
  exists j, In (v_i st, (Z.shiftr w 24, j)) wtab /\ (Z.shiftr w 24 = 17 -> byte2 w = 1)
    /\ forall l st', succs st = Some l -> In st' l -> v_s st' = LIDS /\ v_i st' = j.
Proof.
  intros st w Hst El Hw. pose proof (proj1 (forallb_forall _ _) lid_tab st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as ((i & op & j) & I & R).
  unfold row_b in R. cbn [fst snd] in R. rewrite Hw in R. apply andb_prop in R as (R & R3). apply andb_prop in R as (R1 & R2).
  apply andb_prop in R2 as (R2 & R4). apply Nat.eqb_eq in R1. apply Z.eqb_eq in R2. exists j. split; [ rewrite R1, R2; exact I | split ].
  - intros E. rewrite E, Z.eqb_refl in R4. cbn [negb orb] in R4. apply Z.eqb_eq. exact R4.
  - intros l0 st' Hl Hin. rewrite Hl in R3. pose proof (proj1 (forallb_forall _ _) R3 st' Hin) as Q. cbv beta in Q.
    apply andb_prop in Q as (Q1 & Q2). split; [ apply Pos.eqb_eq; exact Q1 | apply Nat.eqb_eq; exact Q2 ].
Qed.
Lemma lid_at : forall st, In st vm_tab -> v_s st = LIDS -> In (v_i st) (map fst wtab).
Proof.
  intros st Hst El. pose proof (proj1 (forallb_forall _ _) lid_tab st Hst) as A. cbv beta in A.
  rewrite El, Pos.eqb_refl in A. cbn [negb orb] in A. apply existsb_exists in A as (r & I & R).
  unfold row_b in R. apply andb_prop in R as (R & _). apply andb_prop in R as (R & _). apply Nat.eqb_eq in R. rewrite R. exact (in_map fst _ _ I).
Qed.
Definition adr_b (i : nat) (f : ident) : bool :=
  match nth_error (words LIDS) i with Some (Init_addrof g o) => Pos.eqb g f && Ptrofs.eq o Ptrofs.zero | _ => false end.
Lemma lid_adr : (adr_b 3 LIDM && adr_b 6 OB._bhv_cannon_closed_init && adr_b 9 OB._bhv_cannon_closed_loop
  && adr_b 11 SL._load_object_collision_model)%bool = true.
Proof. vm_compute. reflexivity. Qed.
Lemma adr_of : forall i f g o, adr_b i f = true -> nth_error (words LIDS) i = Some (Init_addrof g o) -> g = f /\ o = Ptrofs.zero.
Proof.
  intros i f g o A E. unfold adr_b in A. rewrite E in A. apply andb_prop in A as (A & B). apply Pos.eqb_eq in A.
  split; [ exact A | ]. pose proof (Ptrofs.eq_spec o Ptrofs.zero) as Q. rewrite B in Q. exact Q.
Qed.
Lemma dm_lp : (prog_defmap OB.prog) ! OB._bhv_cannon_closed_loop = Some (Gfun (Internal OB.f_bhv_cannon_closed_loop)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ld : (prog_defmap SL.prog) ! SL._load_object_collision_model = Some (Gfun (Internal SL.f_load_object_collision_model)).
Proof. vm_compute. reflexivity. Qed.

(* the script blocks and tables are none of the globals an update writes *)
Lemma scr_nbl : forallb (fun s => negb (existsb (Pos.eqb s) NBL)) (map v_s vm_tab) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma bh3_nbl : forallb (fun s => negb (existsb (Pos.eqb s) NBL)) BH3 = true.
Proof. vm_compute. reflexivity. Qed.
(* the globals written outside the pool *)
Definition KBL : list ident := SndXc.ps_globals ++ upd_ids.
Lemma kbl_nbl : forall x, In x KBL -> In x NBL.
Proof. intros x H. unfold NBL. apply in_or_app. right. apply in_or_app. right. exact H. Qed.

Section UPD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol bco gmo : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Variable PB : block.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block).
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.

(* the running lid *)
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation Noff := (fun _ : Z => False).
Notation VM := (BX.vmc G bcc pool oo).
Notation PF := (BX.PfrN lp pool oo bcc).

Lemma Hoo : 0 <= oo /\ oo + 608 <= 4294967295. Proof. exact (slot_num k0 Hk0). Qed.
Lemma Hoc : 0 <= oo <= 145312. Proof. unfold NSLOT, OSZ in *. lia. Qed.
Lemma Nbp : bcc <> pool. Proof. ne Hcc Hp. Qed.
Lemma Nbg : bcc <> bco. Proof. ne Hcc Hco. Qed.
Lemma Npg : pool <> bco. Proof. ne Hp Hco. Qed.

(* ---- 2. frames ---- *)
(* the blocks written besides the pool *)
Definition Kb (b : block) : Prop := b = PB \/ LsContract.gblk G KBL b.
Lemma kb_not : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) KBL = false -> ~ Kb b.
Proof. intros id b S E [K | K]; [ exact (Gl _ _ S K) | exact (UnloadObj.gblk_not G KBL id b S E K) ]. Qed.
Lemma kb_in : forall id b, In id KBL -> Genv.find_symbol G id = Some b -> Kb b.
Proof. intros id b I S. right. exists id. split; assumption. Qed.
Lemma kb_pool : ~ Kb pool. Proof. apply (kb_not _ _ Hp). vm_compute. reflexivity. Qed.
Lemma kb_la : ~ Kb la. Proof. apply (kb_not _ _ Hl). vm_compute. reflexivity. Qed.
Lemma kb_bco : ~ Kb bco. Proof. apply (kb_not _ _ Hco). vm_compute. reflexivity. Qed.
Lemma kb_cc : Kb bcc. Proof. apply (kb_in _ _ (in_or_app _ upd_ids _ (or_intror (or_introl eq_refl))) Hcc). Qed.

(* a step that writes the slot (its ring links aside) and those blocks *)
Definition slt (D : Z -> Prop) : reg := fun b z => b = pool /\ exists d, z = oo + d /\ D d.
Definition Fk : reg := fun b z => slt (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104) b z \/ Kb b.
Lemma fk_kp : forall k m m', fr Fk m m' -> kp (OFF lp pool PB Noff k0 k) m m'.
Proof.
  intros k m m' R. apply (kp_fr _ _ _ _ R). intros b z [(-> & j & d & Hj & Hd & -> & Njk & [Nj | []]) | (N & Np)] [(E & d' & E' & D) | K].
  - unfold OSZ in *. lia.
  - exact (kb_pool K).
  - subst b. apply N. exact (pool_nbl lp pool Hp).
  - destruct K as [K | (id & I & S)]; [ exact (Np K) | apply N; exists id; exact (conj (kbl_nbl _ I) S) ].
Qed.
Lemma fk_rings : forall m m' rs, fr Fk m m' -> In k0 (nth 9 rs []) -> rings m pool la = Some rs -> rings m' pool la = Some rs.
Proof.
  intros m m' rs R I. apply (rings_fr lp pool la Hp Hl Fk m m' rs k0 I R).
  - intros j i Hj Hi [(_ & d & E & D) | K]; [ unfold OSZ in *; lia | exact (kb_pool K) ].
  - intros i [(E & _) | K]; [ exact (Npl lp pool la Hp Hl (eq_sym E)) | exact (kb_la K) ].
Qed.

(* the entry *)
Variables (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid).
Hypothesis V0 : vst lp pool la gmo PB m0 rs k0.
Hypothesis E0 : est lp pool la fl gol m0 rs fs.
Notation Nk k := (forall i, (i = 0 \/ i = 4 \/ i = 9)%nat -> ~ In k (nth i rs [])).

Definition rk (m : mem) : Prop :=
  (exists k, kp (OFF lp pool PB Noff k0 k) m0 m /\ Nk k)
  /\ exists rs', rings m pool la = Some rs' /\ nth 9 rs' [] = nth 9 rs [] /\ nth 4 rs' [] = nth 4 rs [].
Lemma nk1 : Nk (-1).
Proof. intros i Hi I. pose proof (ring_rng pool la m0 rs i _ (vs_rings _ _ _ _ _ _ _ _ V0) ltac:(unfold NLIST; lia) I). lia. Qed.
Lemma rk_fr : forall m m', fr Fk m m' -> rk m -> rk m'.
Proof.
  intros m m' R ((k & K & N) & rs' & R1 & R9 & R4). split.
  - exists k. split; [ exact (kp_trans _ _ _ _ K (fk_kp k _ _ R)) | exact N ].
  - exists rs'. split; [ | split; assumption ]. apply (fk_rings _ _ _ R); [ rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ V0) | exact R1 ].
Qed.
Lemma rk_gl : forall m ch id b z x, rk m -> Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) NBL = false ->
  Mem.load ch m0 b z = Some x -> Mem.load ch m b z = Some x.
Proof. intros m ch id b z x ((k & K & _) & _) S E L. apply (K _ _ _ _ (fun i _ => off_gl lp pool PB Gl _ _ _ _ _ i S E) L). Qed.
Lemma rk_cur : forall m, rk m -> Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0) -> Mem.load Mint32 m bco 0 = Some (slot_v pool k0).
Proof. intros m R L. exact (rk_gl m _ _ _ _ _ R Hco ltac:(vm_compute; reflexivity) L). Qed.

(* what the lid's own cells hold *)
Record Rst (lv : bool) (a p t : Z) (m : mem) : Prop := {
  r_rk : rk m;
  r_at : at_lid pool bco oo m a t;
  r_p : Mem.load Mint32 m pool (oo + 396) = Some (Vint (Int.repr p));
  r_g : exists g, Mem.load Mint16signed m pool (oo + 116) = Some (Vint g) /\ Z.testbit (Int.signed g) 0 = lv }.
Definition Fr : reg := fun b z => slt (fun d => 0 <= d < 608 /\ ~ 96 <= d < 104 /\ ~ 116 <= d < 118 /\ ~ 332 <= d < 336 /\ ~ 340 <= d < 344 /\ ~ 396 <= d < 400) b z \/ Kb b.
Lemma fr_fk : forall b z, Fr b z -> Fk b z.
Proof. intros b z [(E & d & E1 & D) | K]; [ left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] | right; exact K ]. Qed.
Lemma fr_pool : forall m m' ch d x, fr Fr m m' -> (d, size_chunk ch) = (116, 2) \/ (d, size_chunk ch) = (332, 4) \/ (d, size_chunk ch) = (340, 4) \/ (d, size_chunk ch) = (396, 4) ->
  Mem.load ch m pool (oo + d) = Some x -> Mem.load ch m' pool (oo + d) = Some x.
Proof.
  intros m m' ch d x R Hd L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi [(_ & d' & E & D) | K]; [ | exact (kb_pool K) ].
  destruct Hd as [Hd | [Hd | [Hd | Hd]]]; injection Hd as -> Sz; rewrite Sz in Hi; lia.
Qed.
Lemma rst_fr : forall lv a p t m m', fr Fr m m' -> Rst lv a p t m -> Rst lv a p t m'.
Proof.
  intros lv a p t m m' R [K (A1 & A2 & A3) P (g & G1 & G2)]. constructor.
  - apply (rk_fr m); [ | exact K ]. apply (fr_impl _ _ _ _ (fun b z _ => fr_fk b z) R).
  - split; [ | split ]; [ | exact (fr_pool m m' Mint32 332 _ R ltac:(cbn [size_chunk]; auto) A2) | exact (fr_pool m m' Mint32 340 _ R ltac:(cbn [size_chunk]; auto) A3) ].
    apply (fr_keep _ _ _ _ _ _ _ R A1). intros i _ [(E & _) | K1]; [ exact (Npg (eq_sym E)) | exact (kb_bco K1) ].
  - exact (fr_pool m m' Mint32 396 _ R ltac:(cbn [size_chunk]; auto) P).
  - exists g. split; [ exact (fr_pool m m' Mint16signed 116 _ R ltac:(cbn [size_chunk]; auto) G1) | exact G2 ].
Qed.

(* the loader's state *)
Definition KK (m : mem) : Prop := exists A a, Kc PB no so bnp bsp bsa bdp bco pool oo A m a.
Definition LV : reg := fun b z => b = PB \/ b = bdp \/ b = bnp \/ b = bsp \/ b = bsa \/ b = bco \/ rng pool oo 4 b z.
Lemma lv_dec : forall b z, LV b z \/ ~ LV b z.
Proof.
  intros b z. unfold LV, rng. destruct (peq b PB); [ tauto | ]. destruct (peq b bdp); [ tauto | ]. destruct (peq b bnp); [ tauto | ].
  destruct (peq b bsp); [ tauto | ]. destruct (peq b bsa); [ tauto | ]. destruct (peq b bco); [ tauto | ]. destruct (peq b pool); [ | tauto ].
  destruct (zle oo z); [ | right; intuition lia ]. destruct (zlt z (oo + 4)); [ tauto | right; intuition lia ].
Qed.
Lemma kk_un : forall (U : reg) m m', Mem.unchanged_on U m m' -> (forall b z, Mem.valid_block m b -> LV b z -> U b z) -> KK m -> KK m'.
Proof.
  intros U m m' R H (A & a & K). exists A, a. apply (kc_fr PB no so bnp bsp bsa bdp bco pool oo Hoo A (fun b z => ~ LV b z) m m' a K).
  - split; [ exact (Mem.unchanged_on_nextblock _ _ _ R) | ]. apply (Mem.unchanged_on_implies _ _ _ _ R). intros b z (Vb & N) _.
    apply (H b z Vb). destruct (lv_dec b z) as [Y | Y]; [ exact Y | destruct (N Y) ].
  - intros b z _ N. unfold LV in N. tauto.
Qed.
Lemma kk_fr : forall F m m', fr F m m' -> (forall b z, F b z -> ~ LV b z) -> KK m -> KK m'.
Proof. intros F m m' (_ & R) H. apply (kk_un _ _ _ R). intros b z Vb L. split; [ exact Vb | intros K; exact (H b z K L) ]. Qed.
Lemma lv_glob : forall id b z, Genv.find_symbol G id = Some b ->
  existsb (Pos.eqb id) [SL._gDynamicSurfacePartition; SL._sSurfaceNodePool; SL._sSurfacePool; SL._gSurfacesAllocated; SL._gCurrentObject; OLP._gObjectPool] = false -> ~ LV b z.
Proof.
  intros id b z S N. cbn [existsb] in N. repeat (apply orb_false_elim in N as (? & N)).
  assert (Q : forall g b', Genv.find_symbol G g = Some b' -> Pos.eqb id g = false -> b <> b').
  { intros g b' S' E ->. apply Pos.eqb_neq in E. exact (E (Genv.genv_vars_inj G _ _ S S')). }
  unfold LV, rng. intros [E | [E | [E | [E | [E | [E | (E & _)]]]]]]; [ exact (Gl _ _ S E) | .. ]; revert E; eapply Q; eassumption.
Qed.
Lemma ps_lv : forall b z, LsContract.gblk G SndXc.ps_globals b -> ~ LV b z.
Proof.
  assert (A : forallb (fun id => negb (existsb (Pos.eqb id) [SL._gDynamicSurfacePartition; SL._sSurfaceNodePool; SL._sSurfacePool; SL._gSurfacesAllocated; SL._gCurrentObject; OLP._gObjectPool])) SndXc.ps_globals = true) by (vm_compute; reflexivity).
  intros b z (id & I & S). apply (lv_glob id b z S). apply negb_true_iff. exact (proj1 (forallb_forall _ _) A id I).
Qed.

(* the script state *)
Lemma vm_un : forall (U : reg) m m' st, Mem.unchanged_on U m m' -> (forall z, Mem.valid_block m bcc -> U bcc z) ->
  (forall z, Mem.valid_block m pool -> oo + 460 <= z < oo + 500 -> U pool z) -> In st vm_tab -> VM m st -> VM m' st.
Proof.
  intros U m m' st R Hc Hq Hst ((b & S & Lc) & Li & Lk). destruct (BX.st_facts st Hst) as (_ & _ & Hd & _).
  split; [ | split ].
  - exists b. split; [ exact S | ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact Lc ]. intros i _. exact (Hc i (load_valid _ _ _ _ _ Lc)).
  - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact Li ]. intros i Hi. apply Hq; [ exact (load_valid _ _ _ _ _ Li) | ].
    cbn [size_chunk] in Hi. unfold OW.O_SIDX in Hi. lia.
  - intros n f Hn. pose proof (Lk n f Hn) as Q. assert (Hlt : (n < List.length (v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    destruct f as [s0 i0|]; [ destruct Q as (b0 & S0 & L0); exists b0; split; [ exact S0 | ] | destruct Q as (c & L0); exists c ];
      (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ R); [ | exact L0 ]; intros i Hi; apply Hq; [ exact (load_valid _ _ _ _ _ L0) | ];
       cbn [size_chunk] in Hi; unfold OW.O_STK in Hi; lia).
Qed.
Lemma vm_fr : forall F m m' st, fr F m m' -> (forall z, ~ F bcc z) -> (forall z, oo + 460 <= z < oo + 500 -> ~ F pool z) ->
  In st vm_tab -> VM m st -> VM m' st.
Proof. intros F m m' st (_ & R) H1 H2. apply (vm_un _ _ _ _ R); [ intros z Vb; exact (conj Vb (H1 z)) | intros z Vb Hz; exact (conj Vb (H2 z Hz)) ]. Qed.

(* ---- 3. up to the init ---- *)
Definition ST : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 348 <= d < 368 \/ 460 <= d < 502 \/ 536 <= d < 540) b z.
Definition STZ : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 348 <= d < 368 \/ 460 <= d < 502) b z.
Definition RAg : reg := fun b z => b = bcc \/ slt (fun d => 140 <= d < 144 \/ 336 <= d < 344 \/ 348 <= d < 368 \/ 396 <= d < 400 \/ 460 <= d < 502 \/ 536 <= d < 540) b z.
Lemma stz_st : forall b z, STZ b z -> ST b z.
Proof. intros b z [E | (E & d & E1 & D)]; [ left; exact E | right; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma st_ra : forall b z, ST b z -> RAg b z.
Proof. intros b z [E | (E & d & E1 & D)]; [ left; exact E | right; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma st_fr : forall b z, ST b z -> Fr b z.
Proof. intros b z [-> | (E & d & E1 & D)]; [ right; exact kb_cc | left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma ra_fk : forall b z, RAg b z -> Fk b z.
Proof. intros b z [-> | (E & d & E1 & D)]; [ right; exact kb_cc | left; split; [ exact E | exists d; split; [ exact E1 | lia ] ] ]. Qed.
Lemma ra_lv : forall b z, RAg b z -> ~ LV b z.
Proof.
  intros b z [-> | (-> & d & -> & D)]; [ apply (lv_glob _ _ _ Hcc); vm_compute; reflexivity | ].
  unfold LV, rng. intros [E | [E | [E | [E | [E | [E | (_ & E)]]]]]]; [ exact (Gl _ _ Hp E) | revert E; ne Hp Sdp | revert E; ne Hp Snp | revert E; ne Hp Ssp | revert E; ne Hp Ssa | exact (Npg E) | lia ].
Qed.
Lemma pf_fr : forall m m', PF m m' -> fr STZ m m'.
Proof.
  intros m m' (U & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & N) _. split; [ intros E; exact (N (or_introl E)) | ]. intros (E & H). apply N. right. split; [ exact E | ].
  exists (z - oo). unfold OW.O_CMD, OW.O_STK in H. lia.
Qed.

Definition Am (m : mem) : Prop := fr RAg m0 m /\ Rst (live l) (l_a l) (l_p l) (l_t l) m.
Lemma am_st : forall m m', fr ST m m' -> Am m -> Am m'.
Proof.
  intros m m' R (A & B). split; [ exact (fr_trans _ _ _ _ A (fr_impl _ _ _ _ (fun b z _ => st_ra b z) R)) | ].
  exact (rst_fr _ _ _ _ _ _ (fr_impl _ _ _ _ (fun b z _ => st_fr b z) R) B).
Qed.
Lemma kk_st : forall m m', fr ST m m' -> KK m -> KK m'.
Proof. intros m m' R. apply (kk_fr _ _ _ R). intros b z H. exact (ra_lv b z (st_ra b z H)). Qed.

Lemma gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ S) | exact (es_nb _ _ _ _ _ _ _ _ E0) ]. Qed.
(* the spawn's entry facts hold up to the init *)
Lemma est_ra : forall m, fr RAg m0 m -> est lp pool la fl gol m rs fs /\ rings m pool la = Some rs.
Proof.
  intros m R. pose proof (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) R) as Rk.
  assert (R1 : rings m pool la = Some rs) by exact (fk_rings _ _ _ Rk (vs_in _ _ _ _ _ _ _ _ V0) (vs_rings _ _ _ _ _ _ _ _ V0)).
  assert (R2 : rk m) by (apply (rk_fr m0 m Rk); split; [ exists (-1); split; [ intros ch b z x _ L; exact L | exact nk1 ] | exists rs; split; [ exact (vs_rings _ _ _ _ _ _ _ _ V0) | auto ] ]).
  split; [ | exact R1 ]. destruct E0 as [F1 F2 F3 F4 F5 F6 F7]. pose proof (proj2 R) as U. pose proof (gv _ _ Hp) as Vp.
  assert (No : forall id b, Genv.find_symbol G id = Some b -> id <> BS._gCurBhvCommand -> id <> OLP._gObjectPool -> forall z, ~ RAg b z).
  { intros id b S N1 N2 z [E | (E & _)]; subst b; [ exact (N1 (Genv.genv_vars_inj G _ _ S Hcc)) | exact (N2 (Genv.genv_vars_inj G _ _ S Hp)) ]. }
  assert (Po : forall j d i, j * OSZ + d <= i < j * OSZ + d + 4 -> d = 4 \/ d = 8 \/ d = 12 \/ d = 96 \/ d = 100 -> ~ RAg pool i).
  { intros j d i Hi Hd [E | (_ & d' & E & D)]; [ exact (Nbp (eq_sym E)) | unfold OSZ in *; lia ]. }
  constructor.
  - apply (free_keep pool fl _) with (m := m0) (3 := U); [ | | exact F1 ].
    + intros j i Hj Hi. split; [ exact Vp | ]. unfold O_NEXT, O_PREV in Hi. destruct (zlt i (j * OSZ + 100)); [ apply (Po j 96) | apply (Po j 100) ]; lia.
    + intros i. split; [ exact (gv _ _ Hf) | apply (No _ _ Hf); RA.neq ].
  - exact F2.
  - intros b' S. rewrite Hb in S. injection S as <-. refine (gfx_keep pool bpg _ m0 m U _ (F3 bpg Hb)).
    intros b z [(-> & j & Hj & K) | (-> & _)]; [ split; [ exact Vp | ] | split; [ exact (gv _ _ Hb) | apply (No _ _ Hb); RA.neq ] ].
    unfold G_PREV, G_CHILD in K. destruct (zlt z (j * OSZ + 8)); [ apply (Po j 4); lia | destruct (zlt z (j * OSZ + 12)); [ apply (Po j 8) | apply (Po j 12) ]; lia ].
  - apply (rk_gl _ _ _ _ _ _ R2 Hgl); [ vm_compute; reflexivity | exact F4 ].
  - intros s bs i d S I N. destruct (F5 s bs i d S I N) as (x & L & Q). exists x. split; [ | exact Q ].
    apply (rk_gl _ _ _ _ _ _ R2 S); [ | exact L ]. apply negb_true_iff. exact (proj1 (forallb_forall _ _) scr_nbl s I).
  - intros Ef. apply (AudioInv.AudioInv_unch G m0 m); [ | exact (F6 Ef) ]. intros b ch z (id & I & S).
    apply (fr_load _ _ _ _ _ _ R (gv _ _ S)). intros i _. assert (Q : forallb (fun x => negb (Pos.eqb x BS._gCurBhvCommand) && negb (Pos.eqb x OLP._gObjectPool)) LsContract.ls_ids = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) Q id I) as Q1. cbv beta in Q1. apply andb_prop in Q1 as (Q1 & Q2).
    apply negb_true_iff in Q1, Q2. apply Pos.eqb_neq in Q1, Q2. exact (No _ _ S Q1 Q2 i).
  - eapply Ple_trans; [ exact F7 | exact (proj1 R) ].
Qed.

(* ---- 4. the natives ---- *)
Hypothesis Sv : sav_ok lp m0.
Hypothesis Lc : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0).
Hypothesis Rv : rd_view G m0 = Some v.
Hypothesis Hh : holdv v = true.
Hypothesis Rl0 : rd_lid m0 pool k0 = Some l.
Hypothesis Lv : live l = true.
Notation u := (v_unl v).
Notation t0 := (l_t l).
Notation p0 := (l_p l).
(* the init removes the lid *)
Definition rm : bool := (l_off l =? 0) && u.
Definition Rend (m : mem) : Prop :=
  match (if rm then None else lid_next u (l_a l) t0) with
  | Some a' => Rst true a' p0 t0 m
  | None => Rst false 3 p0 t0 m end.

Lemma all_some_in : forall {A} (f : Z -> option A) lk ls k x, all_some (map f lk) = Some ls -> In k lk -> f k = Some x -> In x ls.
Proof.
  intros A f lk. induction lk as [| j lk IH]; intros ls k x H I F; [ destruct I | ]. cbn [map all_some] in H.
  destruct (f j) as [y|] eqn:Fj; [ | discriminate H ]. destruct (all_some (map f lk)) as [r|] eqn:R; [ | discriminate H ]. injection H as <-.
  destruct I as [-> | I]; [ rewrite F in Fj; injection Fj as ->; left; reflexivity | right; exact (IH r k x eq_refl I F) ].
Qed.
Lemma in_lids : In l (v_lids v).
Proof.
  pose proof Rv as R. unfold rd_view in R. rewrite Hp, Hl in R.
  repeat match type of R with match ?A with _ => _ end = Some _ => let Q := fresh "Q" in destruct A eqn:Q; try discriminate R end.
  injection R as <-. cbn [v_lids].
  match goal with Q : ring_runs _ _ _ _ 9 _ = Some ?lk, W : all_some (map (rd_lid _ _) ?lk) = Some ?ls |- In _ ?ls => apply (all_some_in _ lk ls k0 l W); [ | exact Rl0 ];
    unfold ring_runs in Q; rewrite (ObjLoop.rings_nth _ _ _ _ (vs_rings _ _ _ _ _ _ _ _ V0) 9 ltac:(unfold NLIST; lia)) in Q; injection Q as <- end.
  apply filter_In. split; [ exact (vs_in _ _ _ _ _ _ _ _ V0) | exact (vs_lid _ _ _ _ _ _ _ _ V0) ].
Qed.
Lemma clk0 : exists c, clk (l_a l) p0 t0 = Some c.
Proof. exact (lid_clk v l (holdv_lid v l Hh in_lids) Lv). Qed.
Lemma apt0 : l_a l = p0 /\ 0 <= l_a l <= 2 /\ 0 <= p0 <= 2 /\ Int.min_signed <= t0 <= Int.max_signed.
Proof.
  destruct clk0 as (c & C). destruct (rd_lid_inv _ _ _ _ Rl0) as (_ & _ & _ & _ & _ & B). apply clk_cases in C. lia.
Qed.
Lemma rst0 : Rst (live l) (l_a l) p0 t0 m0.
Proof.
  destruct (rd_lid_inv _ _ _ _ Rl0) as (_ & (g & G1 & G2) & A & P & T & _). rewrite CM.load_eq in *. constructor.
  - split; [ exists (-1); split; [ intros ch b z x _ L; exact L | exact nk1 ] | exists rs; split; [ exact (vs_rings _ _ _ _ _ _ _ _ V0) | auto ] ].
  - split; [ exact Lc | split; [ exact A | exact T ] ].
  - exact P.
  - exists g. split; [ exact G1 | unfold live; rewrite G2; reflexivity ].
Qed.

(* collisionData = the mesh *)
Variable BL : block.
Hypothesis SBL : Genv.find_symbol G LIDM = Some BL.
Definition MS (m : mem) : Prop := Mem.load Mint32 m pool (oo + 536) = Some (Vptr BL (Ptrofs.repr 0)).
Definition K3 (m m1 : mem) : Prop := (KK m -> KK m1) /\ (forall st, In st vm_tab -> VM m st -> VM m1 st) /\ (MS m -> MS m1).
Lemma k3_fr : forall F m m1, fr F m m1 -> (forall b z, F b z -> ~ LV b z /\ b <> bcc /\ ~ (b = pool /\ oo + 460 <= z < oo + 540)) -> K3 m m1.
Proof.
  intros F m m1 R H. split; [ | split ].
  - apply (kk_fr _ _ _ R). intros b z K. exact (proj1 (H b z K)).
  - intros st. apply (vm_fr _ _ _ _ R); [ intros z K; exact (proj1 (proj2 (H _ _ K)) eq_refl) | intros z Hz K; apply (proj2 (proj2 (H _ _ K))); split; [ reflexivity | lia ] ].
  - intros L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi K. cbn [size_chunk] in Hi. apply (proj2 (proj2 (H _ _ K))). split; [ reflexivity | lia ].
Qed.
Lemma k3_t : forall a b c, K3 a b -> K3 b c -> K3 a c.
Proof. intros a b c (A1 & A2 & A3) (B1 & B2 & B3). split; [ auto | split; [ | auto ] ]. intros st I H. exact (B2 st I (A2 st I H)). Qed.
Lemma pool_lv : forall z, LV pool z -> oo <= z < oo + 4.
Proof.
  intros z [E | [E | [E | [E | [E | [E | (_ & E)]]]]]]; [ exfalso .. | exact E ];
    [ exact (Gl _ _ Hp E) | revert E; ne Hp Sdp | revert E; ne Hp Snp | revert E; ne Hp Ssp | revert E; ne Hp Ssa | exact (Npg E) ].
Qed.
Lemma cc_blk : bcc <> la /\ bcc <> fl /\ bcc <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u bcc /\ ~ LsContract.gblk G SndXc.ps_globals bcc.
Proof.
  split; [ ne Hcc Hl | split; [ ne Hcc Hf | split; [ ne Hcc Hb | split; apply (UnloadObj.gblk_not G _ _ _ Hcc); vm_compute; reflexivity ] ] ].
Qed.
Lemma lv_blk : forall b z, LV b z -> b <> pool -> b <> la /\ b <> fl /\ b <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u b.
Proof.
  assert (S1 : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) ([OLP._gObjectListArray; OLP._gFreeObjectList; area._gObjParentGraphNode] ++ UnloadObj.ws_u) = false ->
     b <> la /\ b <> fl /\ b <> bpg /\ ~ LsContract.gblk G UnloadObj.ws_u b).
  { intros id b S N. rewrite existsb_app in N. apply orb_false_elim in N as (N1 & N2). cbn [existsb] in N1.
    apply orb_false_elim in N1 as (A1 & N1). apply orb_false_elim in N1 as (A2 & N1). apply orb_false_elim in N1 as (A3 & _). apply Pos.eqb_neq in A1, A2, A3.
    assert (J : forall g b', Genv.find_symbol G g = Some b' -> id <> g -> b <> b') by (intros g b' S' D ->; exact (D (Genv.genv_vars_inj G _ _ S S'))).
    split; [ exact (J _ _ Hl A1) | split; [ exact (J _ _ Hf A2) | split; [ exact (J _ _ Hb A3) | exact (UnloadObj.gblk_not G _ _ _ S N2) ] ] ]. }
  intros b z [-> | [-> | [-> | [-> | [-> | [-> | (E & _)]]]]]] N.
  - split; [ intros E; exact (Gl _ _ Hl (eq_sym E)) | split; [ intros E; exact (Gl _ _ Hf (eq_sym E)) | split; [ intros E; exact (Gl _ _ Hb (eq_sym E)) | intros (g & _ & S); exact (Gl _ _ S eq_refl) ] ] ].
  - apply (S1 _ _ Sdp); vm_compute; reflexivity.
  - apply (S1 _ _ Snp); vm_compute; reflexivity.
  - apply (S1 _ _ Ssp); vm_compute; reflexivity.
  - apply (S1 _ _ Ssa); vm_compute; reflexivity.
  - apply (S1 _ _ Hco); vm_compute; reflexivity.
  - contradiction.
Qed.
Lemma spr_blk : forall k b z, b <> pool -> b <> la -> b <> fl -> b <> bpg -> ~ LsContract.gblk G UnloadObj.ws_u b -> SPR lp pool la fl bpg k b z.
Proof.
  intros k b z N1 N2 N3 N4 N5. split; [ split | split; [ left; exact N1 | exact N5 ] ].
  - intros [(E & _) | (E & _)]; contradiction.
  - intros [(E & _) | [E | E]]; contradiction.
Qed.
Lemma spr_slot : forall k d, 0 <= k < NSLOT -> k <> k0 -> 0 <= d < 4 \/ 104 <= d < 608 -> SPR lp pool la fl bpg k pool (oo + d).
Proof.
  intros k d Hk Nk Hd. split; [ split | split ].
  - unfold Gkeep, GCELL, G_PREV, G_CHILD, OSZ. intros [(_ & j & Hj & K) | (K & _)]; [ lia | exact (Npb lp pool bpg Hp Hb K) ].
  - unfold RCELL, O_NEXT, O_PREV, OSZ. intros [(_ & j & Hj & K) | [K | K]]; [ lia | exact (Npl lp pool la Hp Hl K) | exact (Npf lp pool fl Hp Hf K) ].
  - unfold KP, OSZ in *. right. lia.
  - apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
Qed.

Lemma removed_st : forall m m1, Am m -> removed G pool bco oo m m1 -> Rst false 3 p0 t0 m1 /\ K3 m m1.
Proof.
  intros m m1 (RA0 & RS) (mu & co & S & (O1 & O2) & Sep & F & C1 & A1 & F1).
  destruct (est_ra m RA0) as (E & Rg).
  destruct (spawn_un lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs k0 _ mu E Rg S) as (k & Ek & Hk & Nk & (rs' & R & R9 & R4) & U).
  assert (Eco : co = k * OSZ).
  { unfold slot_v in Ek. pose proof (slot_num k Hk) as B. apply (f_equal (fun x => match x with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in Ek.
    rewrite !Ptrofs.unsigned_repr in Ek by num. exact Ek. }
  subst co. assert (N0 : k <> k0) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ _ _ _ _ _ V0))).
  assert (Sl : forall ch d x, 104 <= d -> d + size_chunk ch <= 608 -> (forall y, d <= y < d + size_chunk ch -> ~ 332 <= y < 336 /\ ~ 116 <= y < 118) ->
    Mem.load ch m pool (oo + d) = Some x -> Mem.load ch m1 pool (oo + d) = Some x).
  { intros ch d x D1 D2 D3 L. apply (fr_keep _ _ _ _ _ _ _ F).
    - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i Hi. replace i with (oo + (i - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
    - intros i Hi K. specialize (D3 (i - oo) ltac:(lia)). unfold Rd, rng, OSZ in *. lia. }
  split.
  - constructor.
    + split.
      * exists k. split; [ | exact Nk ]. apply (kp_trans _ m0 m m1); [ exact (fk_kp k _ _ (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) RA0)) | ].
        apply (kp_trans _ m mu m1).
        -- apply (kp_un _ _ _ _ U). intros b z O. apply (off_spr lp pool la fl bpg Hp Hl Hf Hb PB k0 k). exact (off_mono lp pool PB _ _ k0 k b z (fun _ _ => I) O).
        -- apply (kp_mono _ _ _ _ (fun b z => off_mono lp pool PB Noff ownD k0 k b z (fun d (X : False) => match X with end))).
           exact (rd_kp lp pool Hp PB k0 k mu m1 Hk0 Hk F).
      * exists rs'. split; [ | split; assumption ].
        apply (rings_fr lp pool la Hp Hl _ mu m1 rs' k0 ltac:(rewrite R9; exact (vs_in _ _ _ _ _ _ _ _ V0)) F); [ | | exact R ].
        -- intros j i Hj Hi Q. unfold Rd, rng, OSZ in *. lia.
        -- intros i Q. unfold Rd, rng in Q. pose proof (Npl lp pool la Hp Hl) as N. destruct Q as [(Q & _) | [(Q & _) | [(Q & _) | (Q & _)]]]; congruence.
    + split; [ exact C1 | split; [ exact A1 | ] ].
      apply (Sl Mint32 340); [ lia | cbn [size_chunk]; lia | cbn [size_chunk]; lia | exact (proj2 (proj2 (r_at _ _ _ _ _ RS))) ].
    + apply (Sl Mint32 396); [ lia | cbn [size_chunk]; lia | cbn [size_chunk]; lia | exact (r_p _ _ _ _ _ RS) ].
    + eexists. split; [ exact F1 | reflexivity ].
  - apply (k3_t m mu m1).
    + pose proof cc_blk as (B1 & B2 & B3 & B4 & _). split; [ | split ].
      * apply (kk_un _ _ _ U). intros b z _ L. destruct (peq b pool) as [-> | N].
        -- pose proof (pool_lv z L).
           replace z with (oo + (z - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
        -- destruct (lv_blk b z L N) as (L1 & L2 & L3 & L4). exact (spr_blk k b z N L1 L2 L3 L4).
      * intros st. apply (vm_un _ _ _ _ U).
        -- intros z _. exact (spr_blk k bcc z Nbp B1 B2 B3 B4).
        -- intros z _ Hz. replace z with (oo + (z - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
      * intros L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i Hi. cbn [size_chunk] in Hi.
        replace i with (oo + (i - oo)) by lia. apply (spr_slot k _ Hk N0). lia.
    + apply (k3_fr _ _ _ F). intros b z Q. assert (E1 : b = pool) by (unfold Rd, rng in Q; tauto). subst b.
      split; [ | split; [ exact (not_eq_sym Nbp) | unfold Rd, rng, OSZ in *; lia ] ].
      intros L. pose proof (pool_lv z L). unfold Rd, rng, OSZ in *. lia.
Qed.

Lemma am_unl : forall m, Am m -> forall mm, fr (Ro pool oo (Qs lp)) m mm -> unl_ok G u mm.
Proof.
  intros m (RA0 & _) mm F. apply (unl_real lp H12 pool PB Gl Noff k0 (-1) m0 mm u); [ | exact Sv | eapply view_unl; [ .. | exact Rv ]; eassumption ].
  apply (kp_trans _ m0 m mm); [ exact (fk_kp _ _ _ (fr_impl _ _ _ _ (fun b z _ => ra_fk b z) RA0)) | ].
  apply (kp_mono _ _ _ _ (fun b z => off_mono lp pool PB Noff ownR k0 (-1) b z (fun d (X : False) => match X with end))).
  exact (ro_kp lp pool Hp PB k0 m mm Hk0 F).
Qed.
Lemma am_sp : forall m, Am m -> forall mx vx m1, mx = m -> Mem.load Mint32 mx bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  spawn G pool oo mx vx m1 -> sp_ok pool bco oo vx m1.
Proof.
  intros m (RA0 & RS) mx vx m1 -> L S. destruct (est_ra m RA0) as (E & Rg).
  destruct (spawn_un lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs k0 _ m1 E Rg S) as (k & -> & Hk & Nk & _ & U).
  assert (N : k <> k0) by (intros ->; exact (Nk 9%nat ltac:(auto) (vs_in _ _ _ _ _ _ _ _ V0))).
  split.
  - apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _.
    destruct (lv_blk bco i ltac:(unfold LV; tauto) (not_eq_sym Npg)) as (L1 & L2 & L3 & L4). exact (spr_blk k bco i (not_eq_sym Npg) L1 L2 L3 L4).
  - exists (k * OSZ). pose proof (slot_num k Hk). split; [ reflexivity | ]. unfold NSLOT, OSZ in *. lia.
Qed.
Lemma init_st : forall m t m1 vr, Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_init) [] t m1 vr ->
  (if u then Rst false 3 p0 t0 m1 else m1 = m) /\ K3 m m1.
Proof.
  intros m t m1 vr A H.
  pose proof (init_run G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) u (fun x => x = m) (am_sp m A) m t m1 vr eq_refl
    (proj1 (r_at _ _ _ _ _ (proj2 A))) (am_unl m A m (fr_refl _ _)) H) as R.
  destruct u; [ exact (removed_st m m1 A R) | subst m1 ]. split; [ reflexivity | split; [ exact (fun x => x) | split; [ exact (fun _ _ x => x) | exact (fun x => x) ] ] ].
Qed.
Lemma ro_k3 : forall m m1, fr (Ro pool oo (Qs lp)) m m1 -> K3 m m1.
Proof.
  intros m m1 F. apply (k3_fr _ _ _ F). intros b z [Q | Q].
  - assert (E1 : b = pool) by (unfold Rl, rng in Q; tauto). subst b.
    split; [ | split; [ exact (not_eq_sym Nbp) | unfold Rl, rng in *; lia ] ].
    intros L. pose proof (pool_lv z L). unfold Rl, rng, OSZ in *. lia.
  - split; [ exact (ps_lv b z Q) | split; [ intros ->; exact (proj2 (proj2 (proj2 (proj2 cc_blk))) Q) | intros (-> & _); exact (pool_ps lp pool Hp Q) ] ].
Qed.
Lemma loop_st : forall m t m1 vr, rm = false -> Am m -> eval_funcall function_entry2 G m (Internal OB.f_bhv_cannon_closed_loop) [] t m1 vr ->
  Rend m1 /\ K3 m m1.
Proof.
  intros m t m1 vr Hrm A H. destruct clk0 as (c & C). pose proof apt0 as (Eap & _). pose proof (proj2 A) as RS.
  rewrite <- Eap in C.
  pose proof (loop_run G (Hcs lp H12) pool bco oo Hco Hoo (Npc lp pool bco Hp Hco) u (Qs lp) (q_off lp pool bco Hp Hco)
    (snd_real lp H12 pool bco Hco oo Hoo) (fun x => x = m) (am_sp m A)
    (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_ini) (is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_act)
    m t (l_a l) t0 c m1 vr eq_refl (r_at _ _ _ _ _ RS) (or_introl C) (am_unl m A) H) as R.
  unfold Rend. rewrite Hrm. unfold ran in R. destruct (lid_next u (l_a l) t0) as [a'|]; [ | exact (removed_st m m1 A R) ].
  destruct R as (F & At). split; [ | exact (ro_k3 m m1 F) ]. destruct RS as [K _ P (g & G1 & G2)].
  assert (Nq : forall i, ~ Qs lp pool i) by (intros i Q; exact (pool_ps lp pool Hp Q)).
  constructor.
  - apply (rk_fr m); [ | exact K ]. apply (fr_impl _ _ _ _) with (2 := F). intros b z _ [Q | (id & I & S)].
    + left. split; [ unfold Rl, rng in Q; tauto | exists (z - oo); unfold Rl, rng in Q; lia ].
    + right. right. exists id. split; [ apply in_or_app; left; exact I | exact S ].
  - exact At.
  - apply (fr_keep _ _ _ _ _ _ _ F P). intros i Hi [Q | Q]; [ cbn [size_chunk] in Hi; unfold Rl, rng in Q; lia | exact (Nq _ Q) ].
  - exists g. split; [ | rewrite G2; exact Lv ]. apply (fr_keep _ _ _ _ _ _ _ F G1). intros i Hi [Q | Q]; [ cbn [size_chunk] in Hi; unfold Rl, rng in Q; lia | exact (Nq _ Q) ].
Qed.
End UPD.
