(* ======================================================================= *)
(* ScriptHold.v -- one real cur_obj_update of ANY checked script keeps        *)
(* clause H: CoinHold.coin_hold for a script S0 whose natives OtherTab.otab  *)
(* walks.                                                                    *)
(*   scr_chk S0   the check: his opcodes are in ops3, every field written is *)
(*                a rawData word, every CALL_NATIVE is in otab, no jump      *)
(*                leaves the script, and he is no lid, buddy or box          *)
(*   CST          what every word keeps: Hk, LK, BW from the entry and, if   *)
(*                a native of the script spawns, SpW                         *)
(*   nrows        one row per opcode of ops3 (SlotMore's six, and 1 5 6 10   *)
(*                13 15 20 29 31 33 43 50 53)                                *)
(*                and 51 (nrow51: one store in the parent's raw word 22)     *)
(*   script_hold  the update: H, Hk, LK, SDk, the view, LSR                  *)
(*                and 28 (nrow28: ChildRun's two calls by the table walk)    *)
(*                and 30 (nrow30: find_floor's lists from Wk0, his height)   *)
(* RING 12: SpW asks the running slot in a ring under LM (LinkWalk.RLim), 12 *)
(* for every script but bhvSparkleSpawn: a ring-12 script is served only if  *)
(* no native of it spawns (need_sp false: then the natives go by the own-slot *)
(* walk OtherTab.nstab) or it is that one or the small particle (spk; SparkNat). *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers camera area surface_load.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require RenderAnim ObjSpawn UnloadObj LsContract ObjCensus ObjLoop BhvStep PreKeep PostWalk FpuFloor TabDef ObjSelf LinkWalk FloorList ObjFloorH.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView OtherKeep SlotUpd BoxLoop BoxHold.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd SurfMore SurfSame SpawnWalk SpawnHold OtherTab SlotMore CoinHold ListRel ChildRun StarNat SparkNat PoleNat CanNat SplashNat.
Import ListNotations.
Local Open Scope Z_scope.
Module BX := BhvStep.
Module BS := BhvStep.BS.
Module LU := LidUpd.
Module LP := LidPlace.
Module SW := SpawnWalk.
Module SH := SpawnHold.
Module SM := SlotMore.
Module CH := CoinHold.
Module ST := StarNat.
Set Default Timeout 25.
(* tauto would open every hypothesis of the section *)
Ltac inl_ := repeat (first [ left; reflexivity | right ]).

(* ---- 1. the check ---- *)
Definition ops3 : list Z := [0; 14; 17; 42; 45; 12; 16; 35; 39; 40; 47; 8; 5; 1; 6; 9; 10; 13; 15; 20; 31; 33; 43; 50; 29; 53; 51; 28; 30].
Definition raw_ops : list Z := [13; 14; 15; 16; 17; 20; 31; 39].
(* the scripts with the command 51: it writes through the parentObj their entry facts give, so no native of theirs may
   be of the second layer (the red coin's sets parentObj) *)
Definition pbs (S0 : ident) : bool := existsb (Pos.eqb S0) ObjWorld.pbc_ids.
Lemma pbs_in : forall S0, In S0 ObjWorld.pbc_ids -> pbs S0 = true.
Proof. intros S0 I. apply existsb_exists. exists S0. split; [ exact I | apply Pos.eqb_refl ]. Qed.
(* the hidden red-coin star: its two natives are not of the tables; they need its action 0, its counter < 8 and coin #2 *)
Definition stb (S0 : ident) : bool := Pos.eqb S0 ST.STAR.
(* the sparkle spawner: its one native is not of the tables either; it may run from list 12 *)
Definition spk (S0 : ident) : bool := ObjSelf.mem_i S0 SparkNat.SPKS.
Lemma spk_eq : forall S0, spk S0 = true -> stb S0 = false /\ pbs S0 = false.
Proof.
  assert (C : forallb (fun x => negb (stb x) && negb (pbs x)) SparkNat.SPKS = true) by (vm_compute; reflexivity).
  intros S0 E. pose proof (proj1 (forallb_forall _ _) C S0 (ObjSelf.mem_i_true _ _ E)) as Q. cbv beta in Q. apply andb_prop in Q as (A & B). split; apply negb_true_iff; assumption.
Qed.
Lemma stb_spk : forall S0, stb S0 = true -> spk S0 = false.
Proof. intros S0 E. apply Pos.eqb_eq in E. subst S0. vm_compute. reflexivity. Qed.
(* the pole: its init is one store; its loop (word 9) may push Mario's state x, z, which no relation here allows: the
   memory after a push satisfies Qp (below), and only END_LOOP (word 11) runs on it; PoleHold gives Qp *)
Definition pol (S0 : ident) : bool := Pos.eqb S0 ObjWorld.POLES.
Definition PINI : ident := behavior_actions._bhv_pole_init.
Definition PLOP : ident := behavior_actions._bhv_pole_base_loop.
Lemma pol_eq : forall S0, pol S0 = true -> stb S0 = false /\ spk S0 = false /\ pbs S0 = false.
Proof. intros S0 E. apply Pos.eqb_eq in E. subst S0. vm_compute. repeat split; reflexivity. Qed.
Lemma ex_pol : forall S0, stb S0 = true \/ spk S0 = true -> pol S0 = false.
Proof. intros S0 H. destruct (pol S0) eqn:E; [ exfalso | reflexivity ]. destruct (pol_eq S0 E) as (A & B & _). destruct H as [H | H]; congruence. Qed.
(* the cannon base: its one native calls through a table of seven actions, then writes two own words (CanNat) *)
Definition can (S0 : ident) : bool := Pos.eqb S0 ObjWorld.CANS.
Lemma can_eq : forall S0, can S0 = true -> stb S0 = false /\ spk S0 = false /\ pol S0 = false /\ pbs S0 = false.
Proof. intros S0 E. apply Pos.eqb_eq in E. subst S0. vm_compute. repeat split; reflexivity. Qed.
Definition nat_ok (S0 : ident) (i : nat) : bool := match nth_error (words S0) (i + 1) with
  | Some (Init_addrof f _) => if stb S0 then Pos.eqb f ST.INI || Pos.eqb f ST.LOP
      else if spk S0 then ObjSelf.mem_i f SparkNat.SNATS
      else if pol S0 then Pos.eqb f PINI || (Pos.eqb f PLOP && Nat.eqb i 9)
      else if can S0 then Pos.eqb f CanNat.CLOOP
      else match LinkWalk.a_find f (SH.tof OtherTab.otab) with Some [] => true | _ => false end || (OtherTab.x_in f && negb (pbs S0)) || Pos.eqb f SplashNat.SDROP | _ => false end.
(* a native of the first layer (otab) or of the second (xtab: it clears raw word 22 of his parent or of Mario) *)
Definition natp (S0 f : ident) : Prop := (stb S0 = true /\ (f = ST.INI \/ f = ST.LOP)) \/ (spk S0 = true /\ In f SparkNat.SNATS) \/ (stb S0 = false /\ spk S0 = false /\ pol S0 = false /\ ((can S0 = true /\ f = CanNat.CLOOP) \/ LinkWalk.a_find f (SH.tof OtherTab.otab) = Some [] \/ (pbs S0 = false /\ exists i, In (f, i, []) OtherTab.xtab) \/ f = SplashNat.SDROP)).
Lemma star_nst : OtherTab.nst_in ST.INI = false /\ OtherTab.nst_in ST.LOP = false.
Proof. vm_compute. split; reflexivity. Qed.
Lemma nst_st : forall S0 f, natp S0 f -> OtherTab.nst_in f = true -> stb S0 = false.
Proof. intros S0 f [(_ & [-> | ->]) | [(X & _) | (X & _)]] Q; [ rewrite (proj1 star_nst) in Q; discriminate Q | rewrite (proj2 star_nst) in Q; discriminate Q | exact (proj1 (spk_eq S0 X)) | exact X ]. Qed.
Lemma star_pbs : forall S0, stb S0 = true -> pbs S0 = false.
Proof. intros S0 E. apply Pos.eqb_eq in E. subst S0. vm_compute. reflexivity. Qed.
(* the command 28's child is one of the scripts the spawn walk knows *)
Definition ch_ok (S0 : ident) (i : nat) : bool := match nth_error (words S0) (i + 2) with
  | Some (Init_addrof c _) => ObjSelf.mem_i c LinkWalk.bset && negb (stb S0 || spk S0) | _ => false end.
Definition op_b3 (S0 : ident) (st : BhvVM.vst) : bool :=
  match word_at S0 (v_i st) with
  | Some w => let op := Z.shiftr w 24 in existsb (Z.eqb op) ops3
      && (negb (existsb (Z.eqb op) raw_ops) || ((0 <=? byte2 w) && (byte2 w <? 80) && (negb (stb S0) || negb ((byte2 w =? 27) || (byte2 w =? 49))) && (negb (pol S0) || negb ((byte2 w =? 6) || (byte2 w =? 8))))) && (negb (op =? 12) || nat_ok S0 (v_i st))
      && (negb (op =? 51) || ((byte2 w =? 22) && existsb (Pos.eqb S0) ObjWorld.pbc_ids))
      && (negb (op =? 28) || ch_ok S0 (v_i st))
      && (negb (pol S0 && Nat.eqb (v_i st) 11) || (op =? 9))
  | None => true end
  && match succs st with Some l => forallb (fun x => Pos.eqb (v_s x) S0) l | None => true end
  && (negb (pol S0 && Nat.eqb (v_i st) 9) || match succs st with Some l => forallb (fun x => Nat.eqb (v_i x) 11) l | None => true end).
(* a native that spawns: the own-slot walk (OtherTab.nstab) does not take it *)
Definition nst_op (S0 : ident) (i : nat) : bool := pol S0 || match nth_error (words S0) (i + 1) with Some (Init_addrof f _) => OtherTab.nst_in f | _ => false end.
Definition sp_op (S0 : ident) (st : BhvVM.vst) : bool :=
  match word_at S0 (v_i st) with Some w => ((Z.shiftr w 24 =? 12) && negb (nst_op S0 (v_i st))) || (Z.shiftr w 24 =? 28) | None => false end.
Lemma tf : forall b : bool, b = true \/ b = false.
Proof. intros []; auto. Qed.
Definition need_t (tab : list BhvVM.vst) (S0 : ident) : bool := existsb (fun st => Pos.eqb (v_s st) S0 && sp_op S0 st) tab.
Definition need_sp (S0 : ident) : bool := need_t vm_tab S0.
Lemma need_at : forall tab S0 st, In st tab -> v_s st = S0 -> sp_op S0 st = true -> need_t tab S0 = true.
Proof. intros tab S0 st I E O. unfold need_t. apply existsb_exists. exists st. split; [ exact I | ]. rewrite E, Pos.eqb_refl, O. reflexivity. Qed.
Lemma pol_ns : forall S0, pol S0 = true -> need_sp S0 = false.
Proof. intros S0 E. apply Pos.eqb_eq in E. subst S0. vm_compute. reflexivity. Qed.
(* over a table variable: with vm_tab in the term a Qed can unfold it *)
Definition scr_tab (tab : list BhvVM.vst) (S0 : ident) : bool := forallb (fun st => negb (Pos.eqb (v_s st) S0) || op_b3 S0 st) tab.
Definition scr_oth (S0 : ident) : bool := forallb (fun x => negb (Pos.eqb S0 x)) [LIDS; BUDS; BOXS].
Definition scr_chk (S0 : ident) : bool := scr_tab vm_tab S0 && scr_oth S0.
Lemma scr_tab_at : forall tab S0, scr_tab tab S0 = true -> forall st, In st tab -> v_s st = S0 -> op_b3 S0 st = true.
Proof.
  intros tab S0 C st I E. pose proof (proj1 (forallb_forall _ _) C st I) as Q. cbv beta in Q. rewrite E, Pos.eqb_refl in Q. exact Q.
Qed.

Lemma inz : forall x l, existsb (Z.eqb x) l = true -> In x l.
Proof. intros x l H. apply existsb_exists in H as (y & I & E). apply Z.eqb_eq in E. subst y. exact I. Qed.

Lemma t_sp : LinkWalk.a_find ObjSpawn.SPAWN (SH.tof OtherTab.otab) = Some [LinkWalk.any; LinkWalk.any; LinkWalk.any; LinkWalk.AB].
Proof. vm_compute. reflexivity. Qed.
Lemma t_cp : LinkWalk.a_find object_helpers._obj_copy_pos_and_angle (SH.tof OtherTab.otab) = Some [LinkWalk.fr1; LinkWalk.any].
Proof. vm_compute. reflexivity. Qed.
Lemma t_rf : ObjSelf.mem_i ObjSpawn.SPAWN LinkWalk.lrft = true.
Proof. vm_compute. reflexivity. Qed.

(* a list of the node pool, read in a memory that keeps the pool: find_floor's entry fact *)
Lemma swalk_wf2 : forall (g m : mem) (A : block -> Prop) P no, ~ A P ->
  (forall ch z v, Ptrofs.unsigned no <= z -> Mem.load ch g P z = Some v -> Mem.load ch m P z = Some v) ->
  forall f v l, ObjWorld.swalk P no g f v = Some l -> FloorList.wf_list m A v.
Proof.
  intros g m A P no Na K f. induction f as [| f IH]; intros v l H; [ discriminate H | ].
  cbn [ObjWorld.swalk] in H. destruct v as [ | i | | | | b o ]; try discriminate H.
  - destruct (Int.eq i Int.zero) eqn:E; [ | discriminate H ]. apply Int.same_if_eq in E. subst i. constructor.
  - destruct (Pos.eqb b P) eqn:Eb; [ | discriminate H ]. apply Pos.eqb_eq in Eb. subst b.
    destruct (ObjWorld.in_np no (Ptrofs.unsigned o)) eqn:Np; [ cbn [andb] in H | discriminate H ].
    apply ObjWorld.in_slot_spec in Np as (Np & _); [ | reflexivity ].
    rewrite !CM.load_eq in H.
    destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))); [ | discriminate H ].
    destruct (Mem.load Mint32 g P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)))) as [nx |] eqn:L2; [ | discriminate H ].
    destruct (ObjWorld.swalk P no g f nx) as [l' |] eqn:Hw; [ | discriminate H ].
    apply K in L2; [ | change (Ptrofs.repr FloorList.SN_NEXT) with Ptrofs.zero; rewrite Ptrofs.add_zero; exact Np ].
    apply FloorList.wf_cons with nx; [ | exact Na | exact L2 | exact (IH nx l' Hw) ].
    destruct (Mem.load_valid_access _ _ _ _ _ L2) as (Rp & _).
    apply (Mem.perm_valid_block _ _ _ _ _ (Rp _ ltac:(cbn [size_chunk]; split; [ apply Z.le_refl | lia ]))).
Qed.
Lemma ffs_al4 : forallb (fun g => existsb (Pos.eqb g) LinkWalk.al4s) FloorList.ff_statics = true.
Proof. vm_compute. reflexivity. Qed.

Section SCR.
Context {LM : LinkWalk.RLim}.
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
Variable S0 : ident.
Hypothesis Chk : scr_tab vm_tab S0 = true.
Hypothesis Oth : scr_oth S0 = true.
Hypothesis HLM : spk S0 = false -> LM = 12%nat.
Variables (k0 : Z) (rs : list (list Z)) (m0 : mem).
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Notation HK := (Hk lp pool la PB no so rs k0).
Notation LK := (SurfSame.LK lp PB no).
Notation SpW := (SH.SpW lp pool bco la fl gol k0 rs).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Notation VM := (BX.vmc G bcc pool oo).
Notation PF := (BX.PfrN lp pool oo bcc).
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Local Notation Hoc := (sHoc k0 Hk0).
Local Notation Nbp := (sNbp lp pool bcc Hp Hcc).
Local Notation Nbg := (sNbg lp bco bcc Hco Hcc).
Local Notation Npg := (sNpg lp pool bco Hp Hco).
Notation CU := (CU pool bcc k0).
Hypothesis Vr : rings m0 pool la = Some rs.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Hypothesis PBv : Mem.valid_block m0 PB.
Lemma gv0 : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0). Qed.

(* ---- 2. what every word keeps ---- *)
Notation CO := (CH.CO lp pool la bco PB no so k0 rs m0).
Notation LSR := (ListRel.LSR G k0).
(* his parentObj, for the command 51; and what the star's natives need, k2 being coin #2's slot *)
Variable k2 : Z.
Definition STM (m : mem) : Prop := Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr 0))
  /\ (exists c, Mem.load Mint32 m pool (oo + 244) = Some (Vint c) /\ Int.signed c < 8)
  /\ exists bl, Genv.find_symbol G ObjWorld.REDS = Some bl /\ Mem.load Mint32 m pool (k2 * OSZ + 524) = Some (Vptr bl Ptrofs.zero).
Hypothesis Star0 : stb S0 = true -> STM m0 /\ k2 <> k0 /\ 0 <= k2 < NSLOT /\ In k2 (nth 6 rs []).
(* and the display-list pool's end (SpawnWalk.GFP), which HK leaves out *)
Notation GX := (SW.GFP lp).
(* the pole's own x and z *)
Definition PXd (d : Z) : Prop := 160 <= d < 164 \/ 168 <= d < 172.
(* and Mario's state is no more writable than before: the push can be replayed on m0 (PoleHold) *)
Definition PBK (m m' : mem) : Prop := forall b, Genv.find_symbol G SM64.Generated.level_update._gMarioStates = Some b -> Mem.valid_block m b ->
  Mem.valid_block m' b /\ forall o, Mem.perm m' b o Cur Writable -> Mem.perm m b o Cur Writable.
Lemma pbk_t : forall a b c, PBK a b -> PBK b c -> PBK a c.
Proof. intros a b c A B x S V. destruct (A x S V) as (V1 & P1). destruct (B x S V1) as (V2 & P2). split; [ exact V2 | intros o H; exact (P1 o (P2 o H)) ]. Qed.
Lemma pbk_fr : forall F m m', fr F m m' -> (forall b, Genv.find_symbol G SM64.Generated.level_update._gMarioStates = Some b -> forall q, ~ F b q) -> PBK m m'.
Proof.
  intros F m m' (N & U) Nf b S V. split; [ exact (Plt_Ple_trans _ _ _ V N) | ]. intros o H. exact (proj2 (Mem.unchanged_on_perm _ _ _ U b o Cur Writable (conj V (Nf b S o)) V) H).
Qed.
Definition STP (m : mem) : Prop := (stb S0 = true -> STM m) /\ (pol S0 = true -> KD PXd m0 m /\ PBK m0 m).
Definition PK (m : mem) : Prop := (pbs S0 = true -> forall v, Mem.load Mint32 m0 pool (oo + 104) = Some v -> Mem.load Mint32 m pool (oo + 104) = Some v)
  /\ STP m /\ GX m.
Lemma gx_fr : forall F m m', fr F m m' -> (forall b, Genv.find_symbol G SM64.Generated.memory._gGfxPoolEnd = Some b -> forall z, ~ F b z) -> GX m -> GX m'.
Proof. intros F m m' R N H bpe bg S1 S2. destruct (H bpe bg S1 S2) as (o & L). exists o. exact (fr_keep _ _ _ _ _ _ _ R L (fun i _ => N bpe S1 i)). Qed.
Definition STK (m m' : mem) : Prop := (stb S0 = true -> KD (fun d => 332 <= d < 336 \/ 244 <= d < 248) m m' /\ LU.KDg pool k2 (fun d => 524 <= d < 528) m m')
  /\ (pol S0 = true -> KD PXd m m' /\ PBK m m').
Lemma stm_k : forall m m', STK m m' -> stb S0 = true -> STM m -> STM m'.
Proof.
  intros m m' K E (A & (c & B & C) & bl & Sb & D). destruct (proj1 K E) as (K1 & K2). split; [ | split ].
  - apply (K1 Mint32 332 _); [ cbn [size_chunk]; intros; lia | exact A ].
  - exists c. split; [ apply (K1 Mint32 244 _); [ cbn [size_chunk]; intros; lia | exact B ] | exact C ].
  - exists bl. split; [ exact Sb | apply (K2 Mint32 524 _); [ cbn [size_chunk]; intros; lia | exact D ] ].
Qed.
Lemma pk_t : forall m m', PK m -> KD (fun d => 104 <= d < 108) m m' -> STK m m' -> GX m' -> PK m'.
Proof. intros m m' (P & (P' & Px) & _) K Ks Kx. split; [ intros X v L; apply (K Mint32 104 v); [ cbn [size_chunk]; intros; lia | exact (P X v L) ] | split; [ | exact Kx ] ]. split; [ intros X; exact (stm_k m m' Ks X (P' X)) | intros X; exact (conj (LU.kd_t _ m0 m m' (proj1 (Px X)) (proj1 (proj2 Ks X))) (pbk_t m0 m m' (proj2 (Px X)) (proj2 (proj2 Ks X)))) ]. Qed.
(* frames: off his two cells and the coin's *)
Lemma stk_fr : forall F m m', fr F m m' -> (stb S0 = true -> forall q, F pool q -> ~ (332 <= q - oo < 336 \/ 244 <= q - oo < 248) /\ ~ 524 <= q - k2 * OSZ < 528) ->
  (pol S0 = true -> forall q, F pool q -> ~ PXd (q - oo)) -> (forall b, Genv.find_symbol G SM64.Generated.level_update._gMarioStates = Some b -> forall q, ~ F b q) -> STK m m'.
Proof.
  intros F m m' R N Np Nb. split; intros X; [ | split; [ | exact (pbk_fr F m m' R Nb) ]; apply (kd_ow pool k0 _ _ m m' R); intros b q Fq -> D; exact (Np X q Fq D) ]. split; [ apply (kd_ow pool k0 _ _ m m' R) | apply (kd_ow pool k2 _ _ m m' R) ]; intros b q Fq -> D; destruct (N X q Fq) as (A & B); [ exact (A D) | exact (B D) ].
Qed.
Lemma oids_ms : existsb (Pos.eqb SM64.Generated.level_update._gMarioStates) CH.oids = false.
Proof. vm_compute. reflexivity. Qed.
Lemma ownr_ms : forall F, CH.ownr lp pool k0 F -> forall b, Genv.find_symbol G SM64.Generated.level_update._gMarioStates = Some b -> forall q, ~ F b q.
Proof.
  intros F O b Sb q Fq. destruct (O _ _ Fq) as [(E & _) | (id & I & S)]; [ revert E; ne Sb Hp | ]. pose proof (Genv.genv_vars_inj G _ _ S Sb) as E. subst id.
  pose proof oids_ms as X. rewrite (proj2 (existsb_exists _ _)) in X; [ discriminate X | ]. eexists. exact (conj I (Pos.eqb_refl _)).
Qed.
Lemma stk_own : forall F m m', fr F m m' -> CH.ownr lp pool k0 F -> (stb S0 = true -> forall q, F pool q -> ~ (332 <= q - oo < 336 \/ 244 <= q - oo < 248)) ->
  (pol S0 = true -> forall q, F pool q -> ~ PXd (q - oo)) -> STK m m'.
Proof.
  intros F m m' R O N Np. apply (stk_fr F m m' R); [ | exact Np | exact (ownr_ms F O) ]. intros X q Fq. split; [ exact (N X q Fq) | ]. destruct (Star0 X) as (_ & Nk & Rk & _).
  destruct (O _ _ Fq) as [(_ & D & _) | (id & I & S)]; [ unfold OSZ in *; lia | destruct (proj1 (CH.ow_ids id I) (Genv.genv_vars_inj G _ _ S Hp)) ].
Qed.
Lemma stk_np : forall F m m', fr F m m' -> (forall q, ~ F pool q) -> (forall b, Genv.find_symbol G SM64.Generated.level_update._gMarioStates = Some b -> forall q, ~ F b q) -> STK m m'.
Proof. intros F m m' R N Nb. apply (stk_fr F m m' R); [ | | exact Nb ]; intros _ q Fq; destruct (N q Fq). Qed.
Definition CSX (m : mem) : Prop := CO m /\ LSR m0 m /\ PK m.
Definition CST (m : mem) : Prop := CSX m /\ (need_sp S0 = true -> SpW m).
(* the running slot's own cells and the VM's globals: no ring, no other slot's script word *)
Lemma ls_id : forall g x b, g = OLP._gMarioObject \/ In g LinkWalk.bset -> In x (OLP._gObjectPool :: CH.oids) -> Genv.find_symbol G g = Some b -> Genv.find_symbol G x = Some b -> False.
Proof. intros g x b I [Ix | Ix]; [ exact (CH.ls_id lp g x b I (or_introl Ix)) | exact (CH.ls_id lp g x b I (in_cons _ _ _ (in_or_app _ _ _ (or_introl Ix)))) ]. Qed.
Lemma own_lsr : forall F m m', CH.ownr lp pool k0 F -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> fr F m m' -> LSR m m'.
Proof. intros F m m' O N R. eapply CH.own_lsr; eassumption. Qed.
Lemma free_lsr : forall bF m m', ~ Mem.valid_block m0 bF -> fr (fun b _ => b = bF) m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> LSR m m'.
Proof. intros bF m m' N R P. eapply CH.free_lsr; eassumption. Qed.
Definition OPd0 (d : Z) : Prop := 2 <= d < 4 \/ 44 <= d < 96 \/ 116 <= d < 118 \/ 136 <= d < 456 \/ 504 <= d < 524 \/ 536 <= d < 540.
Definition OPd (d : Z) : Prop := OPd0 d /\ (stb S0 = true -> ~ (332 <= d < 336 \/ 244 <= d < 248)) /\ (pol S0 = true -> ~ PXd d).
Definition OPc0 : reg := Rgs pool k0 OPd0.
Definition OPc : reg := Rgs pool k0 OPd.
Lemma co_cu : forall m m', fr CU m m' -> CSX m -> CSX m'.
Proof.
  intros m m' R (A & X & Pk). pose proof (fr_impl _ _ _ _ (fun b z _ => cu_ow pool bcc k0 b z) R) as R'. split; [ | split ].
  - exact (CH.co_ow lp pool la bco bcc PB no so Hp Hl Hco Hcc Gl k0 rs m0 Vr N0 PBv m m' R' A).
  - exact (ListRel.lsr_trans _ _ _ _ _ X (own_lsr _ m m' (CH.ow_ownr lp pool bcc Hcc k0) (CH.co_n _ _ _ _ _ _ _ _ _ _ _ A) R')).
  - apply (pk_t m m' Pk); [ apply (kd_ow pool k0 _ _ m m' R); intros b q [-> | (_ & Q)] E; [ exfalso; revert E; ne Hcc Hp | lia ] | | ].
    2:{ apply (gx_fr _ m m' R); [ | exact (proj2 (proj2 Pk)) ]. intros b Sb z [E | (E & _)]; revert E; [ ne Sb Hcc | ne Sb Hp ]. }
    apply (stk_own _ m m' R); [ intros b q Fq; exact (CH.ow_ownr lp pool bcc Hcc k0 b q (cu_ow pool bcc k0 b q Fq)) | | ].
    all: intros _ q [E | (_ & Q)]; [ exfalso; revert E; ne Hp Hcc | unfold PXd; lia ].
Qed.
Lemma cst_cu : forall m m', fr CU m m' -> CST m -> CST m'.
Proof.
  intros m m' R (A & B). pose proof (fr_impl _ _ _ _ (fun b z _ => cu_ow pool bcc k0 b z) R) as R'. split; [ exact (co_cu m m' R A) | ].
  intros Q. exact (CH.sp_ow lp pool la fl bpg gol bco bcc Hp Hl Hf Hb Hgl Hco Hcc k0 rs Hk0 m m' R' (B Q)).
Qed.
Lemma op_ownr : CH.ownr lp pool k0 OPc0.
Proof. intros b q (-> & D). left. unfold OPd0 in D. split; [ reflexivity | lia ]. Qed.
(* his other cells; the third clause of the state is asked *)
Lemma cst_op0 : forall m m', fr OPc0 m m' -> PK m' -> CST m -> CST m'.
Proof.
  intros m m' R Pk' (([A B C D Gc] & Xl & Pk) & Sp). pose proof (CH.own_hk lp pool la PB no so Hp Hl k0 rs m0 Vr N0 OPc0 m m' op_ownr A R B) as K.
  split; [ split; [ constructor; [ | | | | intros _; exact (proj2 (proj2 Pk')) ] | split; [ exact (ListRel.lsr_trans _ _ _ _ _ Xl (own_lsr OPc0 m m' op_ownr A R)) | exact Pk' ] ] | ].
  - exact (Ple_trans _ _ _ A (proj1 R)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - exact (SurfSame.lk_t _ _ _ _ _ _ C (CH.own_lk lp pool PB no Hp Gl k0 m0 N0 PBv OPc0 m m' op_ownr A R)).
  - apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
    + apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ D)). intros i _ (E & _). revert E. ne Hco Hp.
    + apply (kd_ow pool k0 _ _ m m' R). intros b q (_ & Q) _. unfold OPd0 in Q. lia.
  - intros Q. apply (SH.spw_own lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc m m' Hcc); [ | exact (Sp Q) ]. refine (fr_impl _ _ _ _ _ R).
    intros b z _ (-> & X). right. split; [ reflexivity | exists (z - oo); unfold OPd0 in X; lia ].
Qed.
Lemma cst_op : forall m m', fr OPc m m' -> CST m -> CST m'.
Proof.
  intros m m' R C. pose proof (proj2 (proj2 (proj1 C))) as Pk. apply (cst_op0 m m'); [ exact (fr_impl _ _ _ _ (fun b z _ X => conj (proj1 X) (proj1 (proj2 X))) R) | | exact C ].
  apply (pk_t m m' Pk); [ apply (kd_ow pool k0 _ _ m m' R); intros b q (_ & Q & _) _; unfold OPd0 in Q; lia | | apply (gx_fr _ m m' R); [ intros b Sb z (E & _); revert E; ne Sb Hp | exact (proj2 (proj2 Pk)) ] ].
  apply (stk_own OPc m m' R); [ intros b q (E & Q & _); exact (op_ownr b q (conj E Q)) | intros X q (_ & _ & N & _); exact (N X) | intros X q (_ & _ & _ & N); exact (N X) ].
Qed.
Lemma cst_bw : forall m, CST m -> BW lp pool bco k0 m.
Proof. intros m H. exact (CH.co_b _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 H))). Qed.

(* a native, or the random stream: a walk of a table *)
Notation WI nb := (SW.WInv lp pool bco la fl gol k0 nb (SH.trk k0 rs) (nth 9 rs []) (nth 4 rs [])).
Notation WR nb := (SW.WRel lp pool k0 nb (SH.trk k0 rs) []).
Notation KS := (KD (fun d => 460 <= d < 500)).
Definition KP0 (m m' : mem) : Prop := (pbs S0 = true -> forall v, Mem.load Mint32 m pool (oo + 104) = Some v -> Mem.load Mint32 m' pool (oo + 104) = Some v)
  /\ (stb S0 = true -> STM m -> STM m') /\ (pol S0 = true -> KD PXd m m' /\ PBK m m').
Lemma walk_cst : forall {pk : SW.PKeep} m m', CST m -> SpW m -> WI (Mem.nextblock m) m' -> WR (Mem.nextblock m) m m' -> KP0 m m' -> CST m' /\ KS m m' /\ CH.Bc bcc m m'.
Proof.
  intros pk m m' (([A B C D Gc] & Xl & Pk) & _) P I R Kp. pose proof (SH.keep_hk lp pool bco la fl gol PB no so Hp k0 rs m0 Vr [] m m' P I R) as K.
  pose proof (SH.wrel_fr lp pool Hp k0 rs [] m m' R) as F.
  assert (KR : forall r ch d v, In r LinkWalk.RSL -> 108 <= d -> fst r <= d -> d + size_chunk ch <= snd r -> Mem.load ch m pool (oo + d) = Some v -> Mem.load ch m' pool (oo + d) = Some v).
  { intros r ch d v Ir D0 D1 D2 L. refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 R) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (proj1 P)) _) L).
    intros z Hz. split; [ right | split; [ exact (SW.x_pool lp pool Hp z) | intros (_ & X); unfold SW.OW.OSZ, OSZ in *; lia ] ]. split; [ reflexivity | ]. exists r. split; [ exact Ir | unfold SW.OW.OSZ, OSZ in *; lia ]. }
  assert (KW : KS m m').
  { intros ch d v W L. pose proof (size_chunk_pos ch) as Sz. pose proof (W d ltac:(lia)) as W1. pose proof (W (d + size_chunk ch - 1) ltac:(lia)) as W2.
    refine (KR (460, 500) ch d v _ _ _ _ L); [ unfold LinkWalk.RSL; cbn [In]; inl_ | lia | cbn [fst]; lia | cbn [snd]; lia ]. }
  assert (KP : PK m').
  { split; [ intros X v L; exact (proj1 Kp X v (proj1 Pk X v L)) | split; [ split; [ intros X; exact (proj1 (proj2 Kp) X (proj1 (proj1 (proj2 Pk)) X)) | intros X; exact (conj (LU.kd_t _ m0 m m' (proj1 (proj2 (proj1 (proj2 Pk)) X)) (proj1 (proj2 (proj2 Kp) X))) (pbk_t m0 m m' (proj2 (proj2 (proj1 (proj2 Pk)) X)) (proj2 (proj2 (proj2 Kp) X)))) ] | exact (proj2 (proj2 (SW.j_m _ _ _ _ _ _ _ _ _ _ _ _ I))) ] ]. }
  split; [ split; [ split; [ constructor; [ | | | | intros _; exact (proj2 (proj2 KP)) ] | exact (conj (ListRel.lsr_trans _ _ _ _ _ Xl (proj2 (proj2 R))) KP) ] | ] | split; [ exact KW | ] ].
  - exact (Ple_trans _ _ _ A (proj1 F)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - exact (SurfSame.lk_t _ _ _ _ _ _ C (CH.ap_lk lp PB no m0 N0 PBv _ m m' (SH.fsk_apart lp PB Gl) A F)).
  - apply (bw_ow2 lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
    + exact (LinkWalk.i_co _ _ _ _ _ _ _ _ _ (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ I)).
    + exact (proj2 (proj2 (SW.j_o _ _ _ _ _ _ _ _ _ _ _ _ I))).
  - intros _. exact (SH.spw_back lp pool bco la fl gol k0 rs m' _ I (proj1 P)).
  - intros ch q v L. exact (SH.keep_gl lp pool Hp k0 rs [] m m' ch _ bcc q v R Hcc eq_refl L).
Qed.
(* a native that does not spawn: the own-slot walk; it needs no list fact *)
Definition OwF : reg := fun b z => (b = pool /\ 0 <= z - oo < 608 /\ forall r, In r LinkWalk.XL -> ~ fst r <= z - oo < snd r) \/ exists g, In g LinkWalk.al4s /\ Genv.find_symbol G g = Some b.
Lemma oids_gx : existsb (Pos.eqb SM64.Generated.memory._gGfxPoolEnd) CH.oids = false.
Proof. vm_compute. reflexivity. Qed.
Lemma al4_gx : existsb (Pos.eqb SM64.Generated.memory._gGfxPoolEnd) LinkWalk.al4s = false.
Proof. vm_compute. reflexivity. Qed.
Lemma al4_ms : existsb (Pos.eqb SM64.Generated.level_update._gMarioStates) LinkWalk.al4s = false.
Proof. vm_compute. reflexivity. Qed.
Lemma owf_ownr : CH.ownr lp pool k0 OwF.
Proof.
  intros b q [(-> & D & N) | (g & I & S)]; [ left; split; [ reflexivity | split; [ exact D | ] ] | right; exists g; split; [ right; apply in_or_app; right; exact (ObjSelf.mem_i_true _ _ (proj1 (LinkWalk.al4s_in g I))) | exact S ] ].
  intros X. apply (N (96, 104)); [ unfold LinkWalk.XL; cbn [In]; inl_ | exact X ].
Qed.
Lemma al4_cc : existsb (Pos.eqb BS._gCurBhvCommand) LinkWalk.al4s = false /\ existsb (Pos.eqb OB._gCurrentObject) LinkWalk.al4s = false /\ existsb (Pos.eqb OLP._gObjectPool) LinkWalk.al4s = false.
Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma al4_ne : forall g x b, existsb (Pos.eqb x) LinkWalk.al4s = false -> In g LinkWalk.al4s -> Genv.find_symbol G g = Some b -> Genv.find_symbol G x = Some b -> False.
Proof.
  intros g x b E I S S'. pose proof (Genv.genv_vars_inj G _ _ S S') as Q. subst x.
  assert (Y : existsb (Pos.eqb g) LinkWalk.al4s = true) by (apply existsb_exists; exists g; split; [ exact I | apply Pos.eqb_refl ]). congruence.
Qed.
Lemma owf_csx : forall m m', fr OwF m m' -> STK m m' -> CSX m -> CSX m' /\ KS m m' /\ CH.Bc bcc m m'.
Proof.
  intros m m' R Ks ([A B C D Gc] & Xl & Pk). destruct al4_cc as (Ec & Eo & Ep). pose proof (CH.own_hk lp pool la PB no so Hp Hl k0 rs m0 Vr N0 OwF m m' owf_ownr A R B) as K.
  assert (KX : forall r D0, In r LinkWalk.XL -> (forall d, D0 d -> fst r <= d < snd r) -> LU.KDg pool k0 D0 m m').
  { intros r D0 Ir W. apply (kd_ow pool k0 _ _ m m' R). intros b q [(_ & _ & N) | (g & I & S)] E Q; [ exact (N r Ir (W _ Q)) | subst b; exact (al4_ne g _ _ Ep I S Hp) ]. }
  assert (KW : KS m m').
  { intros ch d v W L. pose proof (size_chunk_pos ch) as Sz. pose proof (W d ltac:(lia)) as W1.
    refine (KX (460, 500) (fun i => 460 <= i < 500) _ (fun i Hi => Hi) ch d v _ L); [ unfold LinkWalk.XL; cbn [In]; inl_ | intros i Hi; exact (W i Hi) ]. }
  split; [ split; [ constructor; [ | | | | intros _; apply (gx_fr OwF m m' R); [ intros b Sb z [(E & _) | (g & I & S)]; [ revert E; ne Sb Hp | exact (al4_ne g _ _ al4_gx I S Sb) ] | exact (proj2 (proj2 Pk)) ] ] | split; [ exact (ListRel.lsr_trans _ _ _ _ _ Xl (own_lsr OwF m m' owf_ownr A R)) | apply (pk_t m m' Pk); [ apply (KX (104, 108)); [ unfold LinkWalk.XL; cbn [In]; inl_ | intros d Hd; exact Hd ] | exact Ks | apply (gx_fr OwF m m' R); [ | exact (proj2 (proj2 Pk)) ]; intros b Sb z [(E & _) | (g & I & S)]; [ revert E; ne Sb Hp | exact (al4_ne g _ _ al4_gx I S Sb) ] ] ] ] | split; [ exact KW | ] ].
  - exact (Ple_trans _ _ _ A (proj1 R)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - exact (SurfSame.lk_t _ _ _ _ _ _ C (CH.own_lk lp pool PB no Hp Gl k0 m0 N0 PBv OwF m m' owf_ownr A R)).
  - apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
    + apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ D)). intros i _ [(E & _) | (g & I & S)]; [ revert E; ne Hco Hp | exact (al4_ne g _ _ Eo I S Hco) ].
    + apply (KX (524, 528)); [ unfold LinkWalk.XL; cbn [In]; inl_ | intros d Hd; exact Hd ].
  - intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ [(E & _) | (g & I & S)]; [ revert E; ne Hcc Hp | exact (al4_ne g _ _ Ec I S Hcc) ].
Qed.
Lemma own_nat : forall fid i bfn fd m t m1 vr, In (fid, i, []) OtherTab.nstab -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m1 vr -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> cur m -> fr OwF m m1.
Proof.
  intros fid i bfn fd m t m1 vr I S Ff Ev N Cu. assert (Uo : Ptrofs.unsigned (Ptrofs.repr oo) = oo) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; unfold OSZ, NSLOT in *; lia).
  assert (Vg : forall id b, Genv.find_symbol G id = Some b -> Plt b (Mem.nextblock m)) by (intros id b Sb; exact (Plt_Ple_trans _ _ _ (gv0 id b Sb) N)).
  assert (U : ObjSelf.SFR LinkWalk.XA4 LinkWalk.XL G (Mem.nextblock m) pool bco (Ptrofs.repr oo) ObjFrame.OSZ m m1).
  { refine (ObjFrame.obj_body_frame_x lp H12 Hsq pool bco (Ptrofs.repr oo) Hp Hco _ LinkWalk.XA4 LinkWalk.XL (Mem.nextblock m) OtherTab.nstab OtherTab.nstab_ok fid i [] bfn fd m [] t m1 vr I S Ff Ev (Forall2_nil _) Cu _).
    - rewrite Uo. change Ptrofs.max_unsigned with 4294967295. unfold ObjFrame.OSZ, OSZ, NSLOT in *. lia.
    - split; [ exact (Vg _ _ Hp) | ]. intros b [-> | (_ & V & _)]; [ exact (Vg _ _ Hco) | exact V ]. }
  split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (Vb & Nf) _.
  unfold ObjSelf.SFP. destruct (peq b pool) as [-> | Np].
  - left. split; [ reflexivity | ]. unfold ObjSelf.own, ObjSelf.obad. rewrite Uo. change ObjFrame.OSZ with 608. destruct (zle oo z) as [Q | Q]; [ | left; lia ]. destruct (zlt z (oo + 608)) as [Q1 | Q1]; [ right | left; lia ].
    destruct (existsb (fun r => (fst r <=? z - oo) && (z - oo <? snd r)) LinkWalk.XL) eqn:Ex.
    + apply existsb_exists in Ex as (r & Ir & Er). apply andb_prop in Er as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. exists r. split; [ exact Ir | lia ].
    + exfalso. apply Nf. left. split; [ reflexivity | split; [ lia | ] ]. intros r Ir X.
      assert (Y : existsb (fun r => (fst r <=? z - oo) && (z - oo <? snd r)) LinkWalk.XL = true) by (apply existsb_exists; exists r; split; [ exact Ir | apply andb_true_iff; split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia ]). congruence.
  - right. right. split; [ exact Np | split; [ exact Vb | ] ]. intros (g & Ig & Sg). apply Nf. right. exists g. exact (conj Ig Sg).
Qed.
Lemma cst_ns : forall m, need_sp S0 = false -> CSX m -> CST m.
Proof. intros m N C. split; [ exact C | ]. intros Q. rewrite N in Q. discriminate Q. Qed.
Lemma seed_fr : forall sb m m1, BX.seed_ch sb m m1 -> fr (fun b _ => b = sb) m m1.
Proof.
  intros sb m m1 H. induction H as [ | m1 i m2 _ IH S ]; [ apply fr_refl | ].
  apply (fr_trans _ _ _ _ IH). apply (fr_store _ _ _ _ _ _ _ S). reflexivity.
Qed.
Lemma seed_stk : forall sb m m1, Genv.find_symbol G BS._gRandomSeed16 = Some sb -> BX.seed_ch sb m m1 -> STK m m1.
Proof. intros sb m m1 Ssb H. apply (stk_np _ m m1 (seed_fr sb m m1 H)); [ intros _ E; revert E; ne Hp Ssb | intros b Sb _ E; revert E; ne Sb Ssb ]. Qed.
Lemma seed_cst : forall sb m m1, Genv.find_symbol G BS._gRandomSeed16 = Some sb -> BX.seed_ch sb m m1 -> CST m -> CST m1.
Proof.
  intros sb m m1 Ssb H C. destruct (tf (need_sp S0)) as [Ns | Ns].
  2:{ apply (cst_ns m1 Ns). refine (proj1 (owf_csx m m1 (fr_impl _ _ _ _ _ (seed_fr sb m m1 H)) (seed_stk sb m m1 Ssb H) (proj1 C))). intros b z _ ->. right. exists BS._gRandomSeed16. split; [ vm_compute; inl_ | exact Ssb ]. }
  pose proof (proj2 C Ns) as P. pose proof (seed_fr sb m m1 H) as (_ & U).
  assert (Np : sb <> pool) by (ne Ssb Hp). assert (Nc : sb <> bco) by (ne Ssb Hco).
  destruct (SW.w_inv lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) [] _ _ m m1 (proj2 P)) as (I' & R).
  { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z X V. split; [ exact V | ]. intros ->.
    destruct X as [[([E | (_ & _ & E)] & _) | (E & _)] | [(E & _) | (_ & E & _)]]; [ exact (Nc E) | | exact (Np E) | exact (Np E) | exact (Np E) ].
    apply E. exists BS._gRandomSeed16. split; [ vm_compute; inl_ | exact Ssb ]. }
  refine (proj1 (walk_cst m m1 C P I' R _)). split; [ | split; [ intros X; exact (stm_k m m1 (seed_stk sb m m1 Ssb H) X) | exact (proj2 (seed_stk sb m m1 Ssb H)) ] ]. intros _ v L. apply (fr_keep _ _ _ _ _ _ _ (seed_fr sb m m1 H) L). intros i _ E. exact (Np (eq_sym E)).
Qed.

(* a write to the globals every walk may write *)
Definition Al4 : reg := fun b _ => exists g, In g LinkWalk.al4s /\ Genv.find_symbol G g = Some b.
Lemma al4_cst : forall m m1, fr Al4 m m1 -> CST m -> CST m1.
Proof.
  intros m m1 R C. assert (Ks : STK m m1) by (apply (stk_np Al4 m m1 R); [ intros q (g & Ig & Sg); exact (al4_ne g _ _ (proj2 (proj2 al4_cc)) Ig Sg Hp) | intros b Sb q (g & Ig & Sg); exact (al4_ne g _ _ al4_ms Ig Sg Sb) ]). destruct (tf (need_sp S0)) as [Ns | Ns].
  2:{ apply (cst_ns m1 Ns). exact (proj1 (owf_csx m m1 (fr_impl _ _ _ _ (fun b z _ X => or_intror X) R) Ks (proj1 C))). }
  pose proof (proj2 C Ns) as P. destruct R as (_ & U). destruct al4_cc as (_ & Eo & Ep).
  destruct (SW.w_inv lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) [] _ _ m m1 (proj2 P)) as (I' & R).
  { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z X V. split; [ exact V | ]. intros (g & Ig & Sg).
    destruct X as [[([E | (_ & _ & E)] & _) | (E & _)] | [(E & _) | (_ & E & _)]]; [ subst b; exact (al4_ne g _ _ Eo Ig Sg Hco) | | subst b; exact (al4_ne g _ _ Ep Ig Sg Hp) | subst b; exact (al4_ne g _ _ Ep Ig Sg Hp) | subst b; exact (al4_ne g _ _ Ep Ig Sg Hp) ].
    apply E. exists g. exact (conj Ig Sg). }
  refine (proj1 (walk_cst m m1 C P I' R _)). split; [ | split; [ intros X; exact (stm_k m m1 Ks X) | exact (proj2 Ks) ] ]. intros _ v L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros z _. split; [ exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (proj1 P)) | ].
  intros (g & Ig & Sg). exact (al4_ne g _ _ Ep Ig Sg Hp).
Qed.

(* the memory after the pole's push: Qp, closed under the VM's own writes *)
Variable Qp : mem -> Prop.
Hypothesis Qcu : forall m m', fr CU m m' -> Qp m -> Qp m'.
Hypothesis Qbw : forall m, Qp m -> BW lp pool bco k0 m.
Hypothesis Qpu : pol S0 = true -> forall m t m1 vr, eval_funcall function_entry2 G m (Internal behavior_actions.f_bhv_pole_base_loop) [] t m1 vr -> CST m ->
  m1 = m \/ (Qp m1 /\ KS m m1 /\ CH.Bc bcc m m1).
(* the invariant at a word; and after the last one *)
Definition IT (i : nat) (m : mem) : Prop := CST m \/ (pol S0 = true /\ i = 11%nat /\ Qp m).
Definition ITx (m : mem) : Prop := CSX m \/ (pol S0 = true /\ Qp m).
Lemma it_x : forall i m, IT i m -> ITx m.
Proof. intros i m [C | (E & _ & Q)]; [ left; exact (proj1 C) | right; exact (conj E Q) ]. Qed.
Lemma it_cu : forall i m m', fr CU m m' -> IT i m -> IT i m'.
Proof. intros i m m' R [C | (E & I & Q)]; [ left; exact (cst_cu m m' R C) | right; exact (conj E (conj I (Qcu m m' R Q))) ]. Qed.
Lemma itx_cu : forall m m', fr CU m m' -> ITx m -> ITx m'.
Proof. intros m m' R [C | (E & Q)]; [ left; exact (co_cu m m' R C) | right; exact (conj E (Qcu m m' R Q)) ]. Qed.
Lemma itx_bw : forall m, ITx m -> BW lp pool bco k0 m.
Proof. intros m [C | (_ & Q)]; [ exact (CH.co_b _ _ _ _ _ _ _ _ _ _ _ (proj1 C)) | exact (Qbw m Q) ]. Qed.
Lemma it_bw : forall i m, IT i m -> BW lp pool bco k0 m.
Proof. intros i m H. exact (itx_bw m (it_x i m H)). Qed.

(* ---- 3. the check, read at a state ---- *)
(* the star's two natives (StarNat) *)
Lemma ks_np : forall F m m', fr F m m' -> (forall q, ~ F pool q) -> (forall q, ~ F bcc q) -> KS m m' /\ CH.Bc bcc m m'.
Proof.
  intros F m m' R N N'. split; [ apply (kd_ow pool k0 _ _ m m' R); intros b q Fq -> _; exact (N q Fq) | ].
  intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _. exact (N' i).
Qed.
Lemma star_cst : forall fid bfn fd m t m1 vr, stb S0 = true -> fid = ST.INI \/ fid = ST.LOP -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> SpW m -> CST m1 /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros fid bfn fd m t m1 vr Es F S Ff Ev C P. pose proof C as (([A B Cl D] & Xl & Pk) & _). pose proof (proj1 (proj1 (proj2 Pk)) Es) as (La & (c & Lc & C8) & bl & Sb & B2).
  destruct (Star0 Es) as (_ & Nk & Rk & I6). assert (Z1 : 0 <= oo /\ oo + 608 <= 4294967295) by (unfold OSZ, NSLOT in *; lia).
  destruct F as [-> | ->].
  - rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) ST.dm_ini _ _ S Ff) in Ev.
    destruct (proj1 (proj2 Xl) pool la rs Hp Hl Vr) as (rs1 & R1 & K1). pose proof (K1 6%nat k2 ltac:(lia) I6) as I2.
    destruct (ST.star_init_w lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) k2 Nk Rk
      m t m1 vr bl rs1 (SW.winv_lm (HLM (stb_spk S0 Es)) (proj2 P)) R1 I2 Sb B2 Ev) as (mA & n & IA & RA0 & KA & KB & Bn & St).
    apply (SW.winv_lm (eq_sym (HLM (stb_spk S0 Es)))) in IA. destruct (walk_cst m mA C P IA RA0) as (CA & K & Kb).
    { split; [ intros X; rewrite (star_pbs S0 Es) in X; discriminate X | split; [ intros _ _ | intros X; rewrite (ex_pol S0 (or_introl Es)) in X; discriminate X ] ]. split; [ exact (KA 332 _ (or_introl eq_refl) La) | split; [ exists c; exact (conj (KA 244 _ (or_intror eq_refl) Lc) C8) | exists bl; exact (conj Sb KB) ] ]. }
    assert (R2 : fr (fun b q => b = pool /\ 244 <= q - oo < 248) mA m1) by (apply (fr_store _ _ _ _ _ _ _ St); cbn [size_chunk]; intros q Hq; split; [ reflexivity | lia ]).
    split; [ | split ].
    + apply (cst_op0 mA m1); [ refine (fr_impl _ _ _ _ _ R2); intros b q _ (E & X); split; [ exact E | unfold OPd0; lia ] | | exact CA ].
      split; [ intros X; rewrite (star_pbs S0 Es) in X; discriminate X | split; [ split; [ intros _ | intros X; rewrite (ex_pol S0 (or_introl Es)) in X; discriminate X ] | ] ].
      2:{ apply (gx_fr _ mA m1 R2); [ intros bx Sbx z (E & _); revert E; ne Sbx Hp | exact (proj2 (proj2 (proj2 (proj2 (proj1 CA))))) ]. }
      split; [ | split ].
      * apply (fr_keep _ _ _ _ _ _ _ R2 (KA 332 _ (or_introl eq_refl) La)). cbn [size_chunk]. intros i Hi (_ & X). lia.
      * exists (Int.repr (8 - n)). split; [ exact (Mem.load_store_same _ _ _ _ _ _ St) | rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia ].
      * exists bl. split; [ exact Sb | ]. apply (fr_keep _ _ _ _ _ _ _ R2 KB). cbn [size_chunk]. intros i Hi (_ & X). unfold OSZ, SW.OW.OSZ in *. lia.
    + intros ch d v W L. assert (K2 : KS mA m1) by (apply (kd_ow pool k0 _ _ mA m1 R2); intros b q (_ & X) _ Y; cbv beta in Y; lia). exact (K2 ch d v W (K ch d v W L)).
    + intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R2 (Kb ch q v L)). intros i _ (E & _). revert E. ne Hcc Hp.
  - rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) ST.dm_lop _ _ S Ff) in Ev.
    destruct (SymbolicLinking.linkorder_resolves_symbol lp SM64.Generated.obj_behaviors.prog SM64.Generated.obj_behaviors._gRedCoinsCollected _ (linked12_LO_obj_behaviors lp H12) ltac:(vm_compute; reflexivity)) as (grc & Sr).
    destruct (ST.loop_run lp H12 bco grc pool oo c m t m1 vr Hco Sr ltac:(ne Hco Sr) ltac:(ne Hp Sr) (proj1 Z1) (proj2 Z1) (bw_o _ _ _ _ _ D) La Lc C8 Ev) as (w & St).
    assert (R : fr (fun b _ => b = grc) m m1) by (apply (fr_store _ _ _ _ _ _ _ St); intros q _; reflexivity).
    split; [ | apply (ks_np _ m m1 R); intros q; [ ne Hp Sr | ne Hcc Sr ] ]. apply (al4_cst m m1); [ | exact C ].
    refine (fr_impl _ _ _ _ _ R). intros b z _ ->. exists SM64.Generated.obj_behaviors._gRedCoinsCollected. split; [ vm_compute; inl_ | exact Sr ].
Qed.
(* a body of the first layer *)
Lemma tab_cst : forall fid bfn fd m t m1 vr, stb S0 = false /\ spk S0 = false /\ pol S0 = false -> LinkWalk.a_find fid (SH.tof OtherTab.otab) = Some [] -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> SpW m -> CST m1 /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros fid bfn fd m t m1 vr (Est & Esp & Epo) F S Ff Ev C P. pose proof (HLM Esp) as HL; pose proof (SW.winv_lm HL (proj2 P)) as P12.
  destruct (SH.tof_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) [] eq_refl
      OtherTab.otab OtherTab.otab_ok fid [] F bfn fd S Ff m [] t m1 vr Ev (Forall2_nil _) P12) as (I' & R & _).
    apply (SW.winv_lm (eq_sym HL)) in I'. refine (walk_cst m m1 C P I' R _). split; [ | split; intros X; congruence ]. intros _ v. apply (SH.l_par lp pool Hp k0 Hk0 (Mem.nextblock m) (proj1 P) m m1 v (Ple_refl _)).
    exact (proj1 (proj2 (SH.lof_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) OtherTab.otab OtherTab.otab_lok fid [] F bfn fd S Ff
      m [] t m1 vr Ev (Forall2_nil _) (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ P12)))).
Qed.
(* the cannon base's: an action, then raw words 28 and 43 of his *)
Lemma can_cst : forall bfn fd m t m1 vr, can S0 = true -> Genv.find_symbol G CanNat.CLOOP = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> SpW m -> CST m1 /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros bfn fd m t m1 vr Ecn S Ff Ev C P. destruct (can_eq S0 Ecn) as (Est & Esp & Epo & _).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) CanNat.dm_loop _ _ S Ff) in Ev.
  destruct (CanNat.can_run lp H12 bco pool oo m t m1 vr (fun mA => CST mA /\ KS m mA /\ CH.Bc bcc m mA) Hco ltac:(unfold OSZ, NSLOT in *; lia) ltac:(unfold OSZ, NSLOT in *; lia) ltac:(ne Hco Hp)
    (LinkWalk.i_tb _ _ _ _ _ _ _ _ _ (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ (proj2 P)))) as (mA & (CA & KA & BA) & R).
  - intros f b fd1 t1 m2 v1 F S1 F1 E1. exact (tab_cst f b fd1 m t1 m2 v1 (conj Est (conj Esp Epo)) F S1 F1 E1 C P).
  - intros m2 (C2 & _). exact (bw_o _ _ _ _ _ (cst_bw m2 C2)).
  - exact Ev.
  - split; [ | split ].
    + apply (cst_op mA m1); [ | exact CA ]. refine (fr_impl _ _ _ _ _ R). intros b q _ (X & Y). split; [ exact X | unfold OPd, OPd0; split; [ lia | split; intros X1; congruence ] ].
    + intros ch d v W L. assert (K2 : KS mA m1) by (apply (kd_ow pool k0 _ _ mA m1 R); intros b q (_ & X) _ Y; cbv beta in Y; lia). exact (K2 ch d v W (KA ch d v W L)).
    + intros ch q v L. apply (fr_keep _ _ _ _ _ _ _ R (BA ch q v L)). intros i _ (E & _). revert E. ne Hcc Hp.
Qed.
(* the water splash's three droplets (SplashNat) *)
Lemma splash_cst : forall bfn fd m t m1 vr, stb S0 = false /\ spk S0 = false /\ pol S0 = false -> Genv.find_symbol G SplashNat.SDROP = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> SpW m -> CST m1 /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros bfn fd m t m1 vr (Est & Esp & Epo) S Ff Ev C P. pose proof (HLM Esp) as HL; pose proof (SW.winv_lm HL (proj2 P)) as P12.
  rewrite (SplashNat.splash_fn lp H12 _ _ S Ff) in Ev.
  destruct (SplashNat.splash_w lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) m t m1 vr Ev P12) as (I' & R).
  apply (SW.winv_lm (eq_sym HL)) in I'. refine (walk_cst m m1 C P I' R _). split; [ | split; intros X; congruence ]. intros _ v.
  apply (SH.l_par lp pool Hp k0 Hk0 (Mem.nextblock m) (proj1 P) m m1 v (Ple_refl _)).
  exact (SplashNat.splash_l lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) m t m1 vr Ev (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ P12)).
Qed.
Lemma nat_cst : forall fid bfn fd m t m1 vr, natp S0 fid -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> SpW m -> CST m1 /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros fid bfn fd m t m1 vr F S Ff Ev C P. destruct F as [(Est & F) | [(Esp & Isp) | (Est & Esp & Epo & [(Ecn & ->) | [F | [(Np & (i & I)) | ->]]])]].
  { exact (star_cst fid bfn fd m t m1 vr Est F S Ff Ev C P). }
  { destruct (spk_eq S0 Esp) as (N1 & N2). destruct (SparkNat.spark_fn lp H12 fid _ _ Isp S Ff) as (cb & Icb & ->).
    destruct (SparkNat.spark_w lp H12 pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs) cb m t m1 vr Icb Ev (proj2 P)) as (I' & R).
    pose proof (ex_pol S0 (or_intror Esp)) as N3. refine (walk_cst m m1 C P I' R _). split; [ | split ]; intros X; congruence. }
  { exact (can_cst bfn fd m t m1 vr Ecn S Ff Ev C P). }
  { exact (tab_cst fid bfn fd m t m1 vr (conj Est (conj Esp Epo)) F S Ff Ev C P). }
  2:{ exact (splash_cst bfn fd m t m1 vr (conj Est (conj Esp Epo)) S Ff Ev C P). }
  pose proof (HLM Esp) as HL; pose proof (SW.winv_lm HL (proj2 P)) as P12.
  (* the flame writes a tracked slot's prevObj *)
  destruct (SH.x_sem (PK := false) lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) _ _ (SH.trk0 k0 rs)
      OtherTab.otab OtherTab.otab_ok OtherTab.xtab OtherTab.xtab_ok fid i [] I bfn fd S Ff m [] t m1 vr Ev (Forall2_nil _) P12) as (I' & R & _).
    apply (SW.winv_lm (eq_sym HL)) in I'. refine (walk_cst m m1 C P I' R _). split; [ | split ]; intros X; congruence.
Qed.
Notation QL := (fun st : BhvVM.vst => v_s st = S0).
Notation row := (BX.cmd_row_op lp pool oo bcc (fun (st : BhvVM.vst) (m : mem) => (fun (i : nat) (m : mem) => IT i m) (v_i st) m)
  (fun (st : BhvVM.vst) (m : mem) => (fun (_ : nat) (m : mem) => ITx m) (v_i st) m) QL).
Lemma at3 : forall st, In st vm_tab -> v_s st = S0 -> op_b3 S0 st = true.
Proof. exact (scr_tab_at vm_tab S0 Chk). Qed.
Lemma tab_s3 : forall st l st', In st vm_tab -> v_s st = S0 -> succs st = Some l -> In st' l -> v_s st' = S0.
Proof.
  intros st l st' I E Hs Hin. pose proof (at3 st I E) as Q. unfold op_b3 in Q. rewrite Hs in Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (_ & Q).
  apply Pos.eqb_eq. exact (proj1 (forallb_forall _ _) Q st' Hin).
Qed.
Lemma word3 : forall st w, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> In (Z.shiftr w 24) ops3
  /\ (In (Z.shiftr w 24) raw_ops -> 0 <= byte2 w < 80 /\ (stb S0 = true -> byte2 w <> 27 /\ byte2 w <> 49) /\ (pol S0 = true -> byte2 w <> 6 /\ byte2 w <> 8)) /\ (Z.shiftr w 24 = 12 -> nat_ok S0 (v_i st) = true)
  /\ (Z.shiftr w 24 = 51 -> byte2 w = 22 /\ In S0 ObjWorld.pbc_ids)
  /\ (Z.shiftr w 24 = 28 -> ch_ok S0 (v_i st) = true) /\ (pol S0 = true -> v_i st = 11%nat -> Z.shiftr w 24 = 9).
Proof.
  intros st w I E Hw. pose proof (at3 st I E) as Q. unfold op_b3 in Q. rewrite Hw in Q. cbv zeta in Q. apply andb_prop in Q as (Q & _). apply andb_prop in Q as (Q & _). apply andb_prop in Q as (Q & Q11).
  apply andb_prop in Q as (Q & P). apply andb_prop in Q as (Q & M). apply andb_prop in Q as (Q & N). apply andb_prop in Q as (Q & R). split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
  - apply existsb_exists in Q as (x & Ix & Ex). apply Z.eqb_eq in Ex. rewrite Ex. exact Ix.
  - intros X. assert (Y : existsb (Z.eqb (Z.shiftr w 24)) raw_ops = true) by (apply existsb_exists; exists (Z.shiftr w 24); split; [ exact X | apply Z.eqb_refl ]).
    rewrite Y in R. cbn [negb orb] in R. apply andb_prop in R as (R & R8). apply andb_prop in R as (R & R3). apply andb_prop in R as (R1 & R2). apply Z.leb_le in R1. apply Z.ltb_lt in R2. split; [ lia | split ].
    2:{ intros Es. rewrite Es in R8. cbn [negb orb] in R8. apply negb_true_iff, orb_false_iff in R8 as (R3' & R4). apply Z.eqb_neq in R3', R4. exact (conj R3' R4). }
    intros Es. rewrite Es in R3. cbn [negb orb] in R3. apply negb_true_iff, orb_false_iff in R3 as (R3 & R4). apply Z.eqb_neq in R3, R4. exact (conj R3 R4).
  - intros X. rewrite X in N. exact N.
  - intros X. rewrite X in M. cbn [Z.eqb Pos.eqb negb orb] in M. apply andb_prop in M as (M1 & M2). split; [ apply Z.eqb_eq; exact M1 | ].
    apply existsb_exists in M2 as (y & Iy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Iy.
  - intros X. rewrite X in P. exact P.
  - intros X Y. rewrite X, Y in Q11. apply Z.eqb_eq. exact Q11.
Qed.
Lemma succ9 : forall st l st', In st vm_tab -> v_s st = S0 -> pol S0 = true -> v_i st = 9%nat -> succs st = Some l -> In st' l -> v_i st' = 11%nat.
Proof.
  intros st l st' I E X Y Hs Hin. pose proof (at3 st I E) as Q. unfold op_b3 in Q. apply andb_prop in Q as (_ & Q). rewrite X, Y, Hs in Q.
  apply Nat.eqb_eq. exact (proj1 (forallb_forall _ _) Q st' Hin).
Qed.
Lemma is_c : forall st w m, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 <> 9 -> IT (v_i st) m -> CST m.
Proof. intros st w m I E Hw N [C | (X & Y & _)]; [ exact C | destruct (N (proj2 (proj2 (proj2 (proj2 (proj2 (word3 st w I E Hw))))) X Y)) ]. Qed.
Lemma need28 : forall st w, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 28 -> need_sp S0 = true.
Proof. intros st w I E Hw O. apply (need_at vm_tab S0 st I E). unfold sp_op. rewrite Hw, O. reflexivity. Qed.
Lemma need3a : forall st w, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 -> nst_op S0 (v_i st) = false -> need_sp S0 = true.
Proof. intros st w I E Hw O Q. apply (need_at vm_tab S0 st I E). unfold sp_op. rewrite Hw, O, Q. reflexivity. Qed.
Lemma ctr2 : forall a b : bool, (a = false -> b = true) -> b = false -> a = true.
Proof. intros [] b H E; [ reflexivity | rewrite (H eq_refl) in E; discriminate E ]. Qed.
Lemma need3 : forall st w, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 -> need_sp S0 = false -> nst_op S0 (v_i st) = true.
Proof. intros st w I E Hw O. exact (ctr2 _ _ (need3a st w I E Hw O)). Qed.
Lemma nat3 : forall st f o, nat_ok S0 (v_i st) = true -> nth_error (words S0) (v_i st + 1) = Some (Init_addrof f o) -> pol S0 = false -> natp S0 f.
Proof.
  intros st f o Q E Epo. unfold nat_ok in Q. rewrite E in Q. destruct (stb S0) eqn:Es.
  { left. split; [ exact Es | ]. apply orb_true_iff in Q as [Q | Q]; apply Pos.eqb_eq in Q; auto. }
  destruct (spk S0) eqn:Ek; [ right; left; split; [ exact Ek | exact (ObjSelf.mem_i_true _ _ Q) ] | ].
  rewrite Epo in Q. right. right. split; [ exact Es | split; [ exact Ek | split; [ exact Epo | ] ] ].
  destruct (can S0) eqn:Ecn; [ left; split; [ reflexivity | apply Pos.eqb_eq; exact Q ] | right ]. apply orb_true_iff in Q as [Q | Q]; [ | right; right; apply Pos.eqb_eq; exact Q ].
  apply orb_true_iff in Q as [Q | Q]; [ left | right; left; apply andb_prop in Q as (Q & Q2); split; [ apply negb_true_iff; exact Q2 | exact (OtherTab.x_in_ok f Q) ] ].
  destruct (LinkWalk.a_find f (SH.tof OtherTab.otab)) as [[| ? ?]|]; [ reflexivity | discriminate Q | discriminate Q ].
Qed.

(* the pole's two *)
Lemma nat_pole : forall st m fid o bfn fd t m1 vr, pol S0 = true -> nat_ok S0 (v_i st) = true -> nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid o) ->
  Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> CST m ->
  (CST m1 \/ (pol S0 = true /\ v_i st = 9%nat /\ Qp m1)) /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros st m fid o bfn fd t m1 vr Ep Nk At S F Ev C. unfold nat_ok in Nk. rewrite At in Nk. destruct (pol_eq S0 Ep) as (E1 & E2 & _). rewrite E1, E2, Ep in Nk.
  apply orb_true_iff in Nk as [Nk | Nk].
  - apply Pos.eqb_eq in Nk. subst fid. rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) PoleNat.dm_ini _ _ S F) in Ev.
    destruct (PoleNat.init_run0 lp H12 bco pool oo m t m1 vr Hco ltac:(unfold OSZ, NSLOT in *; lia) ltac:(unfold OSZ, NSLOT in *; lia) (bw_o _ _ _ _ _ (cst_bw m C)) Ev) as (v & St).
    assert (R : fr (fun b q => b = pool /\ 508 <= q - oo < 512) m m1) by (apply (fr_store _ _ _ _ _ _ _ St); cbn [size_chunk]; intros q Hq; split; [ reflexivity | lia ]).
    split; [ left; apply (cst_op m m1); [ refine (fr_impl _ _ _ _ _ R) | exact C ]; intros b q _ (X & Y); split; [ exact X | unfold OPd, OPd0, PXd; split; [ lia | split; intros _; lia ] ] | split ].
    + apply (kd_ow pool k0 _ _ m m1 R). intros b q (_ & X) _ Y. cbv beta in Y. lia.
    + intros ch q v0 L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ (X & _). revert X. ne Hcc Hp.
  - apply andb_prop in Nk as (Nk & N9). apply Pos.eqb_eq in Nk. apply Nat.eqb_eq in N9. subst fid.
    rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_beh lp H12) PoleNative.dm_pole _ _ S F) in Ev.
    destruct (Qpu Ep m t m1 vr Ev C) as [-> | (Q & K & B)]; [ split; [ left; exact C | split; [ intros ch d v _ L; exact L | intros ch q v L; exact L ] ] | ].
    exact (conj (or_intror (conj Ep (conj N9 Q))) (conj K B)).
Qed.
Lemma nat_any : forall st w m fid o bfn fd t m1 vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid o) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m1 vr -> CST m ->
  (CST m1 \/ (pol S0 = true /\ v_i st = 9%nat /\ Qp m1)) /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros st w m fid o bfn fd t m1 vr I E Hw Ho At S F Ev C. pose proof (proj1 (proj2 (proj2 (word3 st w I E Hw))) Ho) as Nk. destruct (tf (pol S0)) as [Ep | Ep].
  { exact (nat_pole st m fid o bfn fd t m1 vr Ep Nk At S F Ev C). }
  enough (X : CST m1 /\ KS m m1 /\ CH.Bc bcc m m1) by (destruct X as (X1 & X2); exact (conj (or_introl X1) X2)). destruct (tf (need_sp S0)) as [Ns | Ns].
  - exact (nat_cst fid bfn fd m t m1 vr (nat3 st fid _ Nk At Ep) S F Ev C (proj2 C Ns)).
  - pose proof (need3 st w I E Hw Ho Ns) as Q. unfold nst_op in Q. rewrite Ep, At in Q. cbn [orb] in Q. destruct (OtherTab.nst_in_ok fid Q) as (i & Ii).
    assert (Ks : STK m m1).
    { split; intros X; [ | exfalso; exact (Bool.diff_true_false (eq_trans (eq_sym X) Ep)) ]. pose proof (nst_st S0 fid (nat3 st fid _ Nk At Ep) Q) as X'. exfalso. exact (Bool.diff_true_false (eq_trans (eq_sym X) X')). }
    destruct (owf_csx m m1 (own_nat fid i bfn fd m t m1 vr Ii S F Ev (CH.co_n _ _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 C))) (bw_o _ _ _ _ _ (cst_bw _ C))) Ks (proj1 C)) as (C1 & K & Kb).
    exact (conj (cst_ns m1 Ns C1) (conj K Kb)).
Qed.

(* 51, PARENT_BIT_CLEAR: one store in raw word 22 of the parent's slot *)
Definition PBr : reg := fun b z => b = pool /\ exists j, 0 <= j < NSLOT /\ j * OSZ + 224 <= z < j * OSZ + 228.
Lemma cst_pb : forall m m', fr PBr m m' -> CST m -> CST m'.
Proof.
  intros m m' R (([A B C D Gc] & Xl & Pk) & Sp).
  assert (Rk : forall D0 : Z -> Prop, (forall d, D0 d -> 0 <= d < 224 \/ 228 <= d < 608) -> forall j, 0 <= j < NSLOT -> LU.KDg pool j D0 m m').
  { intros D0 W j Hj ch d v Wd L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i Hi (_ & j' & Hj' & Q). pose proof (W _ (Wd (i - j * OSZ) ltac:(lia))). unfold OSZ in *. lia. }
  assert (K : HK m m').
  { constructor.
    - intros i j Hi I _. apply Rk; [ unfold LU.Dk; intros; lia | exact (trk_rng pool la rs m0 Vr i j Hi I) ].
    - intros ch b z v N1 _ _ _ L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ (E & _). apply N1. exists OLP._gObjectPool. split; [ left; reflexivity | rewrite E; exact Hp ].
    - apply (CH.rgs_ex lp pool la Hp Hl rs m0 N0 PBr m m' A R); [ | | exact (hk_r _ _ _ _ _ _ _ _ _ _ B) ].
      + intros j i Hj Hi (_ & j' & Hj' & Q). unfold OSZ in *. lia.
      + intros i (E & _). revert E. ne Hl Hp. }
  split; [ split; [ constructor; [ | | | | intros _; apply (gx_fr _ m m' R); [ intros b Sb z (E & _); revert E; ne Sb Hp | exact (proj2 (proj2 Pk)) ] ] | split ] | ].
  - exact (Ple_trans _ _ _ A (proj1 R)).
  - exact (hk_t _ _ _ _ _ _ _ _ _ _ _ B K).
  - refine (SurfSame.lk_t _ _ _ _ _ _ C (CH.ap_lk lp PB no m0 N0 PBv PBr m m' _ A R)). intros b z (-> & _).
    split; [ exact (Gl _ _ Hp) | intros g Ig; exact (CH.not_ldr lp _ _ g CH.pool_ldr Hp Ig) ].
  - apply (bw_ow lp pool la bco PB no so Gl k0 rs m m' K); [ | | exact D ].
    + apply (fr_keep _ _ _ _ _ _ _ R (bw_o _ _ _ _ _ D)). intros i _ (E & _). revert E. ne Hco Hp.
    + apply Rk; [ intros d0 Hd; cbv beta in Hd; lia | exact Hk0 ].
  - refine (ListRel.lsr_trans _ _ _ _ _ Xl _). apply (ListRel.lsr_keep G k0 pool la Hp Hl m m').
    + intros rs1 R1. apply (CH.rgs_fr lp pool la Hp Hl rs1 m0 N0 PBr m m' A R); [ | | exact R1 ].
      * intros j i Hj Hi (_ & j' & Hj' & Q). unfold OSZ in *. lia.
      * intros i (E & _). revert E. ne Hl Hp.
    + intros g b v I S L. apply (fr_keep _ _ _ _ _ _ _ R L). intros i _ (-> & _). exact (ls_id g _ _ I (or_introl eq_refl) S Hp).
    + intros j v Hj _ L. apply (Rk (fun d => 460 <= d < 464) ltac:(intros d0 Hd; cbv beta in Hd; lia) j Hj Mint32 460 v); [ cbn [size_chunk]; intros d0 Hd; lia | exact L ].
    + intros j v Hj _ _ L. apply (Rk (fun d => 116 <= d < 118) ltac:(intros d0 Hd; cbv beta in Hd; lia) j Hj Mint16signed 116 v); [ cbn [size_chunk]; intros d0 Hd; lia | exact L ].
  - apply (pk_t m m' Pk); [ apply Rk; [ intros d0 Hd; cbv beta in Hd; lia | exact Hk0 ] | | apply (gx_fr _ m m' R); [ intros b Sb z (E & _); revert E; ne Sb Hp | exact (proj2 (proj2 Pk)) ] ]. split; intros X; [ destruct (Star0 X) as (_ & _ & R2 & _) | ].
    { split; apply Rk; try assumption; intros d0 Hd; cbv beta in Hd; lia. }
    split; [ apply Rk; [ unfold PXd; intros d0 Hd; lia | exact Hk0 ] | apply (pbk_fr PBr m m' R); intros b Sb q (E & _); revert E; ne Sb Hp ].
  - intros Q. apply (SH.spw_own22 lp pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 rs bcc m m' Hcc); [ | exact (Sp Q) ]. refine (fr_impl _ _ _ _ _ R).
    intros b z _ (E & X). right. exact (conj E X).
Qed.
Hypothesis Par0 : In S0 ObjWorld.pbc_ids -> exists j, 0 <= j < NSLOT /\ Mem.load Mint32 m0 pool (oo + 104) = Some (slot_v pool j).
(* 28, SPAWN_CHILD: the spawn and the copy by the table walk, then the cursor *)
Lemma ch_in : forall i c o, ch_ok S0 i = true -> nth_error (words S0) (i + 2) = Some (Init_addrof c o) -> In c LinkWalk.bset /\ stb S0 = false /\ spk S0 = false.
Proof. intros i c o Q E. unfold ch_ok in Q. rewrite E in Q. apply andb_prop in Q as (Q & N). split; [ exact (ObjSelf.mem_i_true _ _ Q) | apply negb_true_iff in N; apply orb_false_iff; exact N ]. Qed.
(* the two calls, no script state in sight *)
Lemma child_cst : forall m cs co bsc c t m' vr, In c LinkWalk.bset -> Genv.find_symbol G c = Some bsc -> need_sp S0 = true -> stb S0 = false /\ spk S0 = false -> CST m ->
  Mem.load Mint32 m bcc 0 = Some (Vptr cs co) -> Mem.loadv Mint32 m (Vptr cs (Ptrofs.add co (Ptrofs.repr 8))) = Some (Vptr bsc Ptrofs.zero) ->
  eval_funcall function_entry2 G m (Internal BS.f_bhv_cmd_spawn_child) [] t m' vr ->
  exists m7, CST m7 /\ KS m m7 /\ CH.Bc bcc m m7 /\ vr = Vint (Int.repr 0) /\ Mem.store Mint32 m7 bcc 0 (Vptr cs (Ptrofs.add co (Ptrofs.repr 12))) = Some m'.
Proof.
  intros m cs co bsc c t m' vr Ic Hbsc Ns (Es & Esp) C Hcm L8 Hev. pose proof (proj2 C Ns) as P. pose proof (HLM Esp) as HL. pose proof (SW.winv_lm HL (proj2 P)) as P12. pose proof (cst_bw _ C) as B.
  destruct (ChildRun.child_split lp bcc bco Hcc Hco m cs co bsc _ t m' vr Hcm (bw_o _ _ _ _ _ B) L8 Hev)
    as (b1 & f1 & w2 & w3 & t1 & ms & vk & Sb1 & Ff1 & Ev1 & b2 & f2 & x & t2 & m7 & r2 & Sb2 & Ff2 & Ev2 & Fin).
  pose proof (fun f ks Haf => SH.tof_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) (SH.trk k0 rs) (nth 9 rs []) (nth 4 rs []) (SH.trk0 k0 rs) [] eq_refl
    OtherTab.otab OtherTab.otab_ok f ks Haf) as T.
  destruct (T ObjSpawn.SPAWN _ t_sp b1 f1 Sb1 Ff1 m _ t1 ms vk Ev1) as (I1 & R1 & V1);
    [ constructor; [ exact I | constructor; [ exact I | constructor; [ exact I | constructor; [ exact (ex_intro _ c (ex_intro _ bsc (conj Ic (conj Hbsc eq_refl)))) | constructor ] ] ] ] | exact P12 | ].
  destruct (T object_helpers._obj_copy_pos_and_angle _ t_cp b2 f2 Sb2 Ff2 ms _ t2 m7 r2 Ev2) as (I2 & R2 & _);
    [ constructor; [ exact (V1 t_rf) | constructor; [ exact I | constructor ] ] | exact I1 | ].
  clear T. assert (Kp : KP0 m m7).
  { pose proof (fun f ks Haf => SH.lof_sem lp H12 Hsq pool bco la fl bpg gol Hp Hco Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) OtherTab.otab OtherTab.otab_lok f ks Haf) as T.
    destruct (T ObjSpawn.SPAWN _ t_sp b1 f1 Sb1 Ff1 m _ t1 ms vk Ev1) as (J1 & Q1 & U1);
      [ constructor; [ exact I | constructor; [ exact I | constructor; [ exact I | constructor; [ exact (ex_intro _ c (ex_intro _ bsc (conj Ic (conj Hbsc eq_refl)))) | constructor ] ] ] ] | exact (SW.j_l _ _ _ _ _ _ _ _ _ _ _ _ P12) | ].
    destruct (T object_helpers._obj_copy_pos_and_angle _ t_cp b2 f2 Sb2 Ff2 ms _ t2 m7 r2 Ev2) as (_ & Q2 & _);
      [ constructor; [ exact (U1 t_rf) | constructor; [ exact I | constructor ] ] | exact J1 | ].
    split; [ | split; [ intros X; congruence | intros X; rewrite (pol_ns S0 X) in Ns; discriminate Ns ] ]. intros _ v. exact (SH.l_par lp pool Hp k0 Hk0 (Mem.nextblock m) (proj1 P) m m7 v (Ple_refl _) (Mem.unchanged_on_trans _ _ _ _ Q1 Q2)). }
  apply (SW.winv_lm (eq_sym HL)) in I2. destruct (walk_cst m m7 C P I2 (SW.wrel_trans _ _ _ _ _ _ _ _ _ R1 R2) Kp) as (C7 & K7 & Kb). destruct (Fin (Kb _ _ _ Hcm)) as (-> & S7).
  exists m7. exact (conj C7 (conj K7 (conj Kb (conj eq_refl S7)))).
Qed.
(* the cursor's store moves the state on *)
Lemma vm_cur : forall m m' s i k cs v, VM m (BhvVM.Build_vst s i k) -> Genv.find_symbol G s = Some cs -> Mem.store Mint32 m bcc 0 (Vptr cs v) = Some m' ->
  forall i', v = Ptrofs.repr (4 * Z.of_nat i') -> VM m' (BhvVM.Build_vst s i' k).
Proof.
  intros m m' s i k cs v (_ & Li & Lk) Sb S7 i' E.
  assert (Kp : forall ch q, Mem.load ch m' pool q = Mem.load ch m pool q) by (intros ch q; apply (Mem.load_store_other _ _ _ _ _ _ S7); left; ne Hp Hcc).
  split; [ | split ].
  - exists cs. split; [ exact Sb | rewrite E in S7; exact (Mem.load_store_same _ _ _ _ _ _ S7) ].
  - exact (eq_trans (Kp _ _) Li).
  - intros n0 f E0. exact (eq_ind_r (fun v0 => ObjWorld.frame_ok G f v0) (Lk n0 f E0) (Kp Mint32 _)).
Qed.
Lemma add12 : forall i : nat, Ptrofs.add (Ptrofs.repr (4 * Z.of_nat i)) (Ptrofs.repr 12) = Ptrofs.repr (4 * Z.of_nat (i + 3)).
Proof. clear. intros i. rewrite BX.padd_repr. replace (4 * Z.of_nat i + 12) with (4 * Z.of_nat (i + 3)) by lia. reflexivity. Qed.
Lemma ad8 : forall i : nat, (i < 5000)%nat -> Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (4 * Z.of_nat i)) (Ptrofs.repr 8)) = 4 * Z.of_nat (i + 2).
Proof. intros i Hi. rewrite BX.padd_repr. rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). lia. Qed.
(* 30, DROP_TO_FLOOR: the lists are the update's first memory's (LK), so find_floor's entry facts hold *)
Hypothesis Wk0 : forall id bp z hd, In id FloorList.part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m0 bp z = Some hd ->
  exists l, ObjWorld.swalk PB no m0 ObjWorld.SFUEL hd = Some l.
Lemma cst_ff : forall m, CST m -> ObjFloorH.ff_ok G m.
Proof.
  intros m (([A _ (_ & Kg & KP) _] & _) & _).
  assert (V : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b S; exact (Plt_Ple_trans _ _ _ (gv0 id b S) A)).
  split; [ intros b (id & _ & S); exact (V id b S) | split; [ intros id bp _ S; exact (V id bp S) | ] ].
  intros hd (id & bp & o & I & S & L). cbn [Mem.loadv] in L. rewrite (Kg id bp _ _ (ldr_part id I) S) in L. destruct (Wk0 id bp _ hd I S L) as (l & Hw).
  apply (swalk_wf2 m0 m (FloorList.is_static G) PB no) with (f := ObjWorld.SFUEL) (l := l); [ intros (id' & _ & S'); exact (Gl _ _ S' eq_refl) | | exact Hw ].
  intros ch z v Hz L0. rewrite (KP ch z Hz). exact L0.
Qed.
(* ---- 5. the whole update ---- *)
Hypothesis Rn0 : runs G pool m0 k0 S0 = true.
Definition CONC (m' : mem) : Prop := HK m0 m' /\ LK m0 m' /\ same_scr pool k0 m0 m' /\ LSR m0 m' /\ GX m'.
(* after the last command *)
Definition TAIL (m3 : mem) (m' : mem) : Prop := exists st' bF le t3 le3 m6 out, v_s st' = S0 /\ BX.Vo lp pool oo m3 st'
  /\ exec_stmt function_entry2 G empty_env le m3 BX.COU_POST t3 le3 m6 out /\ ~ Mem.valid_block m0 bF /\ fr (fun b _ => b = bF) m6 m'.
Lemma core_tail : forall m3 m', CSX m3 -> TAIL m3 m' -> CONC m'.
Proof.
  intros m3 m' PO (st' & bF & le & t3 & le3 & m6 & out & Es' & HV' & XT & NF & RF).
  destruct PO as ([P1 P2 P3 P4] & P5 & PkE).
  assert (Vp : Mem.valid_block m3 pool) by exact (Plt_Ple_trans _ _ _ (gv0 _ _ Hp) P1).
  pose proof (CH.tail_any lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 le m3 t3 le3 m6 out (bw_o _ _ _ _ _ P4) Vp XT) as R6. pose proof (Ple_trans _ _ _ P1 (proj1 R6)) as P6.
  pose proof (hk_t _ _ _ _ _ _ _ _ _ _ _ P2 (CH.own_hk lp pool la PB no so Hp Hl k0 rs m0 Vr N0 _ m3 m6 (CH.tl_ownr lp pool k0) P1 R6 P2)) as H6.
  pose proof (CH.free_hk lp pool la PB no so Hp Hl k0 rs m0 N0 bF m6 m' NF RF P6 H6) as H7.
  pose proof (SurfSame.lk_t _ _ _ _ _ _ P3 (SurfSame.lk_t _ _ _ _ _ _ (CH.own_lk lp pool PB no Hp Gl k0 m0 N0 PBv _ m3 m6 (CH.tl_ownr lp pool k0) P1 R6)
    (CH.free_lk lp PB no m0 N0 PBv bF m6 m' NF RF P6))) as L7.
  pose proof (ListRel.lsr_trans _ _ _ _ _ P5 (ListRel.lsr_trans _ _ _ _ _ (own_lsr _ m3 m6 (CH.tl_ownr lp pool k0) P1 R6) (free_lsr bF m6 m' NF RF P6))) as X7.
  split; [ exact H7 | split; [ exact L7 | split; [ | split; [ exact X7 | ] ] ] ].
  2:{ apply (gx_fr _ m6 m' RF); [ intros b Sb z E; subst b; exact (NF (gv0 _ _ Sb)) | ]. apply (gx_fr _ m3 m6 R6); [ | exact (proj2 (proj2 PkE)) ].
      intros b Sb z Q. destruct (CH.tl_ownr lp pool k0 _ _ Q) as [(E & _) | (id & I & S)]; [ revert E; ne Sb Hp | ].
      pose proof (Genv.genv_vars_inj G _ _ S Sb) as E. subst id. pose proof oids_gx as X. rewrite (proj2 (existsb_exists _ _)) in X; [ discriminate X | ]. exists SM64.Generated.memory._gGfxPoolEnd. exact (conj I (Pos.eqb_refl _)). }
  destruct HV' as ((b & Sb & Lc) & _). rewrite Es' in Sb.
  assert (Lb0 : exists o, Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b o)).
  { pose proof Rn0 as R. unfold runs, ld32 in R. rewrite CM.load_eq in R. change (oo + O_CMD) with (oo + 460) in R. destruct (Mem.load Mint32 m0 pool (oo + 460)) as [[ | | | | | b0 o0]|] eqn:L0; try discriminate R.
    unfold sym_is in R. rewrite Sb in R. apply Pos.eqb_eq in R. subst b0. exists o0. reflexivity. }
  destruct Lb0 as (o0 & Lb0). exists b. eexists. eexists. split; [ exact Lb0 | ]. apply (fr_keep _ _ _ _ _ _ _ RF); [ | intros i _ E; subst bF; exact (NF (gv0 _ _ Hp)) ].
  apply (fr_keep _ _ _ _ _ _ _ R6 Lc). change O_CMD with 460. cbn [size_chunk]. intros i W [(_ & D) | (id & I & S)]; [ lia | ].
  pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [I | [I | []]]; discriminate I.
Qed.
Hypothesis Vk0 : vm_ok G pool m0 k0.
Hypothesis Bw0 : BW lp pool bco k0 m0.
Hypothesis Gx0 : GX m0.
Hypothesis Sp0 : need_sp S0 = true -> SpW m0.
(* ---- 4. the rows, with a predicate CQ carried beside the state ---- *)
(* CQ is kept by the loop's own writes (QR: his slot but bytes 0-1, 4-23 and 96-111, raw word 22 of any slot, the cursor, QG, new blocks: Qfr),  *)
(* by the script's natives (Qnat) and by SPAWN_CHILD (Qch). script_run takes True.                                                            *)
Definition QG : list ident := BS._gRandomSeed16 :: FloorList.ff_statics ++ rooms.
Definition QGr : reg := fun b _ => exists g, In g QG /\ Genv.find_symbol G g = Some b.
Definition QD (d : Z) : Prop := 2 <= d < 4 \/ 24 <= d < 96 \/ 112 <= d < 608.
Definition QR : reg := fun b z => (b = pool /\ QD (z - oo)) \/ PBr b z \/ b = bcc \/ QGr b z \/ ~ Mem.valid_block m0 b.
Definition XBq : list (Z * Z) := (20, 24) :: (108, 112) :: TailFoot.XBg.
Lemma xbq_in : forall i, TailRun.HX XBq i -> QD i.
Proof.
  intros i (B & N). pose proof (N (20, 24) ltac:(left; reflexivity)) as N1. pose proof (N (108, 112) ltac:(do 1 right; left; reflexivity)) as N3.
  pose proof (N (4, 20) ltac:(do 2 right; left; reflexivity)) as N4. pose proof (N (96, 108) ltac:(do 3 right; left; reflexivity)) as N5.
  assert (N6 : ~ 0 <= i < 4) by (apply (N (0, 4)); vm_compute; inl_). cbn [fst snd] in *. unfold QD. lia.
Qed.
Lemma mid_q : PostWalk.mid_ck (fun _ => None) XBq (TailFoot.T_gen ++ TailFoot.T_face ++ TailFoot.T_gfx) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma tail_q : forall le m t le' m' out, cur m -> Mem.valid_block m pool -> exec_stmt function_entry2 G empty_env le m BX.COU_POST t le' m' out ->
  fr (fun b z => (b = pool /\ QD (z - oo)) \/ exists id, In id rooms /\ Genv.find_symbol G id = Some b) m m'.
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
  destruct (TailRun.mid_frame lp H12 Hsq bco pool bcc k0 Hco Hp Hk0 Npg Nbp _ _ _ _ _ _ _ _ _ _ mid_q R2 Of (fun k b (E : None = Some b) => ltac:(discriminate E)) X1) as (UB & R3).
  apply (PostWalk.last_step lp H12 Hsq bco pool bcc k0 Hco Hk0 Npg Nbp Hp) in H as (mC & ((U4 & _) & R4 & F4) & Ct4); [ | exact R3 ].
  assert (Go : forall (H0 : Z -> Prop) x y, Mem.unchanged_on (fun b o => ~ (b = pool /\ H0 (o - oo))) x y -> (forall i, H0 i -> QD i) ->
    fr (fun b z => (b = pool /\ QD (z - oo)) \/ exists id, In id rooms /\ Genv.find_symbol G id = Some b) x y).
  { intros H0 mx my U I. split; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | ]. apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (_ & N) _ (E & D). apply N. left. exact (conj E (I _ D)). }
  apply (fr_trans _ m m1); [ apply (Go _ _ _ U1); unfold PostWalk.TH, QD; intros; lia | ]. apply (fr_trans _ m1 mA); [ apply (Go _ _ _ U2); unfold PostWalk.TH, QD; intros; lia | ].
  apply (fr_trans _ mA mB); [ exact (Go _ _ _ UB xbq_in) | ]. apply (fr_trans _ mB mC); [ apply (Go _ _ _ U4); unfold PostWalk.LH, QD; intros; lia | ].
  destruct Ct4 as [-> | (id & b & i & I & S & St)]; [ apply fr_refl | ]. apply (fr_store _ _ _ _ _ _ _ St). intros q _. right. exists id. split; [ | exact S ].
  destruct I as [<- | [<- | []]]; [ left; reflexivity | right; left; reflexivity ].
Qed.
Lemma vo_vp : forall m st, BX.Vo lp pool oo m st -> Mem.valid_block m pool.
Proof.
  intros m st ((b & _ & L) & _). destruct (Mem.load_valid_access _ _ _ _ _ L) as (P & _). apply (Mem.perm_valid_block m pool (oo + 460) Cur Readable). apply P. change BX.OW.O_CMD with 460. cbn [size_chunk]. lia.
Qed.
Definition carries (CQ : mem -> Prop) : Prop :=
  (forall m m', fr QR m m' -> CQ m -> CQ m') /\
  (forall st w m fid o bfn fd t m1 vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid o) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m1 vr -> CST m -> CQ m -> CQ m1) /\
  (forall st w m t m' vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 28 -> VM m st ->
  eval_funcall function_entry2 G m (Internal BS.f_bhv_cmd_spawn_child) [] t m' vr -> CST m -> CQ m -> CQ m').
Section CARRY.
Variable CQ : mem -> Prop.
Hypothesis Qca : carries CQ.
Notation Qfr := (proj1 Qca).
Notation Qnat := (proj1 (proj2 Qca)).
Notation Qch := (proj2 (proj2 Qca)).
Hypothesis CQ0 : CQ m0.
Definition CSQ (m : mem) : Prop := CST m /\ CQ m.
Definition QP (m : mem) : Prop := Qp m /\ CQ m.
Definition ITq (i : nat) (m : mem) : Prop := CSQ m \/ (pol S0 = true /\ i = 11%nat /\ QP m).
Definition ITxq (m : mem) : Prop := (CSX m /\ CQ m) \/ (pol S0 = true /\ QP m).
Lemma csq_x : forall m, CSQ m -> CSX m /\ CQ m.
Proof. intros m (C & Q). exact (conj (proj1 C) Q). Qed.
Lemma itq_x : forall i m, ITq i m -> ITxq m.
Proof. intros i m [C | (E & _ & Q)]; [ left; exact (csq_x m C) | right; exact (conj E Q) ]. Qed.
Lemma itxq_r : forall m, ITxq m -> ITx m /\ CQ m.
Proof. intros m [(C & Q) | (E & P & Q)]; [ exact (conj (or_introl C) Q) | exact (conj (or_intror (conj E P)) Q) ]. Qed.
Lemma q_cu : forall m m', fr CU m m' -> CQ m -> CQ m'.
Proof. intros m m' R. apply Qfr. refine (fr_impl _ _ _ _ _ R). intros b z _ [E | (E & D)]; [ right; right; left; exact E | left; split; [ exact E | unfold QD; lia ] ]. Qed.
Lemma csq_cu : forall m m', fr CU m m' -> CSQ m -> CSQ m'.
Proof. intros m m' R (C & Q). exact (conj (cst_cu m m' R C) (q_cu m m' R Q)). Qed.
Lemma itq_cu : forall i m m', fr CU m m' -> ITq i m -> ITq i m'.
Proof. intros i m m' R [C | (E & I & P & Q)]; [ left; exact (csq_cu m m' R C) | right; exact (conj E (conj I (conj (Qcu m m' R P) (q_cu m m' R Q)))) ]. Qed.
Lemma itxq_cu : forall m m', fr CU m m' -> ITxq m -> ITxq m'.
Proof. intros m m' R [(C & Q) | (E & P & Q)]; [ left; exact (conj (co_cu m m' R C) (q_cu m m' R Q)) | right; exact (conj E (conj (Qcu m m' R P) (q_cu m m' R Q))) ]. Qed.
Lemma itxq_bw : forall m, ITxq m -> BW lp pool bco k0 m.
Proof. intros m H. exact (itx_bw m (proj1 (itxq_r m H))). Qed.
Lemma itq_bw : forall i m, ITq i m -> BW lp pool bco k0 m.
Proof. intros i m H. exact (itxq_bw m (itq_x i m H)). Qed.
Lemma csq_bw : forall m, CSQ m -> BW lp pool bco k0 m.
Proof. intros m H. exact (cst_bw m (proj1 H)). Qed.
Lemma csq_op : forall m m', fr OPc m m' -> CSQ m -> CSQ m'.
Proof.
  intros m m' R (C & Q). split; [ exact (cst_op m m' R C) | ]. apply (Qfr m m'); [ | exact Q ]. refine (fr_impl _ _ _ _ _ R).
  intros b z _ (E & D & _). left. split; [ exact E | unfold OPd0 in D; unfold QD; lia ].
Qed.
Lemma csq_pb : forall m m', fr PBr m m' -> CSQ m -> CSQ m'.
Proof. intros m m' R (C & Q). split; [ exact (cst_pb m m' R C) | ]. apply (Qfr m m'); [ | exact Q ]. refine (fr_impl _ _ _ _ _ R). intros b z _ X. right. left. exact X. Qed.
Lemma csq_seed : forall sb m m1, Genv.find_symbol G BS._gRandomSeed16 = Some sb -> BX.seed_ch sb m m1 -> CSQ m -> CSQ m1.
Proof.
  intros sb m m1 Ssb H (C & Q). split; [ exact (seed_cst sb m m1 Ssb H C) | ]. apply (Qfr m m1); [ | exact Q ]. refine (fr_impl _ _ _ _ _ (seed_fr sb m m1 H)).
  intros b z _ ->. right; right; right; left. exists BS._gRandomSeed16. split; [ left; reflexivity | exact Ssb ].
Qed.
Lemma ffs_csq : forall m m1, fr Al4 m m1 -> fr QGr m m1 -> CSQ m -> CSQ m1.
Proof. intros m m1 R R' (C & Q). split; [ exact (al4_cst m m1 R C) | ]. apply (Qfr m m1); [ | exact Q ]. refine (fr_impl _ _ _ _ _ R'). intros b z _ X. right; right; right; left. exact X. Qed.
Lemma is_cq : forall st w m, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 <> 9 -> ITq (v_i st) m -> CSQ m.
Proof. intros st w m I E Hw N [C | (X & Y & _)]; [ exact C | destruct (N (proj2 (proj2 (proj2 (proj2 (proj2 (word3 st w I E Hw))))) X Y)) ]. Qed.
Lemma nat_anyq : forall st w m fid o bfn fd t m1 vr, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid o) -> Genv.find_symbol G fid = Some bfn -> Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m1 vr -> CSQ m ->
  (CSQ m1 \/ (pol S0 = true /\ v_i st = 9%nat /\ QP m1)) /\ KS m m1 /\ CH.Bc bcc m m1.
Proof.
  intros st w m fid o bfn fd t m1 vr I E Hw Ho At S F Ev (C & Q). pose proof (Qnat st w m fid o bfn fd t m1 vr I E Hw Ho At S F Ev C Q) as Q1.
  destruct (nat_any st w m fid o bfn fd t m1 vr I E Hw Ho At S F Ev C) as ([X | (X & Y & P)] & K); (split; [ | exact K ]); [ left; exact (conj X Q1) | right; exact (conj X (conj Y (conj P Q1))) ].
Qed.
Notation rowq := (BX.cmd_row_op lp pool oo bcc (fun (st : BhvVM.vst) (m : mem) => (fun (i : nat) (m : mem) => ITq i m) (v_i st) m)
  (fun (st : BhvVM.vst) (m : mem) => (fun (_ : nat) (m : mem) => ITxq m) (v_i st) m) QL).

Ltac fs S := apply (fr_store _ _ _ _ _ _ _ S); cbn [size_chunk]; let q := fresh "q" in let Hq := fresh "Hq" in intros q Hq; split; [ reflexivity | unfold OPd, OPd0; split; [ lia | split; let X := fresh "X" in intros X;
  try match goal with H : _ /\ (stb S0 = true -> _) /\ (pol S0 = true -> _) |- _ => let F1 := fresh "F1" in let F2 := fresh "F2" in destruct H as (? & F1 & F2); first [ specialize (F1 X) | specialize (F2 X) ] end; unfold PXd; lia ] ].
Ltac inl := apply inz; reflexivity.
(* what the command 30 does: find_floor's counters, then two own words *)
Lemma dtf_csq : forall m m1, BX.dtf_post lp pool oo m m1 -> CSQ m -> CSQ m1.
Proof.
  intros m m1 S1 C.
  destruct S1 as (fx & fy & fz & tc & mA & h & mB & flg & _ & _ & _ & _ & UA & _ & SA & _ & SB).
  assert (RA0 : fr Al4 m mA).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ UA) | ]. refine (Mem.unchanged_on_implies _ _ _ _ UA _). intros b z (V & N) _. split; [ exact V | ].
    intros (id & I & S). apply N. exists id. split; [ | exact S ]. pose proof (proj1 (forallb_forall _ _) ffs_al4 id I) as E. cbv beta in E.
    apply existsb_exists in E as (y & Iy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Iy. }
  assert (RQ : fr QGr m mA).
  { split; [ exact (Mem.unchanged_on_nextblock _ _ _ UA) | ]. refine (Mem.unchanged_on_implies _ _ _ _ UA _). intros b z (V & N) _. split; [ exact V | ].
    intros (id & I & S). apply N. exists id. split; [ right; apply in_or_app; left; exact I | exact S ]. }
  refine (csq_op mA m1 _ (ffs_csq m mA _ _ C)); [ | exact RA0 | exact RQ ]. apply (fr_trans _ mA mB); [ fs SA | fs SB ].
Qed.
(* SlotMore's EFF2 *)
Lemma eff_csq : forall st w m m1, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> SM.EFF2 lp pool k0 S0 (v_i st) w m m1 -> CSQ m ->
  CSQ m1 \/ (pol S0 = true /\ v_i st = 9%nat /\ Z.shiftr w 24 = 12 /\ QP m1).
Proof.
  intros st w m m1 I Es Hw E C. destruct (word3 st w I Es Hw) as (Io & Rw & Nk & _).
  unfold SM.EFF2, EFF in E. cbv zeta in E. remember (Z.shiftr w 24) as op eqn:Eo. symmetry in Eo.
  destruct E as [[(_ & ->) | [(-> & old & _ & S) | [(-> & S) | [(-> & ta & oa & bt & _ & _ & S) | [(-> & f1 & f2 & f3 & a1 & a2 & _ & S1 & _ & S2 & _ & S3) | (Eo' & fid & bfn & fd & t & vr & At & Sf & Ff & Ev)]]]]]
    | [(-> & S) | [(-> & DTF) | [(-> & z & m2 & _ & S1 & S2) | [(-> & ta & oa & bt & _ & _ & S) | [(-> & A) | (-> & a & _ & S)]]]]]].
  - left. exact C.
  - left. pose proof (Rw ltac:(inl)). refine (csq_op m m1 _ C). fs S.
  - left. pose proof (Rw ltac:(inl)). refine (csq_op m m1 _ C). fs S.
  - left. refine (csq_op m m1 _ C). fs S.
  - left. refine (csq_op m m1 _ C). apply (fr_trans _ m a1); [ fs S1 | apply (fr_trans _ a1 a2); [ fs S2 | fs S3 ] ].
  - destruct (proj1 (nat_anyq st w m fid _ bfn fd t m1 vr I Es Hw (eq_trans Eo Eo') At Sf Ff Ev C)) as [X | (X1 & X2 & X3)]; [ left; exact X | right; exact (conj X1 (conj X2 (conj Eo' X3))) ].
  - left. pose proof (Rw ltac:(inl)). refine (csq_op m m1 _ C). fs S.
  - left. exact (dtf_csq m m1 DTF C).
  - left. refine (csq_op m m1 _ C). apply (fr_trans _ m m2); [ fs S1 | fs S2 ].
  - left. pose proof (Rw ltac:(inl)). refine (csq_op m m1 _ C). fs S.
  - left. destruct A as [-> | (bt & ot & va & v1 & v3 & ma & mb & mc & _ & _ & S1 & S2 & S3 & S4)]; [ exact C | ].
    refine (csq_op m m1 _ C). apply (fr_trans _ m ma); [ fs S1 | apply (fr_trans _ ma mb); [ fs S2 | apply (fr_trans _ mb mc); [ fs S3 | fs S4 ] ] ].
  - left. refine (csq_op m m1 _ C). fs S.
Qed.
Lemma eff9 : forall i w m m1, SM.EFF2 lp pool k0 S0 i w m m1 -> Z.shiftr w 24 = 9 -> m1 = m.
Proof.
  intros i w m m1 E O. unfold SM.EFF2, EFF in E. cbv zeta in E. rewrite O in E.
  destruct E as [[(_ & ->) | [(X & _) | [(X & _) | [(X & _) | [(X & _) | (X & _)]]]]] | [(X & _) | [(X & _) | [(X & _) | [(X & _) | [(X & _) | (X & _)]]]]]]; [ reflexivity | discriminate X .. ].
Qed.
Notation IS := (fun (i : nat) (m : mem) => ITq i m).
Notation ISx := (fun (_ : nat) (m : mem) => ITxq m).
Lemma step2 : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  SM.EFF2 lp pool k0 S0 (v_i st) w m m1 -> IS (v_i st) m -> if Z.shiftr w 24 =? 9 then ISx (v_i st') m1 else IS (v_i st') m1.
Proof.
  intros st w m m1 l st' I E Hw Hs Hin Ef [C | (X & Y & Q)].
  - destruct (eff_csq st w m m1 I E Hw Ef C) as [Q | (X & Y & O & Q)].
    + destruct (_ =? 9); [ exact (or_introl (csq_x _ Q)) | exact (or_introl Q) ].
    + rewrite O. exact (or_intror (conj X (conj (succ9 st l st' I E X Y Hs Hin) Q))).
  - pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (word3 st w I E Hw))))) X Y) as O. rewrite (eff9 _ _ _ _ Ef O), O. exact (or_intror (conj X Q)).
Qed.
Lemma step1 : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  EFF lp pool k0 S0 (v_i st) w m m1 -> IS (v_i st) m -> if Z.shiftr w 24 =? 9 then ISx (v_i st') m1 else IS (v_i st') m1.
Proof. intros st w m m1 l st' I E Hw Hs Hin Ef C. apply (step2 st w m m1 l st' I E Hw Hs Hin); [ | exact C ]. unfold SM.EFF2. cbv zeta. left. exact Ef. Qed.
Definition icu : forall (i : nat) m m', SlotUpd.BX.PfkN lp pool oo bcc m m' -> IS i m -> IS i m' := fun i m m' R => itq_cu i m m' (SlotUpd.ks_cu lp pool bcc k0 m m' R).
Definition ibw : forall (i : nat) m, IS i m -> BW lp pool bco k0 m := itq_bw.
Lemma inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IS (v_i s0) m ->
  nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Proof.
  intros s0 w m fid bfn fd t m1 vr I E Hw Ho C At S F Ev st Hst HV.
  apply (is_cq s0 w m I E Hw ltac:(rewrite Ho; discriminate)) in C. destruct (nat_anyq s0 w m fid _ bfn fd t m1 vr I E Hw Ho At S F Ev C) as (_ & K & Kc).
  exact (vm_kd lp pool bcc k0 m m1 st Hst Kc K HV).
Qed.
Ltac hdl op id f Hid Hhb Hfd Hev :=
  let E := fresh "E" in assert (E : nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id) by (vm_compute; reflexivity);
  rewrite E in Hid; injection Hid as <-;
  rewrite (BX.fun_bs lp H12 id f ltac:(vm_compute; reflexivity) _ _ Hhb Hfd) in Hev; clear E.
Ltac pre B := intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev; cbv beta in HQ, HI;
  let Hw' := fresh "Hw'" in pose proof Hw as Hw'; rewrite HQ in Hw'; apply (is_cq st w m Hst HQ Hw' ltac:(rewrite Ho; first [ (intros X9; discriminate X9) | assumption ])) in HI; pose proof (csq_bw _ HI) as B; pose proof (proj1 (proj2 (word3 _ _ Hst HQ Hw'))) as Rw; rewrite Ho in Rw.
Notation pf_cu := (SlotUpd.ks_cu lp pool bcc k0).
Lemma fin0 : forall op st l st' m', succs st = Some l -> In st' l -> VM m' st' -> CSQ m' ->
  exists l0 st0, succs st = Some l0 /\ In st0 l0 /\ VM m' st0
    /\ BX.INVv (fun (st : BhvVM.vst) (m : mem) => IS (v_i st) m) (fun (st : BhvVM.vst) (m : mem) => ISx (v_i st) m) (Vint (Int.repr 0)) st0 m'
    /\ (Vint (Int.repr 0) = Vint (Int.repr 0) \/ (Vint (Int.repr 0) = Vint (Int.repr 1) /\ In op BX.brk_ops)).
Proof. intros op st l st' m' Hs Hin V C. exists l, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact V | split; [ exact (or_introl C) | left; reflexivity ] ] ] ]. Qed.
Lemma fin1 : forall op st l st' m', In op BX.brk_ops -> succs st = Some l -> In st' l -> VM m' st' -> ITxq m' ->
  exists l0 st0, succs st = Some l0 /\ In st0 l0 /\ VM m' st0
    /\ BX.INVv (fun (st : BhvVM.vst) (m : mem) => IS (v_i st) m) (fun (st : BhvVM.vst) (m : mem) => ISx (v_i st) m) (Vint (Int.repr 1)) st0 m'
    /\ (Vint (Int.repr 1) = Vint (Int.repr 0) \/ (Vint (Int.repr 1) = Vint (Int.repr 1) /\ In op BX.brk_ops)).
Proof. intros op st l st' m' B Hs Hin V C. exists l, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact V | split; [ exact C | right; split; [ reflexivity | exact B ] ] ] ] ]. Qed.
Notation scrp := (SlotUpd.scr_pool lp pool Hp).
Lemma ctl0 : forall op f id, op <> 9 -> BX.ctl_handler op f 0 -> nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id ->
  (prog_defmap BS.prog) ! id = Some (Gfun (Internal f)) -> rowq op.
Proof.
  intros op f hid N9 CT Eid Df. pre B. rewrite Eid in Hid. injection Hid as <-. rewrite (BX.fun_bs lp H12 hid f Df _ _ Hhb Hfd) in Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scrp bco Npg op f 0 m st w t m' vr CT Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exact (fin0 op st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) HI)).
Qed.
Lemma ctl1 : forall op f id, In op BX.brk_ops -> BX.ctl_handler op f 1 -> nth_error ObjCensus.cmd_handlers (Z.to_nat op) = Some id ->
  (prog_defmap BS.prog) ! id = Some (Gfun (Internal f)) -> rowq op.
Proof.
  intros op f hid Bk CT Eid Df. intros m st w id hb fd t m' vr Hst HQ HV HI Hw Ho Hid Hhb Hfd Hev; cbv beta in HQ, HI; pose proof (itq_bw _ _ HI) as B. rewrite Eid in Hid. injection Hid as <-. rewrite (BX.fun_bs lp H12 hid f Df _ _ Hhb Hfd) in Hev.
  destruct (BX.ctl_step lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg scrp bco Npg op f 1 m st w t m' vr CT Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & U).
  exact (fin1 op st l1 st' m' Bk Hs Hin HV' (itxq_cu _ _ (pf_cu _ _ U) (itq_x _ _ HI))).
Qed.
Lemma nrow13 : rowq 13.
Proof.
  pre B. hdl 13 BS._bhv_cmd_add_float BS.f_bhv_cmd_add_float Hid Hhb Hfd Hev.
  destruct (BX.hd_add_float lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & _ & S1 & U).
  pose proof (Rw ltac:(inl)). refine (fin0 13 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m1 _ HI))). fs S1.
Qed.
Lemma nrow15 : rowq 15.
Proof.
  pre B. hdl 15 BS._bhv_cmd_add_int BS.f_bhv_cmd_add_int Hid Hhb Hfd Hev.
  destruct (BX.hd_add_int lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & _ & S1 & U).
  pose proof (Rw ltac:(inl)). refine (fin0 15 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m1 _ HI))). fs S1.
Qed.
Lemma nrow31 : rowq 31.
Proof.
  pre B. hdl 31 BS._bhv_cmd_sum_float BS.f_bhv_cmd_sum_float Hid Hhb Hfd Hev.
  destruct (BX.hd_sum_float lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & a1 & a2 & m1 & _ & _ & S1 & U).
  pose proof (Rw ltac:(inl)). refine (fin0 31 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m1 _ HI))). fs S1.
Qed.
Lemma nrow20 : rowq 20.
Proof.
  pre B. hdl 20 BS._bhv_cmd_set_random_float BS.f_bhv_cmd_set_random_float Hid Hhb Hfd Hev.
  destruct (Genv.find_symbol G BS._gRandomSeed16) as [sb|] eqn:Ssb.
  2:{ destruct (SymbolicLinking.linkorder_resolves_symbol lp BS.prog BS._gRandomSeed16 _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (sb & E).
      exfalso. pose proof (eq_trans (eq_sym Ssb) E) as X. discriminate X. }
  assert (Nps : pool <> sb) by (ne Hp Ssb).
  destruct (BX.hd_set_random_float lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg sb Ssb Nps m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & z & u & m1 & m2 & _ & _ & Sd & S1 & U).
  pose proof (csq_seed sb m m1 Ssb Sd HI) as H1.
  pose proof (Rw ltac:(inl)). refine (fin0 20 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m1 m2 _ H1))). fs S1.
Qed.
Lemma nrow33 : rowq 33.
Proof.
  pre B. hdl 33 BS._bhv_cmd_billboard BS.f_bhv_cmd_billboard Hid Hhb Hfd Hev.
  destruct (BX.hd_billboard lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & _ & S1 & U).
  refine (fin0 33 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m1 _ HI))). fs S1.
Qed.
Lemma nrow53 : rowq 53.
Proof.
  pre B. hdl 53 BS._bhv_cmd_disable_rendering BS.f_bhv_cmd_disable_rendering Hid Hhb Hfd Hev.
  destruct (BX.hd_disable_rendering lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & old & m1 & _ & S1 & U).
  refine (fin0 53 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m1 _ HI))). fs S1.
Qed.
Lemma nrow43 : rowq 43.
Proof.
  pre B. hdl 43 BS._bhv_cmd_set_hitbox_with_offset BS.f_bhv_cmd_set_hitbox_with_offset Hid Hhb Hfd Hev.
  destruct (BX.hd_set_hitbox_with_offset lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & z & z2 & m1 & m2 & m3 & _ & _ & S1 & S2 & S3 & U).
  refine (fin0 43 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m3 _ HI))). apply (fr_trans _ m m1); [ fs S1 | apply (fr_trans _ m1 m2); [ fs S2 | fs S3 ] ].
Qed.
Lemma nrow50 : rowq 50.
Proof.
  pre B. hdl 50 BS._bhv_cmd_scale BS.f_bhv_cmd_scale Hid Hhb Hfd Hev.
  destruct (BX.hd_scale lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & m2 & m3 & S1 & S2 & S3 & U).
  refine (fin0 50 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_op m m3 _ HI))). apply (fr_trans _ m m1); [ fs S1 | apply (fr_trans _ m1 m2); [ fs S2 | fs S3 ] ].
Qed.
Lemma nrow29 : rowq 29.
Proof.
  pre B. hdl 29 BS._bhv_cmd_deactivate BS.f_bhv_cmd_deactivate Hid Hhb Hfd Hev.
  destruct (BX.hd_deactivate lp H12 bco pool oo Hco Hoc Npg bcc Nbp Nbg bco Npg m st w t m' vr Hst HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & S1). unfold BX.OW.O_FLAGS in S1.
  refine (fin1 29 st l1 st' m' ltac:(apply inz; reflexivity) Hs Hin HV' (or_introl (csq_x _ (csq_op m m' _ HI)))). fs S1.
Qed.
Lemma nrow51 : rowq 51.
Proof.
  pre B. destruct (proj1 (proj2 (proj2 (proj2 (word3 _ _ Hst HQ Hw')))) Ho) as (B22 & Ipb). destruct (Par0 Ipb) as (j & Hj & Lj). pose proof (proj1 (proj2 (proj2 (proj1 (proj1 HI)))) (pbs_in S0 Ipb) _ Lj) as Lp.
  hdl 51 BS._bhv_cmd_parent_bit_clear BS.f_bhv_cmd_parent_bit_clear Hid Hhb Hfd Hev.
  assert (Pr : forall pb o, Mem.load Mint32 m pool (oo + 104) = Some (Vptr pb o) -> pb = pool /\ exists po, o = Ptrofs.repr po /\ 0 <= po <= 145312 /\ (po = oo \/ po + 608 <= oo \/ oo + 608 <= po)).
  { intros pb o L. pose proof (eq_trans (eq_sym L) Lp) as E. unfold slot_v in E. injection E as -> ->. split; [ reflexivity | ]. exists (j * OSZ). split; [ reflexivity | unfold OSZ, NSLOT in *; lia ]. }
  destruct (BX.hd_parent_bit_clear lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg m st w t m' vr Hst (bw_s _ _ _ _ _ B) HV (bw_o _ _ _ _ _ B) Hw Ho Pr Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & po & a & old & m1 & L1 & Hpo & _ & _ & _ & S1 & U).
  assert (E : po = j * OSZ).
  { pose proof (eq_trans (eq_sym L1) Lp) as E. unfold slot_v in E. assert (Q : Ptrofs.repr po = Ptrofs.repr (j * OSZ))
      by exact (f_equal (fun o => match o with Some (Vptr _ q) => q | _ => Ptrofs.zero end) E) (* congruence: 108 s *).
    apply (f_equal Ptrofs.unsigned) in Q. rewrite !Ptrofs.unsigned_repr in Q by (change Ptrofs.max_unsigned with 4294967295; unfold OSZ, NSLOT in *; lia). exact Q. }
  refine (fin0 51 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (csq_pb m m1 _ HI))).
  apply (fr_store _ _ _ _ _ _ _ S1). rewrite B22, E. cbn [size_chunk]. intros q Hq. split; [ reflexivity | exists j; split; [ exact Hj | lia ] ].
Qed.
Lemma nrow28 : rowq 28.
Proof.
  pre B. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (word3 _ _ Hst HQ Hw'))))) Ho) as Ck. pose proof (need28 _ _ Hst HQ Hw' Ho) as Ns.
  destruct (BX.sc_w st w Hst Hw Ho) as (c & n & Hc2 & _ & _). pose proof (ch_in _ c Ptrofs.zero Ck ltac:(rewrite <- HQ; exact Hc2)) as (Ic & Es0).
  hdl 28 BS._bhv_cmd_spawn_child BS.f_bhv_cmd_spawn_child Hid Hhb Hfd Hev.
  pose proof (Qch st w m t m' vr Hst HQ Hw' Ho HV Hev (proj1 HI) (proj2 HI)) as Cq.
  pose proof HV as ((b & Hsb & Hcm) & _). destruct (BX.st_facts st Hst) as (Hlen & _ & _ & l & Hls & _).
  pose proof (BX.succs_sc st w Hw Ho) as Es. rewrite Hls in Es. destruct (Nat.ltb _ _) eqn:Elt; [ discriminate Es | ]. apply Nat.ltb_ge in Elt. injection Es as Es.
  destruct (bw_s _ _ _ _ _ B (v_s st) b (v_i st + 2)%nat _ Hsb (in_map _ _ _ Hst) Hc2) as (va & Hl2 & Hia). cbn in Hia. destruct Hia as (bsc & Hbsc & ->).
  assert (L8 : Mem.loadv Mint32 m (Vptr b (Ptrofs.add (Ptrofs.repr (4 * Z.of_nat (v_i st))) (Ptrofs.repr 8))) = Some (Vptr bsc Ptrofs.zero))
    by (cbn [Mem.loadv]; rewrite ad8 by lia; exact Hl2).
  destruct (child_cst m b _ bsc c t m' vr Ic Hbsc Ns Es0 (proj1 HI) Hcm L8 Hev) as (m7 & C7 & K7 & Kb & -> & S7).
  pose proof (vm_kd lp pool bcc k0 m m7 st Hst Kb K7 HV) as V7.
  assert (R7 : fr (fun b0 _ => b0 = bcc) m7 m') by (apply (fr_store _ _ _ _ _ _ _ S7); intros q _; reflexivity).
  pose proof (cst_cu m7 m' (fr_impl _ _ _ _ (fun b0 z _ E => or_introl E) R7) C7) as C8.
  assert (Hin : In (BX.at_ st (v_s st) (v_i st + 3) (v_k st)) l) by (rewrite Es; left; reflexivity).
  refine (fin0 28 st l _ m' Hls Hin _ (conj C8 Cq)). clear - V7 Hsb S7 Hp Hcc. destruct st as [s0 i0 k1]. exact (vm_cur m7 m' s0 i0 k1 b _ V7 Hsb S7 (i0 + 3)%nat (add12 i0)).
Qed.
Lemma nrow30 : rowq 30.
Proof.
  pre B. hdl 30 BS._bhv_cmd_drop_to_floor BS.f_bhv_cmd_drop_to_floor Hid Hhb Hfd Hev.
  destruct (BX.hd_drop_to_floor lp H12 bco pool oo Hco Hoc Npg bcc Hcc Nbp Nbg bco Npg Hp m st w t m' vr Hst (cst_ff m (proj1 HI)) HV (bw_o _ _ _ _ _ B) Hw Ho Hev)
    as (l1 & st' & Hs & Hin & HV' & _ & -> & m1 & S1 & U).
  exact (fin0 30 st l1 st' m' Hs Hin HV' (csq_cu _ _ (pf_cu _ _ U) (dtf_csq m m1 S1 HI))).
Qed.
Theorem nrows : forall op, rowq op.
Proof.
  intros op. destruct (in_dec Z.eq_dec op ops3) as [I | N].
  2:{ intros m st w id hb fd t m' vr Hst HQ _ _ Hw Ho. exfalso. apply N. cbv beta in HQ. rewrite HQ in Hw. rewrite <- Ho. exact (proj1 (word3 st w Hst HQ Hw)). }
  assert (Bi : forall x, existsb (Z.eqb x) BX.brk_ops = true -> In x BX.brk_ops) by exact BX.brk_in.
  cbn [ops3 In] in I. repeat (destruct I as [<- | I]); [ .. | destruct I ].
  - exact (srow0 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1).
  - exact (srow14 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1).
  - exact (srow17 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1).
  - exact (srow42 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1).
  - exact (srow45 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1).
  - exact (srow12 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step1 inat).
  - exact (SM.srow16 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step2).
  - exact (SM.srow35 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step2).
  - exact (SM.srow39 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step2).
  - exact (SM.srow40 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step2).
  - exact (SM.srow47 lp H12 pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu ibw step2).
  - apply (ctl0 8 BS.f_bhv_cmd_begin_loop BS._bhv_cmd_begin_loop); [ discriminate | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - apply (ctl0 5 BS.f_bhv_cmd_begin_repeat BS._bhv_cmd_begin_repeat); [ discriminate | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - apply (ctl1 1 BS.f_bhv_cmd_delay BS._bhv_cmd_delay); [ apply Bi; reflexivity | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - apply (ctl1 6 BS.f_bhv_cmd_end_repeat BS._bhv_cmd_end_repeat); [ apply Bi; reflexivity | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - apply (ctl1 9 BS.f_bhv_cmd_end_loop BS._bhv_cmd_end_loop); [ apply Bi; reflexivity | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - apply (ctl1 10 BS.f_bhv_cmd_break BS._bhv_cmd_break); [ apply Bi; reflexivity | clear; unfold BX.ctl_handler; tauto | vm_compute; reflexivity | vm_compute; reflexivity ].
  - exact nrow13.
  - exact nrow15.
  - exact nrow20.
  - exact nrow31.
  - exact nrow33.
  - exact nrow43.
  - exact nrow50.
  - exact nrow29.
  - exact nrow53.
  - exact nrow51.
  - exact nrow28.
  - exact nrow30.
Qed.

Theorem script_runq : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> exists m3, ITx m3 /\ TAIL m3 m' /\ CQ m'.
Proof.
  intros t m' vr Ev. destruct (BX.vm_ok_Vo lp pool oo m0 k0 eq_refl Vk0) as (st & Hst & HV). pose proof HV as ((b0 & Sb0 & Lb0) & _).
  assert (Es : v_s st = S0).
  { pose proof Rn0 as R. unfold runs, ld32 in R. rewrite CM.load_eq in R.
    change (oo + O_CMD) with (oo + 460) in R. change (Mem.load Mint32 m0 pool (oo + 460) = Some (Vptr b0 (Ptrofs.repr (4 * Z.of_nat (v_i st))))) in Lb0.
    rewrite Lb0 in R. unfold sym_is in R. destruct (Genv.find_symbol G S0) as [bl|] eqn:SL0; [ | discriminate R ].
    apply Pos.eqb_eq in R. subst bl. exact (Genv.genv_vars_inj G _ _ Sb0 SL0). }
  assert (C0 : CSX m0).
  { split; [ | split; [ apply ListRel.lsr_refl | split; [ intros _ v L; exact L | split; [ split; [ intros X; exact (proj1 (Star0 X)) | intros _; split; [ intros ch d v _ L; exact L | intros b _ V; exact (conj V (fun o H => H)) ] ] | exact Gx0 ] ] ] ].
    constructor; [ apply Ple_refl | exact (hk_refl lp pool la PB no so rs k0 m0 Vr) | apply SurfSame.lk_r | exact Bw0 | exact (fun E => E) ]. }
  assert (I0 : forall m, fr (PRg pool k0) m0 m -> act_kept pool k0 m0 m -> IS (v_i st) m).
  { intros m R _. left. apply (csq_op m0 m); [ | exact (conj (conj C0 Sp0) CQ0) ]. refine (fr_impl _ _ _ _ _ R). intros b q _ (E & D). split; [ exact E | unfold OPd, OPd0, PXd; split; [ lia | split; intros _; lia ] ]. }
  destruct (SM.slot_run lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 S0 IS ISx icu (fun _ => itxq_cu) (fun _ m (H : ITxq m) => bw_o _ _ _ _ _ (itxq_bw m H)) ibw tab_s3 nrows
     m0 t m' vr st Ev Hst Es HV (bw_o _ _ _ _ _ Bw0) gv0 I0) as (st' & bF & le & m3 & t3 & le3 & m6 & out & Hst' & Es' & PO & HV' & XT & NF & RF).
  exists m3. destruct (itxq_r m3 PO) as (Po & C3). split; [ exact Po | split ]; [ exists st', bF, le, t3, le3, m6, out; exact (conj Es' (conj HV' (conj XT (conj NF RF)))) | ].
  pose proof (bw_o _ _ _ _ _ (itx_bw m3 Po)) as Cu3. pose proof (vo_vp m3 st' HV') as V3.
  apply (Qfr m6 m'); [ refine (fr_impl _ _ _ _ _ RF); intros b z _ ->; right; right; right; right; exact NF | ].
  apply (Qfr m3 m6); [ | exact C3 ]. refine (fr_impl _ _ _ _ _ (tail_q le m3 t3 le3 m6 out Cu3 V3 XT)). intros b z _ [(E & D) | (id & I & S)]; [ left; exact (conj E D) | ].
  right; right; right; left. exists id. split; [ right; apply in_or_app; right; exact I | exact S ].
Qed.
End CARRY.
Lemma carries_t : carries (fun _ => True).
Proof. split; [ | split ]; intros; exact I. Qed.
Theorem script_run : forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> exists m3, ITx m3 /\ TAIL m3 m'.
Proof.
  intros t m' vr Ev. destruct (script_runq (fun _ => True) carries_t I t m' vr Ev) as (m3 & A & B & _). exact (ex_intro _ m3 (conj A B)).
Qed.
Variables bnp bm : block.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Lnp : Mem.load Mint32 m0 bnp 0 = Some (Vptr PB no).
Hypothesis OBJ : obj_w G bm m0.
Hypothesis Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m0 pool (j * OSZ + O_CMD) = Some (Vptr b o).
Hypothesis Vm : exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km).
Hypothesis Vk : cam_ok lp PB no so m0.
Lemma hold_end : forall m', CONC m' -> LP.holdp G m0 ->
  LP.holdp G m' /\ HK m0 m' /\ LK m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v) /\ same_scr pool k0 m0 m' /\ LSR m0 m' /\ GX m'.
Proof.
  intros m' (K & L & S & X & X2) HH.
  assert (NR : forall id, In id [LIDS; BUDS; BOXS] -> runs G pool m0 k0 id = false).
  { intros id I. destruct (runs G pool m0 k0 id) eqn:E; [ | reflexivity ]. exfalso. 
    pose proof (proj1 (forallb_forall _ _) Oth id I) as Q. cbv beta in Q. rewrite (LU.runs_inj lp pool m0 k0 _ _ E Rn0), Pos.eqb_refl in Q. discriminate Q. }
  assert (NL := NR LIDS (or_introl eq_refl)). assert (NB := NR BUDS (or_intror (or_introl eq_refl))). assert (NX := NR BOXS (or_intror (or_intror (or_introl eq_refl)))).
  assert (SD : SDk lp pool k0 m0 m') by (eapply SurfSame.lk_sd; eassumption).
  split; [ | split; [ exact K | split; [ exact L | split; [ exact SD | split; [ | exact (conj S (conj X X2)) ] ] ] ] ].
  - refine (hold_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk NL NB m' K S SD _ HH). intros _ E. rewrite NX in E. discriminate E.
  - intros w. exact (view_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m0 Vr Vc Vm Vk NL NB m' w K S).
Qed.
(* every script but the pole; for the pole a push may have changed the base: PoleHold *)
Theorem script_holdq : pol S0 = false -> forall CQ, carries CQ -> CQ m0 -> forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> LP.holdp G m0 ->
  CQ m' /\ LP.holdp G m' /\ HK m0 m' /\ LK m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v) /\ same_scr pool k0 m0 m' /\ LSR m0 m' /\ GX m'.
Proof.
  intros Np CQ Qca Q0 t m' vr Ev H0. destruct (script_runq CQ Qca Q0 t m' vr Ev) as (m3 & [C | (X & _)] & T & Q); [ exact (conj Q (hold_end m' (core_tail m3 m' C T) H0)) | ].
  rewrite Np in X. discriminate X.
Qed.
Theorem script_hold : pol S0 = false -> forall t m' vr, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr -> LP.holdp G m0 ->
  LP.holdp G m' /\ HK m0 m' /\ LK m0 m' /\ SDk lp pool k0 m0 m' /\ (forall v, rd_view G m0 = Some v -> rd_view G m' = Some v) /\ same_scr pool k0 m0 m' /\ LSR m0 m' /\ GX m'.
Proof. intros Np t m' vr Ev H0. exact (proj2 (script_holdq Np _ carries_t I t m' vr Ev H0)). Qed.
End SCR.
