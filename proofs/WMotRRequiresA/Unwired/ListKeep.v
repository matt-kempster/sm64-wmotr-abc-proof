(* ======================================================================= *)
(* ListKeep.v -- who keeps ObjLists.lists_ok (which scripts a ring holds).  *)
(*   lists_step  a step whose rings hold old slots with their script word,  *)
(*               or slots that run a calm script of that ring: a spawn (the *)
(*               new slot, an evicted one gone) and the unload              *)
(*   lists_vm    the slot whose script the VM moved (ObjLists.vm_list)      *)
(*   lists_sv    a step that keeps HoldSame.SV (the stages' stores)         *)
(*   kid_calm    SPAWN_CHILD (28) from a calm script: the child is calm,    *)
(*               and create_object puts it in its own list, never ring 0    *)
(* OPEN: the real unload_deactivated_objects and the natives' create_object *)
(* must still give lists_step's premise (rings after the call: the unload's *)
(* outer_inv, ObjOrigin.origin_real).  SPAWN_WATER_DROPLET (55) is run by no *)
(* live script (SpawnRow).                                                  *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus BhvVM ObjMake ObjLoop.
From SM64.Proofs.WMotRRequiresA.Unwired Require HoldSame ObjLists.
Import ListNotations.
Local Open Scope Z_scope.
Module OL := ObjLists.
Module OW := ObjWorld.
Module OLP := object_list_processor.

(* over a list variable: see ObjLists.runs_g *)
Lemma lists_g_step : forall lv (ge : genv) m m' pool la gmo rs rs', Genv.find_symbol ge OLP._gObjectPool = Some pool -> Genv.find_symbol ge OLP._gObjectListArray = Some la ->
  Genv.find_symbol ge OLP._gMarioObject = Some gmo -> OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs' ->
  nth 0 rs' [] = nth 0 rs [] -> Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0 ->
  (forall L k, In L OL.nt_rings -> In k (nth L rs' []) ->
     (In k (nth L rs []) /\ Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD)) \/ OL.runs_g lv ge pool m' L k) ->
  OL.lists_g lv ge m -> OL.lists_g lv ge m'.
Proof.
  intros lv ge m m' pool la gmo rs rs' Sp Sl Sg R R' E0 Em H (p1 & l1 & g1 & rs1 & E1 & E2 & E3 & R1 & (km & Ek & Lk) & W).
  rewrite Sp in E1. injection E1 as <-. rewrite Sl in E2. injection E2 as <-. rewrite Sg in E3. injection E3 as <-. rewrite R in R1. injection R1 as <-.
  exists pool, la, gmo, rs'. do 4 (split; [ assumption | ]). split; [ exists km; split; [ rewrite E0; exact Ek | rewrite Em; exact Lk ] | ].
  intros L k HL Hk. destruct (H L k HL Hk) as [(I & C) | X]; [ | exact X ]. destruct (W L k HL I) as (id & b & o & A & B & S & Ld).
  exists id, b, o. rewrite C. exact (conj A (conj B (conj S Ld))).
Qed.
Definition lists_step := lists_g_step OL.calm.

(* the running slot after VM steps: st0 -> st, one of his family (OL.Qlist) *)
Theorem lists_vm : forall (ge : genv) pool m' L k s0 st b o, OL.Qlist s0 st -> ObjCensus.list_of s0 = Z.of_nat L ->
  Genv.find_symbol ge (BhvVM.v_s st) = Some b -> Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b o) -> OL.runs_in ge pool m' L k.
Proof.
  intros ge pool m' L k s0 st b o (A & B) E S Ld. exists (BhvVM.v_s st), b, o. split; [ exact A | ]. split; [ rewrite B; exact E | exact (conj S Ld) ].
Qed.

Theorem lists_sv : forall lp pool la m m', Genv.find_symbol (lp_ge lp) OLP._gObjectPool = Some pool -> Genv.find_symbol (lp_ge lp) OLP._gObjectListArray = Some la ->
  HoldSame.SV lp pool m m' -> OL.lists_ok (lp_ge lp) m -> OL.lists_ok (lp_ge lp) m'.
Proof.
  intros lp pool la m m' Hp Hl S. apply OL.lists_g_same.
  - intros p1 l1 E1 E2. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-. exact (HoldSame.rings_same lp pool la Hl m m' (HoldSame.sv_sv0 lp pool m m' S)).
  - intros gmo Sg. apply (HoldSame.sv_g _ _ _ _ S OLP._gMarioObject gmo); [ unfold HoldSame.vids; cbn; tauto | exact Sg ].
  - intros p1 k E1 _. rewrite Hp in E1. injection E1 as <-. apply (proj1 (HoldSame.sv_p _ _ _ _ S)). apply HoldSame.prb_ok. vm_compute. reflexivity.
Qed.

(* the children of the script command SPAWN_CHILD, over the VM table *)
Definition kid_chk (lv : list ident) (tab : list BhvVM.vst) : bool :=
  forallb (fun st => implb ((BhvVM.opc st =? 28) && OL.mem_i (BhvVM.v_s st) lv)
    match nth_error (BhvVM.words (BhvVM.v_s st)) (BhvVM.v_i st + 2) with
    | Some (Init_addrof c _) => OL.mem_i c lv && negb (ObjCensus.list_of c =? 0)
        && match nth_error (BhvVM.words c) 0 with Some (Init_int32 n) => ObjMake.bhv_list n =? ObjCensus.list_of c | _ => false end
    | _ => false end) tab.
Lemma kid_chk_ok : kid_chk OL.calm BhvVM.vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kid_g : forall lv tab, kid_chk lv tab = true -> forall st c o n, In st tab -> In (BhvVM.v_s st) lv -> BhvVM.opc st = 28 ->
  nth_error (BhvVM.words (BhvVM.v_s st)) (BhvVM.v_i st + 2) = Some (Init_addrof c o) -> nth_error (BhvVM.words c) 0 = Some (Init_int32 n) ->
  In c lv /\ ObjCensus.list_of c <> 0 /\ ObjMake.bhv_list n = ObjCensus.list_of c.
Proof.
  intros lv tab H st c o n I Il Eo Ec En. unfold kid_chk in H. rewrite forallb_forall in H. specialize (H st I). cbv beta in H.
  apply OL.mem_i_in in Il. rewrite Il, Eo, Ec, En in H. cbn [Z.eqb Pos.eqb andb implb] in H. apply andb_prop in H as (H & C). apply andb_prop in H as (A & B).
  apply OL.mem_i_in in A. apply negb_true_iff, Z.eqb_neq in B. apply Z.eqb_eq in C. exact (conj A (conj B C)).
Qed.
Definition kid_calm := kid_g OL.calm BhvVM.vm_tab kid_chk_ok.
