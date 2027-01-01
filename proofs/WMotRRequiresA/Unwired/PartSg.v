(* PartSg.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- one row of Mario's particle table keeps SlotGfx.SG: MarioPart's  *)
(* walk of spawn_particle with SpawnWalk.SKeep on, Mario's own slot the running one (PW has its prevObj).                                    *)
(*   row_model   the row's model is an id of LOADED                                                                                         *)
(*   part_sg     with MarioPart.part_step, what MarioTurn's spawn stage needs to carry SG beside its P3                                     *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld RenderAnim Tabs ParticleBits MarioTurn MarioRow MarioPart.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx SgWalk.
Import ListNotations.
Local Open Scope Z_scope.
Module MT := MarioTurn.
Module MR := MarioRow.
Module MP := MarioPart.
Module RA := RenderAnim.
Module SG := SgWalk.
Local Existing Instance SgWalk.sk_l | 0.
Definition pS : list (ident * nat * list ak) := Eval vm_compute in SG.mk MP.ptab1.
Lemma pS_ok : forallb (SG.entS MP.PW (SG.tofS MP.PW pS)) pS = true. Proof. vm_compute. reflexivity. Qed.
Lemma pS_find : a_find MP.SPP (SG.tofS MP.PW pS) = Some [any; AK KMat; AB]. Proof. vm_compute. reflexivity. Qed.

Lemma e4 : MT.E4 = MR.fldE OLP._model tuchar. Proof. reflexivity. Qed.
Definition row_m (i : Z) : bool := existsb (fun c : Z * init_data => (fst c =? 16 * i + 8) && match snd c with
  | Init_int8 n => existsb (fun z => (0 <=? z) && (z <? 256) && Int.eq (cast_int_int I16 Signed (Int.zero_ext 8 n)) (Int.repr z)) ModelIds.LOADED | _ => false end) (Tabs.cells 0 (gvar_init OLP.v_sParticleTypes)).
Lemma rows_m : forallb (fun n => row_m (Z.of_nat n)) (seq 0 18) = true. Proof. vm_compute. reflexivity. Qed.
Theorem row_model : forall ge m vs, (forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co) -> TABS ge m -> MT.ROW ge m vs ->
  exists a z bv, vs = [a; Vint (Int.repr z); bv] /\ In z ModelIds.LOADED /\ 0 <= z < 256.
Proof.
  intros ge m vs Hcm T (le & i & v3 & v4 & v5 & Hi & I & _ & E4 & _ & Ea). unfold MT.NI in Hi. rewrite e4 in E4.
  apply (MR.fld_ev ge Hcm _ m i _ _ v4 Mint8unsigned 8) in E4 as (b & Sb & L); [ | intros ms ->; reflexivity | reflexivity | lia | lia | rewrite PTree.gso by RA.neq; exact I ].
  pose proof (proj1 (forallb_forall _ _) rows_m (Z.to_nat i) ltac:(apply in_seq; lia)) as Q. cbv beta in Q. rewrite Z2Nat.id in Q by lia. unfold row_m in Q.
  apply existsb_exists in Q as ((o & d) & Ic & Q). cbn [fst snd] in Q. apply andb_prop in Q as (Q1 & Q). apply Z.eqb_eq in Q1. subst o.
  destruct d as [n | | | | | | | ]; try discriminate Q. apply existsb_exists in Q as (z & Iz & Q). apply andb_prop in Q as (Q & Qe). apply andb_prop in Q as (Q0 & Q1).
  apply Z.leb_le in Q0. apply Z.ltb_lt in Q1. apply Int.same_if_eq in Qe. rewrite <- (proj2 MR.pt_in) in Ic.
  pose proof (Tabs.tabs_cell ge m _ b _ _ T (proj1 MR.pt_in) Sb Ic) as Lc. cbn [Tabs.cell_val] in Lc. rewrite L in Lc. injection Lc as ->.
  unfold MT.ARGS, MT.ATYS in Ea. cbn in Ea. inv Ea. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end. match goal with Q : eval_exprlist _ _ _ _ _ _ _ |- _ => inv Q end.
  match goal with Q : eval_expr _ _ _ _ (Etempvar OLP._t'4 _) _ |- _ => apply RA.ev_temp in Q; rewrite PTree.gso in Q by RA.neq; rewrite PTree.gss in Q; injection Q as <- end.
  match goal with Q : sem_cast (Vint (Int.zero_ext 8 n)) _ _ _ = Some _ |- _ => cbn -[Int.zero_ext cast_int_int] in Q; injection Q as <- end.
  do 3 eexists. split; [ rewrite <- Qe; reflexivity | split; [ exact Iz | lia ] ].
Qed.

Section PART.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool gB la fl bpg gol gmo ln tb : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hm : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Sn : Genv.find_symbol G SlotGfx.LGN = Some ln.
Hypothesis St : Genv.find_symbol G SlotGfx.LGT = Some tb.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Variable rs : list (list Z).
Hypothesis Hcm : forall id co, (prog_comp_env OLP.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Theorem part_sg : forall bf fd m vs t m' vr, Genv.find_symbol G MP.SPP = Some bf -> Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd ->
  SpW lp pool gB la fl gol k0 rs m -> MP.ROWA lp vs -> MT.ROW G m vs -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k0) ->
  eval_funcall function_entry2 G m fd vs t m' vr -> SlotGfx.SG G m -> SlotGfx.SG G m'.
Proof.
  intros bf fd m vs t m' vr Sf Ff P (a & b & s & bs & -> & Is & Ss) Rw Mo Ev S0.
  destruct (row_model G m _ Hcm (i_tb _ _ _ _ _ _ _ _ _ (j_l (SK := None) _ _ _ _ _ _ _ _ _ _ _ m (proj2 P))) Rw) as (a' & z & bv & E & Iz & Rz). injection E as <- -> <-.
  pose proof (SG.tofS_sem lp H12 Hsq pool gB la fl bpg gol ln tb Hp HgB Hl Hf Hb Hgl Sn St k0 Hk0 (Mem.nextblock m) (proj1 P) (trk k0 rs) (nth 9 rs []) (nth 4 rs []) (trk0 k0 rs) MP.PW MP.PW_ok pS pS_ok
    MP.SPP _ pS_find bf fd Sf Ff) as W.
  refine (proj2 (proj2 (SG.sem_sg lp pool gB la fl gol ln tb Hp Sn St k0 (Mem.nextblock m) (proj1 P) (trk k0 rs) (nth 9 rs []) (nth 4 rs []) MP.PW fd _ _ W m _ t m' vr Ev _ (proj2 P) _ S0))).
  - constructor; [ exact I | constructor; [ exists ModelIds.LOADED, z; auto | constructor; [ exists s, bs; auto | constructor ] ] ].
  - intros g k Sg Hk L. right. rewrite Hm in Sg. injection Sg as <-. rewrite Mo in L. split; [ | exists (104, 224); split; [ unfold MP.PW; cbn [In]; tauto | cbn [fst snd]; lia ] ].
    assert (X : Ptrofs.repr (k0 * OW.OSZ) = Ptrofs.repr (k * OW.OSZ)) by (unfold OW.slot_v in L; congruence). clear L. rename X into L. apply (f_equal Ptrofs.unsigned) in L. change OW.OSZ with 608 in L. change OW.NSLOT with 240 in *. rewrite !Ptrofs.unsigned_repr in L by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.
End PART.
