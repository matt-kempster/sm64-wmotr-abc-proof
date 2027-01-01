(* SpawnOwn.v (unwired: SlotGfx.SG through the natives that spawn) -- the running slot's children, sharedChild and prevObj through *)
(* LinkWalk's table of spawning natives: SpawnWalk's walk at W = WD.                                                              *)
(*   dtab      the bodies of ltab that pass; dtab_lost: the others                                                                *)
(*   own_kept  what a call of one leaves alone: those cells of the running slot, and children and sharedChild of a tracked slot   *)
(* Not here: the fresh slot (SpawnShc.origin_shc), a slot of list 12 that is neither, and Mario's prevObj (SpawnWalk.Dq leaves it *)
(* out of a tracked slot's cells, for the flame's native).                                                                        *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Definition WD : list (Z * Z) := [(16, 24); (108, 112)].
Lemma WD_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) WD = true. Proof. reflexivity. Qed.
Fixpoint shr (n : nat) (T : list (ident * nat * list ak)) : list (ident * nat * list ak) := match n with O => T | S n => shr n (filter (w_ent_ok WD (tof T)) T) end.
Definition dtab : list (ident * nat * list ak) := Eval vm_compute in shr 12 ltab.
Lemma dtab_ok : forallb (w_ent_ok WD (tof dtab)) dtab = true. Proof. vm_compute. reflexivity. Qed.
Lemma dtab_lost : (List.length ltab, List.length dtab, map string_of_ident (filter (fun f => negb (existsb (Pos.eqb f) (map (fun c => fst (fst c)) dtab))) (map (fun c => fst (fst c)) ltab)))
  = (37%nat, 35%nat, ["cur_obj_set_model"; "exclamation_box_act_1"]%string).
Proof. vm_compute. reflexivity. Qed.
Section OWN.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Theorem own_kept : forall f ks b fd m vargs t m' vr, a_find f (tof dtab) = Some ks -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd vargs t m' vr -> Forall2 (akw lp pool gB k0 nb0 Q WD) ks vargs -> WInv lp pool gB la fl gol k0 nb0 Q L9 L4 m -> Mem.valid_block m pool ->
    WInv lp pool gB la fl gol k0 nb0 Q L9 L4 m'
    /\ (forall d, d = 16 \/ d = 20 \/ d = 108 -> Mem.load Mint32 m' pool (k0 * OW.OSZ + d) = Mem.load Mint32 m pool (k0 * OW.OSZ + d))
    /\ (forall j d, Q j -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
  Proof.
    intros f ks b fd m vargs t m' vr Af Hs Hff Ev Ha I Vp.
    destruct (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ WD WD_ok dtab dtab_ok f ks Af b fd Hs Hff m vargs t m' vr Ev Ha I) as (I' & (_ & U & _) & _).
    split; [ exact I' | split ].
    - intros d D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp). intros i Hi. cbn [size_chunk] in Hi. split; [ reflexivity | right ].
      destruct D as [-> | [-> | ->]]; [ exists (16, 24) | exists (16, 24) | exists (108, 112) ]; (split; [ unfold WD; cbn [In]; tauto | cbn [fst snd]; lia ]).
    - intros j d Qj Hj D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp). intros i Hi. cbn [size_chunk] in Hi. split; [ reflexivity | left ].
      exists j, (i - j * OW.OSZ). split; [ exact Qj | split; [ exact Hj | split; [ unfold Dq; lia | lia ] ] ].
  Qed.
End OWN.
