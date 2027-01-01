(* SlotGfx.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- what drawing reads of a pool slot, kept by     *)
(* the object code: children (byte 16), sharedChild (20), prevObj (108).                                                       *)
(*   tab_d     ObjFrame.self_tab_n walked with sharedChild and prevObj protected too: 154 of its 157 bodies pass (tab_d_lost)  *)
(*   SG        the clause: children NULL; sharedChild NULL or the entry gLoadedGraphNodes has now for an id of LOADED;         *)
(*             Mario's prevObj NULL (PrevNull.prev_null)                                                                        *)
(*   sg_keep   a step that leaves the three cells, gMarioObject, and the table and its pointer keeps SG                        *)
(*   sg_self   so does every body of tab_d, run on any slot                                                                    *)
(*   sg_mdl    so does a store of a loaded entry into a sharedChild: what the five writers do (ModelIds.sites_ok: their id)    *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_helpers obj_behaviors behavior_script.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame.
From SM64.Proofs.WMotRRequiresA Require BehaviorScripts ObjWorld.
From SM64.Generated Require object_list_processor area.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import SlotGfxTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds PrevNull.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module MI := ModelIds.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Section SG.
Variable G : genv.
Definition LGN : ident := area._gLoadedGraphNodes.
Definition LGT : ident := area._D_8033A160.
Lemma lgn_eq : LGN = MI.LGN. Proof. vm_compute. reflexivity. Qed.
(* NULL, or what gLoadedGraphNodes[z] holds, z loaded *)
Definition node_ok (m : mem) (v : val) : Prop := v = Vint Int.zero \/ exists tb z, Genv.find_symbol G LGT = Some tb /\ In z MI.LOADED /\ Mem.load Mint32 m tb (4 * z) = Some v.
Record SG (m : mem) : Prop := {
  sg_tab : forall b tb, Genv.find_symbol G LGN = Some b -> Genv.find_symbol G LGT = Some tb -> Mem.load Mint32 m b 0 = Some (Vptr tb Ptrofs.zero);
  sg_chd : forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m pool (k * OW.OSZ + 16) = Some (Vint Int.zero);
  sg_shc : forall pool k, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> exists v, Mem.load Mint32 m pool (k * OW.OSZ + 20) = Some v /\ node_ok m v;
  sg_prv : PrevNull.prev_null G m }.
Definition same (m m' : mem) (b : block) (z : Z) : Prop := Mem.load Mint32 m' b z = Mem.load Mint32 m b z.
Lemma node_keep : forall m m' v, (forall tb z, Genv.find_symbol G LGT = Some tb -> In z MI.LOADED -> same m m' tb (4 * z)) -> node_ok m v -> node_ok m' v.
Proof. intros m m' v K [E | (tb & z & S & I & L)]; [ left; exact E | right; exists tb, z; split; [ exact S | split; [ exact I | rewrite (K tb z S I); exact L ] ] ]. Qed.
Theorem sg_keep : forall m m',
  (forall b, Genv.find_symbol G LGN = Some b -> same m m' b 0) -> (forall tb z, Genv.find_symbol G LGT = Some tb -> In z MI.LOADED -> same m m' tb (4 * z)) ->
  (forall b, Genv.find_symbol G OLP._gMarioObject = Some b -> same m m' b 0) ->
  (forall pool k d, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> d = 16 \/ d = 20 \/ d = 108 -> same m m' pool (k * OW.OSZ + d)) ->
  SG m -> SG m'.
Proof.
  unfold same. intros m m' K1 K2 K3 K4 [T C H P]. constructor.
  - intros b tb S1 S2. rewrite (K1 b S1). exact (T b tb S1 S2).
  - intros pool k S Hk. rewrite (K4 pool k 16 S Hk ltac:(auto)). exact (C pool k S Hk).
  - intros pool k S Hk. destruct (H pool k S Hk) as (v & L & N). exists v. split; [ rewrite (K4 pool k 20 S Hk ltac:(auto)); exact L | exact (node_keep m m' v K2 N) ].
  - intros pool gmo k S1 S2 Hk E. rewrite (K3 gmo S2) in E. change PrevNull.O_PREV with 108. rewrite (K4 pool k 108 S1 Hk ltac:(auto)). exact (P pool gmo k S1 S2 Hk E).
Qed.
(* a writer's store: slot k's sharedChild becomes an entry *)
Theorem sg_mdl : forall m m' pool k v, Genv.find_symbol G OLP._gObjectPool = Some pool -> 0 <= k < OW.NSLOT -> node_ok m v ->
  Mem.store Mint32 m pool (k * OW.OSZ + 20) v = Some m' -> SG m -> SG m'.
Proof.
  intros m m' pool k v Sp Hk N St S0.
  assert (Gn : forall id b z, id <> OLP._gObjectPool -> Genv.find_symbol G id = Some b -> same m m' b z).
  { intros id b z Ne S. unfold same. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (Genv.global_addresses_distinct G Ne S Sp). }
  assert (KT : forall tb z, Genv.find_symbol G LGT = Some tb -> In z MI.LOADED -> same m m' tb (4 * z)) by (intros tb z S _; exact (Gn LGT tb _ ltac:(vm_compute; discriminate) S)).
  assert (KP : forall j d, d = 16 \/ d = 108 \/ (d = 20 /\ j <> k) -> same m m' pool (j * OW.OSZ + d)).
  { intros j d D. unfold same. apply (Mem.load_store_other _ _ _ _ _ _ St). right. cbn [size_chunk]. unfold OW.OSZ. lia. }
  destruct S0 as [T C H P]. constructor.
  - intros b tb S1 S2. rewrite (Gn LGN b 0 ltac:(vm_compute; discriminate) S1). exact (T b tb S1 S2).
  - intros p j S Hj. rewrite Sp in S. injection S as <-. rewrite (KP j 16 ltac:(auto)). exact (C pool j Sp Hj).
  - intros p j S Hj. rewrite Sp in S. injection S as <-. destruct (Z.eq_dec j k) as [-> | Ne].
    + exists v. split; [ | exact (node_keep m m' v KT N) ]. rewrite (Mem.load_store_same _ _ _ _ _ _ St).
      destruct N as [-> | (tb & z & _ & _ & L)]; [ reflexivity | f_equal ].
      pose proof (Mem.load_type _ _ _ _ _ L) as E. destruct v; try (destruct E; fail); reflexivity.
    + destruct (H pool j Sp Hj) as (w & L & Nw). exists w. split; [ rewrite (KP j 20 ltac:(auto)); exact L | exact (node_keep m m' w KT Nw) ].
  - intros p gmo j S1 S2 Hj E. rewrite Sp in S1. injection S1 as <-. rewrite (Gn OLP._gMarioObject gmo 0 ltac:(vm_compute; discriminate) S2) in E.
    change PrevNull.O_PREV with 108. rewrite (KP j 108 ltac:(auto)). exact (P pool gmo j Sp S2 Hj E).
Qed.
End SG.

Section SELFK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Theorem sg_self : forall pool gB kc fid i b fd m t m' vres, Genv.find_symbol G POOL = Some pool -> Genv.find_symbol G GCO = Some gB -> (forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) -> 0 <= kc < OW.NSLOT ->
  In (fid, i, []) tab_d -> Genv.find_symbol G fid = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vres -> Mem.load Mint32 m gB 0 = Some (OW.slot_v pool kc) -> SG G m -> SG G m'.
Proof.
  intros pool gB kc fid i b fd m t m' vres Sp Sg Vg0 Hkc Hin Hs Hff Hev Hc S0.
  assert (Ho : Ptrofs.unsigned (Ptrofs.repr (kc * OW.OSZ)) = kc * OW.OSZ) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Hro : Ptrofs.unsigned (Ptrofs.repr (kc * OW.OSZ)) + ObjFrame.OSZ <= Ptrofs.max_unsigned) by (rewrite Ho; change Ptrofs.max_unsigned with 4294967295; change ObjFrame.OSZ with 608; unfold OW.OSZ, OW.NSLOT in *; lia).
  pose proof (Vg0 _ _ Sp) as Vp. pose proof (Vg0 _ _ Sg) as Vg.
  pose proof (obj_body_frame_x lp H12 Hsq pool gB (Ptrofs.repr (kc * OW.OSZ)) Sp Sg Hro (Some allow_n) XBd (Mem.nextblock m) tab_d tab_d_ok
    fid i [] b fd m [] t m' vres Hin Hs Hff Hev (Forall2_nil _) Hc) as U.
  assert (GVm : GV (Some allow_n) G (Mem.nextblock m) pool gB m).
  { split; [ exact Vp | ]. intros x [-> | (_ & Hlt & _)]; [ exact Vg | exact Hlt ]. }
  specialize (U GVm). clear GVm.
  assert (Kg : forall id x z, mem_i id allow_n = false -> id <> POOL -> Genv.find_symbol G id = Some x -> same m m' x z).
  { intros id x z Na Ne Sx. unfold same. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vg0 _ _ Sx)).
    intros j _. right. right. split; [ exact (Genv.global_addresses_distinct G Ne Sx Sp) | split; [ exact (Vg0 _ _ Sx) | ] ].
    intros (y & Iy & Sy). pose proof (Genv.genv_vars_inj G _ _ Sx Sy) as E. subst y.
    assert (T : mem_i id allow_n = true) by (unfold mem_i; apply existsb_exists; exists id; split; [ exact Iy | apply Pos.eqb_refl ]). congruence. }
  assert (Kp : forall k d, 0 <= k < OW.NSLOT -> d = 16 \/ d = 20 \/ d = 108 -> same m m' pool (k * OW.OSZ + d)).
  { intros k d Hk D. unfold same. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp). intros j Hj. cbn [size_chunk] in Hj. left. split; [ reflexivity | ].
    unfold own, obad. rewrite Ho. change ObjFrame.OSZ with OW.OSZ. destruct (Z.eq_dec k kc) as [-> | Ne]; [ right | left; unfold OW.OSZ in *; lia ].
    destruct D as [-> | [-> | ->]]; [ exists (4, 20) | exists (20, 24) | exists (108, 112) ]; (split; [ unfold XBd, XBn; cbn [In]; tauto | cbn [fst snd]; lia ]). }
  refine (sg_keep G m m' _ _ _ _ S0).
  - intros x Sx. exact (Kg LGN x 0 ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) Sx).
  - intros x z Sx _. exact (Kg LGT x _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) Sx).
  - intros x Sx. exact (Kg OLP._gMarioObject x 0 ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) Sx).
  - intros p k d S Hk D. change OLP._gObjectPool with POOL in S. rewrite Sp in S. injection S as <-. exact (Kp k d Hk D).
Qed.
End SELFK.
