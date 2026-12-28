(* ====================================================================== *)
(* FullPool.v -- a spawn with the object pool FULL (GOAL 2 objects).      *)
(*                                                                        *)
(* The real allocate_object, when try_allocate_object finds the free list *)
(* empty, runs find_unimportant_object (the FIRST node of ring 12),       *)
(* unload_object on it, and try_allocate_object again.                    *)
(*  1. THE VICTIM IS HARMLESS, from obj_w as it stands: a ring-12 slot    *)
(*     runs an ObjCensus.live12 script (ow_dry12), and none of those is a *)
(*     special script, the red coin, the hidden star or Mario.  So no     *)
(*     partition surface names the victim, it is not usedObj in a pole /  *)
(*     cannon action, not coin #2 and not coin #2's parent.  And no       *)
(*     live12 script runs a spawning opcode, so at SPAWN_CHILD the victim *)
(*     is not the running object.                                         *)
(*  2. alloc_full: the whole call on the real bodies.  From a full pool a *)
(*     terminating run found ring 12 = k :: l, unloaded k, and handed k   *)
(*     out at the tail of the destination ring.                           *)
(* RING 12 EMPTY: the real code is `while (TRUE) {}`.  The console hangs; *)
(* here exec_stmt has no derivation (spin_none).  That is a hang on both  *)
(* sides, not a stuck state standing in for undefined behavior.           *)
(*  3. alloc_any: both cases in one shape (took): the free list's head,    *)
(*     or an eviction first.  Users: ObjMake / ObjOrigin / ObjChild (the   *)
(*     real spawn calls), SpawnRow (the ghost step).                       *)
(* The design this belongs to: docs/spawn-pool-plan.md.                   *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory
  Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs Events Errors.
From SM64.Generated Require graph_node spawn_object object_list_processor area math_util
  object_helpers behavior_data surface_load.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate.
From SM64.Proofs.WMotRRequiresA Require ObjSelf RenderAnim ObjLoop ObjCensus BhvVM SpawnOw
  UnloadObj UnloadOw UnloadSharp CapAudio AudioInv LsContract.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module RA := RenderAnim.
Module OH := SM64.Generated.object_helpers.
Module OW := ObjWorld.

(* ---------------------------------------------------------------------- *)
(* 1. The victim: ring 12's head.                                          *)
(* ---------------------------------------------------------------------- *)
Definition memi (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.

Lemma apart_in : forall l1 l2, forallb (fun s => negb (memi s l2)) l1 = true ->
  forall s, In s l1 -> In s l2 -> False.
Proof.
  intros l1 l2 H s H1 H2. pose proof (proj1 (forallb_forall _ _) H s H1) as A. cbv beta in A.
  apply negb_true_iff in A. unfold memi in A.
  assert (B : existsb (Pos.eqb s) l2 = true) by (apply existsb_exists; exists s; split; [ exact H2 | apply Pos.eqb_refl ]).
  rewrite B in A. discriminate A.
Qed.

Lemma l12_sp : forallb (fun s => negb (memi s OW.sp_scripts)) ObjCensus.live12 = true.
Proof. vm_compute. reflexivity. Qed.
Definition key3 : list ident := [OW.HSTARS; OW.REDS; OW.MARIOS].
Lemma l12_key : forallb (fun s => negb (memi s key3)) ObjCensus.live12 = true.
Proof. vm_compute. reflexivity. Qed.

(* no ring-12 script runs SPAWN_CHILD (28) or SPAWN_WATER_DROPLET (55) *)
Definition op_chk (l12 : list ident) (tab : list BhvVM.vst) : bool :=
  forallb (fun st => implb (memi (BhvVM.v_s st) l12)
                       (negb ((BhvVM.opc st =? 28) || (BhvVM.opc st =? 55)))) tab.
Lemma op_chk_ok : op_chk ObjCensus.live12 BhvVM.vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma op_chk_st : forall l12 tab, op_chk l12 tab = true ->
  forall st, In st tab -> BhvVM.opc st = 28 \/ BhvVM.opc st = 55 -> ~ In (BhvVM.v_s st) l12.
Proof.
  intros l12 tab H st Hst Ho Hin. pose proof (proj1 (forallb_forall _ _) H st Hst) as A. cbv beta in A.
  assert (B : memi (BhvVM.v_s st) l12 = true)
    by (apply existsb_exists; exists (BhvVM.v_s st); split; [ exact Hin | apply Pos.eqb_refl ]).
  rewrite B in A. destruct Ho as [E | E]; rewrite E in A; discriminate A.
Qed.
Theorem spawner_not12 : forall st, In st BhvVM.vm_tab -> BhvVM.opc st = 28 \/ BhvVM.opc st = 55 ->
  ~ In (BhvVM.v_s st) ObjCensus.live12.
Proof. exact (op_chk_st _ _ op_chk_ok). Qed.

Section VICTIM.
  Variables (ge : genv) (bm pool la fl gol gmo sdp gdi : block) (m : mem) (rs : list (list Z)) (fs : list Z).
  Hypothesis C : OW.ow_core ge pool la fl gol gmo sdp gdi bm m rs fs.
  Variable k : Z.
  (* a ring-12 slot's script; it outlives the unload, which keeps the cursor *)
  Hypothesis v12 : OW.script12_ok ge pool m k.
  Hypothesis Hk : 0 <= k < NSLOT.

  Lemma v_nsp : ~ OW.sp_vm ge pool m k.
  Proof.
    intros (st & _ & Hsp & ((b & Hb & Lb) & _)). destruct v12 as (id & b' & o & Hid & Hb' & L').
    rewrite Lb in L'. injection L' as Eb _. subst b'.
    rewrite (Genv.genv_vars_inj ge _ _ Hb Hb') in Hsp. exact (apart_in _ _ l12_sp id Hid Hsp).
  Qed.

  Lemma v_runs : forall id, In id key3 -> OW.runs ge pool m k id = false.
  Proof.
    intros id Hid. destruct (OW.runs ge pool m k id) eqn:R; [ exfalso | reflexivity ].
    destruct v12 as (id' & b & o & Hin & Hb & L). unfold OW.runs, OW.ld32 in R.
    rewrite OW.CM.load_eq, L in R. unfold OW.sym_is in R.
    destruct (Genv.find_symbol ge id) as [b'|] eqn:Es; [ | discriminate R ]. apply Pos.eqb_eq in R. subst b'.
    rewrite (Genv.genv_vars_inj ge _ _ Es Hb) in Hid. exact (apart_in _ _ l12_key id' Hin Hid).
  Qed.

  (* no listed surface names the victim *)
  Theorem victim_surf : SpawnOw.no_surf_at ge pool m k.
  Proof.
    intros P no so id bp z hd l0 o HP G1 G2 Hin Hs L W Hl Ho E.
    exact (v_nsp (proj2 (proj2 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C)) P no so id bp z hd l0 o k HP G1 G2 Hin Hs L W Hl Ho Hk E)).
  Qed.

  (* it is not the pole / cannon Mario is on *)
  Theorem victim_used : forall a, Mem.load Mint32 m bm 12 = Some (Vint a) ->
    In (Int.unsigned a) WMotRWorld.used_acts -> Mem.load Mint32 m bm WMotRWorld.USED_OFF <> Some (OW.slot_v pool k).
  Proof.
    intros a La Ha E. destruct (proj2 (OW.ow_tie _ _ _ _ _ _ _ _ _ _ _ _ C) a La Ha) as (j & Hj & Lj & Sj).
    rewrite E in Lj. pose proof (OW.slot_v_inj pool k j Hk Hj (SpawnOw.some_inj _ _ Lj)) as Ej.
    subst j. exact (v_nsp Sj).
  Qed.

  (* it is neither coin #2 nor coin #2's parent *)
  Theorem victim_coin : forall c, 0 <= c < NSLOT -> OW.coin2_at ge pool m c ->
    c <> k /\ Mem.load Mint32 m pool (c * OW.OSZ + OW.O_PARENT) <> Some (OW.slot_v pool k).
  Proof.
    intros c Hc (R & _ & _ & _ & _ & P).
    assert (N : c <> k).
    { intros ->. rewrite (v_runs OW.REDS ltac:(right; left; reflexivity)) in R. discriminate R. }
    split; [ exact N | intros E ].
    destruct P as [P | (j & x & Hj & P & Rj & _)]; rewrite E in P.
    - exact (N (eq_sym (OW.slot_v_inj pool k c Hk Hc (SpawnOw.some_inj _ _ P)))).
    - pose proof (OW.slot_v_inj pool k j Hk Hj (SpawnOw.some_inj _ _ P)) as Ej.
      subst j. rewrite (v_runs OW.HSTARS ltac:(left; reflexivity)) in Rj. discriminate Rj.
  Qed.

  (* it is neither Mario nor a hidden star *)
  Theorem victim_mario : Mem.load Mint32 m gmo 0 <> Some (OW.slot_v pool k).
  Proof.
    intros E. destruct (OW.ow_mvm _ _ _ _ _ _ _ _ _ _ _ _ C k Hk E) as (st & _ & Es & ((b & Hb & Lb) & _)).
    pose proof (v_runs OW.MARIOS ltac:(right; right; left; reflexivity)) as R.
    unfold OW.runs, OW.ld32 in R. rewrite OW.CM.load_eq, Lb in R. unfold OW.sym_is in R.
    rewrite Es in Hb. change OW.MARIOS with behavior_data._bhvMario in R.
    rewrite Hb, Pos.eqb_refl in R. discriminate R.
  Qed.
  Theorem victim_hstar : ~ OW.hsl_at ge pool m k.
  Proof. intros (R & _). rewrite (v_runs OW.HSTARS ltac:(left; reflexivity)) in R. discriminate R. Qed.
  Theorem victim_not_key : UnloadOw.not_key ge pool gmo m k.
  Proof.
    split; [ exact victim_mario | split; [ exact victim_hstar | ] ].
    intros H. exact (proj1 (victim_coin k Hk H) eq_refl).
  Qed.
  Theorem victim_fresh : (forall c, In c (concat rs) -> 0 <= c < NSLOT) -> SpawnOw.fresh_at ge pool bm m rs k.
  Proof.
    intros Rc. split; [ exact victim_surf | split; [ exact victim_used | ] ].
    intros c Hc Cc. exact (proj2 (victim_coin c (Rc c Hc) Cc)).
  Qed.
End VICTIM.

(* ---------------------------------------------------------------------- *)
(* 2. The two leaves: the endless loop, find_unimportant_object.           *)
(* ---------------------------------------------------------------------- *)
Lemma spin_none : forall ge e le m t le' m' out,
  exec_stmt function_entry2 ge e le m (Sloop Sskip Sskip) t le' m' out -> False.
Proof.
  intros ge e le m t le' m' out H. remember (Sloop Sskip Sskip) as s eqn:Es.
  induction H; inversion Es; subst; auto;
    repeat match goal with Hx : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hx end;
    repeat match goal with Ho : out_break_or_return _ _ |- _ => inv Ho end.
Qed.

Lemma sz_ok_on : ObjLoop.sz_ok (prog_comp_env SO.prog) SO._ObjectNode NODESZ = true.
Proof. vm_compute. reflexivity. Qed.

Section LEAF.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SO.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables pool la gol : block.
  Hypothesis Hpl : pool <> la.
  Hypothesis Hgol : Genv.find_symbol ge OH._gObjectLists = Some gol.

  Theorem fuo_ok : forall m rs t m' vr,
    rings m pool la = Some rs -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    eval_funcall function_entry2 ge m (Internal OH.f_find_unimportant_object) [] t m' vr ->
    m' = m /\ vr = match nth 12%nat rs [] with [] => Vint Int.zero | k :: _ => slot_v pool k end.
  Proof.
    intros m rs t m' vr Hr Lg H.
    apply fcall_inv0 in H as (le & le' & out & Hb & Hx & Hov); [ | reflexivity ].
    cbn in Hb. injection Hb as <-. cbn [fn_body OH.f_find_unimportant_object] in Hx.
    (* listHead = &gObjectLists[12] *)
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hne)].
    2:{ apply RA.seq_inv in H1 as [(ta & lea & ma & tb & _ & Hb) | (Ha & _)];
        [ apply RA.set_inv in Hb as (_ & _ & _ & _ & E) | apply RA.set_inv in Ha as (_ & _ & _ & _ & E) ]; contradiction. }
    apply RA.seq_inv in H1 as [(ta & lea & ma & tb & Ha & Hb) | (Ha & Hne)].
    2:{ apply RA.set_inv in Ha as (_ & _ & _ & _ & E); contradiction. }
    apply RA.set_inv in Ha as (v3 & E3 & -> & -> & _).
    destruct (RA.ev_gvar ge empty_env m _ OH._gObjectLists (tptr (Tstruct OH._ObjectNode noattr)) v3 Mint32 (PTree.gempty _ _) eq_refl E3) as (b & Hb0 & Hl).
    rewrite Hgol in Hb0. injection Hb0 as <-. cbn [Mem.loadv] in Hl. rewrite Ptrofs.unsigned_zero, Lg in Hl.
    injection Hl as <-. clear E3.
    apply RA.set_inv in Hb as (v & Ev & -> & -> & _).
    apply RA.ev_binop in Ev as (x1 & x2 & X1 & X2 & X3).
    apply RA.ev_temp in X1. rewrite PTree.gss in X1. injection X1 as <-.
    apply RA.ev_const in X2. subst x2. cbn [typeof] in X3.
    match type of X3 with sem_binary_operation _ _ _ ?T _ _ _ = _ =>
      assert (E : sem_binary_operation ge Oadd (Vptr la Ptrofs.zero) T (Vint (Int.repr 12)) tint m
                = Some (Vptr la (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr NODESZ) (Ptrofs.of_ints (Int.repr 12)))))) end.
    { rewrite <- (ObjLoop.sz_ok_lift _ _ _ _ sz_ok_on Hcs). reflexivity. }
    replace (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr NODESZ) (Ptrofs.of_ints (Int.repr 12))))
      with (Ptrofs.repr (hoff 12)) in E by (vm_compute; reflexivity).
    rewrite E in X3. injection X3 as <-. clear E.
    (* obj = listHead->next *)
    apply RA.seq_inv in H2 as [(tc & lec & mc & td & Hc & H4) | (Hc & Hne)].
    2:{ apply RA.set_inv in Hc as (_ & _ & _ & _ & E); contradiction. }
    apply (ldp_set ge _ _ _ _ _ _ _ _ _ _ _ O_NEXT (fo_onext ge Hcs)) in Hc as (b & o & v & Ly & Lv & -> & -> & _).
    rewrite PTree.gss in Ly. injection Ly as <- <-.
    pose proof (proj2 (proj1 (rings_iff pool m la rs Hpl) Hr) 12%nat ltac:(unfold NLIST; lia)) as (Ln & Hch & _).
    replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (hoff 12)) (Ptrofs.repr O_NEXT))) with (hoff 12 + O_NEXT) in Lv
      by (vm_compute; reflexivity).
    unfold ld32 in Ln. rewrite CM.load_eq, Lv in Ln. injection Ln as ->.
    (* if (listHead == obj) obj = NULL *)
    apply RA.seq_inv in H4 as [(te & lee & me & tf & Hi & Hret) | (Hi & Hne)].
    2:{ apply RA.if_inv in Hi as (vc & bc & _ & _ & Hi). destruct bc;
          [ apply RA.set_inv in Hi as (_ & _ & _ & _ & E) | apply RA.skip_inv in Hi as (_ & _ & E) ]; contradiction. }
    apply RA.if_inv in Hi as (vc & bc & Hcd & Hbc & Hi).
    apply RA.ev_binop in Hcd as (x1 & x2 & X1 & X2 & X3). cbn [typeof] in X3, Hbc.
    apply RA.ev_temp in X1. rewrite PTree.gso in X1 by RA.neq. rewrite PTree.gss in X1. injection X1 as <-.
    apply RA.ev_temp in X2. rewrite PTree.gss in X2. injection X2 as <-.
    apply RA.ret_inv in Hret as (-> & vz & Evz & ->).
    apply RA.ev_cast in Evz as (vy & Evy & Cy). apply RA.ev_temp in Evy. cbn [typeof] in Cy.
    cbn [outcome_result_value fn_return OH.f_find_unimportant_object typeof] in Hov. destruct Hov as (_ & Hov).
    destruct (nth 12%nat rs []) as [| k l] eqn:E12.
    - (* empty: the head points at itself *)
      assert (Eb : bc = true).
      { cbn [next_of] in X3. cbn in X3. unfold cmp_ptr in X3. cbn in X3.
        rewrite Ptrofs.eq_true in X3. destruct (eq_block la la) as [_ | X]; [ | congruence ].
        repeat match type of X3 with context [if ?c then _ else _] => destruct c end; cbn in X3; try discriminate X3.
        all: injection X3 as <-; cbn in Hbc; injection Hbc as <-; reflexivity. }
      subst bc. apply RA.set_inv in Hi as (vn & Evn & -> & -> & _).
      apply RA.ev_cast in Evn as (v1 & E1 & C1). apply RA.ev_const in E1. subst v1. cbn in C1. injection C1 as <-.
      rewrite PTree.gss in Evy. injection Evy as <-. cbn in Cy. injection Cy as <-. cbn in Hov. injection Hov as <-.
      split; reflexivity.
    - assert (Eb : bc = false).
      { cbn [next_of] in X3. unfold ObjRing.sv, slot_v in X3. cbn in X3. unfold cmp_ptr in X3. cbn in X3.
        destruct (eq_block la pool) as [X | _]; [ congruence | ].
        repeat match type of X3 with context [if ?c then _ else _] => destruct c end; cbn in X3; try discriminate X3.
        all: injection X3 as <-; cbn in Hbc; injection Hbc as <-; reflexivity. }
      subst bc. apply RA.skip_inv in Hi as (-> & -> & _).
      rewrite PTree.gss in Evy. injection Evy as <-. cbn [next_of] in Cy. unfold ObjRing.sv, slot_v in Cy.
      apply RA.cast_ptr_id in Cy. subst vz. apply RA.cast_ptr_id in Hov. subst vr. split; reflexivity.
  Qed.
End LEAF.

(* ---------------------------------------------------------------------- *)
(* 3. allocate_object's stores, from any temps that hold the new slot      *)
(*    (the second half of ObjCreate.alloc_ok, stated on its own).          *)
(* ---------------------------------------------------------------------- *)
Section TAIL.
  Variable ge : genv.
  Hypothesis Hcs : forall id co, (prog_comp_env SO.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Variables pool gB : block.
  Hypothesis Hpool : Genv.find_symbol ge ObjSelf.POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol ge ObjSelf.GCO = Some gB.
  Hypothesis Hmid : forall b fd, Genv.find_symbol ge SO._mtxf_identity = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal MU.f_mtxf_identity.

  Lemma ar1_tail : forall k le0 ma t le' m' out vr, 0 <= k < NSLOT -> le0 ! SO._obj = Some (slot_v pool k) ->
    exec_stmt function_entry2 ge empty_env le0 ma AR1 t le' m' out ->
    outcome_result_value out (fn_return SO.f_allocate_object) vr m' ->
    vr = slot_v pool k /\ Mem.unchanged_on (KP pool (k * OSZ)) ma m'
    /\ facts m' pool (k * OSZ) (slot_v pool k) alloc_facts.
  Proof.
    intros k le0 ma t le' m' out vr Hk Hx0 HR Hov.
    assert (Hce' : ObjSelf.cext ge CE) by exact Hcs.
    destruct (fxl_sound ge pool gB Hpool HgB CE Hce' SO._obj k Hk 5 AR1 [] _ _
                (fxl_ok CE SO._obj 5 AR1 [] ltac:(vm_compute; discriminate)) _ _ _ _ _ _ HR Hx0 (facts_nil _ _ _ _))
      as (le2 & m2 & t3 & H3 & Hx2 & HF2 & U2).
    rewrite AR1_split in H3.
    apply RA.seq_inv in H3 as [(t4 & le4 & m4 & t5 & HL & H5) | (HL & Hne)].
    2:{ destruct (zloop ge pool gB Hpool HgB CE Hce' SO._obj k Hk SO._i ltac:(RA.neq) RAW_ARR RAW_D
                    ltac:(vm_compute; reflexivity) eq_refl ltac:(vm_compute; reflexivity) _ _ _ _ _ _ _ HL Hx2 HF2)
          as (E' & _). contradiction. }
    destruct (zloop ge pool gB Hpool HgB CE Hce' SO._obj k Hk SO._i ltac:(RA.neq) RAW_ARR RAW_D
                ltac:(vm_compute; reflexivity) eq_refl ltac:(vm_compute; reflexivity) _ _ _ _ _ _ _ HL Hx2 HF2)
      as (_ & Hx4 & HF4 & U4).
    destruct (fxl_sound ge pool gB Hpool HgB CE Hce' SO._obj k Hk 16 AR2 (zeros RAW_D 80 ++ kill RAW_D 320 (ffacts CE SO._obj 5 AR1 [])) _ _
                (fxl_ok CE SO._obj 16 AR2 (zeros RAW_D 80 ++ kill RAW_D 320 (ffacts CE SO._obj 5 AR1 [])) ltac:(vm_compute; discriminate)) _ _ _ _ _ _ H5 Hx4 HF4)
      as (le6 & m6 & t6 & H6 & Hx6 & HF6 & U6).
    rewrite AR2_split in H6.
    (* mtxf_identity(obj->transform) *)
    apply RA.seq_inv in H6 as [(t7 & le7 & m7 & t8 & HC & H8) | (HC & Hne)];
      [ | apply RA.call_inv in HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E'); contradiction ].
    unfold MCALL in HC.
    apply RA.call_inv in HC as (tyargs2 & tyres2 & cc2 & vf2 & vargs2 & fd2 & vres2 & Hcf2 & Evf2 & Eal2 & Hff2 & _ & Hc7 & -> & _).
    cbn in Hcf2. injection Hcf2 as <- <- <-.
    match type of Evf2 with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
      destruct (RA.ev_fun ge empty_env _ _ _ ty vf2 (PTree.gempty _ _) eq_refl Evf2) as (bf7 & Hsf7 & ->) end.
    rewrite (Hmid bf7 fd2 Hsf7 Hff2) in Hc7.
    destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal2) as (ty1 & u & w & Ety & -> & Eu & Cu).
    injection Ety as <-.
    assert (Hu : u = Vptr pool (Ptrofs.add (Ptrofs.repr (k * OSZ)) (Ptrofs.repr TR_OFF))).
    { inv Eu.
      match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hl into Hl0 end.
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => rename Hd into Hd0 end.
      destruct (lad_at ge pool gB Hpool HgB CE Hce' SO._obj k _ _ _ _ _ _ TR_OFF Hx6 Hl0
                  ltac:(vm_compute; reflexivity)) as (-> & -> & ->).
      inv Hd0; cbn in *; try discriminate; reflexivity. }
    subst u. cbn [typeof] in Cu. rewrite sc_arr in Cu. injection Cu as <-.
    rewrite ObjSelf.ptrofs_add_repr in Hc7.
    pose proof (mtx_ok ge m6 pool (k * OSZ + TR_OFF) _ m7 _ ltac:(unfold TR_OFF, OSZ; lia)
                  ltac:(rewrite maxu32; unfold TR_OFF, OSZ, NSLOT in *; lia) Hc7) as U7.
    assert (HF7 : facts m7 pool (k * OSZ) (slot_v pool k) (kill TR_OFF 64 (ffacts CE SO._obj 16 AR2 (zeros RAW_D 80 ++ kill RAW_D 320 (ffacts CE SO._obj 5 AR1 []))))).
    { apply (facts_kill_unch m6 m7 pool (k * OSZ) _ _ TR_OFF 64); [ | exact HF6 ].
      apply (Mem.unchanged_on_implies _ _ _ _ U7). intros b z Hz _. exact Hz. }
    assert (U7' : Mem.unchanged_on (KP pool (k * OSZ)) m6 m7).
    { apply (Mem.unchanged_on_implies _ _ _ _ U7). intros b z Hz _. unfold KP, MF, TR_OFF, OSZ in *.
      destruct Hz as [Hz | [Hz | [Hz | [Hz | Hz]]]]; [ left; exact Hz | right; left; lia | right; right; lia
        | right; left; lia | right; left; lia ]. }
    destruct (fxl_sound ge pool gB Hpool HgB CE Hce' SO._obj k Hk 9 AR3 (kill TR_OFF 64 (ffacts CE SO._obj 16 AR2 (zeros RAW_D 80 ++ kill RAW_D 320 (ffacts CE SO._obj 5 AR1 [])))) _ _
                (fxl_ok CE SO._obj 9 AR3 (kill TR_OFF 64 (ffacts CE SO._obj 16 AR2 (zeros RAW_D 80 ++ kill RAW_D 320 (ffacts CE SO._obj 5 AR1 [])))) ltac:(vm_compute; discriminate)) _ _ _ _ _ _ H8 Hx6 HF7)
      as (le9 & m9 & t9 & H9 & Hx9 & HF9 & U9).
    rewrite AR3_ret in H9.
    apply RA.ret_inv in H9 as (-> & v9 & Ev9 & ->).
    apply RA.ev_temp in Ev9. rewrite Hx9 in Ev9. injection Ev9 as <-.
    cbn [outcome_result_value fn_return SO.f_allocate_object typeof] in Hov. destruct Hov as (_ & Hov).
    apply RA.cast_ptr_id in Hov. subst vr.
    assert (U : Mem.unchanged_on (KP pool (k * OSZ)) ma m9).
    { refine (Mem.unchanged_on_trans _ _ _ _ U2 (Mem.unchanged_on_trans _ _ _ _ U4
                (Mem.unchanged_on_trans _ _ _ _ U6 (Mem.unchanged_on_trans _ _ _ _ U7' U9)))). }
    exact (conj eq_refl (conj U HF9)).
  Qed.
End TAIL.

(* ---------------------------------------------------------------------- *)
(* 4. allocate_object from a full pool, on the real linked program.        *)
(* ---------------------------------------------------------------------- *)
Lemma dm_fuo : (prog_defmap OH.prog) ! SO._find_unimportant_object = Some (Gfun (Internal OH.f_find_unimportant_object)).
Proof. vm_compute. reflexivity. Qed.

Section FULL.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables pool la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
  Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgol : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.

  (* the call is an unload of ring 12's head k (at m, to m1), then an
     ordinary allocation from the one-slot free list [k] (m1 to m') *)
  Theorem alloc_full : forall m rs i t m' vr,
    rings m pool la = Some rs -> free_list m pool fl = Some [] -> NoDup (concat rs ++ []) ->
    gfx_ok G pool m -> (i < NLIST)%nat -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    AudioInv.AudioInv G m -> Ple (Genv.genv_next G) (Mem.nextblock m) ->
    eval_funcall function_entry2 G m (Internal SO.f_allocate_object)
      [Vptr la (Ptrofs.repr (hoff i))] t m' vr ->
    exists k l t1 m1 r, nth 12%nat rs [] = k :: l /\ 0 <= k < NSLOT /\ vr = slot_v pool k
      /\ eval_funcall function_entry2 G m (Internal SO.f_unload_object) [slot_v pool k] t1 m1 r
      /\ rings m1 pool la = Some (upd rs 12 l) /\ free_list m1 pool fl = Some [k] /\ gfx_ok G pool m1
      /\ AudioInv.AudioInv G m1 /\ Mem.load Mint16signed m1 pool (k * OSZ + O_FLAGS) = Some (Vint Int.zero)
      /\ Mem.unchanged_on (UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k) m m1
      /\ rings m' pool la = Some (upd (upd rs 12 l) i (nth i (upd rs 12 l) [] ++ [k]))
      /\ free_list m' pool fl = Some [] /\ gfx_ok G pool m'
      /\ Mem.unchanged_on (fun b z => AKEEP pool la fl bpg b z /\ KP pool (k * OSZ) b z) m1 m'
      /\ facts m' pool (k * OSZ) (slot_v pool k) alloc_facts.
  Proof.
    intros m rs i t m' vr Hr Hfl Hnd Hg Hi Lg HA HN H.
    assert (Hpl : pool <> la) by (apply (sym_ne lp _ _ _ _ Hp Hl); RA.neq).
    assert (Hpf : pool <> fl) by (apply (sym_ne lp _ _ _ _ Hp Hf); RA.neq).
    assert (Hpb : pool <> bpg) by (apply (sym_ne lp _ _ _ _ Hp Hb); RA.neq).
    assert (Hlf : la <> fl) by (apply (sym_ne lp _ _ _ _ Hl Hf); RA.neq).
    assert (Hlb : la <> bpg) by (apply (sym_ne lp _ _ _ _ Hl Hb); RA.neq).
    assert (Hfb : fl <> bpg) by (apply (sym_ne lp _ _ _ _ Hf Hb); RA.neq).
    assert (Hcs := cenv_of lp _ (linked12_LO_spawn_object lp H12)).
    destruct dm_gco as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (gB & HgB).
    pose proof (gfx_at_iff pool bpg Hpb G) as Ig.
    destruct (fcall_inv0 G SO.f_allocate_object m _ t m' vr eq_refl H) as (le & le' & out & Hbt & Hx & Hov).
    cbn in Hbt. injection Hbt as <-. cbn [fn_body SO.f_allocate_object] in Hx.
    (* the first try: NULL, memory kept *)
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & H1 & H2) | (H1 & Hne)].
    2:{ apply RA.seq_inv in H1 as [(ta & lea & ma & tb & _ & Hb1) | (Ha & _)];
        [ apply RA.set_inv in Hb1 as (_ & _ & _ & _ & E)
        | apply RA.call_inv in Ha as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E) ]; contradiction. }
    apply RA.seq_inv in H1 as [(ta & lea & ma & tb & Ha & Hb1) | (Ha & Hne)].
    2:{ apply RA.call_inv in Ha as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); contradiction. }
    apply RA.call_inv in Ha as (tyargs & tyres & cc & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hc & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    match type of Evf with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
      destruct (RA.ev_fun G empty_env _ _ _ ty vf (PTree.gempty _ _) eq_refl Evf) as (bf & Hsf & ->) end.
    rewrite (tao_fun lp H12 bf fd Hsf Hff) in Hc.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal) as (ta1 & tb1 & u1 & u2 & x1 & x2 & Ea2 & -> & Eva & Cca & Evb & Ccb).
    injection Ea2 as <- <-.
    apply RA.ev_temp in Eva. cbn in Eva. injection Eva as <-.
    cbn [typeof] in Cca. apply RA.cast_ptr_id in Cca. subst x1.
    rewrite (ev_gaddr _ _ _ _ _ _ _ _ Evb Hf) in Ccb. cbn [typeof] in Ccb. apply RA.cast_ptr_id in Ccb. subst x2.
    destruct (try_alloc_real lp H12 pool la fl bpg Hp Hl Hf Hb m rs [] i _ ma vres Hr Hfl Hnd Hg Hi Hc)
      as [(_ & -> & ->) | (k0 & fs' & E & _)]; [ | discriminate E ].
    clear Evf Eal Evb Hc Hff.
    apply RA.set_inv in Hb1 as (v & Hv & -> & -> & _).
    apply RA.ev_temp in Hv. cbn [set_opttemp] in Hv. rewrite PTree.gss in Hv. injection Hv as <-.
    cbn [set_opttemp] in H2.
    (* the pool-full branch *)
    assert (IFN : forall le0 m0 s t0 le2 m2 o2, le0 ! SO._obj = Some (Vint Int.zero) ->
      exec_stmt function_entry2 G empty_env le0 m0
        (Sifthenelse (Ebinop Oeq (Etempvar SO._obj (tptr OT)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) s Sskip)
        t0 le2 m2 o2 -> exec_stmt function_entry2 G empty_env le0 m0 s t0 le2 m2 o2).
    { intros le0 m0 s t0 le2 m2 o2 L0 Hif. apply RA.if_inv in Hif as (vc & bc & Hcd & Hbc & Hif).
      apply RA.ev_binop in Hcd as (y1 & y2 & Y1 & Y2 & Y3). cbn [typeof] in Y3, Hbc.
      apply RA.ev_temp in Y1. rewrite L0 in Y1. injection Y1 as <-.
      apply RA.ev_cast in Y2 as (w1 & W1 & W2). apply RA.ev_const in W1. subst w1. cbn in W2. injection W2 as <-.
      vm_compute in Y3. injection Y3 as <-. vm_compute in Hbc. injection Hbc as <-. exact Hif. }
    apply RA.seq_inv in H2 as [(tc & lec & mc & td & Hif & HR) | (Hif & Hne)].
    all: apply IFN in Hif; [ | apply PTree.gss ]; clear IFN.
    all: apply RA.seq_inv in Hif as [(t3 & le3 & m3 & t4 & H3 & H4) | (H3 & Hne3)].
    (* abnormal exits: none of these statements has one *)
    all: try solve [ exfalso; apply RA.seq_inv in H3 as [(tz & lez & mz & ty & _ & Hz) | (Hz & _)];
        [ apply RA.set_inv in Hz as (_ & _ & _ & _ & E)
        | apply RA.call_inv in Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E) ]; contradiction ].
    all: apply RA.seq_inv in H3 as [(t5 & le5 & m5 & t6 & H5 & H6) | (H5 & Hne5)];
      [ | exfalso; apply RA.call_inv in H5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); contradiction ].
    all: apply RA.call_inv in H5 as (tya & tyr & cc' & vf' & va' & fd' & vr' & Hcf' & Evf' & Eal' & Hff' & _ & Hc' & -> & _);
      cbn in Hcf'; injection Hcf' as <- <- <-;
      match type of Evf' with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
        destruct (RA.ev_fun G empty_env _ _ _ ty vf' (PTree.gempty _ _) eq_refl Evf') as (bf' & Hsf' & ->) end;
      rewrite (fun_res lp _ _ _ (linked12_LO_object_helpers lp H12) dm_fuo bf' fd' Hsf' Hff') in Hc';
      inversion Eal'; subst va'; clear Eal';
      destruct (fuo_ok G Hcs pool la gol Hpl Hgol m rs _ m5 vr' Hr Lg Hc') as (-> & Evr);
      apply RA.set_inv in H6 as (v & Hv & -> & -> & _);
      apply RA.ev_temp in Hv; cbn [set_opttemp] in Hv; rewrite PTree.gss in Hv; injection Hv as <-;
      cbn [set_opttemp] in H4;
      apply RA.if_inv in H4 as (vc & bc & Hcd & Hbc & H4);
      apply RA.ev_binop in Hcd as (y1 & y2 & Y1 & Y2 & Y3); cbn [typeof] in Y3, Hbc;
      apply RA.ev_temp in Y1; rewrite PTree.gss in Y1; injection Y1 as <-;
      apply RA.ev_cast in Y2 as (w1 & W1 & W2); apply RA.ev_const in W1; subst w1; cbn in W2; injection W2 as <-;
      destruct (nth 12%nat rs []) as [| k l] eqn:E12; subst vr';
      [ vm_compute in Y3; injection Y3 as <-; vm_compute in Hbc; injection Hbc as <-; exfalso; exact (spin_none _ _ _ _ _ _ _ _ H4)
      | unfold slot_v in Y3; rewrite (cmp_eq_null _ _ _ _ _ _ _ Y3 Hbc) in H4 ].
    (* unload_object(unimportantObj) *)
    all: apply RA.seq_inv in H4 as [(t7 & le7 & m7 & t8 & H7 & H8) | (H7 & Hne7)];
      [ | exfalso; apply RA.call_inv in H7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); contradiction ].
    all: apply RA.call_inv in H7 as (tyb & tyr2 & cc2 & vf2 & va2 & fd2 & vr2 & Hcf2 & Evf2 & Eal2 & Hff2 & _ & Hun & -> & _);
      cbn in Hcf2; injection Hcf2 as <- <- <-;
      match type of Evf2 with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
        destruct (RA.ev_fun G empty_env _ _ _ ty vf2 (PTree.gempty _ _) eq_refl Evf2) as (bf2 & Hsf2 & ->) end;
      rewrite (fun_res lp _ _ _ (linked12_LO_spawn_object lp H12) UnloadObj.dm_uo bf2 fd2 Hsf2 Hff2) in Hun;
      destruct (ObjLoop.exl1 _ _ _ _ _ _ _ Eal2) as (tyc & w & x & Ex & -> & Ew & Cw);
      injection Ex as <-;
      apply RA.ev_temp in Ew; rewrite PTree.gss in Ew; injection Ew as <-;
      cbn [typeof] in Cw; unfold slot_v in Cw; apply RA.cast_ptr_id in Cw; subst x; fold (slot_v pool k) in Hun;
      cbn [set_opttemp] in H8;
      destruct (UnloadSharp.unload_sharp_real lp H12 pool la fl bpg Hp Hl Hf Hb m rs [] 12 [] k l _ m7 vr2
                  Hr Hfl Hnd ltac:(unfold NLIST; lia) E12 Hg HA HN Hun) as (R7 & F7 & G7 & A7 & Z7 & U7);
      cbn [app] in R7;
      (assert (Hk : 0 <= k < NSLOT)
        by (pose proof (proj1 (free_list_iff pool m7 fl [k]) F7) as (_ & Hch & _); exact (proj1 Hch)));
      (assert (Hnd7 : NoDup (concat (upd rs 12 l) ++ [k]))).
    1, 3: assert (L12 : (12 < List.length rs)%nat)
        by (rewrite (proj1 (proj1 (rings_iff pool m la rs Hpl) Hr)); unfold NLIST; lia);
      exact (Permutation.Permutation_NoDup (Permutation.Permutation_sym (UnloadOw.perm_rs rs [] [] l 12 k L12 E12)) Hnd).
    (* the second try: pops k *)
    all: apply RA.seq_inv in H8 as [(t9 & le9 & m9 & t10 & H9 & H10) | (H9 & Hne9)];
      [ | exfalso; apply RA.seq_inv in H9 as [(tz & lez & mz & ty & _ & Hz) | (Hz & _)];
          [ apply RA.set_inv in Hz as (_ & _ & _ & _ & E)
          | apply RA.call_inv in Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E) ]; contradiction ].
    all: apply RA.skip_inv in H10 as (-> & -> & Eo); try contradiction.
    apply RA.seq_inv in H9 as [(tz & lez & mz & ty & Hz & Hy) | (Hz & Hnz)];
      [ | exfalso; apply RA.call_inv in Hz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E); contradiction ].
    apply RA.call_inv in Hz as (tyd & tyr3 & cc3 & vf3 & va3 & fd3 & vr3 & Hcf3 & Evf3 & Eal3 & Hff3 & _ & Hc3 & -> & _).
    cbn in Hcf3. injection Hcf3 as <- <- <-.
    match type of Evf3 with eval_expr _ _ _ _ (Evar _ ?ty) _ =>
      destruct (RA.ev_fun G empty_env _ _ _ ty vf3 (PTree.gempty _ _) eq_refl Evf3) as (bf3 & Hsf3 & ->) end.
    rewrite (tao_fun lp H12 bf3 fd3 Hsf3 Hff3) in Hc3.
    destruct (ObjLoop.exl2 _ _ _ _ _ _ _ _ Eal3) as (tc1 & td1 & p1 & p2 & q1 & q2 & Ea3 & -> & Evc & Ccc & Evd & Ccd).
    injection Ea3 as <- <-.
    apply RA.ev_temp in Evc. do 4 rewrite PTree.gso in Evc by RA.neq. rewrite PTree.gss in Evc. injection Evc as <-.
    cbn [typeof] in Ccc. apply RA.cast_ptr_id in Ccc. subst q1.
    rewrite (ev_gaddr _ _ _ _ _ _ _ _ Evd Hf) in Ccd. cbn [typeof] in Ccd. apply RA.cast_ptr_id in Ccd. subst q2.
    destruct (try_alloc_real lp H12 pool la fl bpg Hp Hl Hf Hb m7 _ [k] i _ mz vr3 R7 F7 Hnd7 G7 Hi Hc3)
      as [(E & _) | (k1 & fs1 & E & -> & R9 & F9 & G9 & U9)]; [ discriminate E | ].
    injection E as <- <-.
    apply RA.set_inv in Hy as (v & Hv & -> & -> & _).
    apply RA.ev_temp in Hv. cbn [set_opttemp] in Hv. rewrite PTree.gss in Hv. injection Hv as <-.
    (* the stores into k *)
    match type of HR with exec_stmt ?fe ?g ?e ?l0 ?mm _ ?tt ?l' ?mm' ?oo =>
      change (exec_stmt fe g e l0 mm AR1 tt l' mm' oo) in HR end.
    destruct (ar1_tail G Hcs pool gB Hp HgB
                (fun b fd => fun_res lp _ _ _ (linked12_LO_math lp H12) dm_mid b fd)
                k _ _ _ _ _ _ vr Hk (PTree.gss _ _ _) HR Hov) as (-> & U & HF).
    exists k, l. eexists _, m7, vr2.
    refine (conj eq_refl (conj Hk (conj eq_refl (conj Hun (conj R7 (conj F7 (conj G7 (conj A7 (conj Z7 (conj U7 _)))))))))).
    refine (conj _ (conj _ (conj _ (conj _ HF)))).
    - exact (rings_keep pool la (KP pool (k * OSZ)) (KP_rcell pool la fl bpg Hpl Hpf Hlf Hpb Hlb Hfb k Hk) (fun i0 => or_introl (not_eq_sym Hpl))
               _ m' _ Hpl U R9).
    - exact (free_keep pool fl (KP pool (k * OSZ)) (KP_rcell pool la fl bpg Hpl Hpf Hlf Hpb Hlb Hfb k Hk) (fun i0 => or_introl (not_eq_sym Hpf))
               _ m' _ U F9).
    - apply (proj2 (Ig m' Hb)). exact (gfx_keep pool bpg (KP pool (k * OSZ)) _ m' U (KP_gcell pool la fl bpg Hpl Hpf Hlf Hpb Hlb Hfb k Hk) (proj1 (Ig _ Hb) G9)).
    - exact (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U9 (fun b z Hz _ => proj1 Hz))
               (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => proj2 Hz))).
  Qed.

  (* the eviction: ring 12 loses its head k through the real unload_object *)
  Definition evict (m : mem) (rs : list (list Z)) (m1 : mem) (rs1 : list (list Z)) (k : Z) : Prop :=
    exists l t r, nth 12%nat rs [] = k :: l /\ rs1 = upd rs 12 l
      /\ eval_funcall function_entry2 G m (Internal SO.f_unload_object) [slot_v pool k] t m1 r
      /\ rings m1 pool la = Some rs1 /\ free_list m1 pool fl = Some [k] /\ gfx_ok G pool m1
      /\ AudioInv.AudioInv G m1 /\ Mem.load Mint16signed m1 pool (k * OSZ + O_FLAGS) = Some (Vint Int.zero)
      /\ Mem.unchanged_on (UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k) m m1.
  (* the slot handed out, and the memory it is popped from *)
  Definition took (m : mem) (rs : list (list Z)) (fs : list Z) (m1 : mem) (rs1 : list (list Z)) (k : Z) (fs1 : list Z) : Prop :=
    (fs = k :: fs1 /\ m1 = m /\ rs1 = rs) \/ (fs = [] /\ fs1 = [] /\ evict m rs m1 rs1 k).

  (* allocate_object, pool full or not *)
  Theorem alloc_any : forall m rs fs i t m' vr,
    rings m pool la = Some rs -> free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
    gfx_ok G pool m -> (i < NLIST)%nat -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    (fs = [] -> AudioInv.AudioInv G m /\ Ple (Genv.genv_next G) (Mem.nextblock m)) ->
    eval_funcall function_entry2 G m (Internal SO.f_allocate_object)
      [Vptr la (Ptrofs.repr (hoff i))] t m' vr ->
    exists m1 rs1 k fs1, took m rs fs m1 rs1 k fs1 /\ 0 <= k < NSLOT /\ vr = slot_v pool k
      /\ rings m' pool la = Some (upd rs1 i (nth i rs1 [] ++ [k]))
      /\ free_list m' pool fl = Some fs1 /\ gfx_ok G pool m'
      /\ Mem.unchanged_on (fun b z => AKEEP pool la fl bpg b z /\ KP pool (k * OSZ) b z) m1 m'
      /\ facts m' pool (k * OSZ) (slot_v pool k) alloc_facts.
  Proof.
    intros m rs fs i t m' vr Hr Hfl Hnd Hg Hi Lg HA H.
    destruct (alloc_real lp H12 pool la fl bpg Hp Hl Hf Hb m rs fs i t m' vr Hr Hfl Hnd Hg Hi H)
      as [E | (k & fs' & E & Hk & Ev & R & F & Gx & U & HF)].
    - subst fs. destruct (HA eq_refl) as (A1 & A2).
      destruct (alloc_full m rs i t m' vr Hr Hfl Hnd Hg Hi Lg A1 A2 H)
        as (k & l & t1 & m1 & r & E & Hk & Ev & X & R1 & F1 & G1 & A & Z1 & U1 & R & F & Gx & U & HF).
      exists m1, (upd rs 12 l), k, []. split; [ right | auto 10 ].
      split; [ reflexivity | split; [ reflexivity | ] ]. exists l, t1, r. auto 20.
    - exists m, rs, k, fs'. split; [ left; auto | auto 10 ].
  Qed.

  (* what an eviction keeps, in the allocation's own terms *)
  Lemma took_unch : forall m rs fs m1 rs1 k fs1, took m rs fs m1 rs1 k fs1 ->
    Mem.unchanged_on (fun b z => AKEEP pool la fl bpg b z /\ KP pool (k * OSZ) b z /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m1.
  Proof.
    intros m rs fs m1 rs1 k fs1 [(_ & -> & _) | (_ & _ & (l & t & r & _ & _ & _ & _ & _ & _ & _ & _ & U))];
      [ apply Mem.unchanged_on_refl | ].
    apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z ((A1 & A2) & A3 & A4) _.
    split; [ | split; [ exact A1 | split; [ exact A2 | exact A4 ] ] ].
    destruct A3 as [A3 | A3]; [ left; exact A3 | right ]. intros d n Hin.
    unfold UnloadSharp.UWL, UnloadSharp.W1L, UnloadSharp.W2L in Hin. cbn [app In] in Hin. unfold OSZ in *.
    repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]). destruct Hin.
  Qed.

  (* a block off the pool, the links and the sound state keeps its loads *)
  Lemma took_ld : forall m rs fs m1 rs1 k fs1 b ch z v, took m rs fs m1 rs1 k fs1 ->
    b <> pool -> b <> la -> b <> fl -> b <> bpg -> ~ LsContract.gblk G UnloadObj.ws_u b ->
    Mem.load ch m b z = Some v -> Mem.load ch m1 b z = Some v.
  Proof.
    intros m rs fs m1 rs1 k fs1 b ch z v [(_ & -> & _) | (_ & _ & (l & t & r & _ & _ & _ & _ & _ & _ & _ & _ & U))] N1 N2 N3 N4 N5 L;
      [ exact L | ].
    apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. intros i _.
    split; [ left; exact N1 | split; [ | split; [ | exact N5 ] ] ].
    - intros [(E & _) | (E & _)]; [ exact (N1 E) | exact (N4 E) ].
    - intros [(E & _) | [E | E]]; [ exact (N1 E) | exact (N2 E) | exact (N3 E) ].
  Qed.
End FULL.
