(* ===================================================================== *)
(* CtrCell (GOAL 2): what the surface loader's list surgery can hit, for   *)
(* ANY node counter (2026-12-25; toward ObjStep.ter_ctr_row).              *)
(*                                                                       *)
(* ter_ctr_row bounds gSurfacesAllocated only, and its premise says       *)
(* nothing on gSurfaceNodesAllocated.  A wild node counter puts the new   *)
(* node anywhere in the pools' block P (8 bytes from the node pool's      *)
(* start, modulo 2^32), even over a surface, so SurfLeaves.cell_run (n <  *)
(* 7000) does not apply.  What survives: cl, a set A of node addresses    *)
(* closed under `next`.  A pointer in a partition word or in the next     *)
(* word of an A node is an A node, or the running slot (pl, oc): a        *)
(* surface's `object` word can lie on a wild node's next word when the    *)
(* two pools differ by 4 mod 8, which no clause excludes.  The walk can   *)
(* then reach the slot's first word (type / flags), so that word is in    *)
(* the invariant too.  So every list store goes to P, the partition or    *)
(* that word: never to a named global other than the partition and the    *)
(* node counter.                                                          *)
(*  PROVED here: cell_ctr (add_surface_to_cell), add_ctr (add_surface),    *)
(*  asurf_ctr (alloc_surface: +1), read_ctr (read_surface_data: +0 or +1), *)
(*  nothing assumed on nodes, floats, positions or the transform.          *)
(*  cl_init gives cl from surf_obj_ok and "the slot's word 0 holds no      *)
(*  pointer" (type / flags; loop_pre's halfword store to flags gives it at *)
(*  the update's start, still to be carried to the native).                *)
(*  NEXT: load_object_surfaces (template SurfObj.surfaces_run, lst / verts *)
(*  dropped; surface->object = (pl, oc) is a good pointer), a frame-only   *)
(*  transform_object_vertices (cursor + blocks: SurfTov minus the floats), *)
(*  then load_object_collision_model.                                      *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfRead.
Import ListNotations.
Local Open Scope Z_scope.

Lemma cst_ptr : forall m v t1 a1 t2 a2 (K : val -> Prop), K v -> cst m v (Tpointer t1 a1) (Tpointer t2 a2) K.
Proof. intros. unfold cst. destruct v; cbn [sint isp orb]; try assumption; intros v' E; cbn in E; try discriminate E; injection E as <-; assumption. Qed.
(* pointer + anything stays in the block *)
Lemma bop_pp : forall ge m t1 t2 b o v (K : val -> Prop) ty, classify_add t1 t2 = add_case_pi ty Signed ->
  (forall o', K (Vptr b o')) -> bop ge m Oadd t1 t2 (Vptr b o) v K.
Proof.
  intros ge m t1 t2 b o v K ty C H. unfold bop. rewrite C.
  assert (G : forall r, sem_binary_operation ge Oadd (Vptr b o) t1 v t2 m = Some r -> K r).
  { intros r E. cbn [sem_binary_operation] in E. unfold sem_add in E. rewrite C in E. unfold sem_add_ptr_int in E.
    destruct v; try discriminate E; cbn in E; repeat match type of E with context [if ?c then _ else _] => destruct c end; try discriminate E; injection E as <-; apply H. }
  destruct v; try exact G. destruct (szT ty); [ apply H | exact G ].
Qed.

Section C.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (P : block) (no so : ptrofs).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bna bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
(* the running slot *)
Variables (pl : block) (oc : ptrofs).
Hypothesis Npl : pl <> P /\ pl <> bnp /\ pl <> bna /\ pl <> bdp.

Definition on8 (o : ptrofs) : Prop := (Ptrofs.unsigned o - Ptrofs.unsigned no) mod 8 = 0.
Definition gd (A : ptrofs -> Prop) (v : val) : Prop :=
  match v with Vptr b o => (b = P /\ A o) \/ (b = pl /\ o = oc) | _ => True end.
Record cl (A : ptrofs -> Prop) (m : mem) : Prop := {
  cl_8 : forall o, A o -> on8 o;
  cl_hd : forall z v, Mem.load Mint32 m bdp z = Some v -> gd A v;
  cl_nx : forall o v, A o -> Mem.load Mint32 m P (Ptrofs.unsigned o) = Some v -> gd A v;
  cl_sl : forall v, Mem.load Mint32 m pl (Ptrofs.unsigned oc) = Some v -> gd A v }.

(* the words cl reads *)
Definition cell (A : ptrofs -> Prop) (b : block) (z : Z) : Prop :=
  b = bdp \/ (b = P /\ exists o, A o /\ z = Ptrofs.unsigned o) \/ (b = pl /\ z = Ptrofs.unsigned oc).
(* a store cl survives: no pointer, a good one, or not at a cell *)
Definition oks (A : ptrofs -> Prop) (ch : memory_chunk) (b : block) (z : Z) (v : val) : Prop :=
  ch <> Mint32 /\ ch <> Many32 /\ ch <> Many64 \/ gd A v \/ ~ cell A b z.

Lemma store_gd : forall A m ch b z v m' b1 z1 w, Mem.store ch m b z v = Some m' -> oks A ch b z v -> cell A b1 z1 ->
  (forall w0, Mem.load Mint32 m b1 z1 = Some w0 -> gd A w0) -> Mem.load Mint32 m' b1 z1 = Some w -> gd A w.
Proof.
  intros A m ch b z v m' b1 z1 w S O C K L. destruct w as [ | | | | | bw ow ]; try exact I.
  edestruct Mem.load_pointer_store as [(Ev & CC & Eb & Ez) | D]; [ exact S | exact L | subst v b1 z1 | ].
  - destruct O as [(N1 & N2 & N3) | [G | N]]; [ | exact G | contradiction ]. destruct ch; cbn in CC; try contradiction; congruence.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S) in L by exact D. exact (K _ L).
Qed.
Lemma cl_store : forall A m ch b z v m', cl A m -> Mem.store ch m b z v = Some m' -> oks A ch b z v -> cl A m'.
Proof.
  intros A m ch b z v m' [H8 Hh Hn Hs] S O. constructor; [ exact H8 | | | ].
  - intros z1 w L. eapply (store_gd A _ _ _ _ _ _ _ _ _ S O); [ left; reflexivity | exact (Hh z1) | exact L ].
  - intros o w Ao L. eapply (store_gd A _ _ _ _ _ _ _ _ _ S O); [ right; left; eauto | exact (fun w0 => Hn o w0 Ao) | exact L ].
  - intros w L. eapply (store_gd A _ _ _ _ _ _ _ _ _ S O); [ right; right; auto | exact Hs | exact L ].
Qed.
Lemma cl_fr : forall A F m m', cl A m -> fr F m m' -> Mem.valid_block m P -> Mem.valid_block m bdp -> Mem.valid_block m pl ->
  (forall z, ~ F P z /\ ~ F bdp z) -> (forall z, Ptrofs.unsigned oc <= z < Ptrofs.unsigned oc + 4 -> ~ F pl z) -> cl A m'.
Proof.
  intros A F m m' [H8 Hh Hn Hs] R VP Vd Vl NF Nl. constructor; [ exact H8 | | | ].
  - intros z v L. rewrite (fr_load _ _ _ _ _ _ R Vd) in L; [ exact (Hh _ _ L) | intros i _; apply NF ].
  - intros o v Ao L. rewrite (fr_load _ _ _ _ _ _ R VP) in L; [ exact (Hn _ _ Ao L) | intros i _; apply NF ].
  - intros v L. rewrite (fr_load _ _ _ _ _ _ R Vl) in L; [ exact (Hs _ L) | intros i Hi; apply Nl; exact Hi ].
Qed.

(* the state gives cl: ObjWorld.surf_obj_ok's walks *)
Lemma cl_init : forall m, (forall z hd, Mem.load Mint32 m bdp z = Some hd -> exists l, OW.swalk P no m OW.SFUEL hd = Some l) ->
  (forall b o, Mem.load Mint32 m pl (Ptrofs.unsigned oc) <> Some (Vptr b o)) ->
  cl (fun o => exists f l, OW.swalk P no m f (Vptr P o) = Some l) m.
Proof.
  intros m H Hs.
  assert (G : forall f v l, OW.swalk P no m f v = Some l -> gd (fun o => exists f l, OW.swalk P no m f (Vptr P o) = Some l) v).
  { intros f v l W. destruct v as [ | | | | | b o ]; try exact I. left. destruct f; cbn [OW.swalk] in W; [ discriminate W | ].
    destruct (Pos.eqb b P && OW.in_np no (Ptrofs.unsigned o))%bool eqn:E; [ | discriminate W ].
    apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. subst b. split; [ reflexivity | ].
    exists (S f), l. cbn [OW.swalk]. rewrite Pos.eqb_refl, E2. exact W. }
  constructor.
  - intros o (f & l & W). destruct f; cbn [OW.swalk] in W; [ discriminate W | ].
    destruct (Pos.eqb P P && OW.in_np no (Ptrofs.unsigned o))%bool eqn:E; [ | discriminate W ].
    apply andb_prop in E as (_ & E2). unfold on8. apply (in_np_iff no ltac:(pose proof (lay no so LY); lia)) in E2 as (k & _ & Ek). rewrite Ek.
    replace (Ptrofs.unsigned no + 8 * k - Ptrofs.unsigned no) with (k * 8) by lia. apply Z.mod_mul. lia.
  - intros z v L. destruct (H z v L) as (l & W). exact (G _ _ _ W).
  - intros o v (f & l & W) L. destruct f; cbn [OW.swalk] in W; [ discriminate W | ].
    destruct (Pos.eqb P P && OW.in_np no (Ptrofs.unsigned o))%bool eqn:E; [ | discriminate W ].
    rewrite !CM.load_eq in W.
    assert (Eo : Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)) = Ptrofs.unsigned o)
      by (change (Ptrofs.repr FloorList.SN_NEXT) with Ptrofs.zero; rewrite Ptrofs.add_zero; reflexivity).
    rewrite Eo, L in W. destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))); [ | discriminate W ].
    destruct (OW.swalk P no m f v) as [l'|] eqn:W'; [ | discriminate W ]. exact (G _ _ _ W').
  - intros v L. destruct v; try exact I. exfalso. exact (Hs _ _ L).
Qed.

Lemma on8_padd : forall i, on8 (padd no (8 * i)).
Proof.
  intros i. unfold on8, padd. rewrite Ptrofs.unsigned_repr_eq. change Ptrofs.modulus with 4294967296.
  set (x := Ptrofs.unsigned no). rewrite (Z.mod_eq (x + 8 * i)) by lia.
  replace (x + 8 * i - 4294967296 * ((x + 8 * i) / 4294967296) - x) with ((i - 536870912 * ((x + 8 * i) / 4294967296)) * 8) by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma on8_4 : forall o o', on8 o -> on8 o' -> Ptrofs.unsigned (padd o 4) <> Ptrofs.unsigned o'.
Proof.
  intros o o' H H' E. unfold on8, padd in *. rewrite Ptrofs.unsigned_repr_eq in E. change Ptrofs.modulus with 4294967296 in E.
  rewrite Z.mod_eq in E by lia. apply Z.mod_divide in H, H'; try lia. destruct H as (p & H), H' as (q & H').
  assert (X : 8 * (p - q - 536870912 * ((Ptrofs.unsigned o + 4) / 4294967296)) = -4) by lia. lia.
Qed.
Lemma padd0 : forall o, padd o 0 = o.
Proof. intros. unfold padd. rewrite Z.add_0_r. apply Ptrofs.repr_unsigned. Qed.

(* what the list surgery writes *)
Definition Flst : reg := fun b z => b = P \/ b = bdp \/ b = bna \/ rng pl (Ptrofs.unsigned oc) 4 b z.

Hypothesis Fnode : is_fn ge SL._alloc_surface_node SL.f_alloc_surface_node.

Theorem node_ctr : forall A m t m' vr, cl A m -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) ->
  eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface_node) [] t m' vr ->
  exists o, vr = Vptr P o /\ on8 o /\ cl (fun x => A x \/ x = o) m' /\ fr Flst m m'.
Proof.
  intros A m t m' vr C L1 H. pose proof (Gl _ _ Sna) as Nna. pose proof (Gl _ _ Sdp) as Ndp.
  assert (Nnd : bna <> bdp) by exact (ne_sym ge _ _ _ _ Sna Sdp eq_refl).
  fstart SL.f_alloc_surface_node.
  stp. stp. stp. gl. evs. ldk. evs. stp. stp. gl. evs. intros n _. stp.
  destruct n as [ | i | | | | bb oo ]; evs; try (intros v Ev; discriminate Ev).
  set (o := padd no (8 * Int.signed i)). assert (O8 : on8 o) by apply on8_padd.
  stp. stp. stp. gl. evs. intros v2 _. stp. gl. split; [ reflexivity | ]. evs.
  apply bop_any; intros v3. apply cst_any; intros v4. intros m1 S1.
  stp. stp. split; [ reflexivity | ]. evs. intros m2 S2. rewrite padd0 in S2.
  assert (R : cl (fun x => A x \/ x = o) m2 /\ fr Flst m m2).
  { split.
    - assert (C1 : cl A m1).
      { eapply cl_store; [ exact C | exact S1 | ]. right. right. intros [E | [(E & _) | (E & _)]]; [ congruence | congruence | ]. destruct Npl as (_ & _ & N & _). congruence. }
      destruct C1 as [H8 Hh Hn Hs].
      assert (Up : forall v, gd A v -> gd (fun x => A x \/ x = o) v) by (intros [ | | | | | b0 o0 ]; try exact (fun x => x); intros [(E1 & E2) | E]; [ left; auto | right; exact E ]).
      constructor.
      + intros x [Ax | ->]; auto.
      + intros z v L. rewrite (Mem.load_store_other _ _ _ _ _ _ S2) in L by (left; congruence). exact (Up _ (Hh _ _ L)).
      + intros x v Ax L. destruct (Ptrofs.eq_dec x o) as [-> | Nx].
        * rewrite (Mem.load_store_same _ _ _ _ _ _ S2) in L. cbn [Val.load_result] in L. injection L as <-. exact I.
        * destruct Ax as [Ax | E]; [ | contradiction ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S2) in L; [ exact (Up _ (Hn _ _ Ax L)) | right ].
          cbn [size_chunk]. pose proof (H8 _ Ax) as X8. unfold on8 in X8, O8. apply Z.mod_divide in X8, O8; try lia.
          destruct X8 as (p & X8), O8 as (q & O8).
          assert (Ptrofs.unsigned x <> Ptrofs.unsigned o) by (intros E; apply Nx; rewrite <- (Ptrofs.repr_unsigned x), E; apply Ptrofs.repr_unsigned). lia.
      + intros v L. rewrite (Mem.load_store_other _ _ _ _ _ _ S2) in L by (left; destruct Npl; congruence). exact (Up _ (Hs _ L)).
    - eapply fr_trans; (eapply fr_store; [ eassumption | intros ? _; unfold Flst; auto ]). }
  clear S1 S2. repeat (stp; try (gl; evs; intros ? _)).
  all: try (apply bop_any; intro; apply cond_any); repeat stp.
  all: unfold Post; evs; exists o; auto.
Qed.

(* where the walk's `list` can point *)
Definition lg (A : ptrofs -> Prop) (w : val) : Prop := match w with Vptr b _ => b = bdp \/ gd A w | _ => True end.
Lemma lg_next : forall A m b x v, cl A m -> lg A (Vptr b x) -> Mem.load Mint32 m b (Ptrofs.unsigned x) = Some v -> gd A v.
Proof. intros A m b x v C [-> | [(-> & Ax) | (-> & ->)]] L; [ exact (cl_hd _ _ C _ _ L) | exact (cl_nx _ _ C _ _ Ax L) | exact (cl_sl _ _ C _ L) ]. Qed.
Lemma gd_lg : forall A v, gd A v -> lg A v.
Proof. intros A [ | | | | | b o ] H; try exact I. right. exact H. Qed.
Lemma lg_flst : forall A b x i, lg A (Vptr b x) -> Ptrofs.unsigned x <= i < Ptrofs.unsigned x + 4 -> Flst b i.
Proof. intros A b x i [-> | [(-> & _) | (-> & ->)]] Hi; unfold Flst, rng; auto. Qed.

(* whatever the unknown temps hold *)
Ltac anyw := repeat first [ progress anyv | match goal with |- forall _ : val, _ => intro end ]; evs.
(* step into a call whose result anyw has named *)
Ltac calw F m1 EV := let b := fresh "b" in let fd := fresh "fd" in let t := fresh "t" in let F1 := fresh "F1" in let F2 := fresh "F2" in
  intros m1 (b & fd & t & F1 & F2 & EV); rewrite (F _ _ F1 F2) in EV; clear F1 F2 b fd.
(* the slot's fields are not looked at: only known pointers are kept *)
Ltac skim := repeat first
  [ match goal with |- wp _ _ (Sset _ _) _ _ _ => sany end
  | match goal with |- wp _ _ (Sifthenelse _ _ _) _ _ _ => apply wp_if; [ assumption | ]; evs; anyw; apply cond_any end
  | stp ].

Theorem cell_ctr : forall A m t m' vr cx cz q, cl A m -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface_to_cell) [Vint (Int.repr 1); cx; cz; Vptr P q] t m' vr ->
  exists A', cl A' m' /\ (forall x, A x -> A' x) /\ fr Flst m m'.
Proof.
  intros A m t m' vr cx cz q C L1 H. pose proof (Gl _ _ Sdp) as Ndp.
  fstart SL.f_add_surface_to_cell.
  stp. stp. stp. callee Fnode m2 EV. apply (node_ctr A) in EV as (o & -> & O8 & C2 & F2); [ | assumption | assumption ].
  stp. set (A1 := fun x => A x \/ x = o) in *.
  apply wp_mid with (R := fun r L mm => r = Out_normal /\ cl A1 mm /\ fr Flst m mm /\
    lsub [ (SL._dynamic, Vint (Int.repr 1)); (SL._surface, Vptr P q); (SL._newNode, Vptr P o) ] L).
  { skim; try (split; [ reflexivity | split; [ exact C2 | split; [ exact F2 | known ] ] ]).
    all: try (split; [ reflexivity | ]; evs; anyw; intros m3 S3; split; [ reflexivity | split; [ | split; [ | known ] ] ];
      [ eapply cl_store; [ exact C2 | exact S3 | left; repeat split; discriminate ]
      | eapply fr_trans; [ exact F2 | eapply fr_store; [ exact S3 | intros; left; reflexivity ] ] ]). }
  intros r L mm (-> & C3 & F3 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L C2 F2 C.
  stp. stp. sany. sany. stp. stp. split; [ reflexivity | ]. evs. intros m4 S4.
  assert (C4 : cl A1 m4).
  { eapply cl_store; [ exact C3 | exact S4 | ]. right. right. intros [E | [(_ & x & Ax & E) | (E & _)]].
    - congruence.
    - exact (on8_4 o x O8 (cl_8 _ _ C3 _ Ax) E).
    - destruct Npl; congruence. }
  assert (F4 : fr Flst m m4) by (eapply fr_trans; [ exact F3 | eapply fr_store; [ exact S4 | intros; left; reflexivity ] ]).
  clear S4 C3 F3 mm.
  apply wp_mid with (R := fun r L mm => r = Out_normal /\ mm = m4 /\ exists w, lg A1 w /\
    lsub [ (SL._newNode, Vptr P o); (SL._list, w) ] L).
  { stp. stp. gl. repeat (evs; first [ eapply bop_pp; [ reflexivity | intro ] | intro ]). evs.
    split; [ reflexivity | split; [ reflexivity | ] ]. eexists. split; cycle 1; [ known | left; reflexivity ]. }
  intros r L mm (-> & -> & w0 & G0 & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
  apply wp_mid with (R := fun r L mm => r = Out_normal /\ mm = m4 /\ exists w, lg A1 w /\
    lsub [ (SL._newNode, Vptr P o); (SL._list, w) ] L).
  { apply wp_loop with (I := fun L mm => mm = m4 /\ exists w, lg A1 w /\ lsub [ (SL._newNode, Vptr P o); (SL._list, w) ] L).
    { split; [ reflexivity | ]. exists w0. split; [ exact G0 | known ]. }
    clear w0 G0. intros L mm (-> & w & G & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L.
    stp. stp. sany. apply wp_if; [ assumption | ]. evs. anyw. apply cond_any.
    2: { stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists w. split; [ exact G | known ]. }
    stp. stp. stp. sany. stp. sany. stp. sany. sany. stp. apply wp_if; [ assumption | ]. evs. anyw. apply cond_any.
    { stp. split; [ reflexivity | split; [ reflexivity | ] ]. exists w. split; [ exact G | known ]. }
    stp. stp. destruct w as [ | | | | | b x ]; evs; try exact I. intros vn Lv. rewrite padd0 in Lv.
    stp. split; [ reflexivity | ]. exists vn. split; [ exact (gd_lg _ _ (lg_next _ _ _ _ _ C4 G Lv)) | known ]. }
  intros r L mm (-> & -> & w & G & Sb). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L w0 G0.
  stp. stp. stp. destruct w as [ | | | | | b x ]; evs; try exact I. intros vn Lv. rewrite padd0 in Lv.
  pose proof (lg_next _ _ _ _ _ C4 G Lv) as Gv.
  stp. split; [ reflexivity | ]. evs. apply cst_ptr. intros m5 S5. rewrite padd0 in S5.
  stp. split; [ reflexivity | ]. evs. intros m6 S6. rewrite padd0 in S6. unfold Post; evs.
  exists A1. split; [ | split; [ intros; left; assumption | ] ].
  - eapply cl_store; [ eapply cl_store; [ exact C4 | exact S5 | right; left; exact Gv ] | exact S6 | right; left; left; split; [ reflexivity | right; reflexivity ] ].
  - eapply fr_trans; [ exact F4 | eapply fr_trans ].
    + eapply fr_store; [ exact S5 | intros; left; reflexivity ].
    + eapply fr_store; [ exact S6 | intros i Hi; exact (lg_flst _ _ _ _ G Hi) ].
Qed.

(* the list surgery so far, from m *)
Definition Lk (m mm : mem) : Prop := exists A, cl A mm /\ fr Flst m mm.
Lemma np_keep : forall m mm, fr Flst m mm -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 mm bnp 0 = Some (Vptr P no).
Proof.
  intros m mm F L. apply (fr_keep _ _ _ _ _ _ _ F L). pose proof (Gl _ _ Snp).
  pose proof (ne_sym ge _ _ _ _ Snp Sna eq_refl). pose proof (ne_sym ge _ _ _ _ Snp Sdp eq_refl).
  intros i _ [E | [E | [E | (E & _)]]]; try congruence. destruct Npl as (_ & N & _). congruence.
Qed.

(* the index leaves change nothing, whatever they are given *)
Lemma min_pure : forall m a b c t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_min_3) [a; b; c] t m' vr -> m' = m.
Proof. intros m a b c t m' vr H. fstart SL.f_min_3. skim; unfold Post; evs; try reflexivity; apply cst_any; reflexivity. Qed.
Lemma max_pure : forall m a b c t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_max_3) [a; b; c] t m' vr -> m' = m.
Proof. intros m a b c t m' vr H. fstart SL.f_max_3. skim; unfold Post; evs; try reflexivity; apply cst_any; reflexivity. Qed.
Lemma low_pure : forall m a t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_lower_cell_index) [a] t m' vr -> m' = m.
Proof. intros m a t m' vr H. fstart SL.f_lower_cell_index. skim; unfold Post; evs; try reflexivity; apply cst_any; reflexivity. Qed.
Lemma upp_pure : forall m a t m' vr, eval_funcall function_entry2 ge m (Internal SL.f_upper_cell_index) [a] t m' vr -> m' = m.
Proof. intros m a t m' vr H. fstart SL.f_upper_cell_index. skim; unfold Post; evs; try reflexivity; apply cst_any; reflexivity. Qed.

Hypothesis Fmin : is_fn ge SL._min_3 SL.f_min_3.
Hypothesis Fmax : is_fn ge SL._max_3 SL.f_max_3.
Hypothesis Flow : is_fn ge SL._lower_cell_index SL.f_lower_cell_index.
Hypothesis Fupp : is_fn ge SL._upper_cell_index SL.f_upper_cell_index.
Hypothesis Fcell : is_fn ge SL._add_surface_to_cell SL.f_add_surface_to_cell.

Theorem add_ctr : forall A m t m' vr q, cl A m -> Mem.load Mint32 m bnp 0 = Some (Vptr P no) ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface) [Vptr P q; Vint (Int.repr 1)] t m' vr -> Lk m m'.
Proof.
  intros A m t m' vr q C L1 H.
  fstart SL.f_add_surface.
  Ltac pcall F lem := repeat first [ sany | stp ]; anyw;
    let m2 := fresh "m2" in let EV := fresh "EV" in calw F m2 EV; apply lem in EV; subst m2.
  set (K := [ (SL._surface, Vptr P q); (SL._dynamic, Vint (Int.repr 1)) ]).
  do 2 pcall Fmin min_pure. do 2 pcall Fmax max_pure. pcall Flow low_pure. pcall Fupp upp_pure. pcall Flow low_pure. pcall Fupp upp_pure.
  repeat first [ sany | stp ].
  assert (K0 : Lk m m) by (exists A; split; [ exact C | apply fr_refl ]).
  apply wp_loop with (I := fun L mm => lsub K L /\ Lk m mm); [ split; [ unfold K; known | exact K0 ] | ].
  clear K0. intros L mm (Sb & KK). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold K.
  stp. apply wp_if; [ assumption | ]. evs. anyw. apply cond_any; stp; [ | unfold Post; evs; exact KK ].
  repeat first [ sany | stp ].
  apply wp_loop with (I := fun L mm => lsub K L /\ Lk m mm); [ split; [ unfold K; known | exact KK ] | ].
  clear KK mm. intros L mm (Sb & KK). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold K.
  stp. apply wp_if; [ assumption | ]. evs. anyw. apply cond_any; stp.
  - stp. anyw. destruct KK as (A2 & C2 & F2). calw Fcell m2 EV.
    apply (cell_ctr A2) in EV as (A3 & C3 & _ & F3); [ | exact C2 | exact (np_keep _ _ F2 L1) ].
    sany. split; [ unfold K; known | exists A3; split; [ exact C3 | eapply fr_trans; eassumption ] ].
  - sany. split; [ unfold K; known | exact KK ].
Qed.

(* ---- read_surface_data: at most one surface, and the counter with it ---- *)
Variables bsp bsa : block.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Nps : pl <> bsa.
Definition Fsrf : reg := fun b z => b = P \/ b = bsa.
Definition Rk (A : ptrofs -> Prop) (m : mem) (a : Z) (mm : mem) : Prop :=
  cl A mm /\ fr Fsrf m mm /\ Mem.load Mint32 mm bsa 0 = Some (Vint (Int.repr a)).
Lemma rk_store : forall A m a mm ch z v m', Rk A m a mm -> Mem.store ch mm P z v = Some m' ->
  oks A ch P z v -> Rk A m a m'.
Proof.
  intros A m a mm ch z v m' (C & F & L) S O. split; [ exact (cl_store _ _ _ _ _ _ _ C S O) | split ].
  - eapply fr_trans; [ exact F | eapply fr_store; [ exact S | intros; left; reflexivity ] ].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; exact (Gl _ _ Ssa) ].
Qed.
(* a store into a surface of a halfword / byte / float / NULL *)
Ltac rks K := let mk := fresh "mk" in let S := fresh "S" in let K' := fresh "K" in intros mk S;
  first [ pose proof (rk_store _ _ _ _ _ _ _ _ K S ltac:(left; repeat split; discriminate)) as K'
        | pose proof (rk_store _ _ _ _ _ _ _ _ K S ltac:(right; left; exact I)) as K' ]; clear S K; rename K' into K; evs.

Theorem asurf_ctr : forall A m t m' vr a, cl A m -> Mem.load Mint32 m bsp 0 = Some (Vptr P so) ->
  Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_alloc_surface) [] t m' vr -> (exists q, vr = Vptr P q) /\ Rk A m (a + 1) m'.
Proof.
  intros A m t m' vr a C L1 L2 H.
  fstart SL.f_alloc_surface.
  stp. stp. stp. gl. evs. ldk. evs. stp. stp. gl. evs. ldk. evs. stp. match goal with |- context [(SL._surface, Vptr P ?x)] => set (q := x) end.
  stp. stp. stp. gl. evs. ldk. evs. stp. gl. split; [ reflexivity | ]. evs. intros m1 S1. ofs S1.
  assert (K1 : Rk A m (a + 1) m1).
  { split; [ | split ].
    - eapply cl_store; [ exact C | exact S1 | right; left; exact I ].
    - eapply fr_store; [ exact S1 | intros; right; reflexivity ].
    - rewrite (Mem.load_store_same _ _ _ _ _ _ S1). cbn [Val.load_result]. rewrite add_repr. reflexivity. }
  clear S1. clearbody q.
  skim; do 5 (skim; split; [ reflexivity | ]; evs; anyw; rks K1); skim; unfold Post; evs;
    (split; [ eexists; reflexivity | exact K1 ]).
Qed.

Hypothesis Fas : is_fn ge SL._alloc_surface SL.f_alloc_surface.
(* sqrtf changes no memory (docs/TRUST.md 3.5) *)
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.

Theorem read_ctr : forall A m t m' vr a v1 v2, cl A m -> Mem.load Mint32 m bsp 0 = Some (Vptr P so) ->
  Mem.load Mint32 m bsa 0 = Some (Vint (Int.repr a)) ->
  eval_funcall function_entry2 ge m (Internal SL.f_read_surface_data) [v1; v2] t m' vr ->
  (vr = Vint (Int.repr 0) /\ m' = m) \/ ((exists q, vr = Vptr P q) /\ Rk A m (a + 1) m').
Proof.
  intros A m t m' vr a v1 v2 C L1 L2 H.
  fstart SL.f_read_surface_data.
  Ltac strt := repeat match goal with |- wp _ _ (Sset _ _) _ _ _ => sany | |- wp _ _ (Ssequence _ _) _ _ _ => stp end.
  Ltac nop m := strt; match goal with |- wp ?g ?e ?s ?Q' ?L0 ?m0 =>
      let X := fresh "X" in assert (X : wp g e s (fun r L mm => r = Out_normal /\ mm = m /\ lsub [] L) L0 m0);
      [ | apply (wp_impl _ _ _ _ _ _ _ X); clear X ] end;
    [ skim; (split; [ reflexivity | split; [ reflexivity | intros ? ? N; discriminate N ] ])
    | let r := fresh "r" in let L := fresh "L" in let mm := fresh "mm" in let Sb := fresh "Sb" in
      intros r L mm (-> & -> & Sb); cbv beta iota; apply (wp_weak _ _ _ _ _ _ _ Sb); clear Sb L ].
  strt. stp. anyw. intros m2 EV. apply Hsq in EV. subst m2.
  do 4 nop m. strt. apply wp_if; [ assumption | ]. evs. anyw. apply cond_any.
  { repeat stp. unfold Post; evs. left. split; reflexivity. }
  stp. strt. stp. callee Fas m2 EV. apply (asurf_ctr A m _ m2 _ a C L1 L2) in EV as ((q & ->) & K1).
  stp. Ltac sf K1 := strt; stp; (split; [ reflexivity | ]); evs; anyw; rks K1.
  do 9 sf K1. do 6 sf K1.
  repeat stp. unfold Post; evs. right. split; [ eexists; reflexivity | exact K1 ].
Qed.
End C.
