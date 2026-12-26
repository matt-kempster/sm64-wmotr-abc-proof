(* ===================================================================== *)
(* CtrLid (GOAL 2, toward ObjStep.ter_ctr_row; Unwired): the cannon lid.    *)
(*   LSt        what the lid's load needs at the call: CtrObj.Kc, valid     *)
(*              globals, a number at the slot's first half (NodeTy.node24), *)
(*              the lid mesh and collisionData = it (CollPin.coll_set),     *)
(*              and the walk invariant (LinkBox.linv_of)                    *)
(*   lst_rel    LSt survives any walk step (LInv and LRel)                  *)
(*   lid_nat_ctr  the lid's init and loop natives keep LSt, so the counter  *)
(*   lid_load_ctr the load moves the counter by at most 2 (0 in a time stop) *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require surface_load object_list_processor area behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require ObjWorld WMotRLevel ObjKit ObjTable.
From SM64.Proofs.WMotRRequiresA Require Import ObjSelf.
From SM64.Proofs.WMotRRequiresA Require Unwired.LinkWalk Unwired.LinkBox Unwired.NodeTy.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf Unwired.SurfVerts Unwired.SurfObj Unwired.SurfLocm
  Unwired.CtrCell Unwired.CtrObj Unwired.CtrLocm Unwired.CtrBox.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Module OW := ObjWorld.
Module LW := LinkWalk.
Module LB := LinkBox.

Definition lid_nat : list ident :=
  [Ctypesdefs.ident_of_string "bhv_cannon_closed_init"; Ctypesdefs.ident_of_string "bhv_cannon_closed_loop"]%string.
Lemma lid_nat_ter : forallb (fun f => existsb (Pos.eqb f) LB.ter_nat) lid_nat = true.
Proof. vm_compute. reflexivity. Qed.

Section LID.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables (P : block) (no so : ptrofs).
  Variables bnp bsp bna bsa bdp bco : block.
  Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
  Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
  Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
  Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
  Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
  Hypothesis Sco : Genv.find_symbol G SL._gCurrentObject = Some bco.
  Variables (Ob la fl bpg gol : block) (k : Z).
  Hypothesis Sob : Genv.find_symbol G object_list_processor._gObjectPool = Some Ob.
  Hypothesis Sla : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
  Hypothesis Sfl : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
  Hypothesis Sbp : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Sgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  (* the pools' block is above the globals (ow_spool) and below nb0 *)
  Hypothesis HP : Ple (Genv.genv_next G) P.
  Variable nb0 : block.
  Hypothesis HPn : Plt P nb0.
  Notation oo := (k * OW.OSZ).
  Notation oc := (Ptrofs.repr oo).
  Notation K := (Kc P no so bnp bsp bsa bdp bco Ob oo).
  Notation INV := (LW.LInv lp Ob bco la fl gol k nb0).
  Notation REL := (LW.LRel lp Ob k nb0).

  Lemma nb0_ge : Ple (Genv.genv_next G) nb0.
  Proof. exact (Ple_trans _ _ _ HP (Plt_Ple _ _ HPn)). Qed.
  Lemma gl_P : forall x b, Genv.find_symbol G x = Some b -> b <> P.
  Proof. intros x b S ->. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) HP)). Qed.
  Lemma hoo : 0 <= oo /\ oo + 608 <= 4294967295.
  Proof. change OW.OSZ with 608. change OW.NSLOT with 240 in Hk. lia. Qed.

  (* Kc is kept by the walk *)
  Lemma kc_rel : forall A m m' a, K A m a -> INV m -> REL m m' ->
    (exists i, Mem.load Mint16signed m Ob oo = Some (Vint i)) -> K A m' a.
  Proof.
    intros A m m' a [[H8 Hh Hn Hs] N1 S1 G1 O1 VP Vd VO] I R (i & L16).
    pose proof (LW.i_nb _ _ _ _ _ _ _ _ _ I) as N.
    assert (Kp : forall ch g b z, Genv.find_symbol G g = Some b -> mem_i g LW.skipl = false -> Mem.load ch m' b z = Mem.load ch m b z)
      by (intros ch g b z Sg E; exact (LW.r_ld lp Ob k nb0 nb0_ge ch m m' g b z N R Sg E)).
    assert (Vk : forall b, Mem.valid_block m b -> Mem.valid_block m' b)
      by (intros b V; exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ R))).
    assert (L16' : Mem.load Mint16signed m' Ob oo = Some (Vint i)).
    { pose proof (LW.r_ld_s lp Ob Sob k nb0 nb0_ge Mint16signed m m' 0 N R (or_introl eq_refl)) as E.
      rewrite Z.add_0_r in E. rewrite E. exact L16. }
    constructor; [ | | | | | exact (Vk _ VP) | exact (Vk _ Vd) | exact (Vk _ VO) ].
    - constructor; [ exact H8 | | | ].
      + intros z v L. rewrite (Kp _ _ _ _ Sdp eq_refl) in L. exact (Hh z v L).
      + intros o v Ao L. rewrite (LW.r_ld_b lp Ob k nb0 Mint32 m m' P _ N R HP HPn) in L. exact (Hn o v Ao L).
      + intros v L. rewrite (Ptrofs.unsigned_repr oo) in L by (change Ptrofs.max_unsigned with 4294967295; pose proof hoo; lia).
        pose proof (half_np _ _ _ _ _ L16' L) as Nv. destruct v; try exact Logic.I. exfalso. exact (Nv _ _ eq_refl).
    - rewrite (Kp _ _ _ _ Snp eq_refl). exact N1.
    - rewrite (Kp _ _ _ _ Ssp eq_refl). exact S1.
    - rewrite (Kp _ _ _ _ Ssa eq_refl). exact G1.
    - rewrite (Kp _ _ _ _ Sco eq_refl). exact O1.
  Qed.

  Variable B : block.
  Hypothesis SB : Genv.find_symbol G OW.LIDM = Some B.
  Record LSt (A : ptrofs -> Prop) (m : mem) (a : Z) : Prop := {
    s_k : K A m a;
    s_gv : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b;
    s_half : exists i, Mem.load Mint16signed m Ob oo = Some (Vint i);
    s_mesh : OW.mesh_ok G OW.LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m;
    s_coll : Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B Ptrofs.zero);
    s_inv : INV m }.

  Lemma tsa_rel : forall m m', INV m -> REL m m' -> OW.tsa G m' = OW.tsa G m.
  Proof.
    intros m m' I R. unfold OW.tsa. destruct (Genv.find_symbol G SL._gTimeStopState) as [b|] eqn:Sg; [ | reflexivity ].
    rewrite (LW.r_ld lp Ob k nb0 nb0_ge Mint32 m m' _ b 0 (LW.i_nb _ _ _ _ _ _ _ _ _ I) R Sg eq_refl). reflexivity.
  Qed.

  Theorem lst_rel : forall A m m' a, LSt A m a -> INV m' -> REL m m' -> LSt A m' a /\ OW.tsa G m' = OW.tsa G m.
  Proof.
    intros A m m' a [HK GV HH (B' & SB' & MO) LC I] I' R. split; [ | exact (tsa_rel m m' I R) ].
    pose proof (LW.i_nb _ _ _ _ _ _ _ _ _ I) as N. constructor.
    - exact (kc_rel A m m' a HK I R HH).
    - intros g b Sg. exact (Plt_Ple_trans _ _ _ (GV g b Sg) (Mem.unchanged_on_nextblock _ _ _ R)).
    - destruct HH as (i & L). exists i.
      pose proof (LW.r_ld_s lp Ob Sob k nb0 nb0_ge Mint16signed m m' 0 N R (or_introl eq_refl)) as E.
      rewrite Z.add_0_r in E. rewrite E. exact L.
    - exists B'. split; [ exact SB' | ]. intros j x Hj.
      rewrite (LW.r_ld lp Ob k nb0 nb0_ge Mint16signed m m' _ B' _ N R SB' eq_refl). exact (MO j x Hj).
    - rewrite (LW.r_ld_s lp Ob Sob k nb0 nb0_ge Mint32 m m' 536 N R (or_intror (or_intror (or_introl eq_refl)))). exact LC.
    - exact I'.
  Qed.

  Theorem lid_nat_ctr : forall f, In f lid_nat -> forall A m a b fd t m' vr, LSt A m a ->
    Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m' vr -> LSt A m' a /\ OW.tsa G m' = OW.tsa G m.
  Proof.
    intros f Hin A m a b fd t m' vr H Hs Hff Hev.
    pose proof (proj1 (forallb_forall _ _) lid_nat_ter f Hin) as E. cbv beta in E.
    apply existsb_exists in E as (x & Hx & E). apply Pos.eqb_eq in E. subst x.
    destruct (LB.ter_nat_ok lp H12 Hsq Ob bco la fl bpg gol Sob Sco Sla Sfl Sbp Sgl k Hk nb0 nb0_ge f Hx b fd Hs Hff m t m' vr Hev (s_inv A m a H)) as (I' & R).
    exact (lst_rel A m m' a H I' R).
  Qed.

  Theorem lid_load_ctr : forall A m a t m' vr, LSt A m a ->
    eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m' vr ->
    fr (Fall P bna bsa bdp Ob oo) m m' /\ exists a', a <= a' <= a + (if OW.tsa G m then 0 else OW.D_LID) /\ Mem.load Mint32 m' bsa 0 = Some (Vint (Int.repr a')).
  Proof.
    intros A m a t m' vr H Hev.
    exact ((lid_ctr G (cenv_sl lp H12) P no so bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco gl_P (fns_lp lp H12) (fns2_lp lp H12)
             (sq_calls lp H12 Hsq) Ob oo Sob hoo B SB A m t m' vr a (s_gv A m a H) (s_mesh A m a H) (s_k A m a H) (s_coll A m a H) Hev)).
  Qed.
End LID.
