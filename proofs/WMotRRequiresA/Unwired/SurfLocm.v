(* ===================================================================== *)
(* SurfLocm (GOAL 2): load_object_collision_model, from its generated     *)
(* body, for the box (box_run) and the cannon lid (lid_run) (2026-12-25). *)
(*  - load_run: either only oDrawingDistance and the node flags of the    *)
(*    running slot change (fr Sq), or it is no time stop and the loader's *)
(*    state grew: at most nt surfaces, 4 nodes each, every new surface    *)
(*    names the slot, every list keeps what it held; besides the loader's *)
(*    own cells (Fld) only Sl of the slot changes.                        *)
(*  - load_ts: in a time stop always the first case.                      *)
(*  - load_stage: the stage fact (lst, n <= NN + 4 (a - NS)) goes         *)
(*    through a call, ctrv grows by at most nt (0 in a time stop).        *)
(*  SurfStage.clear_lst gives lst right after clear_dynamic_surfaces.     *)
(*                                                                       *)
(* THE HYPOTHESES (ent, entl), and where a real state gives each:         *)
(*  e_cur   gCurrentObject = the slot: the loop body's first store.       *)
(*  e_gv    globals are valid blocks: true since start-up, but no clause  *)
(*          of Pobj says it (a premise of the walkers' lemmas).           *)
(*  e_col   collisionData = the mesh.  MISSING in part: coll_pin allows   *)
(*          NULL at any script word; the game has the mesh from word 2    *)
(*          (LOAD_COLLISION_DATA) on.                                     *)
(*  e_mesh  ter_ok's mesh_ok (mesh_dat below).                            *)
(*  e_n e_a room: a from vbud (NS + DS <= SP_CAP); n from the stage fact. *)
(*  entl, asked only outside a time stop:                                 *)
(*   lst    pool pointers: spool_ok; lists end inside the pools:          *)
(*          surf_obj_ok (swalk_nl).  MISSING: no list names a node at or  *)
(*          above the counter, dynamic lists use no static node, the pool *)
(*          block is valid (clear_lst: from stat_ok, also MISSING).       *)
(*   scales box: cur_obj_scale(2) in the same native, before the load.    *)
(*          Lid: 1 from its spawn.  MISSING (no clause reads the scale).  *)
(*   xf_ok  MISSING: throwMatrix NULL and the position within +-20000,    *)
(*          or `transform` already built from such a position.            *)
(*          Position: the lid's HOME is pinned (LID_ROW, past word 4) but *)
(*          not its position (it opens: down 15, then 200 sideways).  The *)
(*          box has no home or position pin (ObjWorld.coll_ok's note).    *)
(*   sine_ok MISSING: gSineTable holds its initializer (values <= 1).     *)
(*  Hsq     the accepted sqrtf floor (FpuFloor.sqrtf_spec).               *)
(*  Hsv     its value clause (FpuValue.sqrtf_value).                      *)
(*  fns, fns2, symbols: linked12.  Gl: spool_ok (P above the globals).    *)
(*                                                                       *)
(* DESIGN, Hobj_ter_ctr (ObjStep.ter_ctr_row).  Its premise is Pobj and   *)
(* vbud only: nothing bounds the node counter, so load_stage cannot be    *)
(* used on the row as stated; it has to carry a stage fact.               *)
(*  1. stg m := tsa m = true \/ exists n a, lst m n a /\ NN <= n <=       *)
(*     NN + 4 (a - NS), beside vbud in ObjLoop's terrain walk.  Lists 11  *)
(*     and 9 run first, so only terrain updates must keep it.             *)
(*  2. Start: clear_lst.  A time-stop frame skips the clear but needs     *)
(*     nothing (load_ts), so stg never crosses a frame.                   *)
(*  3. Step: one call per update (TerCtrCensus) by load_stage; the other  *)
(*     stores miss the pools, the partitions and the counters.            *)
(*  4. To add to the invariant: stat_ok (static lists under NN / NS, the  *)
(*     head cells' second words 0; never written after the level load),   *)
(*     the sine table, and per box / lid slot: position, throwMatrix /    *)
(*     transform, lid scale, mesh from word 2 on.                         *)
(*                                                                       *)
(* DESIGN, the native site bhvCannonClosed@10 (native_res_on).            *)
(*  load_run with e_col .. e_ld at INV_k gives the footprint; then per    *)
(*  clause of obj_w:                                                      *)
(*   - all but surfaces and counter: by frame (Sl misses what they read;  *)
(*     to check cell by cell: 2, 80, 412, 540..603).                      *)
(*   - surf_obj_ok, cls_surf_at: g_pg (old surface or a new one), g_ob    *)
(*     (a new one names slot k), nl_sfuel.  A new one asks two facts of   *)
(*     slot k: sp_vm (V at the lid's script gives it) and angle velocity  *)
(*     0.  MISSING: obj_w has the angle velocity only for slots that some *)
(*     surface already names, so not at a lid's or box's first load.      *)
(*   - ctr_s_ok: a' <= a + 2 <= NS + DS.  MISSING at INV_k: vbud (the     *)
(*     site's premise has no budget left for this slot).                  *)
(*  The box site (word 8) asks the same after its action function.        *)
(* ===================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require object_helpers object_list_processor.
From SM64.Proofs.WMotRRequiresA Require WMotRLevel ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLists Unwired.SurfLeaves Unwired.SurfAdd Unwired.SurfFloat Unwired.SurfXf Unwired.SurfVerts Unwired.SurfTov Unwired.SurfRead Unwired.SurfObj.
From SM64.Proofs.WMotRRequiresA Require Import FpuValue.
Import ListNotations.
Local Open Scope Z_scope.

(* a frame that writes nothing the transform reads *)
Lemma xf_keep : forall F Ob oo m m' c, fr F m m' -> (forall z, oo + 80 <= z < oo + 84 \/ oo + 160 <= z < oo + 172 \/ oo + 208 <= z < oo + 220 \/ oo + 540 <= z < oo + 604 -> ~ F Ob z) ->
  xf_ok Ob oo m c -> xf_ok Ob oo m' c.
Proof.
  intros F Ob oo m m' c H N [(A & PO & AN) | (tb & to & A & MA & Hr)]; [ left | right; exists tb, to ];
    (split; [ apply (fr_keep _ _ _ _ _ _ _ H A); cbn [size_chunk]; intros i Hi; apply N; lia | split; [ | try exact Hr ] ]).
  2: { revert AN. apply ang_impl. intros z Hz L. apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros i Hi. apply N. lia. }
  - intros j Hj. destruct (PO j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ].
    apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros i Hi. apply N. lia.
  - apply (mat_keep _ _ _ _ _ _ _ H MA). intros i Hi. apply N. lia.
Qed.
Lemma scales_keep : forall F Ob oo m m' s, fr F m m' -> (forall z, oo + 44 <= z < oo + 56 -> ~ F Ob z) -> scales Ob oo m s -> scales Ob oo m' s.
Proof.
  intros F Ob oo m m' s H N SC j Hj. destruct (SC j Hj) as (f & L & Bf). exists f. split; [ | exact Bf ].
  apply (fr_keep _ _ _ _ _ _ _ H L). cbn [size_chunk]. intros i Hi. apply N. lia.
Qed.
Lemma upto_in : forall n i, 0 <= i < n -> In i (upto n).
Proof. intros n i H. unfold upto. apply in_map_iff. exists (Z.to_nat i). split; [ lia | apply in_seq; lia ]. Qed.
Lemma lsub_nil : forall L, lsub [] L.
Proof. intros L x v H. discriminate H. Qed.
Ltac anyvs := repeat (first [ match goal with |- forall v w : val, _ => intro end | progress anyv ]).
(* a local variable: evs leaves its vK folded *)
Ltac lv := unfold vK at 1; evs.
Ltac inl := unfold ldr; cbn [app In]; tauto.
Ltac forget := match goal with |- wp _ _ _ _ ?L _ => apply (wp_weak _ _ _ _ _ _ _ (lsub_nil L)) end.

Section L.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hsq : forall va m v m', calls ge SL._sqrtf va m v m' -> m' = m.
Hypothesis Hsv : forall x m v m', sqrt_in x = true -> calls ge SL._sqrtf [Vsingle x] m v m' -> v = Vsingle (Float32.sqrt x).

Lemma dist_run : forall m t m' vr va, eval_funcall function_entry2 ge m (Internal OH.f_dist_between_objects) va t m' vr -> m' = m.
Proof.
  intros m t m' vr va H. fstart OH.f_dist_between_objects.
  forget. stp. stp. sany. stp. sany. sany.
  stp. stp. sany. stp. sany. sany. stp. stp. sany. stp. sany. sany.
  forget. stp. stp. anyvs. intros vr0 m1 EV. apply Hsq in EV as ->.
  apply wp_ret; [ exact Hcenv | ]. unfold Post. evs. anyvs. reflexivity.
Qed.

Variable P : block.
Variables no so : ptrofs.
Hypothesis LY : OW.pool_lay no so.
Variables bnp bsp bna bsa bdp bco : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol ge SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Sco : Genv.find_symbol ge SL._gCurrentObject = Some bco.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis F : fns ge.
Record fns2 : Prop := {
  f_rot : is_fn ge MU._mtxf_rotate_zxy_and_translate MU.f_mtxf_rotate_zxy_and_translate;
  f_bld : is_fn ge SL._obj_build_transform_from_pos_and_angle OH.f_obj_build_transform_from_pos_and_angle;
  f_scl : is_fn ge SL._obj_apply_scale_to_matrix OH.f_obj_apply_scale_to_matrix;
  f_tov : is_fn ge SL._transform_object_vertices SL.f_transform_object_vertices;
  f_los : is_fn ge SL._load_object_surfaces SL.f_load_object_surfaces;
  f_dist : is_fn ge SL._dist_between_objects OH.f_dist_between_objects }.
Hypothesis F2 : fns2.

(* the running object: the slot at oo of the object pool *)
Variables (Ob : block) (oo : Z).
Hypothesis Sob : Genv.find_symbol ge object_list_processor._gObjectPool = Some Ob.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Section MESH.
(* its mesh l: nv vertices, nt triangles; its scale is at most s *)
Variables (B : block) (gB : ident) (l : list Z) (nv nt s : Z).
Hypothesis SB : Genv.find_symbol ge gB = Some B.
Hypothesis GB : forallb (fun g => negb (Pos.eqb gB g)) (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) = true.
Hypothesis Hmb : mesh_b l nv nt s = true.
Hypothesis Hln : 5 + 3 * nv + 3 * nt <= Zlength l <= 1000000.
Hypothesis Hsz : 0 <= s <= 8 /\ 0 <= nv <= 200 /\ 0 <= nt.

(* what a call that loads needs besides (a time-stop call needs none of it) *)
Definition entl (m : mem) (n a : Z) (c : Z -> Z) : Prop :=
  lst ge P no so bnp bsp bna bsa bdp lo m n a /\ scales Ob oo m s /\ xf_ok Ob oo m c /\ sine_ok ge m.
(* what the call needs of its entry memory *)
Record ent (m : mem) (n a : Z) (c : Z -> Z) : Prop := {
  e_gv : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b;
  e_cur : Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo));
  e_col : Mem.load Mint32 m Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0));
  e_mesh : dat m B 0 (Zlength l) (shf l);
  e_n : lo <= n /\ n + 4 * nt <= OW.NP_CAP;
  e_a : 0 <= a /\ a + nt <= OW.SP_CAP;
  e_pos : forall j, 0 <= j < 3 -> -20000 <= c j <= 20000;
  e_ld : OW.tsa ge m = false -> entl m n a c }.

(* the slot's own cells: oDrawingDistance (412) and the node flags (2) on
   every path; throwMatrix (80) and transform (540..603) only when it loads *)
Definition Sq : reg := fun b z => rng Ob (oo + 412) 4 b z \/ rng Ob (oo + 2) 2 b z.
Definition Sl : reg := fun b z => Sq b z \/ Fxf Ob oo b z.
Notation Fl := (Fld P no so bna bsa bdp lo).
Notation Gr := (grew ge P no so bnp bsp bna bsa bdp lo).

Theorem load_run : forall m t m' vr n a c, ent m n a c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Sq m m' \/
  (OW.tsa ge m = false /\ exists n' a', a' <= a + nt /\ Gr Sl m m' n n' a a' (Vptr Ob (Ptrofs.repr oo)) c /\ built Ob oo m' c).
Proof.
  intros m t m' vr n a c [GV LO LC DT (Hn1 & Hn2) (Ha1 & Ha2) Hc EL] H.
  destruct Hsz as (Hs & Hnv & Hnt). unfold OW.NP_CAP, OW.SP_CAP in *.
  (* the mesh, as facts *)
  assert (MB : shf l 1 = nv /\ shf l (2 + 3 * nv) = 0 /\ shf l (3 + 3 * nv) = nt /\ shf l (4 + 3 * nv + 3 * nt) = 65
     /\ vsmall (shf l) nv s /\ (forall q, 0 <= q < 3 * nt -> 0 <= shf l (4 + 3 * nv + q) < nv)).
  { pose proof Hmb as K. unfold mesh_b in K. cbv zeta in K. repeat rewrite andb_true_iff in K. destruct K as (((((K1 & K2) & K3) & K4) & K5) & K6).
    apply Z.eqb_eq in K1, K2, K3, K4. rewrite forallb_forall in K5, K6.
    split; [ exact K1 | split; [ exact K2 | split; [ exact K3 | split; [ exact K4 | split ] ] ] ].
    - intros i Hi. unfold vs1. apply Z.leb_le. exact (K5 i (upto_in _ _ Hi)).
    - intros q Hq. pose proof (K6 q (upto_in _ _ Hq)) as K. cbv beta in K. apply andb_prop in K as (KA & KB). apply Z.leb_le in KA. apply Z.ltb_lt in KB. lia. }
  destruct MB as (M1 & M2 & M3 & M4 & M5 & M6). revert DT M1 M2 M3 M4 M5 M6. generalize (shf l) as sh. generalize dependent (Zlength l). intros len Hln' sh DT M1 M2 M3 M4 M5 M6.
  (* the numbers, once: lia is slow in the contexts below *)
  assert (P1 : 0 <= n) by lia. assert (P4 : a + nt <= OW.SP_CAP) by exact Ha2. assert (P5 : n + 4 * nt <= OW.NP_CAP) by exact Hn2.
  set (d := 2 * (2 + 3 * nv)). set (d2 := 2 * (4 + 3 * nv + 3 * nt)).
  assert (P9 : 0 <= d) by (unfold d; lia). assert (P10 : d + 2 * (2 + 3 * nt) <= 4294967295) by (unfold d; lia).
  assert (P11 : 0 <= d <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d; lia).
  assert (P12 : 0 <= d2 <= Ptrofs.max_unsigned) by (change Ptrofs.max_unsigned with 4294967295; unfold d2; lia).
  assert (P13 : 0 <= 2 + 3 * nv < len) by lia. assert (P14 : 0 <= 4 + 3 * nv + 3 * nt < len) by lia.
  assert (P15 : d + 4 + 6 * nt = d2) by (unfold d, d2; lia).
  assert (DL : forall i, 0 <= i < 2 + 3 * nt -> 0 <= 2 + 3 * nv + i < len /\ 0 + 2 * (2 + 3 * nv + i) = d + 2 * i) by (intros i Hi; unfold d; lia).
  assert (P16 : sh (2 + 3 * nv + 0) = 0) by (replace (2 + 3 * nv + 0) with (2 + 3 * nv) by lia; exact M2).
  assert (P17 : sh (2 + 3 * nv + 1) - nt = 0) by (replace (2 + 3 * nv + 1) with (3 + 3 * nv) by lia; lia).
  assert (P18 : forall q, 0 <= q < 3 * nt -> 0 <= sh (2 + 3 * nv + (2 + q)) < nv)
    by (intros q Hq; replace (2 + 3 * nv + (2 + q)) with (4 + 3 * nv + q) by lia; exact (M6 q Hq)).
  assert (P19 : forall n1 a1, a <= a1 -> a1 <= a + nt -> n <= n1 <= n + 4 * (a1 - a) -> a1 <= 2300 /\ n1 <= 7000 /\ lo <= n1) by (intros; lia).
  assert (P20 : 2 + 3 * nv <= len) by lia. assert (P21 : 0 + 2 * len <= 4294967295) by lia.
  clear Hln' Hn2 Ha2.
  (* the blocks *)
  assert (NBg : forall g, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Pos.eqb gB g = false).
  { intros g Ig. pose proof (proj1 (forallb_forall _ _) GB g Ig) as K. cbv beta in K. apply negb_true_iff in K. exact K. }
  assert (Bn : forall g b, In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr) -> Genv.find_symbol ge g = Some b -> B <> b)
    by (intros g b Ig E; exact (ne_sym ge _ _ _ _ SB E (NBg g Ig))).
  assert (ObP : Ob <> P) by exact (Gl _ _ Sob). assert (BP : B <> P) by exact (Gl _ _ SB).
  assert (BO : B <> Ob) by (apply (Bn _ _ (or_introl eq_refl) Sob)).
  assert (Obl : forall g, In g ldr -> Genv.find_symbol ge g <> Some Ob).
  { intros g Ig E. assert (K : forallb (fun g => negb (Pos.eqb object_list_processor._gObjectPool g)) ldr = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in K. specialize (K g Ig). apply negb_true_iff in K. exact (ne_sym ge _ _ _ _ Sob E K eq_refl). }
  assert (coO : bco <> Ob) by exact (ne_sym ge _ _ _ _ Sco Sob eq_refl).
  pose proof (GV _ _ Sob) as VO. pose proof (GV _ _ SB) as VB. pose proof (GV _ _ Sco) as Vco.
  (* inv would substitute nv and nt *)
  assert (M1' : sh 1 - nv = 0) by lia. assert (M3' : sh (3 + 3 * nv) - nt = 0) by lia. clear M1 M3.
  fstartv SL.f_load_object_collision_model.
  assert (M1 : sh 1 = nv) by lia. assert (M3 : sh (3 + 3 * nv) = nt) by lia. clear M1' M3'.
  match goal with A1 : Mem.alloc m 0 _ = (?x, ?b), A2 : Mem.alloc ?x 0 _ = (?y, ?b'), A3 : Mem.alloc ?y 0 _ = (?z, ?b'') |- _ =>
    rename b into Bf; rename b' into V; rename b'' into C; rename A1 into Al1; rename A2 into Al2; rename A3 into Al3; rename x into ma; rename y into mb; rename z into mc end.
  assert (Nf : ~ Mem.valid_block m Bf) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (Va : forall b, Mem.valid_block m b -> Mem.valid_block ma b) by (intros; eapply Mem.valid_block_alloc; eassumption).
  assert (Vb : forall b, Mem.valid_block ma b -> Mem.valid_block mb b) by (intros; eapply Mem.valid_block_alloc; eassumption).
  assert (NV0 : ~ Mem.valid_block ma V) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (NC0 : ~ Mem.valid_block mb C) by (eapply Mem.fresh_block_alloc; eassumption).
  assert (VVb : Mem.valid_block mb V) by (eapply Mem.valid_new_block; eassumption).
  assert (NV : ~ Mem.valid_block m V) by auto. assert (NC : ~ Mem.valid_block m C) by auto.
  assert (VC : V <> C) by (intros ->; exact (NC0 VVb)).
  assert (VVc : Mem.valid_block mc V) by (eapply Mem.valid_block_alloc; eassumption).
  (* the locals *)
  set (Lc := fun (b : block) (_ : Z) => b = Bf \/ b = V \/ b = C).
  assert (Lcn : forall b z, Mem.valid_block m b -> ~ Lc b z) by (intros b z Vv [-> | [-> | ->]]; auto).
  set (Bq := fun b z => Lc b z \/ Sq b z). set (BX := fun b z => Lc b z \/ Sl b z).
  assert (BqX : forall b z, Bq b z -> BX b z) by (intros b z [I | I]; [ left; exact I | right; left; exact I ]).
  assert (ApX0 : Mem.valid_block m P -> apart ge P BX).
  { intros VP b z [I | [[(-> & _) | (-> & _)] | [(-> & _) | (-> & _)]]]; try exact (conj ObP Obl).
    split; [ intros ->; exact (Lcn _ z VP I) | intros g _ E; exact (Lcn _ z (GV _ _ E) I) ]. }
  assert (F0 : fr Bq m mc).
  { eapply fr_trans; [ eapply fr_alloc; exact Al1 | eapply fr_trans; [ eapply fr_alloc; exact Al2 | eapply fr_alloc; exact Al3 ] ]. }
  clear Al1 Al2 Al3 Va Vb NV0 NC0 VVb ma mb Nf.
  assert (Nq : forall b z, Mem.valid_block m b -> b <> Ob -> ~ Bq b z).
  { intros b z Vv Ne [I | [(E & _) | (E & _)]]; [ exact (Lcn _ _ Vv I) | exact (Ne E) | exact (Ne E) ]. }
  assert (NqO : forall z, z <> oo + 2 -> z <> oo + 3 -> ~ (oo + 412 <= z < oo + 416) -> ~ Bq Ob z).
  { intros z Z1 Z2 Z3 [I | [(_ & E) | (_ & E)]]; [ exact (Lcn _ _ VO I) | lia | lia ]. }
  (* the data pointer *)
  set (obj := Vptr Ob (Ptrofs.repr oo)) in *.
  assert (LO0 : Mem.load Mint32 mc bco 0 = Some (Vptr Ob (Ptrofs.repr oo))) by (exact (fr_keep _ _ _ _ _ _ _ F0 LO (fun i _ => Nq bco i Vco coO))).
  assert (LC0 : Mem.load Mint32 mc Ob (oo + 536) = Some (Vptr B (Ptrofs.repr 0))).
  { apply (fr_keep _ _ _ _ _ _ _ F0 LC). cbn [size_chunk]. intros i Hi. apply NqO; lia. }
  assert (NcoC : bco <> C) by (intros E; rewrite E in Vco; exact (NC Vco)).
  assert (NOC : Ob <> C) by (intros E; rewrite E in VO; exact (NC VO)).
  assert (NBC : B <> C) by (intros E; rewrite E in VB; exact (NC VB)).
  assert (NOV : Ob <> V) by (intros E; rewrite E in VO; exact (NV VO)).
  assert (NBV : B <> V) by (intros E; rewrite E in VB; exact (NV VB)).
  assert (NcoV : bco <> V) by (intros E; rewrite E in Vco; exact (NV Vco)).
  (* the state up to the load *)
  set (St := fun mm => fr Bq m mm /\ Mem.valid_block mm V /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr 0))).
  assert (StO : forall mm, St mm -> Mem.load Mint32 mm bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
  { intros mm (Fm & _). exact (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)). }
  stp. stp. stp. gl. evs. lds. stp. stp. lds. stp. split; [ reflexivity | ]. evs. stov.
  match goal with S : Mem.store _ mc C 0 _ = Some ?x |- _ => rename x into m1;
    assert (S1 : St m1) by (split; [ eapply fr_trans; [ exact F0 | eapply fr_store; [ exact S | intros i _; left; right; right; reflexivity ] ]
      | split; [ eapply Mem.store_valid_block_1; eassumption | assumption ] ]); clear S end.
  repeat match goal with K : Mem.load _ m1 _ _ = _ |- _ => clear K end. clear F0 VVc.
  forget. stp. stp. sany. sany. stp. stp. sany. sany. forget.
  (* the distance to Mario *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; reflexivity ].
    stp. stp. sany. stp. sany. stp. anyvs. callee (f_dist F2) mx EV. apply dist_run in EV as ->. sany. split; reflexivity. }
  intros o Lx mm (-> & ->). forget. clear Lx.
  (* the drawing distance *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ St mm).
  { pose proof (StO _ S1) as LO1. stp. sany. stp. sany. stp. anyvs. apply cond_any; [ | stp; split; [ reflexivity | exact S1 ] ].
    stp. stp. gl. evs. lds. stp. sany. stp. sany. stp. split; [ reflexivity | ]. evs. anyvs.
    intros m2 S. ofs S. split; [ reflexivity | ]. destruct S1 as (Fm & VVm & LCm). split; [ | split ].
    - eapply fr_trans; [ exact Fm | eapply fr_store; [ exact S | ] ]. cbn [size_chunk]. intros i Hi. right. left. split; [ reflexivity | lia ].
    - eapply Mem.store_valid_block_1; eassumption.
    - rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact LCm | left; congruence ]. }
  clear S1 m1. intros o Lx m1 (-> & S1). forget. clear Lx.
  (* load, or not *)
  apply wp_mid with (R := fun o L mm => o = Out_normal /\ (fr Bq m mm \/ (OW.tsa ge m = false /\ exists n' a', a' <= a + nt /\ Gr BX m mm n n' a a' obj c /\ built Ob oo mm c))).
  { apply wp_mid with (R := fun o L mm => o = Out_normal /\ mm = m1 /\ (OW.tsa ge m = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L)).
    { destruct (OW.tsa ge m) eqn:TS.
      - unfold OW.tsa in TS. change surface_load._gTimeStopState with SL._gTimeStopState in TS.
        destruct (Genv.find_symbol ge SL._gTimeStopState) as [bts|] eqn:Sts; [ | discriminate TS ].
        destruct (Mem.load Mint32 m bts 0) as [[| x | | | | ]|] eqn:Lts; try discriminate TS. apply negb_true_iff in TS.
        assert (NtO : bts <> Ob) by exact (ne_sym ge _ _ _ _ Sts Sob eq_refl).
        pose proof (fr_keep _ _ _ _ _ _ _ (proj1 S1) Lts (fun i _ => Nq bts i (GV _ _ Sts) NtO)) as Lt1.
        stp. stp. stp. gl. evs. lds. stp.
        intros v6 E6. change (Some (Vint (Int.repr 64)) = Some v6) in E6. injection E6 as <-.
        intros v7 E7. change (Some (Vint (Int.and x (Int.repr 64))) = Some v7) in E7. injection E7 as <-.
        intros v8 E8. change (Some (Val.of_bool (negb (negb (Int.eq (Int.and x (Int.repr 64)) Int.zero)))) = Some v8) in E8. rewrite TS in E8. change (Some (Vint Int.zero) = Some v8) in E8. injection E8 as <-.
        evs. stp. stp. stp. split; [ reflexivity | split; [ reflexivity | intros _; known ] ].
      - assert (Tr : forall L : lenv, false = true -> lsub [(SL._t'3, Vint (Int.repr 0))] L) by discriminate.
        stp. stp. sany. stp. anyvs. apply cond_any; sany; forget; (stp; intros vc; apply cond_any; [ stp; sany; stp; sany; sany | sany ]); auto. }
    intros o Lx mm (-> & -> & Tz). destruct (OW.tsa ge m) eqn:TS.
    { apply (wp_weak _ _ _ _ _ _ _ (Tz eq_refl)). stp. stp. split; [ reflexivity | left; exact (proj1 S1) ]. }
    clear Tz. forget. clear Lx. destruct (EL eq_refl) as (LS & SC & XF & Sn). pose proof (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ LS) as VP. pose proof (ApX0 VP) as ApX. stp. intros v3. apply cond_any; [ | stp; split; [ reflexivity | left; exact (proj1 S1) ] ].
    destruct S1 as (Fm & VVm & LCm).
    pose proof (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)) as LO1.
    pose proof (dat_keep _ _ _ _ _ _ _ Fm (fun z _ => Nq B z VB BO) DT) as DT1.
    assert (SC1 : scales Ob oo m1 s) by (apply (scales_keep _ _ _ _ _ _ Fm); [ intros z Hz; apply NqO; lia | exact SC ]).
    assert (XF1 : xf_ok Ob oo m1 c) by (apply (xf_keep _ _ _ _ _ _ Fm); [ intros z Hz; apply NqO; lia | exact XF ]).
    assert (SinO : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> Ob) by (intros b E; exact (ne_sym ge _ _ _ _ E Sob eq_refl)).
    assert (Sn1 : sine_ok ge m1) by (apply (sine_keep _ _ _ _ Fm); [ intros b z E; exact (Nq b z (GV _ _ E) (SinO b E)) | exact Sn ]).
    stp. stp. stp. lv. lds. stp. split; [ reflexivity | ]. evs. rewrite padd_repr. stov.
    match goal with S : Mem.store _ m1 C 0 _ = Some ?x |- _ => rename x into m2; rename S into S2 end.
    match goal with K : Mem.load Mint32 m2 C 0 = Some (Vptr B (Ptrofs.repr ?x)) |- _ => replace x with 2 in K by reflexivity; rename K into LC2 end.
    assert (Fc : fr (rng C 0 4) m1 m2) by (eapply fr_store; [ exact S2 | intros i Hi; split; [ reflexivity | cbn [size_chunk] in Hi; lia ] ]).
    assert (Nc : forall b z, b <> C -> ~ rng C 0 4 b z) by (intros b z Ne (E & _); exact (Ne E)).
    match goal with K : Mem.load Mint32 m2 bco 0 = _ |- _ => rename K into LO2 end.
    pose proof (dat_keep _ _ _ _ _ _ _ Fc (fun z _ => Nc B z NBC) DT1) as DT2.
    pose proof (scales_keep _ _ _ _ _ _ Fc (fun z _ => Nc Ob z NOC) SC1) as SC2.
    pose proof (xf_keep _ _ _ _ _ _ Fc (fun z _ => Nc Ob z NOC) XF1) as XF2.
    assert (SinL : forall b, Genv.find_symbol ge MU._gSineTable = Some b -> b <> V /\ b <> C)
      by (intros b E; pose proof (GV _ _ E) as Vs; split; intros ->; auto).
    assert (Sn2 : sine_ok ge m2) by (apply (sine_keep _ _ _ _ Fc); [ intros b z E; exact (Nc b z (proj2 (SinL b E))) | exact Sn1 ]).
    pose proof (fr_valid _ _ _ _ Fc VVm) as VV2.
    repeat match goal with K : Mem.load _ m2 _ _ = _ |- _ => first [ constr_eq K LO2; fail 1 | constr_eq K LC2; fail 1 | clear K ] end.
    clear S2. forget. stp. stp. lv. lv. pcast. callee (f_tov F2) mt EV.
    apply (transform_run ge Hcenv Ob oo Hoo SinO (f_rot F2) (f_bld F2) (f_scl F2) bco Sco coO m2 _ mt _ V C B 0 len sh nv s c) in EV as (F3 & LC3 & VT & BT);
      [ | exact Hs | exact Hnv | exact Hc | exact P20 | exact M1 | discriminate | exact P21 | exact M5 | congruence | congruence | exact BO | exact NBV | exact NBC | exact VC | exact NcoV | exact NcoC
        | exact SinL | exact DT2 | exact LC2 | exact LO2 | exact SC2 | exact XF2 | exact Sn2 | exact VV2 ].
    assert (F4 : fr BX m mt).
    { eapply fr_trans; [ eapply fr_impl; [ intros b z _; exact (BqX b z) | exact Fm ] | ].
      eapply fr_trans; [ eapply fr_impl; [ | exact Fc ]; intros b z _ (-> & _); left; right; right; reflexivity | ].
      eapply fr_impl; [ | exact F3 ]. intros b z _ [(-> & _) | [(-> & _) | I]]; [ left; right; left; reflexivity | left; right; right; reflexivity | right; right; exact I ]. }
    assert (Nt : forall b z, b <> V -> b <> C -> b <> Ob -> ~ Ftov Ob oo V C nv b z)
      by (intros b z N1 N2 N3 [(E & _) | [(E & _) | [(E & _) | (E & _)]]]; auto).
    pose proof (fr_keep _ _ _ _ _ _ _ F3 LO2 (fun i _ => Nt bco i NcoV NcoC coO)) as LOt.
    pose proof (dat_keep _ _ _ _ _ _ _ F3 (fun z _ => Nt B z NBV NBC BO) DT2) as DTt.
    assert (Hn0 : lo <= n) by lia.
    pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo BX m mt n a obj c Hn0 ApX LS F4) as Gt.
    clear Fm VVm DT1 SC1 XF1 Sn1 Fc Nc LO2 DT2 SC2 XF2 Sn2 VV2 LC2 F3 F4 m1 m2.
    pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gt) as Lt.
    assert (NCP : C <> P /\ forall g, Genv.find_symbol ge g <> Some C) by (split; [ congruence | intros g E; exact (NC (GV _ _ E)) ]).
    assert (NVP : V <> P /\ V <> C /\ forall g, Genv.find_symbol ge g <> Some V) by (split; [ congruence | split; [ exact VC | intros g E; exact (NV (GV _ _ E)) ] ]).
    assert (Inl : forall g, In g ldr -> In g (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr)) by (intros g Ig; right; right; exact Ig).
    assert (NBP : B <> P /\ B <> C /\ B <> bna /\ B <> bsa /\ B <> bdp).
    { split; [ exact BP | split; [ exact NBC | split; [ | split ] ] ].
      - apply (Bn SL._gSurfaceNodesAllocated); [ apply Inl; inl | exact Sna ].
      - apply (Bn SL._gSurfacesAllocated); [ apply Inl; inl | exact Ssa ].
      - apply (Bn SL._gDynamicSurfacePartition); [ apply Inl, ldr_part; cbn; auto | exact Sdp ]. }
    apply wp_loop with (I := fun _ mm => mm = mt \/ exists n' a', a' <= a + nt /\ Gr BX m mm n n' a a' obj c
       /\ Mem.load Mint32 mm C 0 = Some (Vptr B (Ptrofs.repr d2)) /\ dat mm B 0 len sh /\ built Ob oo mm c).
    { left. reflexivity. }
    intros Lx mm I. forget. clear Lx. destruct I as [-> | (n' & a' & Ha' & G' & LC' & DT' & BT')].
    - destruct (DTt (2 + 3 * nv) P13) as (LT & _). rewrite M2 in LT. change (0 + 2 * (2 + 3 * nv)) with d in LT, LC3.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mt C 0 = Some v12) in E12. rewrite LC3 in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d P11), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 0) (Int.repr 65))) with true. evs. stp. stp. lv. lv. pcast. callee (f_los F2) mu EV.
      assert (DTs : dat mt B d (2 + 3 * nt) (fun i => sh (2 + 3 * nv + i))).
      { intros i Hi. destruct (DL i Hi) as (I1 & I2). rewrite <- I2. exact (DTt _ I1). }
      apply (surfaces_run ge Hcenv P no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Sco Gl lo Hlo F Hsq Hsv V C B NCP NVP NBP
               mt _ mu _ n a d nt nv (fun i => sh (2 + 3 * nv + i)) c Ob (Ptrofs.repr oo)
               P1 Hn1 Ha1 P4 P5 Hnt Hnv Hc (xf_r _ _ _ _ XF) P9 P10 P16 (proj1 (Z.sub_move_0_r _ _) P17) P18 Lt DTs VT LC3 LOt) in EV as (n1 & a1 & Ha' & G1 & LC1).
      stp. right. exists n1, a1. split; [ exact Ha' | split; [ | split; [ | split ] ] ].
      + pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Gn1. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) as Ga1.
        destruct (P19 _ _ Ga1 Ha' Gn1) as (Q1 & Q2 & _).
        apply (grew_trans ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo BX m mt mu n n n1 a a a1 obj c ApX P1 Hn1 Ha1 Q1 Q2 Gt).
        eapply grew_X; [ | exact G1 ]. intros b z (-> & _). left; right; right; reflexivity.
      + rewrite <- P15. exact LC1.
      + apply (dat_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1)); [ | exact DTt ].
        intros z _ [I | (E & _)]; [ | exact (NBC E) ].
        destruct NBP as (Q1 & _ & Q2 & Q3 & Q4). revert I. apply far_Fld. exact (conj Q1 (conj Q2 (conj Q3 Q4))).
      + eapply built_keep; [ exact (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G1) | | exact BT ].
        intros z _ [I | (E & _)]; [ | exact (NOC E) ].
        assert (Q4 : Ob <> bdp) by exact (ne_sym ge _ _ _ _ Sob Sdp eq_refl). assert (Q2 : Ob <> bna) by exact (ne_sym ge _ _ _ _ Sob Sna eq_refl).
        assert (Q3 : Ob <> bsa) by exact (ne_sym ge _ _ _ _ Sob Ssa eq_refl). revert I. apply far_Fld. exact (conj ObP (conj Q2 (conj Q3 Q4))).
    - destruct (DT' (4 + 3 * nv + 3 * nt) P14) as (LT & _). rewrite M4 in LT. change (0 + 2 * (4 + 3 * nv + 3 * nt)) with d2 in LT.
      stp. stp. stp. lv. intros v12 E12. change (Mem.load Mint32 mm C 0 = Some v12) in E12. rewrite LC' in E12. injection E12 as <-. evs.
      stp. stp. intros v13 E13. rewrite (Ptrofs.unsigned_repr d2 P12), LT in E13. injection E13 as <-. evs.
      stp. change (negb (Int.eq (Int.repr 65) (Int.repr 65))) with false. evs. stp.
      split; [ reflexivity | right; split; [ reflexivity | exists n', a'; exact (conj Ha' (conj G' BT')) ] ]. }
  clear S1 m1. intros o Lx mm (-> & Hd). forget. clear Lx.
  (* the visibility flag *)
  assert (LOe : Mem.load Mint32 mm bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
  { destruct Hd as [Fm | (_ & n' & a' & _ & G' & _)]; [ exact (fr_keep _ _ _ _ _ _ _ Fm LO (fun i _ => Nq bco i Vco coO)) | ].
    apply (fr_keep _ _ _ _ _ _ _ (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') LO). intros z _ [I | [I | [I | I]]].
    - revert I. apply far_Fld. exact (far_co ge P bna bsa bdp bco Sna Ssa Sdp Sco Gl).
    - exact (Lcn _ _ Vco I).
    - exact (Nq bco z Vco coO (or_intror I)).
    - destruct I as [(E & _) | (E & _)]; exact (coO E). }
  apply wp_impl with (Q := fun o (_ : lenv) mz => o = Out_normal /\ fr Sq mm mz).
  { stp. sany. stp. sany. stp. anyvs. apply cond_any;
      (stp; stp; gl; evs; lds; stp; sany; stp; sany; stp; split; [ reflexivity | ]; evs; anyvs;
       let S := fresh "S" in intros mz S; ofs S; split; [ reflexivity | ]; eapply fr_store; [ exact S | ]; cbn [size_chunk]; intros i Hi; right; split; [ reflexivity | lia ]). }
  intros o Lx mz (-> & Fz). unfold Post; evs. intros mf Hf. apply fr_frees in Hf.
  assert (Fl2 : fr Lc mz mf) by (eapply fr_impl; [ | exact Hf ]; intros b z _ I; unfold Lc; inb I; subst b; tauto).
  destruct Hd as [Fm | (Ts & n' & a' & Ha' & G' & BT')].
  - left. apply fr_new. eapply fr_trans; [ | eapply fr_trans ].
    + eapply fr_impl; [ | exact Fm ]. intros b z Vv [I | I]; [ destruct (Lcn b z Vv I) | left; exact I ].
    + eapply fr_impl; [ | exact Fz ]. intros b z _ I. left. exact I.
    + eapply fr_impl; [ | exact Fl2 ]. intros b z _ I. right. intros Vv. exact (Lcn b z Vv I).
  - destruct (EL Ts) as (LS & _). pose proof (ApX0 (l_vP _ _ _ _ _ _ _ _ _ _ _ _ _ LS)) as ApX.
    right. split; [ exact Ts | exists n', a'; split; [ exact Ha' | split ] ].
    2: { eapply built_keep; [ exact Fl2 | intros z _ I; exact (Lcn Ob z VO I) | ].
         eapply built_keep; [ exact Fz | | exact BT' ]. intros z Hz [(_ & Q) | (_ & Q)]; lia. }
    pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Gn1. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Ga1.
    pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G') as Ls1. destruct (P19 _ _ Ga1 Ha' Gn1) as (Q1 & Q2 & Hn3).
    assert (Fe : fr BX mm mf).
    { eapply fr_trans; [ eapply fr_impl; [ | exact Fz ]; intros b z _ I; right; left; exact I | eapply fr_impl; [ | exact Fl2 ]; intros b z _ I; left; exact I ]. }
    pose proof (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo BX mm mf n' a' obj c Hn3 ApX Ls1 Fe) as G2.
    assert (G3 : Gr BX m mf n n' a a' obj c)
      by (apply (grew_trans ge P no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo BX m mm mf n n' n' a a' a' obj c ApX P1 Hn1 Ha1 Q1 Q2 G' G2)).
    destruct G3 as [A1 A2 A3 A4 A5 A6]. constructor; try assumption.
    apply fr_new. eapply fr_impl; [ | exact A3 ]. intros b z Vv [I | [I | I]]; [ left; left; exact I | destruct (Lcn b z Vv I) | left; right; exact I ].
Qed.

(* in a time stop: only the slot's own two fields *)
Corollary load_ts : forall m t m' vr n a c, ent m n a c -> OW.tsa ge m = true ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr -> fr Sq m m'.
Proof. intros m t m' vr n a c En Ts H. destruct (load_run _ _ _ _ _ _ _ En H) as [K | (E & _)]; [ exact K | congruence ]. Qed.

(* the loader's stage fact goes through a call: a surfaces handed out, at
   most 4 nodes each past the static ones; the counter grows by at most nt,
   and not at all in a time stop; the time-stop word is kept *)
Lemma sl_apart : apart ge P Sl.
Proof.
  assert (A : forall b z, Sl b z -> b = Ob) by (intros b z [[(-> & _) | (-> & _)] | [(-> & _) | (-> & _)]]; reflexivity).
  intros b z I. apply A in I as ->. split; [ exact (Gl _ _ Sob) | ].
  intros g Ig E. assert (K : forallb (fun g => negb (Pos.eqb object_list_processor._gObjectPool g)) ldr = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in K. specialize (K g Ig). apply negb_true_iff in K. exact (ne_sym ge _ _ _ _ Sob E K eq_refl).
Qed.
Lemma ctrv_of : forall m n a, lst ge P no so bnp bsp bna bsa bdp lo m n a -> 0 <= a <= 2300 -> OW.ctrv ge m = a.
Proof.
  intros m n a L Ha. unfold OW.ctrv. change surface_load._gSurfacesAllocated with SL._gSurfacesAllocated.
  rewrite Ssa, (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ L). apply Int.signed_repr. num.
Qed.
Theorem load_stage : forall m t m' vr n a c, ent m n a c -> lst ge P no so bnp bsp bna bsa bdp lo m n a -> OW.NN <= n <= OW.NN + 4 * (a - OW.NS) ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  exists n' a', lst ge P no so bnp bsp bna bsa bdp lo m' n' a' /\ OW.NN <= n' <= OW.NN + 4 * (a' - OW.NS)
    /\ OW.ctrv ge m = a /\ OW.ctrv ge m' = a' /\ a <= a' <= a + (if OW.tsa ge m then 0 else nt) /\ OW.tsa ge m' = OW.tsa ge m.
Proof.
  intros m t m' vr n a c En LS Hn H. pose proof (load_run _ _ _ _ _ _ _ En H) as R.
  destruct En as [GV _ _ _ (Hn1 & _) (Ha1 & Ha2) _ _]. unfold OW.SP_CAP in Ha2. destruct Hsz as (_ & _ & Hnt).
  assert (T : forall n1 a1, fr (fun b z => Fl n n1 a a1 b z \/ Sl b z) m m' -> OW.tsa ge m' = OW.tsa ge m).
  { intros n1 a1 Fm. unfold OW.tsa. change surface_load._gTimeStopState with SL._gTimeStopState.
    destruct (Genv.find_symbol ge SL._gTimeStopState) as [bts|] eqn:Sts; [ | reflexivity ].
    rewrite (fr_load _ _ _ _ _ _ Fm (GV _ _ Sts)); [ reflexivity | ]. intros z _ [I | I].
    - revert I. apply far_Fld. split; [ exact (Gl _ _ Sts) | split; [ exact (ne_sym ge _ _ _ _ Sts Sna eq_refl)
        | split; [ exact (ne_sym ge _ _ _ _ Sts Ssa eq_refl) | exact (ne_sym ge _ _ _ _ Sts Sdp eq_refl) ] ] ].
    - assert (E : bts <> Ob) by exact (ne_sym ge _ _ _ _ Sts Sob eq_refl). destruct I as [[(E1 & _) | (E1 & _)] | [(E1 & _) | (E1 & _)]]; exact (E E1). }
  assert (G : exists n' a', a' <= a + (if OW.tsa ge m then 0 else nt) /\ Gr Sl m m' n n' a a' (Vptr Ob (Ptrofs.repr oo)) c).
  { destruct R as [Fm | (-> & R)]; [ | destruct R as (n1 & a1 & R1 & R2 & _); exists n1, a1; exact (conj R1 R2) ]. exists n, a. split; [ destruct (OW.tsa ge m); lia | ].
    apply (grew_quiet ge P no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp lo Sl m m' n a _ c Hn1 sl_apart LS).
    eapply fr_impl; [ | exact Fm ]. intros b z _ I. left. exact I. }
  destruct G as (n' & a' & Ha' & G). exists n', a'.
  pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G). pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G).
  pose proof (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as L'.
  assert (a' <= a + nt) by (destruct (OW.tsa ge m); lia).
  split; [ exact L' | split; [ lia | split; [ apply (ctrv_of _ _ _ LS); lia | split; [ apply (ctrv_of _ _ _ L'); lia | split; [ lia | ] ] ] ] ].
  exact (T n' a' (g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)).
Qed.
End MESH.

Notation Gr := (grew ge P no so bnp bsp bna bsa bdp lo).
(* the two real meshes: the side conditions, by computation *)
Definition gok (g0 : ident) : bool := forallb (fun g => negb (Pos.eqb g0 g)) (object_list_processor._gObjectPool :: SL._gCurrentObject :: ldr).
Lemma meshes_side : gok OW.BOXM = true /\ gok OW.LIDM = true
  /\ mesh_b (WMotRLevel.shorts WMotRLevel.box_init) 8 12 2 = true /\ mesh_b (WMotRLevel.shorts WMotRLevel.lid_init) 4 2 1 = true
  /\ Zlength (WMotRLevel.shorts WMotRLevel.box_init) = 66 /\ Zlength (WMotRLevel.shorts WMotRLevel.lid_init) = 24.
Proof. vm_compute. repeat split; reflexivity. Qed.
(* THE BOX (12 surfaces) and THE LID (2) *)
Theorem box_run : forall B, Genv.find_symbol ge OW.BOXM = Some B ->
  forall m t m' vr n a c, ent B (WMotRLevel.shorts WMotRLevel.box_init) OW.D_BOX 2 m n a c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Sq m m' \/ (OW.tsa ge m = false /\ exists n' a', a' <= a + OW.D_BOX /\ Gr Sl m m' n n' a a' (Vptr Ob (Ptrofs.repr oo)) c /\ built Ob oo m' c).
Proof.
  intros B SB. destruct meshes_side as (G1 & _ & M1 & _ & Z1 & _).
  apply (load_run B OW.BOXM _ 8 12 2 SB G1 M1); [ rewrite Z1 | ]; lia.
Qed.
Theorem lid_run : forall B, Genv.find_symbol ge OW.LIDM = Some B ->
  forall m t m' vr n a c, ent B (WMotRLevel.shorts WMotRLevel.lid_init) OW.D_LID 1 m n a c ->
  eval_funcall function_entry2 ge m (Internal SL.f_load_object_collision_model) [] t m' vr ->
  fr Sq m m' \/ (OW.tsa ge m = false /\ exists n' a', a' <= a + OW.D_LID /\ Gr Sl m m' n n' a a' (Vptr Ob (Ptrofs.repr oo)) c /\ built Ob oo m' c).
Proof.
  intros B SB. destruct meshes_side as (_ & G1 & _ & M1 & _ & Z1).
  apply (load_run B OW.LIDM _ 4 2 1 SB G1 M1); [ rewrite Z1 | ]; lia.
Qed.
End L.

(* e_mesh, from the invariant's clause (ObjWorld.ter_ok's mesh_ok) *)
Lemma mesh_dat : forall ge id l m B, OW.mesh_ok ge id l m -> Genv.find_symbol ge id = Some B ->
  forallb (fun x => (-32768 <=? x) && (x <? 32768)) l = true -> dat m B 0 (Zlength l) (shf l).
Proof.
  intros ge id l m B (b & Sb & K) SB R i Hi. rewrite SB in Sb. injection Sb as <-. rewrite Zlength_correct in Hi.
  assert (E : nth_error l (Z.to_nat i) = Some (shf l i)) by (apply nth_error_nth'; lia).
  split; [ replace (0 + 2 * i) with (2 * Z.of_nat (Z.to_nat i)) by lia; exact (K _ _ E) | ].
  rewrite forallb_forall in R. pose proof (R _ (nth_error_In _ _ E)) as Q. cbv beta in Q. apply andb_prop in Q as (Q1 & Q2).
  apply Z.leb_le in Q1. apply Z.ltb_lt in Q2. exact (conj Q1 Q2).
Qed.
Lemma meshes_s16 : forallb (fun x => (-32768 <=? x) && (x <? 32768)) (WMotRLevel.shorts WMotRLevel.box_init) = true
  /\ forallb (fun x => (-32768 <=? x) && (x <? 32768)) (WMotRLevel.shorts WMotRLevel.lid_init) = true.
Proof. vm_compute. split; reflexivity. Qed.
