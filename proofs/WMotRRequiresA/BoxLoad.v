(* ======================================================================= *)
(* BoxLoad.v -- the exclamation box's mesh load, and its action 2 whole.     *)
(*   BLD        what a load asks of the surface lists (LidUpd.LD0 with the   *)
(*              box's 12 triangles)                                          *)
(*   load_box   one run of the loader at a box: its place goes on, `ds` and  *)
(*              every other slot's off_box go on, and the frame              *)
(*   act2_run   act2_pre, then load_box                                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require LoadSm.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake.
From SM64.Proofs.WMotRRequiresA Require FpuFloor FpuValue WMotRLevel.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidStep LidReal LidView BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidMove LidSurf SurfMore LidUpd.
Import ListNotations.
Local Open Scope Z_scope.
Module LP := LidPlace.
Module LU := LidUpd.
Notation BOXL := (WMotRLevel.shorts WMotRLevel.box_init).

Lemma slot_v_inj : forall pool j k, 0 <= j < NSLOT -> 0 <= k < NSLOT -> slot_v pool j = slot_v pool k -> j = k.
Proof.
  intros pool j k Hj Hk E. unfold slot_v in E. assert (E1 : Ptrofs.repr (j * OSZ) = Ptrofs.repr (k * OSZ)) by congruence. clear E. rename E1 into E. apply (f_equal Ptrofs.unsigned) in E.
  unfold NSLOT, OSZ in *. rewrite !Ptrofs.unsigned_repr in E by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.
Lemma box_rng : forall x y z, In (x, y, z) box_xyz -> -20000 <= x <= 20000 /\ -19000 <= y <= 19000 /\ -20000 <= z <= 20000.
Proof.
  intros x y z I. vm_compute in I. repeat (destruct I as [E | I]; [ injection E as <- <- <-; lia | ]). destruct I.
Qed.

Section BLOAD.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables pool bco PB : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (no so : ptrofs) (bnp bsp bna bsa bdp : block).
Hypothesis Snp : Genv.find_symbol G SL._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G SL._sSurfacePool = Some bsp.
Hypothesis Sna : Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol G SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation KD := (LU.KDg pool k0).
Variable BB : block.
Hypothesis SBB : Genv.find_symbol G BOXM = Some BB.
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Lemma bHoo : 0 <= oo /\ oo + 608 <= 4294967295. Proof. exact (slot_num k0 Hk0). Qed.

(* the surface lists: well formed; outside a time stop also the sine table
   and room for the box's twelve triangles *)
Definition BLD (m : mem) : Prop := pool_lay no so /\ exists lo n a, 2908 <= lo <= n /\ n <= NP_CAP /\ 0 <= a <= SP_CAP
  /\ lst G PB no so bnp bsp bna bsa bdp lo m n a /\ (tsa G m = false -> sine_ok G m /\ n + 48 <= NP_CAP /\ a + 12 <= SP_CAP).
(* after it *)
Definition BLS (m : mem) : Prop := exists lo n a, 2908 <= lo <= n /\ n <= NP_CAP /\ 0 <= a <= SP_CAP /\ lst G PB no so bnp bsp bna bsa bdp lo m n a.
Definition SDb (m m' : mem) : Prop := (ds G m -> ds G m') /\ (forall k, 0 <= k < NSLOT -> k <> k0 -> off_box G pool m k -> off_box G pool m' k)
  /\ SurfMore.SM G (slot_v pool k0) m m'.
(* what the load writes *)
Definition Pld (d : Z) : Prop := 2 <= d < 4 \/ 80 <= d < 84 \/ 412 <= d < 416 \/ 540 <= d < 604.
Definition Wld : reg := fun b z => Rg pool oo Pld b z \/ PBW PB no so b z \/ b = bna \/ b = bsa \/ b = bdp.
Lemma rg_ap : forall P, apart G PB (Rg pool oo P).
Proof.
  intros P b z (-> & _). split; [ exact (Gl _ _ Hp) | ]. intros g Ig Sg.
  assert (N : forallb (fun g => negb (Pos.eqb OLP._gObjectPool g)) ldr = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in N. pose proof (N g Ig) as Q. cbv beta in Q. rewrite <- (Genv.genv_vars_inj G _ _ Sg Hp), Pos.eqb_refl in Q. discriminate Q.
Qed.
Lemma ld_rg : forall P m m' lo n a, pool_lay no so -> 2908 <= lo <= n -> n <= NP_CAP -> 0 <= a <= SP_CAP -> fr (Rg pool oo P) m m' ->
  lst G PB no so bnp bsp bna bsa bdp lo m n a -> lst G PB no so bnp bsp bna bsa bdp lo m' n a /\ SDb m m'.
Proof.
  intros P m m' lo n a LY B1 B2 B3 R L. unfold NP_CAP, SP_CAP in *.
  destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp _ m m' n a ltac:(lia) B3 (rg_ap P) L R) as (L' & Q1 & Q2).
  split; [ exact L' | split; [ exact Q1 | split; [ intros k _ _; exact (Q2 pool k) | ] ] ].
  exact (SurfMore.quiet_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) _ m m' n a ltac:(lia) B3 (rg_ap P) L R _).
Qed.
Lemma sd_t : forall a b c, SDb a b -> SDb b c -> SDb a c.
Proof. intros a b c (A1 & A2 & A3) (B1 & B2 & B3). split; [ auto | split; [ | exact (SurfMore.sm_t _ _ _ _ _ A3 B3) ] ]. intros k Hk N O. exact (B2 k Hk N (A2 k Hk N O)). Qed.
Lemma tsa_rg : forall P m m', (forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) -> fr (Rg pool oo P) m m' -> tsa G m' = tsa G m.
Proof.
  intros P m m' GV R. unfold tsa. destruct (Genv.find_symbol G surface_load._gTimeStopState) as [bt|] eqn:St; [ | reflexivity ].
  rewrite (fr_load _ _ _ _ _ _ R (GV _ _ St)); [ reflexivity | ]. intros i _ (E & _). revert E. ne St Hp.
Qed.
Lemma sin_pool : forall b, Genv.find_symbol G MU._gSineTable = Some b -> b <> pool.
Proof. intros b Sb. ne Sb Hp. Qed.
Lemma bld_rg : forall P m m', (forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) -> fr (Rg pool oo P) m m' -> BLD m -> BLD m' /\ SDb m m'.
Proof.
  intros P m m' GV R (LY & lo & n & a & B1 & B2 & B3 & L & S). destruct (ld_rg P m m' lo n a LY B1 B2 B3 R L) as (L' & D).
  split; [ | exact D ]. split; [ exact LY | exists lo, n, a ]. repeat (split; [ assumption | ]). rewrite (tsa_rg P m m' GV R). intros T.
  destruct (S T) as (Sn & S1 & S2). split; [ exact (sin_fr G pool oo sin_pool P m m' R Sn) | auto ].
Qed.

(* the load *)
Theorem load_box : forall x y z m t m1 vr, In (x, y, z) box_xyz ->
  mesh_ok G BOXM BOXL m -> (forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) ->
  Mem.load Mint32 m bco 0 = Some (slot_v pool k0) -> Mem.load Mint32 m pool (oo + 536) = Some (Vptr BB (Ptrofs.repr 0)) ->
  BLD m -> LP.placed m pool oo (LP.boxT x y z) (LP.boxT x y z) -> scales pool oo m 2 ->
  eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr ->
  LP.placed m1 pool oo (LP.boxT x y z) (LP.boxT x y z) /\ KD (fun d => 0 <= d < 608 /\ ~ Pld d) m m1 /\ fr Wld m m1 /\ BLS m1 /\ SDb m m1.
Proof.
  intros x y z m t m1 vr I9 Mm GV Lc M (LY & lo & n & a & B1 & B2 & B3 & Ls & LS) PL SC H.
  destruct (box_rng _ _ _ I9) as (Rx & _ & Rz).
  destruct (LP.placed_xf _ _ _ _ (LP.boxT_r x y z) PL) as (c & Wc & XF).
  assert (KW : fr Wld m m1 -> KD (fun d => 0 <= d < 608 /\ ~ Pld d) m m1).
  { intros F. apply (LU.kd_fr _ _ _ _ F). intros d (D & N) [(_ & Q) | [Q | [Q | [Q | Q]]]].
    - apply N. replace d with (oo + d - oo) by lia. exact Q.
    - exact (Gl _ _ Hp (proj1 Q)).
    - revert Q; ne Hp Sna.
    - revert Q; ne Hp Ssa.
    - revert Q; ne Hp Sdp. }
  assert (Go : exists lo1 n1 a1, 0 <= lo1 /\ ent G PB no so bnp bsp bna bsa bdp bco lo1 pool oo BB BOXL D_BOX 2 m n1 a1 c
    /\ (tsa G m = false -> lo1 = lo /\ n1 = n /\ a1 = a /\ n + 48 <= NP_CAP /\ a + 12 <= SP_CAP)).
  { assert (Hc : (forall j, 0 <= j < 3 -> -20000 <= c j <= 20000) /\ -20001 <= c 4 /\ c 5 <= 20001) by (unfold LP.boxT in Wc; pose proof (box_rng _ _ _ I9); split; [ apply cases3; lia | lia ]).
    pose proof (mesh_dat _ _ _ _ _ Mm SBB (proj1 meshes_s16)) as DT.
    destruct (tsa G m) eqn:T0.
    - exists 0, 0, 0. split; [ lia | split; [ | discriminate ] ]. change D_BOX with 12. unfold NP_CAP, SP_CAP.
      constructor; [ exact GV | exact Lc | exact M | exact DT | unfold NP_CAP; lia | unfold SP_CAP; lia | exact Hc | rewrite T0; discriminate ].
    - destruct (LS eq_refl) as (Sn & R1 & R2). exists lo, n, a. split; [ lia | split; [ | auto ] ]. change D_BOX with 12.
      constructor; [ exact GV | exact Lc | exact M | exact DT | lia | lia | exact Hc | intros _; exact (conj Ls (conj SC (conj XF Sn))) ]. }
  destruct Go as (lo1 & n1 & a1 & Hlo & EN & LE).
  destruct (box_run G (Hcs lp H12) (LU.sq_real lp H12 Hsq) (LU.sqv_real lp H12 Hsv) PB no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Hco Gl lo1 Hlo
    (LU.fns_real lp H12) (LU.fns2_real lp H12) pool oo Hp bHoo BB SBB m t m1 vr n1 a1 c EN H)
    as [F | (Ts & n' & a' & Ha' & Gr & Bu)].
  - assert (F1 : fr (Rg pool oo Pld) m m1).
    { apply (fr_impl _ _ _ _) with (2 := F). intros b i _ [(-> & Q) | (-> & Q)]; (split; [ reflexivity | unfold Pld; lia ]). }
    assert (K : KD (fun d => 0 <= d < 608 /\ ~ (2 <= d < 4 \/ 412 <= d < 416)) m m1).
    { apply (LU.kd_fr _ _ _ _ F). intros d (D & N) [(_ & Q) | (_ & Q)]; lia. }
    assert (F2 : fr Wld m m1) by (apply (fr_impl _ _ _ _) with (2 := F1); intros b i _ Q; left; exact Q).
    destruct (ld_rg Pld m m1 lo n a LY B1 B2 B3 F1 Ls) as (L' & D).
    split; [ exact (LU.plw_kd _ _ _ m m1 K ltac:(unfold LU.PRd; intros; lia) PL) | split; [ exact (KW F2) | split; [ exact F2 | split; [ | exact D ] ] ] ].
    exists lo, n, a. auto.
  - destruct (LE Ts) as (-> & -> & -> & R1 & R2). change (a' <= a + 12) in Ha'. unfold NP_CAP, SP_CAP in *.
    pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga. pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn.
    assert (NX : forall i, ~ Sl pool oo PB i) by (intros i [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact (Gl _ _ Hp (eq_sym Q))).
    assert (F2 : fr Wld m m1).
    { apply (fr_impl _ _ _ _) with (2 := g_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr).
      intros b i _ [Q | [[(-> & Q) | (-> & Q)] | [(-> & Q) | (-> & Q)]]]; [ | left; split; [ reflexivity | unfold Pld; lia ] .. ].
      right. unfold Fld, rng in Q. destruct Q as [(Q & _) | [(Q & _) | [(Q & Q1) | [(j & J & Q & Q1) | [(Q & Q1) | (Q & _)]]]]]; auto;
        left; (split; [ exact Q | unfold SI_SPAN; lia ]). }
    pose proof (KW F2) as K. pose proof Wc as (W0 & W1 & W2 & W3 & _).
    split; [ | split; [ exact K | split; [ exact F2 | split ] ] ].
    + destruct PL as [(c0 & Wc0 & PO & AN) _]. constructor.
      * exists c0. split; [ exact Wc0 | split ].
        -- exact (LU.pos_kd _ m m1 _ K ltac:(unfold Pld; intros; lia) PO).
        -- exact (LU.ang_kd _ m m1 _ K ltac:(unfold Pld; intros; lia) AN).
      * right. destruct Bu as (tb & to & Tb & Mt). exists tb, to, c. exact (conj Tb (conj Wc Mt)).
    + exists lo, n', a'. split; [ lia | split; [ unfold NP_CAP; lia | split; [ unfold SP_CAP; lia | exact (g_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) ] ] ].
    + assert (Rc : -20000 <= c 0 <= 20000 /\ -20000 <= c 2 <= 20000 /\ 1 <= c 3 <= 2) by lia. split; [ | split ].
      * exact (LidSurf.box_ds G PB no so bnp bsp bna bsa bdp lo LY Sna Ssa Sdp Gl (Sl pool oo) m m1 n n' a a' _ c NX ltac:(lia) ltac:(lia) Rc Ls Gr x y z I9 W0 W2 W3).
      * (* the new surfaces are the box's, not slot k's *)
        intros k Hk Nk. unfold off_box.
        apply (LidSurf.grew_per G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo (fun m0 s => sobj m0 s = Some (slot_v pool k) -> ds_at m0 outb s)
          (Sl pool oo) m m1 n n' a a' _ c NX ltac:(lia) ltac:(lia) ltac:(lia) Ls Gr).
        -- intros i Hi KE. exact (LidSurf.slot_ds PB so (fun v => v = Some (slot_v pool k)) outb m m1 i KE).
        -- intros i Hi _ E. exfalso. pose proof (g_ob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr i Hi) as Lo.
           unfold LidSurf.srf_at, sobj in E. cbn [Mem.loadv] in E.
           assert (Ea : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (Ptrofs.unsigned so + 48 * i)) (Ptrofs.repr 44)) = Ptrofs.unsigned so + 48 * i + 44).
           { pose proof (lay no so LY) as Hl. rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; change Ptrofs.max_unsigned with 4294967295;
               rewrite ?Ptrofs.unsigned_repr; try (change Ptrofs.max_unsigned with 4294967295); lia. }
           rewrite Ea, Lo in E. apply Nk. symmetry. apply (slot_v_inj pool k0 k Hk0 Hk). unfold slot_v in *. congruence.
      * refine (SurfMore.grew_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo ltac:(lia) (Sl pool oo) m m1 n n' a a' _ c _ (conj _ _) (conj _ _) Ls Gr _); [ | lia .. | ].
        2: { exact (LoadSm.box_wr G (Hcs lp H12) (LU.sq_real lp H12 Hsq) (LU.sqv_real lp H12 Hsv) PB no so LY bnp bsp bna bsa bdp bco Snp Ssp Sna Ssa Sdp Hco Gl lo Hlo
               (LU.fns_real lp H12) (LU.fns2_real lp H12) pool oo Hp bHoo BB SBB x y z I9 m t m1 vr n n' a a' _ c W0 ltac:(lia) W2 W3 ltac:(lia) ltac:(lia) ltac:(lia) EN Ls Gr H). }
        intros b i Q. apply (rg_ap (fun _ => True) b i). split; [ | exact I ]. destruct Q as [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact Q.
Qed.

(* ---- action 2, whole ---- *)
Notation at_box m a t H lo hi := (bcs pool bco oo m a t H lo hi).
Definition Pa2 (d : Z) : Prop := P2 d \/ Pld d.
Definition Wa2 : reg := fun b z => Rg pool oo Pa2 b z \/ PBW PB no so b z \/ b = bna \/ b = bsa \/ b = bdp.
Theorem act2_run : forall x y z m t0 m1 vr t, In (x, y, z) box_xyz -> 0 <= t <= Int.max_signed ->
  mesh_ok G BOXM BOXL m -> (forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) ->
  Mem.load Mint32 m pool (oo + 536) = Some (Vptr BB (Ptrofs.repr 0)) ->
  BLD m -> LP.placed m pool oo (LP.boxW x y z) (LP.boxT x y z) -> scales pool oo m 2 -> (exists lo hi, at_box m 2 t y lo hi /\ (t <> 0 -> lo = y /\ hi = y)) -> hbx G pool m ->
  eval_funcall function_entry2 G m (Internal BA.f_exclamation_box_act_2) [] t0 m1 vr ->
  exists a', at_box m1 a' t y y y /\ (a' = 2 \/ a' = 3 /\ LP.cl m1 pool (oo + 176) 0 30 /\ LP.cl m1 pool (oo + 228) (-8) 0)
    /\ LP.placed m1 pool oo (LP.boxW x y z) (LP.boxT x y z) /\ scales pool oo m1 2 /\ fr Wa2 m m1 /\ BLS m1 /\ SDb m m1.
Proof.
  intros x y z m t0 m1 vr t I9 Ht Mm GV M LD PL SC (lo & hi & J & Ey) HB Ev.
  assert (Nco : bco <> pool) by (ne Hco Hp).
  assert (Oh : forall id f, (prog_defmap object_helpers.prog) ! id = Some (Gfun (Internal f)) -> is_fn G id f)
    by (intros id f D; exact (is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) D)).
  destruct (act2_pre G (Hcs lp H12) pool bco oo Hco bHoo Nco ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity) (fun id co Hc => SymbolicLinking.linkorder_comp_env_extends lp object_helpers.prog id co (linked12_LO_object_helpers lp H12) Hc) ltac:(apply Oh; vm_compute; reflexivity) ltac:(apply Oh; vm_compute; reflexivity)
    m t0 m1 vr t y lo hi Ht J HB Ev) as (mm & a' & (b & fd & t1 & vr1 & Sb & Fb & Run) & F & Jm & Ha).
  assert (Jm' : at_box mm a' t y y y).
  { destruct (Z.eqb_spec t 0) as [E | N]; [ exact Jm | destruct (Ey N) as (-> & ->); exact Jm ]. }
  clear Jm Ey J. rewrite (LU.sl_fn lp H12 _ _ LU.dm_ld b fd Sb Fb) in Run.
  assert (GVm : forall g b0, Genv.find_symbol G g = Some b0 -> Mem.valid_block mm b0).
  { intros g b0 S. unfold Mem.valid_block. eapply Plt_Ple_trans; [ exact (GV g b0 S) | exact (proj1 F) ]. }
  assert (K2 : KD (fun d => 0 <= d < 608 /\ ~ P2 d) m mm).
  { apply (LU.kd_fr _ _ _ _ F). intros d (_ & N) (_ & Q). apply N. replace d with (oo + d - oo) by lia. exact Q. }
  assert (Mmm : mesh_ok G BOXM BOXL mm).
  { destruct Mm as (b0 & S0 & L0). exists b0. split; [ exact S0 | ]. intros j v Hj. apply (fr_keep _ _ _ _ _ _ _ F (L0 j v Hj)). intros i _ (E & _). revert E. ne S0 Hp. }
  destruct (bld_rg P2 m mm GV F LD) as (LDm & D1).
  destruct (box_rng _ _ _ I9) as (_ & Ry & _).
  assert (PLm : LP.placed mm pool oo (LP.boxT x y z) (LP.boxT x y z)).
  { destruct PL as [(c0 & (W0 & W1 & W2 & W3) & PO & AN) TH].
    assert (ANc : ang_ok pool oo mm (LP.cofe x y z 1 y y)) by (pose proof (LU.ang_kd _ m mm _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) AN) as [Q | (_ & Q)]; [ lia | right; split; [ reflexivity | exact Q ] ]). destruct (j_y _ _ _ _ _ _ _ _ _ Jm') as (fy & Ly & By). constructor.
    - exists (LP.cofe x y z 1 y y). split; [ unfold LP.boxT, LP.cofe; cbn; lia | split; [ | exact ANc ] ]. unfold pos_ok. apply cases3.
      + pose proof (LU.psf_kd _ m mm 0 _ _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) (LU.pos_f _ _ 0 PO ltac:(lia))) as Q. rewrite W0 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
      + exists fy. split; [ replace (oo + 160 + 4 * 1) with (oo + 164) by lia; exact Ly | ]. change (LP.cofe x y z 1 y y 1) with y. split; [ apply (fin_le y y); [ lia | lia | exact By ] | intros _; exact By ].
      + pose proof (LU.psf_kd _ m mm 2 _ _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) (LU.pos_f _ _ 2 PO ltac:(lia))) as Q. rewrite W2 in Q. destruct Q as (f & L & B). exists f. split; [ exact L | split; [ exact B | intros J; discriminate J ] ].
    - exact (LU.thr_kd _ m mm _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) TH). }
  assert (Mm536 : Mem.load Mint32 mm pool (oo + 536) = Some (Vptr BB (Ptrofs.repr 0))).
  { apply (K2 Mint32 536 _); [ cbn [size_chunk]; unfold P2, Ph, Pvs; intros; lia | exact M ]. }
  destruct (load_box x y z mm t1 m1 vr1 I9 Mmm GVm (j_cur _ _ _ _ _ _ _ _ _ Jm') Mm536 LDm PLm (LU.scl_kd _ m mm _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) SC) Run)
    as (P1 & K & FW & BS1 & D2).
  assert (Kc1 : forall a lo0 hi0, 88 <= a -> a + 4 <= 400 -> LP.cl mm pool (oo + a) lo0 hi0 -> LP.cl m1 pool (oo + a) lo0 hi0)
    by (intros a lo0 hi0 A1 A2; apply (LU.cl_kd _ mm m1 _ _ _ K); unfold Pld; intros; lia).
  exists a'. split; [ | split; [ | split; [ exact (LP.placed_impl _ _ _ _ _ _ _ (LP.boxT_W x y z) (fun c H => H) P1) | split; [ | split; [ | split; [ exact BS1 | exact (sd_t _ _ _ D1 D2) ] ] ] ] ] ].
  - destruct Jm' as [J1 J2 J3 J4 J5 J6 J7]. constructor.
    + apply (fr_keep _ _ _ _ _ _ _ FW J1). intros i _ [(E & _) | [E | [E | [E | E]]]]; [ exact (Nco E) | exact (Gl _ _ Hco (proj1 E)) | revert E; ne Hco Sna | revert E; ne Hco Ssa | revert E; ne Hco Sdp ].
    + apply (K Mint32 332 _); [ cbn [size_chunk]; unfold Pld; intros; lia | exact J2 ].
    + apply (K Mint32 340 _); [ cbn [size_chunk]; unfold Pld; intros; lia | exact J3 ].
    + exact (LU.bst_kd _ mm m1 K ltac:(unfold Pld; intros; lia) J4).
    + apply (Kc1 164); [ lia | lia | exact J5 ].
    + apply (Kc1 360); [ lia | lia | exact J6 ].
    + exact (LU.nd_kd _ mm m1 K ltac:(unfold Pld; intros; lia) J7).
  - destruct Ha as [E | (E & V & Gv)]; [ left; exact E | right ]. split; [ exact E | split; [ apply (Kc1 176); [ lia | lia | exact V ] | apply (Kc1 228); [ lia | lia | exact Gv ] ] ].
  - apply (LU.scl_kd _ mm m1 _ K); [ unfold Pld; intros; lia | ]. exact (LU.scl_kd _ m mm _ K2 ltac:(unfold P2, Ph, Pvs; intros; lia) SC).
  - eapply fr_trans; [ refine (fr_impl _ _ _ _ _ F) | refine (fr_impl _ _ _ _ _ FW) ]; intros b0 i _ Q.
    + left. destruct Q as (E & Q). split; [ exact E | left; exact Q ].
    + destruct Q as [(E & Q) | Q]; [ left; split; [ exact E | right; exact Q ] | right; exact Q ].
Qed.
End BLOAD.
