(* ======================================================================= *)
(* HoldTer.v -- the terrain walk keeps clause H, object by object.           *)
(*   PW        the walk's invariant: core, the stage facts, gMarioPlatform,  *)
(*             S1, and outside a time stop the surface lists (LLS)           *)
(*   CL l      TerWalk's cursor fact: a lid still to run is live, a lid in   *)
(*             D0 or behind the shot's clock is still to run, and outside a time stop no surface names  *)
(*             a slot still to run                                           *)
(*   gco_keep, flg_keep  the loop's own two stores keep both                 *)
(*   coin_unnamed        no surface names a coin formation                   *)
(*   ts_frozen           a lid's or a box's row in the time-stop loop        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require platform_displacement object_list_processor behavior_script area level_update mario camera save_file surface_load behavior_data memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit MWFReal NoAImpliesNoFlyLinked AGates.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjPhase ObjLoop RenderKeep ClearKeep FfWorld SurfLists SurfAdd SurfObj BhvVM ObjStep CollWalk ObjRing.
From SM64.Proofs.WMotRRequiresA Require Import LidHold HoldFrame HoldSame.
From SM64.Proofs.WMotRRequiresA Require LidPlace SurfMore SavePin SurfSame StopFrz SurfRel LidView OtherKeep SpawnWalk EnvUnl.
Import ListNotations.
Local Open Scope Z_scope.
Module BS := behavior_script.
Module SL := surface_load.
Local Opaque CM.load.

Section TER.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variable bm : block.
Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
Variables (bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Notation S1 := (HF.S1 lp pool la).
Notation core := (HF.core lp SavePin.Y_ENT).
Notation r9 := (HF.r9 pool la).
Notation act0 := (HF.act0 pool).
Notation dead := (HF.dead lp).
Notation PL := (HF.PL lp pool la).
Notation SV := (HoldSame.SV lp pool).
Notation SF := (HoldSame.SF lp).
Notation LK := (SurfSame.LK lp).

(* ---- 1. the invariant and the cursor ---- *)
Definition named (m : mem) (x : val) : Prop := exists s, on_part G m s /\ sobj m s = Some x.
(* the lists while objects load: LST once some lids and boxes have loaded *)
Definition LLS (m : mem) : Prop := (exists PB no so bnp bsp bna bsa bdp lo n a, OW.pool_lay no so /\ Ple (Genv.genv_next G) PB
  /\ Genv.find_symbol G SL._sSurfaceNodePool = Some bnp /\ Genv.find_symbol G SL._sSurfacePool = Some bsp
  /\ Genv.find_symbol G SL._gSurfaceNodesAllocated = Some bna /\ Genv.find_symbol G SL._gSurfacesAllocated = Some bsa
  /\ Genv.find_symbol G SL._gDynamicSurfacePartition = Some bdp
  /\ 2908 <= lo <= n /\ n <= OW.NP_CAP /\ 0 <= a <= OW.SP_CAP /\ SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m n a) /\ SurfMore.nbd G m
  (* no node is on two lists: the loader's appends (SurfPut) need it *)
  /\ SurfRel.SEP G m.
Definition vok (m : mem) (v : view) : bool := platv v (gplat G m) && weq v && gent v && tsoff v.
Definition PW (m : mem) : Prop := core m /\ VW lp m (vok m) /\ PL m /\ S1 m /\ (OW.tsa G m = false -> LLS m) /\ SpawnWalk.PIN lp m.
Definition CL (l : list Z) (m : mem) : Prop := exists v, rd_view G m = Some v
  /\ (forall x, In x (v_lids v) -> In (l_k x) l -> live x = true)
  /\ (v_unl v = true -> forall x, In x (v_lids v) -> late v x = true -> In (l_k x) l)
  /\ (OW.tsa G m = false -> forall k, In k l -> 0 <= k < OW.NSLOT -> ~ named m (OW.slot_v pool k)).

(* ---- 2. a step off the view and off the surface pools ---- *)
Lemma lls_lk : forall m m', (forall PB no bnp, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> LK PB no m m') ->
  LLS m -> LLS m'.
Proof.
  intros m m' K ((PB & no & so & bnp & bsp & bna & bsa & bdp & lo & n & a & LY & Np & S1' & S2 & S3 & S4 & S5 & B1 & B2 & B3 & L) & Nb & Sp).
  assert (L2 : Mem.load Mint32 m bnp 0 = Some (Vptr PB no)) by (destruct L; assumption).
  pose proof (K PB no bnp S1' L2) as Kk. split.
  - exists PB, no, so, bnp, bsp, bna, bsa, bdp, lo, n, a. repeat (split; [ assumption | ]).
    eapply SurfSame.lk_lst; eassumption.
  - split; [ | exact (SurfSame.lk_sep lp PB no bnp S1' so m m' LY L2 Kk Sp) ]. destruct Kk as (_ & Kg & _). intros bna' bsa' n' a' E1 E2 R1 R2 L3 L4.
    rewrite (Kg SL._gSurfaceNodesAllocated bna' Mint32 0 ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) E1) in L3.
    rewrite (Kg SL._gSurfacesAllocated bsa' Mint32 0 ltac:(unfold SurfObj.ldr; cbn [app In]; tauto) E2) in L4.
    exact (Nb bna' bsa' n' a' E1 E2 R1 R2 L3 L4).
Qed.
Lemma named_sf : forall m m' x, SF m m' -> named m' x -> named m x.
Proof. intros m m' x F (s & Os & E). destruct (sf_sobj lp m m' s F Os) as (O0 & Eq). exists s. rewrite Eq in E. exact (conj O0 E). Qed.

(* SpawnWalk.PIN reads the globals EnvUnl.two and no other cell *)
Lemma pin_some : forall m m', (forall id b x, In id EnvUnl.two -> Genv.find_symbol G id = Some b -> Mem.load Mint32 m b 0 = Some x -> Mem.load Mint32 m' b 0 = Some x) ->
  SpawnWalk.PIN lp m -> SpawnWalk.PIN lp m'.
Proof.
  intros m m' K (P1 & P2 & P3). split; [ | split ].
  - intros bp bs Sb Ss. apply (K mario._gMarioState bp _ ltac:(unfold EnvUnl.two; cbn [In]; auto) Sb). exact (P1 bp bs Sb Ss).
  - intros b Sb. apply (K behavior_data._bhvBowserCourseRedCoinStar b _ ltac:(unfold EnvUnl.two; cbn [In]; auto) Sb). exact (P2 b Sb).
  - intros bpe bg Sb Sg. destruct (P3 bpe bg Sb Sg) as (o & L). exists o. exact (K memory._gGfxPoolEnd bpe _ ltac:(unfold EnvUnl.two; cbn [In]; auto) Sb L).
Qed.
(* OtherKeep.Hk leaves out gGfxPoolEnd (LinkWalk.xgl), so the caller gives GFP after the step *)
Lemma pin_hk : forall PB no so rs k m m', (forall id b, Genv.find_symbol G id = Some b -> b <> PB) -> OtherKeep.Hk lp pool la PB no so rs k m m' ->
  SpawnWalk.GFP lp m' -> SpawnWalk.PIN lp m -> SpawnWalk.PIN lp m'.
Proof.
  intros PB no so rs k m m' Gl K Gx (P1 & P2 & _). split; [ | split; [ | exact Gx ] ].
  - intros bp bs Sb Ss. exact (OtherKeep.hk_gb lp pool la PB no so Gl rs k m m' Mint32 mario._gMarioState bp 0 _ K ltac:(vm_compute; reflexivity) Sb (P1 bp bs Sb Ss)).
  - intros b Sb. exact (OtherKeep.hk_gb lp pool la PB no so Gl rs k m m' Mint32 behavior_data._bhvBowserCourseRedCoinStar b 0 _ K ltac:(vm_compute; reflexivity) Sb (P2 b Sb)).
Qed.

Theorem same_keep : forall m m', SV m m' -> (forall x, SavePin.hgt G m = Some x -> SavePin.hgt G m' = Some x) -> SF m m' -> gplat G m' = gplat G m -> OW.tsa G m' = OW.tsa G m ->
  (SpawnWalk.PIN lp m -> SpawnWalk.PIN lp m') ->
  (forall v, rd_view G m = Some v -> rd_view G m' = Some v) ->
  (forall PB no bnp, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> LK PB no m m') ->
  (PW m -> PW m') /\ forall l, CL l m -> CL l m'.
Proof.
  intros m m' S Ky F Gp T Pn Vw K. split.
  - intros (C & (v & V & W) & P & Hs & Ls & Pi). pose proof (Vw v V) as V'.
    pose proof C as ((( _ & v1 & p1 & V1 & _ & Hv & _) & _) & _). rewrite V in V1. injection V1 as <-.
    split; [ | split; [ | split; [ | split; [ | split; [ | exact (Pn Pi) ] ] ] ] ].
    + exact (hs_core lp pool la Hp Hl m m' v v S F C V V' Hv eq_refl (fun a b => conj a b) (sv_sav lp pool Hp m m' S Ky (SavePin.low_vw G m m' v v V V' (fun X => X) (fun X => X)))).
    + exists v. split; [ exact V' | ]. unfold vok in *. rewrite Gp. exact W.
    + exact (hs_PL lp pool la Hl m m' S Gp P).
    + exact (hs_S1 lp pool la Hl m m' v v S F V V' eq_refl Hs).
    + rewrite T. intros E. exact (lls_lk m m' K (Ls E)).
  - intros l (v & V & A & B & C). exists v. split; [ exact (Vw v V) | split; [ exact A | split; [ exact B | ] ] ].
    rewrite T. intros E k I Hk N. exact (C E k I Hk (named_sf m m' _ F N)).
Qed.

(* ---- 3. the loop's own two stores ---- *)
Section TWO.
Variables (go : block) (m m' : mem).
Hypothesis Sgo : Genv.find_symbol G BS._gCurrentObject = Some go.
Hypothesis O : OW.obj_w G bm m.
Hypothesis Ph : RenderKeep.phiw lp bm m.
Hypothesis Nb : Ple (Mem.nextblock m) (Mem.nextblock m').
Hypothesis KL : forall ch b z, b <> go -> (b = pool -> exists j d, pd d (size_chunk ch) /\ z = j * OW.OSZ + d) -> Mem.load ch m' b z = Mem.load ch m b z.

Lemma two_g : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id BS._gCurrentObject = false -> Pos.eqb id OLP._gObjectPool = false ->
  forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros id b Sb N1 N2 ch z. apply KL.
  - intros ->. rewrite (Genv.genv_vars_inj G _ _ Sb Sgo), Pos.eqb_refl in N1. discriminate N1.
  - intros ->. rewrite (Genv.genv_vars_inj G _ _ Sb Hp), Pos.eqb_refl in N2. discriminate N2.
Qed.
Lemma two_dyn : forall b, Ple (Genv.genv_next G) b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros b N ch z. apply KL; [ intros -> | intros ->; exfalso ];
    [ pose proof (Genv.genv_symb_range G _ Sgo) as Q | pose proof (Genv.genv_symb_range G _ Hp) as Q ]; unfold Ple, Plt in *; lia.
Qed.
Lemma two_ids : forall l, forallb (fun id => negb (Pos.eqb id BS._gCurrentObject || Pos.eqb id OLP._gObjectPool)) l = true ->
  forall id b, In id l -> Genv.find_symbol G id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros l F id b I Sb. pose proof (proj1 (forallb_forall _ _) F id I) as Q. cbv beta in Q. apply negb_true_iff, orb_false_iff in Q as (Q1 & Q2).
  exact (two_g id b Sb Q1 Q2).
Qed.
Lemma two_gl : forall ch id z, Pos.eqb id BS._gCurrentObject = false -> Pos.eqb id OLP._gObjectPool = false -> gl G m' ch id z = gl G m ch id z.
Proof.
  intros ch id z N1 N2. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:Sb; [ | reflexivity ].
  rewrite !CM.load_eq. exact (two_g id b Sb N1 N2 ch z).
Qed.
Lemma two_sv : SV m m'.
Proof.
  constructor.
  - apply two_ids. vm_compute. reflexivity.
  - intros ch z _. apply two_gl; vm_compute; reflexivity.
  - apply HoldSame.sp_pd. intros ch k d D. apply KL; [ | intros _; exists k, d; exact (conj D eq_refl) ].
    intros E. rewrite E in Hp. pose proof (Genv.genv_vars_inj G _ _ Hp Sgo) as Q. vm_compute in Q. discriminate Q.
  - unfold rd_cut. rewrite two_gl by (vm_compute; reflexivity). destruct (gl G m Mint32 CA._gCamera 0) as [[| | | | | b o]|] eqn:E; try reflexivity.
    unfold gl in E. destruct (Genv.find_symbol G CA._gCamera) as [bg|] eqn:Sg; [ | discriminate E ]. rewrite CM.load_eq in E.
    rewrite !CM.load_eq, (two_dyn b (cam_dyn lp bm m Ph bg b o Sg E)). reflexivity.
Qed.
Lemma two_lk : forall PB no bnp, Genv.find_symbol G SL._sSurfaceNodePool = Some bnp -> Mem.load Mint32 m bnp 0 = Some (Vptr PB no) -> LK PB no m m'.
Proof.
  intros PB no bnp Sn Ln. split; [ exact Nb | split ].
  - intros g b ch z I Sb. revert g b I Sb ch z. apply two_ids. vm_compute. reflexivity.
  - intros ch z _. apply two_dyn.
    destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
    destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no1 & so & Np & _ & (b2 & S2 & L2) & _).
    rewrite Sn in S2. injection S2 as <-. rewrite Ln in L2. injection L2 as -> _. exact Np.
Qed.
Lemma two_tsa : OW.tsa G m' = OW.tsa G m.
Proof.
  unfold OW.tsa. destruct (Genv.find_symbol G SL._gTimeStopState) as [b|] eqn:Sb; [ | reflexivity ].
  rewrite (two_g _ b Sb) by (vm_compute; reflexivity). reflexivity.
Qed.
Lemma two_view : forall v, rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros v V. destruct (view_t lp pool la Hp Hl m v V) as (T & X & Z).
  rewrite (sv_view lp bm SafeB pool la Hp Hl m m' v (v_time v) (v_sx v) (v_sz v) O two_sv V).
  - destruct v; reflexivity.
  - rewrite two_gl by (vm_compute; reflexivity). exact T.
  - rewrite two_gl by (vm_compute; reflexivity). exact X.
  - rewrite two_gl by (vm_compute; reflexivity). exact Z.
Qed.
Theorem two_keep : (PW m -> PW m') /\ forall l, CL l m -> CL l m'.
Proof.
  destruct O as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no1 & so & Np & _ & (b2 & S2 & L2) & _).
  apply same_keep; [ exact two_sv | intros x0 X0; unfold SavePin.hgt in *; rewrite two_gl by (vm_compute; reflexivity); exact X0 | exact (SurfSame.lk_sf lp P no1 b2 S2 bm m O L2 m' (two_lk P no1 b2 S2 L2)) | | exact two_tsa | | exact two_view | exact two_lk ].
  - unfold gplat. apply two_gl; vm_compute; reflexivity.
  - apply pin_some. intros id b x I Sb Lx. rewrite (two_ids EnvUnl.two ltac:(vm_compute; reflexivity) id b I Sb). exact Lx.
Qed.
End TWO.

Theorem gco_keep : forall go m m' x, Genv.find_symbol G BS._gCurrentObject = Some go -> OW.obj_w G bm m -> RenderKeep.phiw lp bm m ->
  Mem.store Mint32 m go 0 x = Some m' -> (PW m -> PW m') /\ forall l, CL l m -> CL l m'.
Proof.
  intros go m m' x Sgo O Ph St. apply (two_keep go m m' Sgo O Ph).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch b z N _. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact N.
Qed.
Theorem flg_keep : forall go k m m' x, Genv.find_symbol G BS._gCurrentObject = Some go -> OW.obj_w G bm m -> RenderKeep.phiw lp bm m ->
  Mem.store Mint16signed m pool (k * OW.OSZ + 2) x = Some m' -> (PW m -> PW m') /\ forall l, CL l m -> CL l m'.
Proof.
  intros go k m m' x Sgo O Ph St. apply (two_keep go m m' Sgo O Ph).
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ St). apply Ple_refl.
  - intros ch b z _ N. apply (Mem.load_store_other _ _ _ _ _ _ St). destruct (eq_block b pool) as [E | E]; [ right | left; exact E ].
    destruct (N E) as (j & d & D & ->). unfold pd, OW.OSZ in *. pose proof (size_chunk_pos ch). cbn [size_chunk]. lia.
Qed.

(* ---- 4. no surface names a coin formation (ObjWorld.cls_ok) ---- *)
Lemma coin_nsp : existsb (Pos.eqb OW.COINF) OW.sp_scripts = false.
Proof. vm_compute. reflexivity. Qed.
Theorem coin_unnamed : forall m k, OW.obj_w G bm m -> 0 <= k < OW.NSLOT -> OW.runs G pool m k OW.COINF = true -> ~ named m (OW.slot_v pool k).
Proof.
  intros m k (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C) Hk R (s & (hd & (id & b & o & I & Sb & L0) & Os) & E).
  rewrite Hp in E1. injection E1 as <-.
  destruct (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & so & Np & G1 & G2 & LY & W).
  destruct (W id b _ hd I Sb L0) as (l & Wl & Fl).
  pose proof (OW.swalk_on_list P no m hd s Os _ l Wl) as Is.
  destruct (proj1 (Forall_forall _ _) Fl s Is) as (o' & -> & In' & _).
  assert (Lo : Mem.load Mint32 m P (Ptrofs.unsigned o' + OW.S_OBJ) = Some (OW.slot_v pool k)).
  { cbn [sobj Mem.loadv] in E. rewrite OW.uadd_small in E by (pose proof (OW.in_sp_lim _ _ In'); unfold OW.SURF_SZ in *; lia). exact E. }
  destruct (proj2 (proj2 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C)) P no so id b _ hd l o' k Np G1 G2 I Sb L0 Wl Is In' Hk Lo) as (st & _ & Isp & ((b1 & S1' & L1) & _)).
  unfold OW.runs, OW.ld32 in R. rewrite CM.load_eq, L1 in R. apply OW.sym_is_sound in R.
  pose proof (Genv.genv_vars_inj G _ _ S1' R) as Q. rewrite Q in Isp.
  assert (X : existsb (Pos.eqb OW.COINF) OW.sp_scripts = true) by (apply existsb_exists; exists OW.COINF; exact (conj Isp (Pos.eqb_refl _))).
  rewrite coin_nsp in X. discriminate X.
Qed.
(* ---- 5. the time-stop loop: a lid or a box is frozen ---- *)
Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_on).
Lemma a_ow : forall m, A m -> OW.obj_w G bm m /\ RenderKeep.phiw lp bm m.
Proof. intros m (_ & P & _ & _ & _ & O). exact (conj O P). Qed.
(* in a time stop with the cannon open there is no lid (tsoff), so D0 asks nothing *)
Lemma cl_tail : forall k l m, PW m -> OW.tsa G m = true -> CL (k :: l) m -> CL l m.
Proof.
  intros k l m (_ & (v1 & V1 & W) & _) T (v & V & A1 & _ & C). rewrite V in V1. injection V1 as <-.
  exists v. split; [ exact V | split; [ intros x I J; exact (A1 x I (or_intror J)) | split; [ | intros E; congruence ] ] ].
  intros U x I _. exfalso. unfold vok in W. apply andb_prop in W as [_ W]. unfold tsoff in W. rewrite U in W. cbn [negb orb] in W.
  apply orb_true_iff in W as [W | W].
  - destruct (v_lids v); [ destruct I | discriminate W ].
  - pose proof (bitoff_f _ _ W) as Q. rewrite (tsa_bit lp m (v_time v) (proj1 (view_t lp pool la Hp Hl m v V))) in T. congruence.
Qed.
Lemma frz_of : forall m rs k, LP.places G m -> OW.rings m pool la = Some rs -> In k (nth 9 rs []) ->
  OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true -> LP.frz m pool (k * OW.OSZ).
Proof.
  intros m rs k (p1 & l1 & lk & bk & E1 & E2 & RL & RB & HL & HB) R I D. rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  unfold ring_runs in RL, RB. rewrite (ObjLoop.rings_nth _ _ _ _ R 9 ltac:(unfold OW.NLIST; lia)) in RL, RB. injection RL as <-. injection RB as <-.
  destruct D as [D | D].
  - destruct (HB k ltac:(apply filter_In; exact (conj I D))) as (x & y & z & l & _ & _ & _ & _ & B). exact (conj (LP.bx_it _ _ _ _ _ B) (LP.bx_af _ _ _ _ _ B)).
  - destruct (HL k ltac:(apply filter_In; exact (conj I D))) as (x & y & z & l & _ & _ & _ & (_ & _ & F) & _). exact F.
Qed.
(* the same without the cursor, for a row that has no walk around it (TurnRow) *)
Theorem ts_froz : forall k rs le m t le' m' out, A m -> PW m ->
  OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true ->
  le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) Sskip) t le' m' out ->
  (PW m' /\ (forall l, CL l m -> CL l m') /\ OW.rings m' pool la = Some rs)
  /\ exists go m1 i, Genv.find_symbol G BS._gCurrentObject = Some go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
    /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m'.
Proof.
  intros k rs le m t le' m' out HA HP R I D Hv Hx. destruct (a_ow m HA) as (O & Ph).
  pose proof HP as (((_ & Pl) & _) & _).
  pose proof (frz_of m rs k Pl R I D) as Fz. pose proof O as O1.
  destruct O1 as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs1 & fs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & C).
  rewrite Hp in E1. injection E1 as <-. rewrite Hl in E2. injection E2 as <-.
  pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R1. rewrite R in R1. injection R1 as <-.
  pose proof (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C) as (Nd & _). pose proof (NoDup_app_remove_r _ _ Nd) as Nr.
  destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & I1 & Lm & _).
  pose proof (LidView.ring_rng pool la m rs 9 k R ltac:(unfold OW.NLIST; lia) I) as Hk.
  pose proof (LidView.ring_rng pool la m rs 0 km R ltac:(unfold OW.NLIST; lia) I1) as Hkm.
  assert (N : k <> km) by (intros ->; exact (CollWalk.nodup_disj rs 0 9 km Nr ltac:(discriminate) I1 I)).
  destruct (SymbolicLinking.linkorder_resolves_symbol lp BS.prog BS._gCurrentObject _ (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (go & Sgo).
  assert (Ne : forall id b, Genv.find_symbol G id = Some b -> Pos.eqb id BS._gCurrentObject = false -> b <> go).
  { intros id b Sb Q ->. rewrite (Genv.genv_vars_inj G _ _ Sb Sgo), Pos.eqb_refl in Q. discriminate Q. }
  destruct (StopFrz.frz_body lp H12 go pool gmo k km m le t le' m' out Sgo E5 (Ne _ _ Hp eq_refl) (Ne _ _ E5 eq_refl) Hk Hkm N Lm Fz Hv Hx) as (m1 & i & St1 & St2).
  destruct (ObjStep.gco_step lp H12 bm Hbm_sym bc oc0 SafeB Hbc_sym Hoc0 go pool k m m1 Sgo Hp St1 HA) as (HA1 & Hc1 & R1).
  destruct (ObjStep.flg_step lp bm Hbm_sym bc oc0 SafeB Hbc_sym go pool k m1 m' i Hp (Ne _ _ Hp eq_refl) St2 HA1 Hc1) as (_ & _ & R2).
  destruct (a_ow m1 HA1) as (O1 & Ph1).
  destruct (gco_keep go m m1 _ Sgo O Ph St1) as (K1 & K2). destruct (flg_keep go k m1 m' _ Sgo O1 Ph1 St2) as (K3 & K4).
  split; [ | exists go, m1, i; exact (conj Sgo (conj St1 St2)) ].
  split; [ exact (K3 (K1 HP)) | split; [ exact (fun l HC => K4 _ (K2 _ HC)) | rewrite (R2 la Hl), (R1 la Hl); exact R ] ].
Qed.
Theorem ts_frozen : forall k pre post rs le m t le' m' out, A m -> PW m -> OW.tsa G m = true ->
  OW.rings m pool la = Some rs -> nth 9 rs [] = pre ++ k :: post -> OW.runs G pool m k OW.BOXS = true \/ OW.runs G pool m k OW.LIDS = true ->
  CL (k :: post) m -> le ! OLP._firstObj = Some (OW.slot_v pool k) ->
  exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre OLP.f_update_objects_during_time_stop) Sskip) t le' m' out ->
  (PW m' /\ CL post m' /\ OW.rings m' pool la = Some rs)
  /\ exists go m1 i, Genv.find_symbol G BS._gCurrentObject = Some go /\ Mem.store Mint32 m go 0 (OW.slot_v pool k) = Some m1
    /\ Mem.store Mint16signed m1 pool (k * OW.OSZ + 2) (Vint i) = Some m'.
Proof.
  intros k pre post rs le m t le' m' out HA HP T R E D HC Hv Hx.
  assert (I : In k (nth 9 rs [])) by (rewrite E; apply in_or_app; right; left; reflexivity).
  destruct (ts_froz k rs le m t le' m' out HA HP R I D Hv Hx) as ((H1 & H2 & H3) & H4).
  exact (conj (conj H1 (conj (H2 _ (cl_tail k post m HP T HC)) H3)) H4).
Qed.
(* slot k is still to run in this frame: if it is a lid, it is live (one is removed only in its own update,
   and unloaded in the same frame), and outside a time stop no surface names it *)
Definition to_run (k : Z) (m : mem) : Prop := exists l, In k l /\ CL l m.
(* ---- 6. THE SPINE'S TERRAIN ROW as the walk asks it ----
   ObjLoop.ter_row, from a memory where the walk's own invariant PW holds, on
   the side b of the time stop its loop runs on, the running slot under its
   budget by its own number, and still to run.  PROVED in TurnRow (from Hobj_cou_t and the
   turns of a box and a lid) *)
Definition ter_sp (b : bool) (f : function) : Prop :=
  forall hd v le m t le' m' out, A m -> PW m -> OW.tsa G m = b -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd v -> ObjLoop.vbud G m v ->
    (forall k, OW.tsa G m = false -> 0 <= k < OW.NSLOT -> v = OW.slot_v pool k -> OW.ctrv G m + OW.sdyn G pool m k <= OW.NS + OW.DS) ->
    (forall k rs, OW.rings m pool la = Some rs -> In k (nth 9 rs []) -> v = OW.slot_v pool k -> to_run k m) ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    A m' /\ ObjLoop.in_ring_l G bm ObjLoop.ter_ls m' hd v /\ ObjLoop.ter_post G m m' v.
End TER.
