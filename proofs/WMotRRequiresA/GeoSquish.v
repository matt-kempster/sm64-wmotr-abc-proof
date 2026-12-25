(* ======================================================================= *)
(* GeoSquish (GOAL 2, 2026-12-24): INPUT_SQUISHED (0x40) stays clear over  *)
(* the real update_mario_geometry_inputs, and over the whole real          *)
(* update_mario_inputs, in a world with SquishData.sq_data.                *)
(*                                                                          *)
(* The walk of the generated body (GeoFoot.geo_body_eq), callee by callee   *)
(* (GeoCalls): the last find_floor and vec3f_find_ceil ran at one (x, z),   *)
(* m->pos's, and nothing after them writes pos, floor, ceil, floorHeight or *)
(* ceilHeight before the squish test; so at the test the floor and the      *)
(* ceiling are a pair SquishData.sq_guard_false speaks about, and the only  *)
(* `input |= 0x40` of the body is not reached.                              *)
(*   geo_squish   the geometry call                                         *)
(*   umi_squish   update_mario_inputs (UmiSplit.umi_shape around it):       *)
(*                afterwards input has neither 0x40 nor 0x882, and every    *)
(*                surface reads as before (sk), so sq_data still holds      *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Linking Ctypesdefs.
From SM64.Generated Require mario math_util surface_collision level_update.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv
  MarioModel.MathGeomGated MarioModel.MathBodies MarioModel.RealFrameValue MarioModel.RealFrameLinked
  WMotRRequiresA.FloorList WMotRRequiresA.FloorHeight WMotRRequiresA.CeilPair WMotRRequiresA.FloorExec
  WMotRRequiresA.AirXc WMotRRequiresA.FpWalk WMotRRequiresA.BodyFrame WMotRRequiresA.LsContract
  WMotRRequiresA.UmiFoot WMotRRequiresA.GeoFoot WMotRRequiresA.GeoCalls WMotRRequiresA.SquishData.
From SM64.Proofs.WMotRRequiresA Require CeilHeight FfWorld FrameSplit ProRows RenderAnim LtwFrame
  TerrainSound UmiSplit.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module LU := SM64.Generated.level_update.
Module RA := RenderAnim.

(* ---------------------------------------------------------------------- *)
(* 0. THE SURFACE FOOTPRINT: the partitions' cells and every block that is *)
(* no global's (the pools' among them) read the same.  Transitive, needs no*)
(* world fact, and gives sq_data at the end from sq_data at the start.     *)
(* ---------------------------------------------------------------------- *)
Section SK.
Variable G : genv.
Definition sk (m m' : mem) : Prop :=
  Ple (Mem.nextblock m) (Mem.nextblock m')
  /\ (forall id b, In id part_ids -> Genv.find_symbol G id = Some b ->
        forall ch z, Mem.load ch m' b z = Mem.load ch m b z)
  /\ (forall b, ~ Plt b (Genv.genv_next G) -> Plt b (Mem.nextblock m) ->
        forall ch z, Mem.load ch m' b z = Mem.load ch m b z).

Lemma sk_trans : forall a b c, sk a b -> sk b c -> sk a c.
Proof.
  intros a b c (N1 & P1 & Q1) (N2 & P2 & Q2). split; [exact (Ple_trans _ _ _ N1 N2) |]. split.
  - intros id bl Hi Hs ch z. rewrite (P2 id bl Hi Hs). exact (P1 id bl Hi Hs ch z).
  - intros bl H V ch z. rewrite (Q2 bl H (Plt_Ple_trans _ _ _ V N1)). exact (Q1 bl H V ch z).
Qed.

Theorem sk_sq : forall m m' gp szS rl, sk m m' -> Wff G m gp szS rl -> sq_data G m -> sq_data G m'.
Proof.
  intros m m' gp szS rl (_ & P & Q) (_ & _ & _ & W4 & _ & W6 & _).
  apply (sq_data_back G m m').
  - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). left. exists id, bp, z, x.
    do 4 (split; [assumption |]). cbn [Mem.loadv] in *. rewrite <- (P id bp Hin Hs). exact Hl.
  - intros hd (id & bp & z & x & Hin & Hs & Hz & Hx & Hl). left. exists id, bp, z, x.
    do 4 (split; [assumption |]). cbn [Mem.loadv] in *. rewrite <- (P id bp Hin Hs). exact Hl.
  - intros hd s Hp Ho. apply (ol_back_v m _ hd (proj1 (W6 hd Hp)) m' s); [| exact Ho].
    intros b z Hb V. exact (Q b Hb V Mint32 z).
  - intros hd b o Hp Ho ch z. destruct (W4 hd _ Hp Ho) as (b' & o' & E & V & _). injection E as <- <-.
    apply Q; [| exact V]. pose proof (proj2 (W6 hd Hp) b o Ho) as L. unfold Plt, Ple in *. lia.
Qed.
End SK.

Section LP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) LU._gMarioStates = Some bm.
Local Notation G := (lp_ge lp).

Let LOm : linkorder mario.prog lp := linked12_LO_mario lp H12.
Let LOs : linkorder surface_collision.prog lp := linked12_LO_surf lp H12.
Let LOmath : linkorder math_util.prog lp := linked12_LO_math lp H12.
Let LOl : linkorder level_update.prog lp := linked12_LO_lvl lp H12.

Let HC : cenv_has G := cenv_has_link lp LOs.
Let Rffl : ffl_pinned G := res_link lp _ _ _ LOs dm_ffl.
Let Rfcl : CeilList.fcl_pinned G := res_link lp _ _ _ LOs dm_fcl.
Let Rwl : WallFind.wfl_pinned G := res_link lp _ _ _ LOs dm_wfl.
Let Rff : resolves_to G mario._find_floor surface_collision.f_find_floor := res_link lp _ _ _ LOs dm_ff.
Let Rfc : resolves_to G mario._find_ceil surface_collision.f_find_ceil := res_link lp _ _ _ LOs dm_fc.
Let Rfw : resolves_to G surface_collision._find_wall_collisions surface_collision.f_find_wall_collisions
  := res_link lp _ _ _ LOs dm_fw.
Let Rwat : resolves_to G mario._find_water_level surface_collision.f_find_water_level :=
  res_link lp _ _ _ LOs dm_wl.
Let Rat : resolves_to G math_util._atan2_lookup math_util.f_atan2_lookup := res_link lp _ _ _ LOmath dm_al.
Let Ra2 : resolves_to G mario._atan2s math_util.f_atan2s := res_link lp _ _ _ LOmath dm_a2.
Let Rts : resolves_to G mario._mario_get_terrain_sound_addend mario.f_mario_get_terrain_sound_addend :=
  res_link lp _ _ _ LOm dm_ts.

Lemma dm_wall : (prog_defmap surface_collision.prog) ! M._f32_find_wall_collision
  = Some (Gfun (Internal surface_collision.f_f32_find_wall_collision)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_gas : (prog_defmap surface_collision.prog) ! M._find_poison_gas_level
  = Some (Gfun (Internal surface_collision.f_find_poison_gas_level)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_vfc : (prog_defmap mario.prog) ! M._vec3f_find_ceil = Some (Gfun (Internal mario.f_vec3f_find_ceil)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cp : (prog_defmap math_util.prog) ! M._vec3f_copy = Some (Gfun (Internal math_util.f_vec3f_copy)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_slip : (prog_defmap mario.prog) ! M._mario_floor_is_slippery
  = Some (Gfun (Internal mario.f_mario_floor_is_slippery)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cls : (prog_defmap mario.prog) ! M._mario_get_floor_class
  = Some (Gfun (Internal mario.f_mario_get_floor_class)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ltw : (prog_defmap level_update.prog) ! M._level_trigger_warp
  = Some (Gfun (Internal LU.f_level_trigger_warp)).
Proof. vm_compute. reflexivity. Qed.

Lemma gwalks : geo_walks G = true.
Proof. pose proof geo_chk12 as W. rewrite (ge12_ok lp H12) in W. exact W. Qed.

Ltac from_g :=
  let W := fresh "W" in
  pose proof gwalks as W; unfold geo_walks in W;
  repeat match type of W with (_ && _) = true => apply andb_true_iff in W as [W ?] end;
  assumption.

Lemma C0 : cell_is G (mpos 0) 60 4 = true.  Proof. from_g. Qed.
Lemma C1 : cell_is G (mpos 1) 64 4 = true.  Proof. from_g. Qed.
Lemma C2 : cell_is G (mpos 2) 68 4 = true.  Proof. from_g. Qed.
Lemma Cf : cell_is G e_floor 104 4 = true.  Proof. from_g. Qed.
Lemma Cc : cell_is G e_ceil 100 4 = true.   Proof. from_g. Qed.
Lemma Cfh : cell_is G e_fh 112 4 = true.    Proof. from_g. Qed.
Lemma Cch : cell_is G e_ch 108 4 = true.    Proof. from_g. Qed.
Lemma Cp : fld_is G mposa 60 = true.        Proof. from_g. Qed.

Local Notation V0 := (Vptr bm Ptrofs.zero).
Local Notation xs := (exec_stmt function_entry2 G empty_env).

(* ---------------------------------------------------------------------- *)
(* 1. Mario's cells through the parameter.                                 *)
(* ---------------------------------------------------------------------- *)

Lemma cell_inv : forall a d s, cell_is G a d s = true -> lv_cell G M._m a = Some (d, s).
Proof.
  intros a d s H. unfold cell_is in H. destruct (lv_cell G M._m a) as [[d' s'] |]; [| discriminate H].
  apply andb_true_iff in H as [A B]. apply Z.eqb_eq in A, B. subst. reflexivity.
Qed.

Lemma cell_lv : forall a d s le m loc ofs bf, cell_is G a d s = true -> le ! M._m = Some V0 ->
  eval_lvalue G empty_env le m a loc ofs bf -> loc = bm /\ ofs = Ptrofs.repr d /\ bf = Full.
Proof.
  intros a d s le m loc ofs bf C Hg L.
  destruct (lv_cell_sound G M._m bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg (cell_inv _ _ _ C) L) as (A & B & D & _).
  rewrite Ptrofs.add_zero_l in B. auto.
Qed.

Lemma rd : forall a d s ch le m v, cell_is G a d s = true -> 0 <= d <= 4096 ->
  access_mode (typeof a) = By_value ch -> le ! M._m = Some V0 ->
  eval_expr G empty_env le m a v -> Mem.load ch m bm d = Some v.
Proof.
  intros a d s ch le m v C Hd Am Hg E.
  pose proof (cell_inv _ _ _ C) as C'.
  inv E; try discriminate C'.
  destruct (cell_lv _ _ _ _ _ _ _ _ C Hg H) as (-> & -> & ->).
  inv H0; try congruence.
  rewrite Am in H1. injection H1 as <-. cbn [Mem.loadv] in H2.
  rewrite Ptrofs.unsigned_repr in H2 by (change Ptrofs.max_unsigned with 4294967295; lia). exact H2.
Qed.

Lemma st : forall a d s ch rhs le m t le' m' out, cell_is G a d s = true -> 0 <= d <= 4096 ->
  access_mode (typeof a) = By_value ch -> le ! M._m = Some V0 ->
  xs le m (Sassign a rhs) t le' m' out ->
  exists v2 v, eval_expr G empty_env le m rhs v2 /\ sem_cast v2 (typeof rhs) (typeof a) m = Some v
    /\ Mem.store ch m bm d v = Some m' /\ le' = le /\ out = Out_normal.
Proof.
  intros a d s ch rhs le m t le' m' out C Hd Am Hg X.
  apply RA.assign_inv in X as (b & o & bf & v2 & v & L & E & Cs & A & -> & ->).
  destruct (cell_lv _ _ _ _ _ _ _ _ C Hg L) as (-> & -> & ->).
  pose proof (RA.store_by_value G _ _ _ _ _ _ _ ch Am eq_refl A) as St.
  rewrite Ptrofs.unsigned_repr in St by (change Ptrofs.max_unsigned with 4294967295; lia).
  exists v2, v. auto.
Qed.

(* &m->f *)
Lemma adr : forall a ty d s le m v, cell_is G a d s = true -> le ! M._m = Some V0 ->
  eval_expr G empty_env le m (Eaddrof a ty) v -> v = Vptr bm (Ptrofs.repr d).
Proof.
  intros a ty d s le m v C Hg E. inv E; [| inv H].
  match goal with L : eval_lvalue _ _ _ _ a _ _ _ |- _ => rename L into L0 end.
  destruct (cell_lv _ _ _ _ _ _ _ _ C Hg L0) as (-> & -> & _). reflexivity.
Qed.

(* m->pos *)
Lemma parr : forall le m v, le ! M._m = Some V0 -> eval_expr G empty_env le m mposa v ->
  v = Vptr bm (Ptrofs.repr 60).
Proof.
  intros le m v Hg E.
  destruct (ev_arr G _ _ _ _ _ _ _ _ _ E) as (loc & ofs & bf & L & ->).
  pose proof Cp as C. unfold fld_is in C. destruct (mfield G M._m mposa) as [[d ty] |] eqn:F; [| discriminate C].
  apply Z.eqb_eq in C. subst d.
  destruct (mfield_sound G M._m bm Ptrofs.zero _ _ _ _ _ _ _ _ _ Hg F L) as (-> & -> & _).
  rewrite Ptrofs.add_zero_l. reflexivity.
Qed.

(* &m->pos[i] *)
Lemma pel : forall i d s le m v, cell_is G (mpos i) d s = true -> le ! M._m = Some V0 ->
  eval_expr G empty_env le m (mposp i) v -> v = Vptr bm (Ptrofs.repr d).
Proof.
  intros i d s le m v C Hg E. pose proof E as E0.
  apply RA.ev_binop in E as (v1 & v2 & E1 & E2 & Sb).
  apply (parr _ _ _ Hg) in E1. apply eval_expr_Econst_int_val in E2. subst v1 v2.
  change (typeof mposa) with (tarray tfloat 3) in Sb. cbn [typeof] in Sb.
  rewrite ProRows.sb_add_pf in Sb. injection Sb as <-.
  assert (L : eval_lvalue G empty_env le m (mpos i) bm
                (Ptrofs.add (Ptrofs.repr 60) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr i)))) Full)
    by (apply eval_Ederef; exact E0).
  destruct (cell_lv _ _ _ _ _ _ _ _ C Hg L) as (_ & -> & _). reflexivity.
Qed.

Lemma cast_f : forall v w m, sem_cast v tfloat tfloat m = Some w -> w = v.
Proof. intros v w m H. destruct v; cbn in H; try discriminate H; injection H as <-; reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The world of the call.                                              *)
(* ---------------------------------------------------------------------- *)

Variable gp : meminj.
Variable rl : list (option val).
Variable m0 : mem.
Hypothesis Hsr : forall b, is_static G b -> rblk rl b.
Hypothesis Hbr : rblk rl bm.
Hypothesis W0 : Wff G m0 gp FfWorld.SZ_SURFACE rl.
Hypothesis SQ : sq_data G m0.
Hypothesis Vm : Mem.valid_block m0 bm.

Lemma Nbm : ~ is_static G bm.
Proof.
  intros (id & Hin & Hs).
  assert (N : id <> LU._gMarioStates).
  { unfold ff_statics in Hin. cbn [In] in Hin.
    destruct Hin as [<- | [<- | [<- | []]]]; intros E; vm_compute in E; discriminate E. }
  exact (Genv.global_addresses_distinct G N Hs Hbm eq_refl).
Qed.

(* every cell of Mario's state the walk may write *)
Definition WA : list (Z * Z) := [(60, 12); (104, 4); (112, 4); (100, 4); (108, 4)] ++ geo_cells.

Definition IB (m m' : mem) : Prop := forall K, K = KS \/ K = KA -> ib bm K m -> ib bm K m'.
Lemma ib_refl : forall m, IB m m.  Proof. intros m K _ H. exact H. Qed.
Lemma ib_trans : forall a b c, IB a b -> IB b c -> IB a c.
Proof. intros a b c H1 H2 K HK H. exact (H2 K HK (H1 K HK H)). Qed.

(* the state so far *)
Definition J (m : mem) : Prop := Stp G bm WA m0 m /\ IB m0 m.

Lemma J_v : forall m, J m -> Mem.valid_block m bm.
Proof. intros m (S & _). exact (stp_valid G bm _ _ _ _ S Vm). Qed.
Lemma J_w : forall m, J m -> Wff G m gp FfWorld.SZ_SURFACE rl.
Proof. intros m (S & _). exact (stp_wff G bm gp rl Hsr Hbr _ _ _ S W0). Qed.

Lemma stp_ib : forall ws m m', Stp G bm ws m m' -> Mem.valid_block m bm -> off ws 2 2 = true -> IB m m'.
Proof.
  intros ws m m' S V O K _ H i L. apply H.
  rewrite <- (stp_bm G bm Nbm ws m m' Mint16unsigned 2 S V O). exact L.
Qed.

Definition incl_b (ws : list (Z * Z)) : bool :=
  forallb (fun c => existsb (fun c' => Z.eqb (fst c) (fst c') && Z.eqb (snd c) (snd c')) WA) ws.
Lemma incl_ok : forall ws, incl_b ws = true -> incl ws WA.
Proof.
  intros ws H c Hc. unfold incl_b in H. rewrite forallb_forall in H. specialize (H c Hc).
  apply existsb_exists in H as (c' & Hin & E). apply andb_true_iff in E as (A & B).
  apply Z.eqb_eq in A, B. destruct c, c'. cbn [fst snd] in A, B. subst. exact Hin.
Qed.

Lemma J_step : forall ws m m', J m -> Stp G bm ws m m' -> incl_b ws = true -> off ws 2 2 = true -> J m'.
Proof.
  intros ws m m' HJ S I O. pose proof HJ as (S0 & I0). split.
  - exact (stp_trans G bm _ _ _ _ S0 (stp_mono G bm _ _ _ _ (incl_ok _ I) S)).
  - exact (ib_trans _ _ _ I0 (stp_ib _ _ _ S (J_v _ HJ) O)).
Qed.

Lemma J0 : J m0.
Proof. split; [apply stp_refl | apply ib_refl]. Qed.

(* a store of a listed 4-byte cell *)
Lemma st4 : forall m d v m',
  Mem.store Mfloat32 m bm d v = Some m' -> Stp G bm [(d, 4)] m m'.
Proof.
  intros m d v m' S. refine (st_stp G bm _ _ _ Mfloat32 d v m' (stp_refl G bm _ m) _ S).
  cbn [existsb fst snd size_chunk]. rewrite !Z.leb_refl. reflexivity.
Qed.

(* the floor pair: m->floor is a floor hit (of m0) at the s16 casts of
   m->pos's x / z, at m->floorHeight -- or a NULL / unread cell *)
Definition PF (m : mem) (xv zv : val) (hf : float32) : Prop :=
  Mem.load Mfloat32 m bm 60 = Some xv /\ Mem.load Mfloat32 m bm 68 = Some zv
  /\ Mem.load Mfloat32 m bm 112 = Some (Vsingle hf)
  /\ forall f, Mem.load Mint32 m bm 104 = Some f -> nn f \/ FP G m0 f (ycast xv) (ycast zv) hf.
Definition PC (m : mem) (xv zv : val) (hc : float32) : Prop :=
  Mem.load Mfloat32 m bm 108 = Some (Vsingle hc)
  /\ exists c, Mem.load Mint32 m bm 100 = Some c
       /\ ((c = Vint Int.zero /\ hc = CeilHeight.c20000) \/ CP G m0 c (ycast xv) (ycast zv) hc).

Lemma PF_keep : forall ws m m' xv zv hf, Stp G bm ws m m' -> Mem.valid_block m bm ->
  off ws 60 4 && off ws 68 4 && off ws 112 4 && off ws 104 4 = true -> PF m xv zv hf -> PF m' xv zv hf.
Proof.
  intros ws m m' xv zv hf S V O (A & B & C & D).
  repeat (apply andb_true_iff in O as [O ?]).
  unfold PF. rewrite !(stp_bm G bm Nbm ws m m' Mfloat32 _ S V) by assumption.
  rewrite (stp_bm G bm Nbm ws m m' Mint32 104 S V) by assumption. auto.
Qed.
Lemma PC_keep : forall ws m m' xv zv hc, Stp G bm ws m m' -> Mem.valid_block m bm ->
  off ws 108 4 && off ws 100 4 = true -> PC m xv zv hc -> PC m' xv zv hc.
Proof.
  intros ws m m' xv zv hc S V O (A & B).
  apply andb_true_iff in O as [O1 O2].
  unfold PC. rewrite (stp_bm G bm Nbm ws m m' Mfloat32 _ S V) by assumption.
  rewrite (stp_bm G bm Nbm ws m m' Mint32 100 S V) by assumption. auto.
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. The pieces.                                                          *)
(* ---------------------------------------------------------------------- *)

Ltac tneq := let HH := fresh in intros HH; vm_compute in HH; discriminate HH.
Ltac glob_none := apply PTree.gempty.

Lemma wall_run : forall o r le m t le' m' out, J m -> le ! M._m = Some V0 ->
  xs le m (wall_st o r) t le' m' out -> J m' /\ le' = le /\ out = Out_normal.
Proof.
  intros o r le m t le' m' out HJ Hg X. unfold wall_st in X.
  apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & ->).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOs dm_wall) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 0) _ |- _ => apply (pel _ _ _ _ _ _ C0 Hg) in He; subst end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 1) _ |- _ => apply (pel _ _ _ _ _ _ C1 Hg) in He; subst end.
  repeat match goal with He : eval_expr _ _ _ _ (mposp 2) _ |- _ => apply (pel _ _ _ _ _ _ C2 Hg) in He; subst end.
  repeat match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  pose proof (wall_stp G bm gp rl Hsr Hbr HC Rfw Rwl m _ _ _ m' _ (J_w _ HJ) (J_v _ HJ) Hcall) as S.
  split; [exact (J_step _ _ _ HJ S eq_refl eq_refl) | split; reflexivity].
Qed.

Lemma ff_run : forall tx ty tz tr le m t le' m' out,
  forallb (fun x => negb (Pos.eqb x M._m)) [tx; ty; tz; tr]
  && negb (Pos.eqb tx ty) && negb (Pos.eqb tx tz) && negb (Pos.eqb ty tz) = true ->
  J m -> le ! M._m = Some V0 -> xs le m (ff_st tx ty tz tr) t le' m' out ->
  J m' /\ le' ! M._m = Some V0 /\ out = Out_normal /\ exists xv zv hf, PF m' xv zv hf.
Proof.
  intros tx ty tz tr le m t le' m' out Hn HJ Hg X. unfold ff_st in X.
  cbn [forallb] in Hn.
  repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
  repeat match goal with H : negb _ = true |- _ => apply negb_true_iff, Pos.eqb_neq in H end.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (xv & Ex & -> & -> & _).
  apply seq_n in X4 as (t5 & le5 & m5 & t6 & X5 & X6); [| reflexivity].
  apply RA.set_inv in X5 as (yv & Ey & -> & -> & _).
  apply seq_n in X6 as (t7 & le7 & m7 & t8 & X7 & X8); [| reflexivity].
  apply RA.set_inv in X7 as (zv & Ez & -> & -> & _).
  assert (G1 : (PTree.set tx xv le) ! M._m = Some V0) by (rewrite PTree.gso by congruence; exact Hg).
  assert (G2 : (PTree.set ty yv (PTree.set tx xv le)) ! M._m = Some V0) by (rewrite PTree.gso by congruence; exact G1).
  assert (G3 : (PTree.set tz zv (PTree.set ty yv (PTree.set tx xv le))) ! M._m = Some V0)
    by (rewrite PTree.gso by congruence; exact G2).
  apply (rd _ _ _ Mfloat32 _ _ _ C0 ltac:(lia) eq_refl Hg) in Ex.
  apply (rd _ _ _ Mfloat32 _ _ _ C2 ltac:(lia) eq_refl G2) in Ez.
  apply RA.call_inv in X8 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ Rff Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => apply (adr _ _ _ _ _ _ _ Cf G3) in He; subst end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar tx _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite !PTree.gso in He by congruence; rewrite PTree.gss in He; injection He as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar ty _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite PTree.gso in He by congruence; rewrite PTree.gss in He; injection He as <- end.
  match goal with He : eval_expr _ _ _ _ (Etempvar tz _) _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite PTree.gss in He; injection He as <- end.
  cbn [typeof] in *.
  repeat match goal with Hc : sem_cast _ tfloat tfloat _ = Some _ |- _ => apply cast_f in Hc; subst end.
  pose proof (J_v _ HJ) as Vv. pose proof (J_w _ HJ) as Ww.
  destruct (ff_stp G bm gp rl Hsr Hbr Nbm HC Rffl m _ _ _ 104 _ _ _ Ww Vv ltac:(lia) Hcall) as (S1 & h & -> & F).
  pose proof (J_step _ _ _ HJ S1 eq_refl eq_refl) as J1.
  cbn [set_opttemp] in X2.
  match type of X2 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G4 : L ! M._m = Some V0) by (rewrite PTree.gso by congruence; exact G3) end.
  apply (st _ _ _ Mfloat32 _ _ _ _ _ _ _ Cfh ltac:(lia) eq_refl G4) in X2 as (v2 & v & E2 & Cv & Sv & -> & ->).
  apply eval_expr_Etempvar_val in E2. rewrite PTree.gss in E2. injection E2 as <-.
  cbn [typeof] in Cv. apply cast_f in Cv. subst v.
  pose proof (st4 _ _ _ _ Sv) as S2.
  pose proof (J_step _ _ _ J1 S2 eq_refl eq_refl) as J2. pose proof (J_v _ J1) as V1.
  split; [exact J2 |]. split; [exact G4 |]. split; [reflexivity |].
  exists xv, zv, h. split; [| split; [| split]].
  - rewrite (stp_bm G bm Nbm _ _ _ Mfloat32 60 S2 V1 eq_refl), (stp_bm G bm Nbm _ _ _ Mfloat32 60 S1 Vv eq_refl). exact Ex.
  - rewrite (stp_bm G bm Nbm _ _ _ Mfloat32 68 S2 V1 eq_refl), (stp_bm G bm Nbm _ _ _ Mfloat32 68 S1 Vv eq_refl). exact Ez.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Sv). reflexivity.
  - intros f L. rewrite (stp_bm G bm Nbm _ _ _ Mint32 104 S2 V1 eq_refl) in L.
    destruct (F f L) as [N | P]; [left; exact N | right].
    exact (fp_back G bm gp rl Hsr Hbr _ _ _ _ _ _ _ (proj1 HJ) W0 P).
Qed.

Lemma null_run : forall le m t le' m' out xv zv hf, J m -> le ! M._m = Some V0 -> PF m xv zv hf ->
  xs le m null_st t le' m' out ->
  J m' /\ le' ! M._m = Some V0 /\ out = Out_normal /\ exists xv zv hf, PF m' xv zv hf.
Proof.
  intros le m t le' m' out xv zv hf HJ Hg P X. unfold null_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply RA.set_inv in X1 as (v1 & _ & -> & -> & _).
  assert (G1 : (PTree.set M._t'41 v1 le) ! M._m = Some V0) by (rewrite PTree.gso by tneq; exact Hg).
  apply RA.if_inv in X2 as (v & b & _ & _ & X2). destruct b.
  - apply seq_n in X2 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
    apply seq_n in X3 as (t5 & le5 & m5 & t6 & X5 & X6); [| reflexivity].
    apply RA.set_inv in X5 as (v5 & _ & -> & -> & _).
    assert (G2 : (PTree.set M._t'45 v5 (PTree.set M._t'41 v1 le)) ! M._m = Some V0)
      by (rewrite PTree.gso by tneq; exact G1).
    unfold cp_st in X6.
    apply RA.call_inv in X6 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
    rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOmath dm_cp) Hsf Hff) in Hcall.
    inversion Eal; subst.
    match goal with He : eval_expr _ _ _ _ mposa _ |- _ => apply (parr _ _ _ G2) in He; subst end.
    match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ =>
      change (typeof mposa) with (tarray tfloat 3) in Hc; cbn in Hc; injection Hc as <- end.
    pose proof (cp_stp G bm m _ _ _ _ (J_v _ HJ) Hcall) as S.
    refine (ff_run _ _ _ _ _ _ _ _ _ _ _ (J_step _ _ _ HJ S eq_refl eq_refl) G2 X4). vm_compute. reflexivity.
  - apply RA.skip_inv in X2 as (-> & -> & ->). split; [exact HJ |]. split; [exact G1 |]. split; [reflexivity |].
    exists xv, zv, hf. exact P.
Qed.

Lemma ceil_run : forall le m t le' m' out xv zv hf, J m -> le ! M._m = Some V0 -> PF m xv zv hf ->
  xs le m ceil_st t le' m' out ->
  J m' /\ le' ! M._m = Some V0 /\ out = Out_normal /\ PF m' xv zv hf /\ exists hc, PC m' xv zv hc.
Proof.
  intros le m t le' m' out xv zv hf HJ Hg P X. unfold ceil_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (v3 & _ & -> & -> & _).
  assert (G1 : (PTree.set M._t'40 v3 le) ! M._m = Some V0) by (rewrite PTree.gso by tneq; exact Hg).
  apply RA.call_inv in X4 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_vfc) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ mposa _ |- _ => apply (parr _ _ _ G1) in He; subst end.
  match goal with He : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => apply (adr _ _ _ _ _ _ _ Cc G1) in He; subst end.
  repeat match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  pose proof (J_v _ HJ) as Vv. pose proof (J_w _ HJ) as Ww.
  destruct (vfc_stp G bm gp rl Hsr Hbr Nbm HC Rfcl Rfc m _ _ _ _ Ww Vv Hcall)
    as (S1 & xv' & zv' & h & Lx & Lz & -> & c & L & F).
  pose proof (J_step _ _ _ HJ S1 eq_refl eq_refl) as J1.
  destruct P as (Px & Pz & P3).
  assert (xv' = xv) by congruence. assert (zv' = zv) by congruence. subst xv' zv'.
  cbn [set_opttemp] in X2.
  match type of X2 with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G4 : L ! M._m = Some V0) by (rewrite PTree.gso by tneq; exact G1) end.
  apply (st _ _ _ Mfloat32 _ _ _ _ _ _ _ Cch ltac:(lia) eq_refl G4) in X2 as (v2 & v & E2 & Cv & Sv & -> & ->).
  apply eval_expr_Etempvar_val in E2. rewrite PTree.gss in E2. injection E2 as <-.
  cbn [typeof] in Cv. apply cast_f in Cv. subst v.
  pose proof (st4 _ _ _ _ Sv) as S2.
  pose proof (J_step _ _ _ J1 S2 eq_refl eq_refl) as J2. pose proof (J_v _ J1) as V1.
  split; [exact J2 |]. split; [exact G4 |]. split; [reflexivity |]. split.
  - exact (PF_keep _ _ _ _ _ _ S2 V1 eq_refl (PF_keep _ _ _ _ _ _ S1 Vv eq_refl (conj Px (conj Pz P3)))).
  - exists h. split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Sv); reflexivity |].
    exists c. split; [rewrite (stp_bm G bm Nbm _ _ _ Mint32 100 S2 V1 eq_refl); exact L |].
    destruct F as [N | P]; [left; exact N | right].
    exact (cp_back G bm gp rl Hsr Hbr _ _ _ _ _ _ _ (proj1 HJ) W0 P).
Qed.

Lemma gas_run : forall le m t le' m' out, J m -> le ! M._m = Some V0 -> xs le m gas_st t le' m' out ->
  Stp G bm [] m m' /\ J m' /\ le' ! M._m = Some V0 /\ out = Out_normal.
Proof.
  intros le m t le' m' out HJ Hg X. unfold gas_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X2); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (v3 & _ & -> & -> & _).
  apply seq_n in X4 as (t5 & le5 & m5 & t6 & X5 & X6); [| reflexivity].
  apply RA.set_inv in X5 as (v5 & _ & -> & -> & _).
  apply RA.call_inv in X6 as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOs dm_gas) Hsf Hff) in Hcall.
  apply RA.set_inv in X2 as (v2 & _ & -> & -> & ->).
  pose proof (gas_stp G bm m _ _ _ _ Hcall) as S.
  split; [exact S |]. split; [exact (J_step _ _ _ HJ S eq_refl eq_refl) |].
  split; [| reflexivity]. cbn [set_opttemp].
  rewrite !PTree.gso by tneq. exact Hg.
Qed.

(* the pieces under UmiFoot's two walks *)
Lemma geo_memid : forall optid a al le m t le' m' out, geo_ok a al = true ->
  xs le m (Scall optid a al) t le' m' out -> m' = m.
Proof.
  intros optid a al le m t le' m' out Hok Hx.
  destruct (is_call_inv _ _ Hok) as (fid & targs & tres & cc & -> & Hin).
  destruct (scall_evar_inv2 _ _ _ _ _ _ _ _ _ _ _ _ Hx (PTree.gempty _ _) eq_refl)
    as (b & fd & tyargs & tyres & cc' & vargs & vres & Hs & Hf & _ & _ & Hev).
  destruct Hin as [<- | [<- | [<- | [<- | []]]]].
  - rewrite (find_funct_res _ _ _ _ _ Ra2 Hs Hf) in Hev.
    exact (proj1 (atan2s_value_contract G Rat _ _ _ _ _ Hev)).
  - rewrite (find_funct_res _ _ _ _ _ Rwat Hs Hf) in Hev.
    exact (proj1 (find_water_level_value_contract G _ _ _ _ _ Hev)).
  - rewrite (find_funct_res _ _ _ _ _ Rts Hs Hf) in Hev.
    exact (proj1 (TerrainSound.terrain_sound_value_contract G _ _ _ _ _ Hev)).
  - rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOm dm_slip) Hs Hf) in Hev.
    exact (slip_memid G (res_link lp _ _ _ LOm dm_cls) _ _ _ _ _ Hev).
Qed.

Lemma gl0 : forall x b, In x [] -> Genv.find_symbol G x = Some b -> b <> bm.
Proof. intros x b []. Qed.

Lemma rest_run : forall s le m t le' m' out, In s geo_rest -> J m -> le ! M._m = Some V0 ->
  xs le m s t le' m' out -> Stp G bm geo_cells m m' /\ J m' /\ le' ! M._m = Some V0.
Proof.
  intros s le m t le' m' out Hin HJ Hg X.
  assert (F : forallb (fpx_chk G M._m geo_cells [] geo_ok) geo_rest = true) by from_g.
  assert (B1 : forallb (ib_chk G M._m KS [] geo_ok) geo_rest = true) by from_g.
  assert (B2 : forallb (ib_chk G M._m KA [] geo_ok) geo_rest = true) by from_g.
  rewrite forallb_forall in F, B1, B2.
  destruct (fpx_walk G M._m bm geo_cells [] geo_ok
              ltac:(intros optid a al le1 m1 t1 le2 m2 out1 Hok _ Hx; rewrite (geo_memid _ _ _ _ _ _ _ _ _ Hok Hx);
                    apply fpx_refl)
              _ _ _ _ _ _ _ _ X eq_refl (F s Hin) Hg) as (Fp & Hg').
  pose proof (fpx_stp G bm geo_cells _ _ eq_refl Fp) as S.
  split; [exact S |]. split; [| exact Hg']. pose proof HJ as (S0 & I0). split.
  - exact (stp_trans G bm _ _ _ _ S0 (stp_mono G bm _ _ _ _ (incl_ok geo_cells eq_refl) S)).
  - apply (ib_trans _ _ _ I0). intros K HK Hib.
    assert (B : ib_chk G M._m K [] geo_ok s = true) by (destruct HK as [-> | ->]; auto).
    refine (proj1 (ib_walk G M._m bm K [] gl0 geo_ok _ _ _ _ _ _ _ _ _ X eq_refl B Hg Hib)).
    intros optid a al le1 m1 t1 le2 m2 out1 Hok _ Hx. rewrite (geo_memid _ _ _ _ _ _ _ _ _ Hok Hx). exact (fun H => H).
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. THE SQUISH TEST.                                                     *)
(* ---------------------------------------------------------------------- *)

Lemma flags_fo : FrameSplit.fo_of (prog_comp_env mario.prog) M._Surface M._flags = Some (SF_FLAGS, Full).
Proof. vm_compute. reflexivity. Qed.

Lemma ev_sfl : forall le m x v, eval_expr G empty_env le m (sfl x) v ->
  exists s, le ! x = Some s /\ exists bs os, s = Vptr bs os
    /\ Mem.loadv Mint8signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr SF_FLAGS))) = Some v.
Proof.
  intros le m x v E. unfold sfl, tSf in E.
  destruct (RA.ev_fld G empty_env m le x M._Surface M._flags tschar v Mint8signed SF_FLAGS
              (fun co Hco => FrameSplit.lp_fo lp LOm _ _ co _ Hco flags_fo) eq_refl E) as (b & o & A & B).
  exists (Vptr b o). split; [exact A |]. exists b, o. auto.
Qed.

Lemma sb_shl_1_0 : forall (ce : composite_env) m,
  sem_binary_operation ce Oshl (Vint (Int.repr 1)) tint (Vint (Int.repr 0)) tint m = Some (Vint Int.one).
Proof. reflexivity. Qed.

(* `flags & (1 << 0)` *)
Lemma ev_and0 : forall le m x v, eval_expr G empty_env le m (Ebinop Oand (Etempvar x tschar) bit0 tint) v ->
  exists i, le ! x = Some (Vint i) /\ v = Vint (Int.and i Int.one).
Proof.
  intros le m x v E. apply RA.ev_binop in E as (v1 & v2 & E1 & E2 & Sb).
  apply eval_expr_Etempvar_val in E1.
  unfold bit0 in E2. apply RA.ev_binop in E2 as (w1 & w2 & D1 & D2 & Sc).
  apply eval_expr_Econst_int_val in D1. apply eval_expr_Econst_int_val in D2. subst w1 w2.
  cbn [typeof] in Sc. rewrite sb_shl_1_0 in Sc. injection Sc as <-.
  destruct v1; try (cbn in Sb; discriminate Sb). cbn in Sb. injection Sb as <-.
  exists i. split; [exact E1 | reflexivity].
Qed.

(* some flag read by the test has bit 0 *)
Definition dflag (m : mem) : Prop :=
  exists s i, (Mem.load Mint32 m bm 104 = Some s \/ Mem.load Mint32 m bm 100 = Some s)
    /\ sflag m s i /\ dyn_bit i = true.

Lemma cast_bool_i : forall i m v, sem_cast (Vint i) tint tbool m = Some v ->
  v = Vint (if Int.eq i Int.zero then Int.zero else Int.one).
Proof. intros i m v H. cbn in H. destruct (Int.eq i Int.zero); injection H as <-; reflexivity. Qed.

Lemma dyn_run : forall le m t le' m' out, le ! M._m = Some V0 -> xs le m dyn_st t le' m' out ->
  m' = m /\ out = Out_normal /\ le' ! M._m = Some V0
  /\ (exists s i, Mem.load Mint32 m bm 104 = Some s /\ sflag m s i)
  /\ exists w, le' ! M._t'11 = Some (Vint w) /\ (w = Int.zero \/ dflag m).
Proof.
  intros le m t le' m' out Hg X. unfold dyn_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X); [| reflexivity].
  apply RA.set_inv in X1 as (f & Ef & -> & -> & _).
  apply (rd _ _ _ Mint32 _ _ _ Cf ltac:(lia) eq_refl Hg) in Ef.
  apply seq_n in X as (t3 & le3 & m3 & t4 & X3 & X); [| reflexivity].
  apply RA.set_inv in X3 as (i1 & E1 & -> & -> & _).
  apply ev_sfl in E1 as (s & Hs & bs & os & -> & L1). rewrite PTree.gss in Hs. injection Hs as ->.
  apply RA.if_inv in X as (vc & b & Ec & Bc & X).
  apply ev_and0 in Ec as (i & Hi & ->). rewrite PTree.gss in Hi. injection Hi as ->.
  assert (Sf : sflag m (Vptr bs os) i) by (exists bs, os; auto).
  assert (G2 : (PTree.set M._t'25 (Vint i) (PTree.set M._t'24 (Vptr bs os) le)) ! M._m = Some V0)
    by (rewrite !PTree.gso by tneq; exact Hg).
  cbn in Bc. injection Bc as <-.
  destruct (negb (Int.eq (Int.and i Int.one) Int.zero)) eqn:D.
  - apply RA.set_inv in X as (v & Ev & -> & -> & ->). apply eval_expr_Econst_int_val in Ev. subst v.
    split; [reflexivity |]. split; [reflexivity |]. split; [rewrite PTree.gso by tneq; exact G2 |].
    split; [exists (Vptr bs os), i; auto |].
    eexists. split; [apply PTree.gss |]. right. exists (Vptr bs os), i. auto.
  - apply seq_n in X as (t5 & le5 & m5 & t6 & X5 & X); [| reflexivity].
    apply RA.set_inv in X5 as (c & Ec & -> & -> & _).
    apply (rd _ _ _ Mint32 _ _ _ Cc ltac:(lia) eq_refl G2) in Ec.
    assert (G3 : (PTree.set M._t'26 c (PTree.set M._t'25 (Vint i) (PTree.set M._t'24 (Vptr bs os) le))) ! M._m = Some V0)
      by (rewrite PTree.gso by tneq; exact G2).
    apply RA.if_inv in X as (vc & b & _ & _ & X). destruct b.
    + apply seq_n in X as (t7 & le7 & m7 & t8 & X7 & X8); [| reflexivity].
      apply seq_n in X7 as (t9 & le9 & m9 & t10 & X9 & X10); [| reflexivity].
      apply RA.set_inv in X9 as (c' & Ec' & -> & -> & _).
      apply (rd _ _ _ Mint32 _ _ _ Cc ltac:(lia) eq_refl G3) in Ec'.
      apply seq_n in X10 as (t11 & le11 & m11 & t12 & X11 & X12); [| reflexivity].
      apply RA.set_inv in X11 as (j1 & E2 & -> & -> & _).
      apply ev_sfl in E2 as (s & Hs & bc & oc & -> & L2). rewrite PTree.gss in Hs. injection Hs as ->.
      apply RA.set_inv in X12 as (v & Ev & -> & -> & _).
      apply RA.ev_cast in Ev as (v1 & Ev & Cv).
      apply ev_and0 in Ev as (j & Hj & ->). rewrite PTree.gss in Hj. injection Hj as ->.
      cbn [typeof] in Cv. apply cast_bool_i in Cv. subst v.
      apply RA.set_inv in X8 as (v & Ev & -> & -> & ->).
      apply RA.ev_cast in Ev as (v1 & Ev & Cv).
      apply eval_expr_Etempvar_val in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
      cbn [typeof] in Cv. apply cast_bool_i in Cv. subst v.
      split; [reflexivity |]. split; [reflexivity |].
      split; [rewrite !PTree.gso by tneq; exact Hg |].
      split; [exists (Vptr bs os), i; auto |].
      eexists. split; [apply PTree.gss |].
      destruct (Int.eq (Int.and j Int.one) Int.zero) eqn:Dj; [left; reflexivity | right].
      exists (Vptr bc oc), j. split; [right; exact Ec' |].
      split; [exists bc, oc; auto | unfold dyn_bit; rewrite Dj; reflexivity].
    + apply RA.set_inv in X as (v & Ev & -> & -> & ->).
      apply RA.ev_cast in Ev as (v1 & Ev & Cv). apply eval_expr_Econst_int_val in Ev. subst v1.
      cbn [typeof] in Cv. apply cast_bool_i in Cv. subst v.
      split; [reflexivity |]. split; [reflexivity |].
      split; [rewrite PTree.gso by tneq; exact G3 |].
      split; [exists (Vptr bs os), i; auto |].
      eexists. split; [apply PTree.gss | left; reflexivity].
Qed.

(* the binary32 test as Clight evaluates it *)
Lemma ev_c0 : forall le m v, eval_expr G empty_env le m c0f v -> v = Vsingle f0.
Proof. intros le m v H. exact (RA.ev_single _ _ _ _ _ _ _ H). Qed.
Lemma ev_c150 : forall le m v, eval_expr G empty_env le m c150f v -> v = Vsingle c150.
Proof. intros le m v H. exact (RA.ev_single _ _ _ _ _ _ _ H). Qed.
Lemma sb_le : forall (ce : composite_env) a b m,
  sem_binary_operation ce Ole (Vsingle a) tfloat (Vsingle b) tfloat m = Some (Val.of_bool (Float32.cmp Cle a b)).
Proof. reflexivity. Qed.
Lemma sb_sub : forall (ce : composite_env) a b m,
  sem_binary_operation ce Osub (Vsingle a) tfloat (Vsingle b) tfloat m = Some (Vsingle (Float32.sub a b)).
Proof. reflexivity. Qed.

Lemma gap_run : forall le m t le' m' out hf hc, le ! M._m = Some V0 ->
  Mem.load Mfloat32 m bm 112 = Some (Vsingle hf) -> Mem.load Mfloat32 m bm 108 = Some (Vsingle hc) ->
  squish_test hc hf = false -> xs le m gap_st t le' m' out ->
  m' = m /\ out = Out_normal /\ le' ! M._m = Some V0.
Proof.
  intros le m t le' m' out hf hc Hg Lf Lc T X. unfold gap_st in X.
  apply seq_n in X as (t1 & le1 & m1 & t2 & X1 & X); [| reflexivity].
  apply seq_n in X1 as (t3 & le3 & m3 & t4 & X3 & X4); [| reflexivity].
  apply RA.set_inv in X3 as (v3 & E3 & -> & -> & _).
  apply (rd _ _ _ Mfloat32 _ _ _ Cch ltac:(lia) eq_refl Hg) in E3. rewrite Lc in E3. injection E3 as <-.
  assert (G1 : (PTree.set M._t'22 (Vsingle hc) le) ! M._m = Some V0) by (rewrite PTree.gso by tneq; exact Hg).
  apply seq_n in X4 as (t5 & le5 & m5 & t6 & X5 & X6); [| reflexivity].
  apply RA.set_inv in X5 as (v5 & E5 & -> & -> & _).
  apply (rd _ _ _ Mfloat32 _ _ _ Cfh ltac:(lia) eq_refl G1) in E5. rewrite Lf in E5. injection E5 as <-.
  apply RA.set_inv in X6 as (v6 & E6 & -> & -> & _).
  apply RA.ev_binop in E6 as (a1 & a2 & E7 & E8 & Sb).
  apply eval_expr_Etempvar_val in E7. rewrite PTree.gso in E7 by tneq. rewrite PTree.gss in E7. injection E7 as <-.
  apply eval_expr_Etempvar_val in E8. rewrite PTree.gss in E8. injection E8 as <-.
  cbn [typeof] in Sb. rewrite sb_sub in Sb. injection Sb as <-.
  match type of X with exec_stmt _ _ _ ?L _ _ _ _ _ _ => set (le6 := L) in * end.
  assert (G6 : le6 ! M._m = Some V0) by (subst le6; rewrite !PTree.gso by tneq; exact Hg).
  assert (D6 : le6 ! M._ceilToFloorDist = Some (Vsingle (Float32.sub hc hf))) by (subst le6; apply PTree.gss).
  clearbody le6. unfold squish_test in T.
  apply RA.seq_inv in X as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Nn)].
  2: { exfalso. apply RA.if_inv in X7 as (? & b & _ & _ & X7). destruct b; apply RA.set_inv in X7 as (? & _ & _ & _ & E); exact (Nn E). }
  assert (A : m7 = m /\ le7 ! M._m = Some V0 /\ le7 ! M._t'10 = Some (Vint Int.zero)).
  { apply RA.if_inv in X7 as (vc & b & Ec & Bc & X7).
    apply RA.ev_binop in Ec as (a1 & a2 & Ea & Eb & Sb).
    apply ev_c0 in Ea. apply eval_expr_Etempvar_val in Eb. rewrite D6 in Eb. injection Eb as <-. subst a1.
    cbn [typeof c0f edist] in Sb. rewrite sb_le in Sb. injection Sb as <-.
    cbn [typeof] in Bc. apply ProRows.bv_of_bool in Bc. subst b.
    destruct (Float32.cmp Cle f0 (Float32.sub hc hf)).
    - cbn [andb] in T.
      apply RA.set_inv in X7 as (v & Ev & -> & -> & _).
      apply RA.ev_cast in Ev as (v1 & Ev & Cv).
      apply RA.ev_binop in Ev as (a1 & a2 & Ea & Eb & Sb).
      apply ev_c150 in Eb. apply eval_expr_Etempvar_val in Ea. rewrite D6 in Ea. injection Ea as <-. subst a2.
      cbn [typeof c150f edist] in Sb. rewrite sb_le, T in Sb. injection Sb as <-.
      cbn in Cv. injection Cv as <-.
      split; [reflexivity |]. split; [rewrite PTree.gso by tneq; exact G6 | apply PTree.gss].
    - apply RA.set_inv in X7 as (v & Ev & -> & -> & _). apply eval_expr_Econst_int_val in Ev. subst v.
      split; [reflexivity |]. split; [rewrite PTree.gso by tneq; exact G6 | apply PTree.gss]. }
  destruct A as (-> & G7 & T10).
  apply RA.if_inv in X8 as (vc & b & Ec & Bc & X8).
  apply eval_expr_Etempvar_val in Ec. rewrite T10 in Ec. injection Ec as <-.
  cbn in Bc. injection Bc as <-.
  apply RA.skip_inv in X8 as (-> & -> & ->). auto.
Qed.

Lemma sflag_back : forall m s i, J m -> sflag m s i ->
  (exists b o, s = Vptr b o /\ Mem.valid_block m0 b /\ ~ rblk rl b) -> sflag m0 s i.
Proof.
  intros m s i (S & _) (bs & os & -> & L) (b & o & E & V & N). injection E as <- <-.
  exists bs, os. split; [reflexivity |]. cbn [Mem.loadv] in *.
  rewrite <- (stp_nr G bm rl Hsr Hbr _ _ _ _ _ _ S V N). exact L.
Qed.

Lemma sq_run : forall le m t le' m' out xv zv hf hc, J m -> le ! M._m = Some V0 ->
  PF m xv zv hf -> PC m xv zv hc -> xs le m sq_st t le' m' out ->
  m' = m /\ out = Out_normal /\ le' ! M._m = Some V0.
Proof.
  intros le m t le' m' out xv zv hf hc HJ Hg (_ & _ & Lh & HF) (Lc & c & Lcc & HCc) X. unfold sq_st in X.
  apply RA.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Nn)].
  2: { exfalso. exact (Nn (proj1 (proj2 (dyn_run _ _ _ _ _ _ Hg X1)))). }
  destruct (dyn_run _ _ _ _ _ _ Hg X1) as (-> & _ & G1 & (sF & iF & LF & SF) & w & T11 & Hw).
  apply RA.if_inv in X2 as (vc & b & Ec & Bc & X2).
  apply eval_expr_Etempvar_val in Ec. rewrite T11 in Ec. injection Ec as <-.
  cbn in Bc. injection Bc as <-.
  destruct Hw as [-> | (s & i & Hor & Sf & Db)].
  { cbn in X2. apply RA.skip_inv in X2 as (-> & -> & ->). auto. }
  destruct (negb (Int.eq w Int.zero)); [| apply RA.skip_inv in X2 as (-> & -> & ->); auto].
  eapply (gap_run le1 m); [exact G1 | exact Lh | exact Lc | | exact X2].
  (* the floor is a hit: its flags were read *)
  destruct (HF sF LF) as [N | (hdF & A1 & A2 & A3)].
  { exfalso. destruct SF as (bs & os & -> & _). destruct N as [N | N]; discriminate N. }
  pose proof (w_on G gp rl m0 _ _ W0 (floor_head_part _ _ _ A1) A2) as ONF.
  assert (EX : exists X Z, ycast xv = Vint X /\ ycast zv = Vint Z).
  { destruct A3 as ((bs & os & X0 & Z0 & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & _ & E1 & E2 & _) & _). eauto. }
  destruct EX as (X0 & Z0 & E1 & E2). rewrite E1, E2 in A3, HCc.
  destruct Hor as [L | L].
  - (* the floor is dynamic *)
    rewrite LF in L. injection L as <-.
    pose proof (sflag_back _ _ _ HJ Sf ONF) as Sf0.
    apply (sq_guard_false G m0 SQ hdF sF c X0 Z0 hf hc A1 A2 A3); [| exists i; auto].
    destruct HCc as [N | (hd & B1 & B2 & B3)]; [right; exact N | left; exists hd; auto].
  - (* the ceiling is dynamic *)
    rewrite Lcc in L. injection L as <-. destruct HCc as [(-> & _) | (hd & B1 & B2 & B3)].
    { exfalso. destruct Sf as (bs & os & E & _). discriminate E. }
    pose proof (w_on G gp rl m0 _ _ W0 (ceil_head_part _ _ _ B1) B2) as ONC.
    pose proof (sflag_back _ _ _ HJ Sf ONC) as Sf0.
    apply (sq_guard_false G m0 SQ hdF sF c X0 Z0 hf hc A1 A2 A3); [left; exists hd; auto | exists i; auto].
Qed.

(* ---------------------------------------------------------------------- *)
(* 5. The rest: no surface cell is read again.                            *)
(* ---------------------------------------------------------------------- *)

(* what the call leaves: the input bits, gShowDebugText, and every surface *)
Definition Fin (m : mem) : Prop :=
  IB m0 m /\ (UmiSplit.dbg_off lp m0 -> UmiSplit.dbg_off lp m) /\ sk G m0 m.

Lemma glob_lt : forall id b, Genv.find_symbol G id = Some b -> ~ Plt b (Genv.genv_next G) -> False.
Proof. intros id b Hs H. exact (H (Genv.genv_symb_range _ _ Hs)). Qed.

Lemma stp_sk : forall ws m m', Stp G bm ws m m' -> Wff G m gp FfWorld.SZ_SURFACE rl -> sk G m m'.
Proof.
  intros ws m m' S W. split; [exact (stp_nb G bm _ _ _ S) |]. split.
  - intros id b Hi Hs ch z. destruct (w_part G gp rl m id b W Hi Hs) as (V & N).
    exact (stp_nr G bm rl Hsr Hbr _ _ _ ch b z S V N).
  - intros b H V ch z. apply (stp_ld G bm _ _ _ ch b z S V). intros i _. split.
    + intros (id & _ & Hs). exact (glob_lt id b Hs H).
    + intros ->. exfalso. exact (glob_lt _ _ Hbm H).
Qed.

Lemma dbg_ne : M._gShowDebugText <> LU._gMarioStates /\ ~ In M._gShowDebugText ff_statics
  /\ ~ In M._gShowDebugText LtwFrame.ltw_ws.
Proof.
  assert (C : negb (existsb (Pos.eqb M._gShowDebugText) (LU._gMarioStates :: ff_statics ++ LtwFrame.ltw_ws)) = true)
    by (vm_compute; reflexivity).
  apply negb_true_iff in C.
  assert (N : forall x, In x (LU._gMarioStates :: ff_statics ++ LtwFrame.ltw_ws) -> M._gShowDebugText <> x).
  { intros x Hx E. subst x. assert (T : existsb (Pos.eqb M._gShowDebugText) (LU._gMarioStates :: ff_statics ++ LtwFrame.ltw_ws) = true)
      by (apply existsb_exists; exists M._gShowDebugText; split; [exact Hx | apply Pos.eqb_refl]). congruence. }
  split; [apply N; left; reflexivity |].
  split; intros Hx; refine (N _ _ eq_refl); right; apply in_or_app; [left | right]; exact Hx.
Qed.

Lemma ld_v : forall ch m b z v, Mem.load ch m b z = Some v -> Mem.valid_block m b.
Proof.
  intros ch m b z v L. destruct (Mem.load_valid_access _ _ _ _ _ L) as (R & _).
  apply (Mem.perm_valid_block _ _ z Cur Readable). apply R. pose proof (size_chunk_pos ch). lia.
Qed.

Lemma dbg_nb : forall b, Genv.find_symbol G M._gShowDebugText = Some b -> b <> bm /\ ~ is_static G b.
Proof.
  intros b Hs. destruct dbg_ne as (N1 & N2 & _). split.
  - intros ->. exact (N1 (Genv.genv_vars_inj _ _ _ Hs Hbm)).
  - intros (id & Hin & Hs'). apply N2. rewrite (Genv.genv_vars_inj _ _ _ Hs Hs'). exact Hin.
Qed.

Lemma J_fin : forall m, J m -> Fin m.
Proof.
  intros m (S & I). split; [exact I |]. split; [| exact (stp_sk _ _ _ S W0)].
  intros D b Hs. destruct (dbg_nb b Hs) as (Nb & Ns).
  rewrite (stp_ld G bm _ _ _ Mint8signed b 0 S (ld_v _ _ _ _ _ (D b Hs)) ltac:(intros i _; split; [exact Ns | congruence])).
  exact (D b Hs).
Qed.

Lemma warp_run : forall le m t le' m' out, J m -> le ! M._m = Some V0 -> xs le m warp_st t le' m' out -> Fin m'.
Proof.
  intros le m t le' m' out HJ Hg X. unfold warp_st in X.
  apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr & Hcf & Evf & Eal & Hff & _ & Hcall & _ & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| glob_none | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ (res_link lp _ _ _ LOl dm_ltw) Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  match goal with He : eval_expr _ _ _ _ em _ |- _ =>
    apply eval_expr_Etempvar_val in He; rewrite Hg in He; injection He as <- end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  pose proof (LtwFrame.ltw_frame lp H12 bm _ _ _ _ _ Hcall) as Q.
  destruct (J_fin _ HJ) as (I & D & K0). split; [| split].
  - apply (ib_trans _ _ _ I). intros K _ H i L. apply H.
    rewrite <- (Q2_load _ _ _ Q Mint16unsigned bm 2); [exact L |].
    intros z Hz. cbn [size_chunk] in Hz. split.
    + intros (g & Hin & Hs). pose proof (Genv.genv_vars_inj _ _ _ Hs Hbm) as E. subst g.
      assert (T : existsb (Pos.eqb LU._gMarioStates) LtwFrame.ltw_ws = true)
        by (apply existsb_exists; exists LU._gMarioStates; split; [exact Hin | apply Pos.eqb_refl]).
      vm_compute in T. discriminate T.
    + unfold LtwFrame.OFS_INV. intros (_ & R). lia.
  - intros D0 b Hs. pose proof (D D0 b Hs) as L. destruct (dbg_nb b Hs) as (Nb & _).
    rewrite (Q2_load _ _ _ Q Mint8signed b 0); [exact L |].
    intros z _. split; [| intros (E & _); exact (Nb E)].
    intros (g & Hin & Hs'). apply (proj2 (proj2 dbg_ne)).
    rewrite (Genv.genv_vars_inj _ _ _ Hs Hs'). exact Hin.
  - apply (sk_trans _ _ _ _ K0). pose proof (proj1 (proj2 Q)) as N.
    split; [exact N |]. split.
    + intros id b Hi Hs ch z. apply (Q2_load _ _ _ Q). intros i _. split.
      * intros (g & Hgi & Hs'). pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as E. subst g.
        assert (T : forallb (fun x => negb (existsb (Pos.eqb x) LtwFrame.ltw_ws)) part_ids = true)
          by (vm_compute; reflexivity).
        rewrite forallb_forall in T. specialize (T _ Hi). apply negb_true_iff in T.
        assert (T' : existsb (Pos.eqb id) LtwFrame.ltw_ws = true)
          by (apply existsb_exists; exists id; split; [exact Hgi | apply Pos.eqb_refl]). congruence.
      * intros (E & _). subst b. destruct (w_part G gp rl m id bm (J_w _ HJ) Hi Hs) as (_ & Nr). exact (Nr Hbr).
    + intros b H _ ch z. apply (Q2_load _ _ _ Q). intros i _. split.
      * intros (g & _ & Hs). exact (glob_lt g b Hs H).
      * intros (E & _). subst b. exact (glob_lt _ _ Hbm H).
Qed.

(* two statements in a row, the first one of geo_rest *)
Lemma rest_seq : forall s s2 le m t le' m' out, In s geo_rest -> J m -> le ! M._m = Some V0 ->
  xs le m (Ssequence s s2) t le' m' out ->
  Fin m' \/ exists le1 m1 t1, Stp G bm geo_cells m m1 /\ J m1 /\ le1 ! M._m = Some V0
              /\ xs le1 m1 s2 t1 le' m' out.
Proof.
  intros s s2 le m t le' m' out Hin HJ Hg X.
  apply RA.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)].
  - destruct (rest_run _ _ _ _ _ _ _ Hin HJ Hg X1) as (S & J1 & G1). right. exists le1, m1, t2. auto.
  - left. exact (J_fin _ (proj1 (proj2 (rest_run _ _ _ _ _ _ _ Hin HJ Hg X1)))).
Qed.

Ltac inr := unfold geo_rest; cbn [In]; auto 12.

Lemma floor_run : forall le m t le' m' out xv zv hf hc, J m -> le ! M._m = Some V0 ->
  PF m xv zv hf -> PC m xv zv hc -> xs le m floor_br t le' m' out -> Fin m'.
Proof.
  intros le m t le' m' out xv zv hf hc HJ Hg P Q X. unfold floor_br in X.
  apply rest_seq in X as [F | (le1 & m1 & t1 & S1 & J1 & G1 & X)]; [exact F | | inr | exact HJ | exact Hg].
  pose proof (PF_keep _ _ _ _ _ _ S1 (J_v _ HJ) eq_refl P) as P1.
  pose proof (PC_keep _ _ _ _ _ _ S1 (J_v _ HJ) eq_refl Q) as Q1.
  apply rest_seq in X as [F | (le2 & m2 & t2 & S2 & J2 & G2 & X)]; [exact F | | inr | exact J1 | exact G1].
  pose proof (PF_keep _ _ _ _ _ _ S2 (J_v _ J1) eq_refl P1) as P2.
  pose proof (PC_keep _ _ _ _ _ _ S2 (J_v _ J1) eq_refl Q1) as Q2'.
  apply rest_seq in X as [F | (le3 & m3 & t3 & S3 & J3 & G3 & X)]; [exact F | | inr | exact J2 | exact G2].
  pose proof (PF_keep _ _ _ _ _ _ S3 (J_v _ J2) eq_refl P2) as P3.
  pose proof (PC_keep _ _ _ _ _ _ S3 (J_v _ J2) eq_refl Q2') as Q3.
  apply RA.seq_inv in X as [(t4 & le4 & m4 & t5 & X1 & X) | (X1 & Nn)];
    destruct (sq_run _ _ _ _ _ _ _ _ _ _ J3 G3 P3 Q3 X1) as (E4 & O4 & G4); [subst m4 | contradiction].
  apply rest_seq in X as [F | (le5 & m5 & t6 & S5 & J5 & G5 & X)]; [exact F | | inr | exact J3 | exact G4].
  apply rest_seq in X as [F | (le6 & m6 & t7 & S6 & J6 & G6 & X)]; [exact F | | inr | exact J5 | exact G5].
  exact (J_fin _ (proj1 (proj2 (rest_run (gpc 14) _ _ _ _ _ _ ltac:(inr) J6 G6 X)))).
Qed.

Theorem geo_fin : forall t m' vr,
  eval_funcall function_entry2 G m0 (Internal M.f_update_mario_geometry_inputs) [V0] t m' vr -> Fin m'.
Proof.
  intros t m' vr Hev.
  destruct (UmiSplit.fc1 lp _ _ _ _ _ _ _ _ Hev eq_refl eq_refl) as (le & le' & t' & out & Hg & X).
  rewrite geo_body_eq in X.
  apply seq_n in X as (t1 & le1 & m1 & t1' & X1 & X); [| reflexivity].
  destruct (wall_run _ _ _ _ _ _ _ _ J0 Hg X1) as (J1 & -> & _).
  apply seq_n in X as (t2 & le2 & m2 & t2' & X2 & X); [| reflexivity].
  destruct (wall_run _ _ _ _ _ _ _ _ J1 Hg X2) as (J2 & -> & _).
  apply seq_n in X as (t3 & le3 & m3 & t3' & X3 & X); [| reflexivity].
  destruct (ff_run M._t'46 M._t'47 M._t'48 M._t'1 _ _ _ _ _ _ ltac:(vm_compute; reflexivity) J2 Hg X3)
    as (J3 & G3 & _ & xv1 & zv1 & hf1 & P3).
  apply RA.seq_inv in X as [(t4 & le4 & m4 & t4' & X4 & X) | (X4 & Nn)];
    destruct (null_run _ _ _ _ _ _ _ _ _ J3 G3 P3 X4) as (J4 & G4 & O4 & xv & zv & hf & P4);
    [| contradiction].
  apply seq_n in X as (t5 & le5 & m5 & t5' & X5 & X); [| reflexivity].
  destruct (ceil_run _ _ _ _ _ _ _ _ _ J4 G4 P4 X5) as (J5 & G5 & _ & P5 & hc & Q5).
  apply seq_n in X as (t6 & le6 & m6 & t6' & X6 & X); [| reflexivity].
  destruct (gas_run _ _ _ _ _ _ J5 G5 X6) as (S6 & J6 & G6 & _).
  pose proof (PF_keep _ _ _ _ _ _ S6 (J_v _ J5) eq_refl P5) as P6.
  pose proof (PC_keep _ _ _ _ _ _ S6 (J_v _ J5) eq_refl Q5) as Q6.
  apply rest_seq in X as [F | (le7 & m7 & t7' & S7 & J7 & G7 & X)]; [exact F | | inr | exact J6 | exact G6].
  pose proof (PF_keep _ _ _ _ _ _ S7 (J_v _ J6) eq_refl P6) as P7.
  pose proof (PC_keep _ _ _ _ _ _ S7 (J_v _ J6) eq_refl Q6) as Q7.
  apply seq_n in X as (t8 & le8 & m8 & t8' & X8 & X); [| reflexivity].
  apply RA.set_inv in X8 as (v8 & _ & -> & -> & _).
  match type of X with exec_stmt _ _ _ ?L _ _ _ _ _ _ =>
    assert (G8 : L ! M._m = Some V0) by (rewrite PTree.gso by tneq; exact G7) end.
  apply RA.if_inv in X as (vc & b & _ & _ & X). destruct b.
  - exact (floor_run _ _ _ _ _ _ _ _ _ _ J7 G8 P7 Q7 X).
  - exact (warp_run _ _ _ _ _ _ J7 G8 X).
Qed.
End LP.

(* ---------------------------------------------------------------------- *)
(* 6. Over the frame world.                                               *)
(* ---------------------------------------------------------------------- *)
Section TOP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variable bm : block.
Hypothesis Hbm : Genv.find_symbol (lp_ge lp) LU._gMarioStates = Some bm.
Local Notation G := (lp_ge lp).

(* THE GEOMETRY CALL never sets INPUT_SQUISHED *)
Theorem geo_squish : forall m gp rl t m' vr,
  (forall b, is_static G b -> rblk rl b) -> rblk rl bm ->
  Wff G m gp FfWorld.SZ_SURFACE rl -> sq_data G m -> Mem.valid_block m bm ->
  eval_funcall function_entry2 G m (Internal M.f_update_mario_geometry_inputs)
    [Vptr bm Ptrofs.zero] t m' vr ->
  (ib bm KS m -> ib bm KS m') /\ (ib bm KA m -> ib bm KA m')
  /\ (UmiSplit.dbg_off lp m -> UmiSplit.dbg_off lp m') /\ sk G m m'.
Proof.
  intros m gp rl t m' vr Hsr Hbr W SQ V Hev.
  destruct (geo_fin lp H12 bm Hbm gp rl m Hsr Hbr W SQ V t m' vr Hev) as (I & D & K).
  split; [exact (I KS (or_introl eq_refl)) | split; [exact (I KA (or_intror eq_refl)) | exact (conj D K)]].
Qed.

(* THE WHOLE update_mario_inputs: from a frame world with sq_data, input
   afterwards has neither INPUT_SQUISHED (the second half of
   FfWorld.inputs_ok) nor 0x882 (ffw's ff_Ai); and the call leaves every
   surface as it was, so sq_data holds after it too *)
Theorem umi_squish : forall m t m' vr,
  FfWorld.ffw G bm m -> sq_data G m -> UmiSplit.ctl_ok bm m -> UmiSplit.dbg_off lp m ->
  eval_funcall function_entry2 G m (Internal M.f_update_mario_inputs) [Vptr bm Ptrofs.zero] t m' vr ->
  ib bm KS m' /\ ib bm KA m' /\ sk G m m' /\ sq_data G m'.
Proof.
  intros m t m' vr (_ & (d & F) & _) SQ Hc Hd Hev.
  destruct (UmiSplit.umi_shape lp H12 bm Hbm m t m' vr Hev Hc) as (m1 & t1 & m2 & vr1 & Fp & I & Hg & Suf).
  set (rl := FfWorld.ff_rl_of bm d).
  assert (Hsr : forall b, is_static G b -> rblk rl b).
  { intros b (id & Hin & Hs). apply (FfWorld.ffw_rl_sym G bm m d id b F); [| exact Hs].
    unfold ff_statics in Hin. unfold FfWorld.ffw_reg_ids. cbn [In] in Hin |- *.
    destruct Hin as [<- | [<- | [<- | []]]]; auto. }
  assert (Hbr : rblk rl bm) by apply FfWorld.ffw_rl_bm.
  pose proof (FfWorld.ff_W _ _ _ _ F) as W. fold rl in W.
  assert (V : Mem.valid_block m bm) by exact (ld_v _ _ _ _ _ (FfWorld.ff_Lf _ _ _ _ F)).
  pose proof (fpx_stp G bm pre_cells _ _ eq_refl Fp) as S.
  pose proof (stp_wff G bm (FfWorld.fw_gp d) rl Hsr Hbr _ _ _ S W) as W1.
  assert (SQ1 : sq_data G m1)
    by exact (sq_data_keep2 G m m1 rl (FfWorld.fw_gp d)
                (fun ch b z Hv N => stp_nr G bm rl Hsr Hbr _ _ _ ch b z S Hv N) W SQ).
  assert (D1 : UmiSplit.dbg_off lp m1).
  { intros b Hs. destruct (dbg_nb lp bm Hbm b Hs) as (Nb & Ns).
    rewrite (stp_ld G bm _ _ _ Mint8signed b 0 S (ld_v _ _ _ _ _ (Hd b Hs))
               ltac:(intros i _; split; [exact Ns | congruence])). exact (Hd b Hs). }
  destruct (geo_squish m1 _ _ _ _ _ Hsr Hbr W1 SQ1 (stp_valid G bm _ _ _ _ S V) Hg) as (IS & IA & D2 & K2).
  destruct (Suf (D2 D1)) as (Fp2 & SA & SS).
  assert (K : sk G m m').
  { apply (sk_trans G m m1 m'); [exact (stp_sk lp bm Hbm _ rl Hsr Hbr _ _ _ S W) |].
    apply (sk_trans G m1 m2 m' K2). destruct Fp2 as (U & N & _).
    split; [rewrite N; apply Ple_refl |]. split.
    - intros id b Hi Hs ch z. destruct (w_part G _ rl m id b W Hi Hs) as (V0 & Nr).
      eapply Mem.load_unchanged_on_1; [exact U | |].
      + exact (Plt_Ple_trans _ _ _ V0 (Ple_trans _ _ _ (stp_nb G bm _ _ _ S) (proj1 K2))).
      + intros i _. split.
        * intros (E & _). subst b. exact (Nr Hbr).
        * intros (x & [<- | []] & Hx). pose proof (Genv.genv_vars_inj _ _ _ Hs Hx) as E. subst id.
          unfold part_ids in Hi. cbn [In] in Hi. destruct Hi as [E | [E | []]]; vm_compute in E; discriminate E.
    - intros b H V0 ch z. eapply Mem.load_unchanged_on_1; [exact U | exact V0 |].
      intros i _. split.
      + intros (E & _). subst b. exact (glob_lt lp _ _ Hbm H).
      + intros (x & _ & Hx). exact (glob_lt lp _ _ Hx H). }
  split; [| split; [| split; [exact K | exact (sk_sq G _ _ _ _ _ K W SQ)]]];
    [apply SS, IS | apply SA, IA]; (eapply ib_weak; [| exact I]); [exact KM_KS | exact KM_KA].
Qed.
End TOP.
