(* ======================================================================= *)
(* SurfPut.v -- where add_surface puts a triangle.                          *)
(*   adds       between two memories: sep1 holds after, and a surface on a   *)
(*              list was there before, or is a slot i of a0 .. a1-1 that      *)
(*              holds a triangle t, on the dynamic list 48 cz + 3 cx + cls    *)
(*              of a cell (cx, cz) that t's box spans, its flag as the wall   *)
(*              test says (SurfWhich.cls, wfl), and t has the property Tv    *)
(*   put_run    add_surface(slot i, TRUE) is such a step                     *)
(*   adds_trans, adds_quiet   steps compose; a step that writes no list and  *)
(*              no earlier slot adds nothing                                *)
(*   level_off  a triangle level in y (the lid's two) is on no wall list      *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require ObjWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLists SurfLeaves SurfXf SurfAdd.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import WallProj SurfWhich SurfFull.
From SM64.Proofs.WMotRRequiresA Require Import SurfNy.
Import ListNotations.
Local Open Scope Z_scope.

Definition tcls (t : vx) : Z := cls (nmy t).
Definition twfl (t : vx) : bool := wfl (nmy t) (nmx t).
Definition spans (t : vx) (cx cz : Z) : Prop := 0 <= cx < 16 /\ 0 <= cz < 16
  /\ lci (min3 (tx1 t) (tx2 t) (tx3 t)) <= cx <= uci (max3 (tx1 t) (tx2 t) (tx3 t))
  /\ lci (min3 (tz1 t) (tz2 t) (tz3 t)) <= cz <= uci (max3 (tz1 t) (tz2 t) (tz3 t)).

Lemma level_off : forall t, ty1 t = ty2 t -> ty2 t = ty3 t -> B22 (ka t) -> B22 (kb t) -> B22 (kc t) -> big t -> tcls t <> 2.
Proof.
  intros t E1 E2 A B C G H. pose proof (wall_proj _ _ _ A B C G (cls_wall _ H)) as W.
  assert (Za : ka t = 0) by (unfold ka; rewrite E1, E2; ring). assert (Zc : kc t = 0) by (unfold kc; rewrite E1, E2; ring).
  destruct (xflag _); contradiction.
Qed.

Section A.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variable P : block.
Variables no so : ptrofs.
Notation N0 := (Ptrofs.unsigned no).
Notation S0 := (Ptrofs.unsigned so).
Hypothesis LY : OW.pool_lay no so.
Variables bnp bna bsa bdp : block.
Hypothesis Snp : Genv.find_symbol ge SL._sSurfaceNodePool = Some bnp.
Hypothesis Sna : Genv.find_symbol ge SL._gSurfaceNodesAllocated = Some bna.
Hypothesis Ssa : Genv.find_symbol ge SL._gSurfacesAllocated = Some bsa.
Hypothesis Sdp : Genv.find_symbol ge SL._gDynamicSurfacePartition = Some bdp.
Hypothesis Gl : forall x b, Genv.find_symbol ge x = Some b -> b <> P.
Variable lo : Z.
Hypothesis Hlo : 0 <= lo.
Hypothesis Fnode : is_fn ge SL._alloc_surface_node SL.f_alloc_surface_node.
Hypothesis Fcell : is_fn ge SL._add_surface_to_cell SL.f_add_surface_to_cell.
Hypothesis Fmin : is_fn ge SL._min_3 SL.f_min_3.
Hypothesis Fmax : is_fn ge SL._max_3 SL.f_max_3.
Hypothesis Flow : is_fn ge SL._lower_cell_index SL.f_lower_cell_index.
Hypothesis Fupp : is_fn ge SL._upper_cell_index SL.f_upper_cell_index.
Notation WLd := (WL P no so bna bdp lo).
Notation nlP := (nl P no).
Notation ph := (phead ge).
Notation sf i := (Vptr P (Ptrofs.repr (S0 + 48 * i))).
Notation triP := (tri P so).
Notation sepP := (sep1 ge P no bdp).
Local Notation grownP := (grown ge P no so bnp bna bdp lo).
Local Notation grown_cellP := (grown_cell ge Hcenv P no so LY bnp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo Fnode).
Local Notation KZP := (KZ P so).
Local Notation KXP := (KX P so).
(* s is on the list of the head at bp, z *)
Definition onl (m : mem) (bp : block) (z : Z) (s : val) : Prop := exists hd ns ss, Mem.load Mint32 m bp z = Some hd /\ nlP m hd ns ss /\ In s ss.
Definition newon (Tv : vx -> Prop) (m : mem) (a a' : Z) (bp : block) (z : Z) (s : val) : Prop := bp = bdp /\ exists i t cx cz, a <= i < a' /\ s = sf i
  /\ triP m i t (fl8 (twfl t)) /\ spans t cx cz /\ z = 8 * (48 * cz + 3 * cx + tcls t) /\ Tv t.
Record adds (Tv : vx -> Prop) (m m' : mem) (a a' : Z) : Prop := {
  ad_sep : sepP m';
  ad_on : forall id bp z s, ph id bp -> onl m' bp z s -> onl m bp z s \/ newon Tv m' a a' bp z s }.

Lemma tri_ext : forall m m' i t f, (forall ch d, 6 <= d -> d + size_chunk ch <= 44 -> Mem.load ch m' P (S0 + 48 * i + d) = Mem.load ch m P (S0 + 48 * i + d)) ->
  forall f', Mem.load Mint8signed m' P (S0 + 48 * i + 4) = Some f' -> triP m i t f -> triP m' i t f'.
Proof.
  intros m m' i t f K f' Lf [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 (l & h & Q1 & Q2 & Q3) _ (oo & Q4)]. unfold wd in *.
  constructor; unfold wd; try (rewrite K by (cbn [size_chunk]; lia); assumption); try assumption.
  - exists l, h. rewrite !K by (cbn [size_chunk]; lia). exact (conj Q1 (conj Q2 Q3)).
  - exists oo. rewrite K by (cbn [size_chunk]; lia). exact Q4.
Qed.
Lemma tri_same : forall m m' i t f, (forall ch d, 4 <= d -> d + size_chunk ch <= 44 -> Mem.load ch m' P (S0 + 48 * i + d) = Mem.load ch m P (S0 + 48 * i + d)) ->
  triP m i t f -> triP m' i t f.
Proof.
  intros m m' i t f K T. apply (tri_ext m m' i t f); [ intros; apply K; lia | | exact T ].
  rewrite K by (cbn [size_chunk]; lia). exact (t_fl _ _ _ _ _ _ T).
Qed.
Lemma adds_trans : forall Tv m1 m2 m3 a1 a2 a3, a1 <= a2 <= a3 ->
  (forall i t f, a1 <= i < a2 -> triP m2 i t f -> triP m3 i t f) -> adds Tv m1 m2 a1 a2 -> adds Tv m2 m3 a2 a3 -> adds Tv m1 m3 a1 a3.
Proof.
  intros Tv m1 m2 m3 a1 a2 a3 Ha K [_ A] [S B]. constructor; [ exact S | ]. intros id bp z s Hp O.
  destruct (B id bp z s Hp O) as [O2 | (E & i & t & cx & cz & Hi & Es & T & R)]; [ destruct (A id bp z s Hp O2) as [O1 | (E & i & t & cx & cz & Hi & Es & T & R)] | ].
  - left. exact O1.
  - right. split; [ exact E | ]. exists i, t, cx, cz. split; [ lia | split; [ exact Es | split; [ exact (K _ _ _ Hi T) | exact R ] ] ].
  - right. split; [ exact E | ]. exists i, t, cx, cz. split; [ lia | split; [ exact Es | split; [ exact T | exact R ] ] ].
Qed.
(* a step that changes no list *)
Definition same_l (m m' : mem) : Prop := forall id bp z hd', ph id bp -> Mem.load Mint32 m' bp z = Some hd' ->
  Mem.load Mint32 m bp z = Some hd' /\ exists ns ss, nlP m hd' ns ss /\ nlP m' hd' ns ss.
Lemma adds_quiet : forall Tv m m' a, sepP m -> same_l m m' -> adds Tv m m' a a.
Proof.
  intros Tv m m' a S Q. constructor.
  - intros id bp z hd ns ss id' bp' z' hd' ns' ss' y Hp L K Hp' Ed L' K' I I'.
    destruct (Q _ _ _ _ Hp L) as (L0 & x1 & x2 & A1 & A2). destruct (nl_det _ _ _ _ _ _ K _ _ A2) as (-> & ->).
    destruct (Q _ _ _ _ Hp' L') as (L0' & x1' & x2' & B1 & B2). destruct (nl_det _ _ _ _ _ _ K' _ _ B2) as (-> & ->).
    exact (S _ _ _ _ _ _ _ _ _ _ _ _ y Hp L0 A1 Hp' Ed L0' B1 I I').
  - intros id bp z s Hp (hd & ns & ss & L & K & I). left. destruct (Q _ _ _ _ Hp L) as (L0 & x1 & x2 & A1 & A2).
    destruct (nl_det _ _ _ _ _ _ K _ _ A2) as (-> & ->). exists hd, ns, ss. exact (conj L0 (conj A1 I)).
Qed.

(* the loop's fact: surface i is on some of the cells' lists, or still on none *)
Definition LF (m mm : mem) (i : Z) (t : vx) (b : bool) : Prop := sepP mm /\ triP mm i t (fl8 b)
  /\ (forall id bp z s, ph id bp -> onl mm bp z s -> onl m bp z s \/ (b = twfl t /\ bp = bdp /\ s = sf i /\ exists cx cz, spans t cx cz /\ z = 8 * (48 * cz + 3 * cx + tcls t)))
  /\ (b = false \/ b = twfl t).
Lemma lf_cell : forall m mm m' n i t b cx cz tr vr, lo <= n -> 0 <= n < OW.NP_CAP -> 0 <= i < OW.SP_CAP -> spans t cx cz ->
  Mem.load Mint32 mm bnp 0 = Some (Vptr P no) -> Mem.load Mint32 mm bna 0 = Some (Vint (Int.repr n)) -> part_ok ge P no so mm n OW.SP_CAP -> dyn_lo P no bdp mm lo ->
  LF m mm i t b -> eval_funcall function_entry2 ge mm (Internal SL.f_add_surface_to_cell) [Vint (Int.repr 1); Vint (Int.repr cx); Vint (Int.repr cz); sf i] tr m' vr ->
  LF m m' i t (twfl t).
Proof.
  intros m mm m' n i t b cx cz tr vr Hln Hn Hi Sp L1 L2 PO DL (S & T & O & Bb) EV. pose proof Sp as (Cx & Cz & _).
  destruct (cell_which ge Hcenv P no so LY bnp bna bsa bdp Snp Sna Ssa Sdp Gl lo Hlo Fnode mm tr m' vr n i cx cz _ _ _ Hn Hln Hi Cx Cz L1 L2 PO DL S
     (t_nx _ _ _ _ _ _ T) (t_ny _ _ _ _ _ _ T) (t_fl _ _ _ _ _ _ T) EV) as (U & Lf).
  destruct (cell_run ge Hcenv P no so LY bnp bna bsa Snp Sna Ssa bdp Sdp Gl lo Hlo Fnode mm tr m' vr n i cx cz Hn Hln Hi Cx Cz L1 L2 PO DL EV) as (_ & Ch & _).
  assert (Ef : twfl t || b = twfl t) by (destruct Bb as [-> | ->]; [ apply orb_false_r | apply orb_diag ]). fold (twfl t) in Lf. rewrite Ef in Lf.
  split; [ exact (put_sep ge P no so bdp mm m' n _ _ _ PO S U) | split; [ | split; [ | right; reflexivity ] ] ].
  - refine (tri_ext mm m' i t _ _ _ Lf T). intros ch d Hd1 Hd2. pose proof (lay no so LY) as Hl. pose proof (size_chunk_pos ch). unfold OW.NP_CAP, OW.SP_CAP in *.
    apply (chain_load _ ch P (S0 + 48 * i + d) _ _) with (2 := Ch).
    intros ch0 b0 z v [(-> & _) | [(_ & A1 & A2) | [(_ & -> & (k & K1 & K2 & ->) & _) | [(_ & -> & j & J & ->) | (-> & _)]]]]; cbn [size_chunk].
    + left. exact (Gl _ _ Sna).
    + right. lia.
    + right. lia.
    + right. lia.
    + left. exact (Gl _ _ Sdp).
  - intros id bp z s Hp (hd & ns & ss & L & K & I). destruct (U _ _ _ _ Hp L) as (h1 & n1 & s1 & n2 & s2 & A1 & A2 & A3 & A4).
    destruct (nl_det _ _ _ _ _ _ K _ _ A3) as (-> & ->).
    assert (Old : In s s1 -> onl m bp z s \/ (twfl t = twfl t /\ bp = bdp /\ s = sf i /\ exists cx cz, spans t cx cz /\ z = 8 * (48 * cz + 3 * cx + tcls t))).
    { intros J. destruct (O id bp z s Hp (ex_intro _ h1 (ex_intro _ n1 (ex_intro _ s1 (conj A1 (conj A2 J)))))) as [O1 | (_ & O1)]; [ left; exact O1 | right; split; [ reflexivity | exact O1 ] ]. }
    destruct A4 as [(-> & -> & _ & A5) | (-> & ->)]; [ | exact (Old I) ].
    destruct (A5 _ I) as [J | ->]; [ exact (Old J) | right ].
    split; [ reflexivity | split; [ reflexivity | split; [ reflexivity | ] ] ]. exists cx, cz. split; [ exact Sp | reflexivity ].
Qed.

Lemma put_loop : forall m mm t m' vr n0 n i a0 a1 (W : val -> Prop) x1 x2 x3 z1 z2 z3 tr,
  (forall cx cz, 0 <= cx < 16 -> 0 <= cz < 16 -> lci (min3 x1 x2 x3) <= cx <= uci (max3 x1 x2 x3) -> lci (min3 z1 z2 z3) <= cz <= uci (max3 z1 z2 z3) -> spans tr cx cz) ->
  (exists b, LF m mm i tr b) ->
  0 <= n0 -> lo <= n0 -> 0 <= a0 <= i -> i < a1 -> a1 <= OW.SP_CAP ->
  s16 x1 -> s16 x2 -> s16 x3 -> s16 z1 -> s16 z2 -> s16 z3 ->
  n + ncells x1 x2 x3 z1 z2 z3 <= OW.NP_CAP ->
  W (Vptr P (Ptrofs.repr (S0 + 48 * i))) -> (forall s, W s -> srf P so OW.SP_CAP s) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 10) = Some (Vint (Int.repr x1)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 16) = Some (Vint (Int.repr x2)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 22) = Some (Vint (Int.repr x3)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 14) = Some (Vint (Int.repr z1)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 20) = Some (Vint (Int.repr z2)) ->
  Mem.load Mint16signed mm P (S0 + 48 * i + 26) = Some (Vint (Int.repr z3)) ->
  grownP m mm n0 n a0 a1 W ->
  eval_funcall function_entry2 ge mm (Internal SL.f_add_surface) [Vptr P (Ptrofs.repr (S0 + 48 * i)); Vint (Int.repr 1)] t m' vr ->
  exists b, LF m m' i tr b.
Proof.
  intros m mm t m' vr n0 n i a0 a1 W x1 x2 x3 z1 z2 z3 tr SPN J H0 Hl0 Ha Hi Ha1 X1 X2 X3 Z1 Z2 Z3 Cap HW WS Lx1 Lx2 Lx3 Lz1 Lz2 Lz3 G H.
  pose proof (lay no so LY) as Hl. pose proof (gr_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Le.
  fstart SL.f_add_surface. unfold OW.SP_CAP, OW.NP_CAP, s16 in *.
  assert (M1 : s16 (min3 x1 x2 x3)) by (unfold s16, min3; lia). assert (M2 : s16 (min3 z1 z2 z3)) by (unfold s16, min3; lia).
  assert (M3 : s16 (max3 x1 x2 x3)) by (unfold s16, max3; lia). assert (M4 : s16 (max3 z1 z2 z3)) by (unfold s16, max3; lia).
  unfold ncells in *. unfold wid in *.
  pose proof (lci_rng (min3 x1 x2 x3)) as C1. pose proof (uci_rng (max3 x1 x2 x3)) as C2.
  pose proof (lci_rng (min3 z1 z2 z3)) as C3. pose proof (uci_rng (max3 z1 z2 z3)) as C4.
  repeat auto1. sx. callee Fmin m2 EV. apply (min_3_run ge Hcenv) in EV as (-> & ->); [ | assumption .. ].
  unfold s16 in M1, M2, M3, M4.
  stp. sx. repeat auto1. sx. callee Fmin m2 EV. apply (min_3_run ge Hcenv) in EV as (-> & ->); [ | assumption .. ].
  stp. sx. repeat auto1. sx. callee Fmax m2 EV. apply (max_3_run ge Hcenv) in EV as (-> & ->); [ | assumption .. ].
  stp. sx. repeat auto1. sx. callee Fmax m2 EV. apply (max_3_run ge Hcenv) in EV as (-> & ->); [ | assumption .. ].
  stp. sx. stp. stp. stp. sx. callee Flow m2 EV. apply (lower_run ge Hcenv) in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Fupp m2 EV. apply (upper_run ge Hcenv) in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Flow m2 EV. apply (lower_run ge Hcenv) in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. stp. sx. callee Fupp m2 EV. apply (upper_run ge Hcenv) in EV as (-> & ->); [ | assumption ].
  stp. sx. stp. stp. sx.
  set (lx := lci (min3 x1 x2 x3)) in *. set (ux := uci (max3 x1 x2 x3)) in *.
  set (lz := lci (min3 z1 z2 z3)) in *. set (uz := uci (max3 z1 z2 z3)) in *.
  set (wx := Z.max 0 (ux - lx + 1)) in *. set (wz := Z.max 0 (uz - lz + 1)) in *.
  assert (Ewx : wx = Z.max 0 (ux - lx + 1)) by reflexivity. assert (Ewz : wz = Z.max 0 (uz - lz + 1)) by reflexivity.
  clearbody lx ux lz uz wx wz. clear M1 M2 M3 M4 Lx1 Lx2 Lx3 Lz1 Lz2 Lz3 X1 X2 X3 Z1 Z2 Z3.
  apply wp_loop with (I := fun L mm => exists cz, lz <= cz <= Z.max lz (uz + 1) /\ lsub (KZP i lx ux uz cz) L
     /\ grownP m mm n0 (n + (cz - lz) * wx) a0 a1 W /\ exists b, LF m mm i tr b).
  { exists lz. split; [ lia | split; [ unfold KZ; known | ] ]. replace (n + (lz - lz) * wx) with n by lia. exact (conj G J). }
  clear G J mm. intros L mm (cz & Rz & Sb & G & J). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KZ.
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec uz cz) as [Ez | Ez]; cbn [negb]; stp.
  { unfold Post; evs. exact J. }
  stp. stp. sx.
  apply wp_loop with (I := fun L mm => exists cx, lx <= cx <= Z.max lx (ux + 1) /\ lsub (KXP i lx ux uz cz cx) L
     /\ grownP m mm n0 (n + (cz - lz) * wx + (cx - lx)) a0 a1 W /\ exists b, LF m mm i tr b).
  { exists lx. split; [ lia | split; [ unfold KX, KZ; cbn [app]; known | ] ].
    replace (n + (cz - lz) * wx + (lx - lx)) with (n + (cz - lz) * wx) by lia. exact (conj G J). }
  clear G J mm. intros L mm (cx & Rx & Sb & G & J). apply (wp_weak _ _ _ _ _ _ _ Sb). clear Sb L. unfold KX, KZ; cbn [app].
  stp. stp. rewrite lt_repr by lia. destruct (Z.ltb_spec ux cx) as [Ex | Ex]; cbn [negb]; stp.
  { stp. rewrite add_repr. sx. exists (cz + 1). split; [ lia | split; [ unfold KZ; known | ] ].
    replace (n + (cz + 1 - lz) * wx) with (n + (cz - lz) * wx + (cx - lx)) by (replace (cx - lx) with wx by lia; ring). exact (conj G J). }
  stp. sx. callee Fcell m2 EV.
  assert (Cn : n + (cz - lz) * wx + (cx - lx) < 7000).
  { assert ((cz - lz) * wx + (cx - lx) < wz * wx); [ | lia ].
    assert (cz - lz + 1 <= wz) by lia. assert (cx - lx < wx) by lia. nia. }
  assert (J2 : exists b, LF m m2 i tr b).
  { destruct J as (b & J). exists (twfl tr). destruct G as [Le9 Np9 Na9 Ok9 Lo9 Ch9 Pg9]. apply (lf_cell m mm m2 (n + (cz - lz) * wx + (cx - lx)) i tr b cx cz t8 vr0); try eassumption; try (unfold OW.NP_CAP, OW.SP_CAP; lia). apply SPN; lia. }
  pose proof (grown_cellP m mm m2 n0 _ i a0 a1 cx cz _ _ W H0 Hl0 Cn Ha Hi Ha1 ltac:(lia) ltac:(lia) HW G EV WS) as G2.
  stp. rewrite add_repr. sx. exists (cx + 1). split; [ lia | split; [ unfold KX, KZ; cbn [app]; known | ] ].
  replace (n + (cz - lz) * wx + (cx + 1 - lx)) with (n + (cz - lz) * wx + (cx - lx) + 1) by lia. exact (conj G2 J2).
Qed.

Theorem put_run : forall (Tv : vx -> Prop) m t m' vr n i tr, Tv tr -> lo <= n -> 0 <= n -> 0 <= i < OW.SP_CAP ->
  s16 (tx1 tr) -> s16 (tx2 tr) -> s16 (tx3 tr) -> s16 (tz1 tr) -> s16 (tz2 tr) -> s16 (tz3 tr) ->
  n + ncells (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr) <= OW.NP_CAP ->
  Mem.load Mint32 m bnp 0 = Some (Vptr P no) -> Mem.load Mint32 m bna 0 = Some (Vint (Int.repr n)) -> part_ok ge P no so m n OW.SP_CAP -> dyn_lo P no bdp m lo ->
  sepP m -> triP m i tr (fl8 false) ->
  eval_funcall function_entry2 ge m (Internal SL.f_add_surface) [sf i; Vint (Int.repr 1)] t m' vr ->
  adds Tv m m' i (i + 1).
Proof.
  intros Tv m t m' vr n i tr HT Hl0 H0 Hi0 X1 X2 X3 Z1 Z2 Z3 Cap Lnp Lna PO DL SP T H.
  assert (EI : exists b, LF m m' i tr b).
  2: { destruct EI as (b & S & T' & O & _). constructor; [ exact S | ]. intros id bp z s Hp On.
       destruct (O id bp z s Hp On) as [O1 | (-> & -> & -> & cx & cz & Sp & ->)]; [ left; exact O1 | right ]. split; [ reflexivity | ].
       exists i, tr, cx, cz. split; [ lia | split; [ reflexivity | split; [ exact T' | split; [ exact Sp | split; [ reflexivity | exact HT ] ] ] ] ]. }
  pose proof (t_x1 _ _ _ _ _ _ T) as Lx1. pose proof (t_x2 _ _ _ _ _ _ T) as Lx2. pose proof (t_x3 _ _ _ _ _ _ T) as Lx3.
  pose proof (t_z1 _ _ _ _ _ _ T) as Lz1. pose proof (t_z2 _ _ _ _ _ _ T) as Lz2. pose proof (t_z3 _ _ _ _ _ _ T) as Lz3. unfold wd in *.
  assert (J : LF m m i tr false) by (split; [ exact SP | split; [ exact T | split; [ intros id bp z s _ On; left; exact On | left; reflexivity ] ] ]).
  assert (SPN : forall cx cz, 0 <= cx < 16 -> 0 <= cz < 16 -> lci (min3 (tx1 tr) (tx2 tr) (tx3 tr)) <= cx <= uci (max3 (tx1 tr) (tx2 tr) (tx3 tr)) ->
     lci (min3 (tz1 tr) (tz2 tr) (tz3 tr)) <= cz <= uci (max3 (tz1 tr) (tz2 tr) (tz3 tr)) -> spans tr cx cz) by (intros; unfold spans; split; [ | split; [ | split ] ]; assumption).
  assert (WS : forall s, sf i = s -> srf P so OW.SP_CAP s) by (intros s <-; exists i; split; [ exact Hi0 | reflexivity ]).
  assert (G : grownP m m n n i (i + 1) (eq (sf i))).
  { constructor; [ lia | exact Lnp | exact Lna | exact PO | exact DL | apply ch_nil | exact (pgrow_refl ge P no so m n _ _ PO) ]. }
  apply (put_loop m m t m' vr n n i i (i + 1) (eq (sf i)) (tx1 tr) (tx2 tr) (tx3 tr) (tz1 tr) (tz2 tr) (tz3 tr) tr SPN (ex_intro _ false J));
    try assumption; try reflexivity; unfold OW.SP_CAP in *; lia.
Qed.
End A.
