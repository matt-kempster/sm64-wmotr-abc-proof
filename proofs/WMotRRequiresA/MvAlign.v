(* ====================================================================== *)
(* MvAlign (GOAL 2): the executor's contract for the REAL                 *)
(* mtxf_align_terrain_triangle, as align_with_floor calls it.             *)
(*                                                                        *)
(* align_with_floor itself is walked: pos[1] := floorHeight, and Mario's  *)
(* object's throwMatrix := &sFloorAlignMatrix[m->unk00].  The call        *)
(* between them builds the matrix.  Its footprint (MvFoot.mtxf_foot): 64  *)
(* bytes of sFloorAlignMatrix (region rA, clobbered) and find_floor's     *)
(* three counters (fresh 16-bit values).  Nothing else changes.           *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario_actions_moving math_util surface_collision.
From SM64.Proofs Require Import Interp.SymExec2 MarioModel.LinkedTwelve MarioModel.RealFrameLinked
  WMotRRequiresA.WallExec WMotRRequiresA.AirWr WMotRRequiresA.SmaXc WMotRRequiresA.MvFoot.
From SM64.Proofs.WMotRRequiresA Require CamFootSound SndXc.
From SM64.Proofs Require FpuFloor MarioModel.AudioBodies.
Import ListNotations.
Local Open Scope Z_scope.

Module MAT := mario_actions_moving.

Definition TYA : type := tarray (tarray (tarray tfloat 4) 4) 2.
Definition ws16 : wset := [(0, Mint16signed)].
Definition ws32 : wset := [(0, Mint16signed); (2, Mint16signed)].

Section CMX.
Variable nbase : positive.
Variable R0 : list (positive * Z).
Variable gtab : list (ident * positive).
Variables rA rFI rMS rCL : positive.

Definition mtx_static_ok : bool :=
  match gfind gtab MAT._sFloorAlignMatrix, gfind gtab surface_collision._gFindFloorIncludeSurfaceIntangible,
        gfind gtab surface_collision._gNumFindFloorMisses, gfind gtab surface_collision._gNumCalls,
        r0_size R0 rA with
  | Some a, Some i, Some q, Some r, Some sa =>
      Pos.eqb a rA && Pos.eqb i rFI && Pos.eqb q rMS && Pos.eqb r rCL && Z.eqb sa Ptrofs.modulus
      && negb (Pos.eqb rFI rA) && negb (Pos.eqb rMS rA) && negb (Pos.eqb rCL rA)
  | _, _, _, _, _ => false
  end.

(* &sFloorAlignMatrix[i], i a u16 cell *)
Definition is_mtx (a : sval) : bool :=
  match a with
  | Sbinop Oadd (Sptr r z) ty (Sinit _ _ Mint16unsigned) (Tint I16 Unsigned _) =>
      Pos.eqb r rA && Ptrofs.eq z Ptrofs.zero && (if type_eq ty TYA then true else false)
  | _ => false
  end.

Definition c_mtx : xcontract :=
  fun args g =>
  match args with
  | a :: _ =>
      if mtx_static_ok && is_mtx a && forallb (fun e => negb (Pos.eqb (sreg e) rA)) (g_sm g) then
        let g1 := gcl [rA] g in
        let g2 := freshn 1 g1 in
        let g3 := freshn 2 g2 in
        let g4 := freshn 1 g3 in
        match sstores nbase R0 g4 (wentries rFI 0 (g_nx g1) ws16 ++ wentries rMS 0 (g_nx g2) ws32
                                   ++ wentries rCL 0 (g_nx g3) ws16) with
        | Some g' => Some [(g', Sconst Vundef)]
        | None => None
        end
      else None
  | [] => None
  end.
End CMX.

(* the pointer's value *)
Lemma is_mtx_den : forall ge m0 rA E a v, is_mtx rA a = true -> e_base E rA = Ptrofs.zero ->
  den ge m0 E a = Some v ->
  exists o, v = Vptr (e_blk E rA) o /\ Ptrofs.unsigned o + 64 <= Ptrofs.max_unsigned.
Proof.
  intros ge m0 rA E a v H HB D. unfold is_mtx in H.
  destruct a as [ | | | | | | | op a1 ty a2 ty2 | | ]; try discriminate H.
  destruct op; try discriminate H.
  destruct a1 as [ | r z | | | | | | | | ]; try discriminate H.
  destruct a2 as [ | | r2 o2 ch | | | | | | | ]; try discriminate H.
  destruct ch; try discriminate H.
  destruct ty2 as [ | [] [] at2 | | | | | | | ]; try discriminate H.
  apply andb_true_iff in H as [H T]. apply andb_true_iff in H as [Er Ez].
  apply Pos.eqb_eq in Er. subst r.
  pose proof (Ptrofs.eq_spec z Ptrofs.zero) as Zz. rewrite Ez in Zz. subst z.
  destruct (type_eq ty TYA) as [-> |]; [| discriminate T].
  cbn [den] in D. rewrite HB, Ptrofs.add_zero in D.
  destruct (Mem.load Mint16unsigned m0 (e_blk E r2) (Ptrofs.unsigned (e_base E r2) + o2)) as [w |] eqn:L; [| discriminate D].
  pose proof (Mem.load_cast _ _ _ _ _ L) as C. cbn in C.
  destruct w as [ | i | | | | ]; try (cbn in D; discriminate D).
  assert (B : 0 <= Int.unsigned i < 65536).
  { cbn [Val.zero_ext] in C. injection C as C. rewrite C. pose proof (Int.zero_ext_range 16 i) as R.
    change (Int.zwordsize) with 32 in R. specialize (R ltac:(lia)). exact R. }
  cbn in D. injection D as <-. eexists. split; [reflexivity |].
  rewrite Ptrofs.add_zero_l.
  assert (S : Int.signed i = Int.unsigned i).
  { apply Int.signed_eq_unsigned. change Int.max_signed with 2147483647. lia. }
  unfold Ptrofs.of_ints, Ptrofs.of_intu, Ptrofs.of_int, Ptrofs.mul. rewrite ?S.
  change Ptrofs.max_unsigned with 4294967295.
  rewrite (Ptrofs.unsigned_repr (Int.unsigned i)) by (change Ptrofs.max_unsigned with 4294967295; lia).
  change (Ptrofs.unsigned (Ptrofs.repr 64)) with 64.
  rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). lia.
Qed.

Section SND.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Local Notation G := (globalenv lp).
Variable nbase : positive.
Variable R0 : list (positive * Z).
Variable gtab : list (ident * positive).
Variable kv : list (positive * Z * memory_chunk * sval).
Variable m0 : mem.
Variable uf : positive -> list (option val) -> Prop.
Variable gp : meminj.
Hypothesis gp_old : forall b x, gp b = Some x -> Plt b (Mem.nextblock m0).
(* every global's block is older than the walk *)
Hypothesis HG0 : forall g b, Genv.find_symbol G g = Some b -> Plt b (Mem.nextblock m0).
Variables rA rFI rMS rCL : positive.

Local Notation MM := (MMg G nbase R0 gtab kv m0 uf gp).

Theorem c_mtx_sound : forall args g cps E m vargs t m' vres,
  c_mtx nbase R0 gtab rA rFI rMS rCL args g = Some cps ->
  MM E m g ->
  Forall2 (fun a v => den G m0 E a = Some v /\ sok nbase (g_nx g) a) args vargs ->
  eval_funcall function_entry2 G m (Internal math_util.f_mtxf_align_terrain_triangle) vargs t m' vres ->
  exists c, In c cps /\ CM G nbase R0 gtab kv m0 uf gp E (g_nx g) (g_loc g) m' vres c.
Proof.
  intros args g cps E m vargs t m' vres Hc MMh HF Hev.
  unfold c_mtx in Hc. destruct args as [| a rest]; [discriminate Hc |].
  destruct (mtx_static_ok R0 gtab rA rFI rMS rCL && is_mtx rA a
            && forallb (fun e => negb (Pos.eqb (sreg e) rA)) (g_sm g)) eqn:CK; [| discriminate Hc].
  set (g1 := gcl [rA] g) in Hc. set (g2 := freshn 1 g1) in Hc. set (g3 := freshn 2 g2) in Hc.
  set (g4 := freshn 1 g3) in Hc.
  set (l := wentries rFI 0 (g_nx g1) ws16 ++ wentries rMS 0 (g_nx g2) ws32 ++ wentries rCL 0 (g_nx g3) ws16) in Hc.
  destruct (sstores nbase R0 g4 l) as [g' |] eqn:S; [| discriminate Hc]. injection Hc as <-.
  apply andb_true_iff in CK as [CK NCLb]. apply andb_true_iff in CK as [ST IMX].
  unfold mtx_static_ok in ST.
  destruct (gfind gtab MAT._sFloorAlignMatrix) as [a0 |] eqn:Ga; [| discriminate ST].
  destruct (gfind gtab surface_collision._gFindFloorIncludeSurfaceIntangible) as [i0 |] eqn:Gi; [| discriminate ST].
  destruct (gfind gtab surface_collision._gNumFindFloorMisses) as [q0 |] eqn:Gq; [| discriminate ST].
  destruct (gfind gtab surface_collision._gNumCalls) as [r0 |] eqn:Gr; [| discriminate ST].
  destruct (r0_size R0 rA) as [sa |] eqn:Sa; [| discriminate ST].
  repeat rewrite andb_true_iff in ST. destruct ST as [[[[[[[Ea Ei] Eq] Er] Es] N1] N2] N3].
  apply Pos.eqb_eq in Ea, Ei, Eq, Er. apply Z.eqb_eq in Es. subst a0 i0 q0 r0 sa.
  pose proof MMh as (EO & _ & _ & _ & _ & NXm & _). pose proof EO as (_ & _ & _ & A4 & _).
  destruct (A4 _ _ Ga) as (_ & Ba & Hsa). destruct (A4 _ _ Gi) as (_ & Bi & Hsi).
  destruct (A4 _ _ Gq) as (_ & Bq & Hsq'). destruct (A4 _ _ Gr) as (_ & Br & Hsr).
  (* the arguments and the footprint *)
  inversion HF as [| x v rest' vrest [Dp _] HF']; subst.
  destruct (is_mtx_den _ _ _ _ _ _ IMX Ba Dp) as (o & -> & Ho).
  assert (AR : exists p y r, vrest = [p; y; r]).
  { clear - Hev. inv Hev. match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => rename H into B end.
    destruct vrest as [| p [| y [| r [| z rr]]]]; cbn in B; try discriminate B; eauto. }
  destruct AR as (p & y & r & ->).
  destruct (mtxf_foot lp H12 Hsq m (e_blk E rA) o p y r t m' vres
              (fun gg b Hs => Plt_Ple_trans _ _ _ (HG0 gg b Hs) NXm) Hsa Ho Hev) as ((NB1 & P1 & _) & U).
  (* the fresh names *)
  set (E1 := updw (e_blk E rFI) 0 m' E (g_nx g1) ws16).
  set (E2 := updw (e_blk E rMS) 0 m' E1 (g_nx g2) ws32).
  set (E3 := updw (e_blk E rCL) 0 m' E2 (g_nx g3) ws16).
  destruct (updw_blk (e_blk E rFI) 0 m' ws16 E (g_nx g1)) as (EB1 & EBs1). fold E1 in EB1, EBs1.
  destruct (updw_blk (e_blk E rMS) 0 m' ws32 E1 (g_nx g2)) as (EB2 & EBs2). fold E2 in EB2, EBs2.
  destruct (updw_blk (e_blk E rCL) 0 m' ws16 E2 (g_nx g3)) as (EB3 & EBs3). fold E3 in EB3, EBs3.
  assert (EB : e_blk E3 = e_blk E) by congruence.
  assert (EBs : e_base E3 = e_base E) by congruence.
  assert (P12 : Ple (g_nx g1) (g_nx g2)) by exact (proj2 (proj2 (proj2 (proj2 (freshn_meta 1 g1))))).
  assert (P23 : Ple (g_nx g2) (g_nx g3)) by exact (proj2 (proj2 (proj2 (proj2 (freshn_meta 2 g2))))).
  assert (P34 : Ple (g_nx g3) (g_nx g4)) by exact (proj2 (proj2 (proj2 (proj2 (freshn_meta 1 g3))))).
  assert (M1 : MM E1 m g2).
  { unfold E1, g2. apply (updw_MM G nbase R0 gtab kv m0 uf gp _ _ _ ws16);
      [exact (MM_gcl G nbase R0 gtab kv m0 uf gp _ _ _ _ MMh) | reflexivity]. }
  assert (M2 : MM E2 m g3).
  { unfold E2, g3. apply (updw_MM G nbase R0 gtab kv m0 uf gp _ _ _ ws32); [exact M1 | reflexivity]. }
  assert (M3 : MM E3 m g4).
  { unfold E3, g4. apply (updw_MM G nbase R0 gtab kv m0 uf gp _ _ _ ws16); [exact M2 | reflexivity]. }
  assert (RX : Rx E E3 (g_nx g)).
  { eapply Rx_trans; [| unfold E3; apply updw_Rx | exact (Ple_trans _ _ _ P12 P23)].
    eapply Rx_trans; [unfold E1; apply updw_Rx | unfold E2; apply updw_Rx | exact P12]. }
  assert (ND16 : NoDup (map fst ws16)) by (repeat constructor; cbn; tauto).
  assert (ND32 : NoDup (map fst ws32)) by (repeat constructor; cbn; lia).
  assert (LCg : g_loc g4 = g_loc g) by reflexivity.
  assert (HD : forall b z ch, Mem.valid_block m b ->
            (forall k, In k l -> cell_disj E3 (skey k) b z ch) ->
            (forall rc, In rc [rA] -> rng_disj R0 E3 rc b z ch) ->
            Mem.load ch m' b z = Mem.load ch m b z).
  { intros b z ch V D C. pose proof (size_chunk_pos ch) as Sp.
    assert (KW : forall rr n ws d, (forall k, In k (wentries rr 0 n ws) -> In k l) -> e_base E rr = Ptrofs.zero ->
              In (d, Mint16signed) ws -> e_blk E rr <> b \/ d + 2 <= z \/ z + size_chunk ch <= d).
    { intros rr n ws d Il Bz Hd. destruct (wentries_has rr 0 ws n d Mint16signed Hd) as (k & Ik).
      pose proof (D _ (Il _ Ik)) as X. cbn [skey cell_disj] in X.
      unfold addr in X. rewrite EB, EBs, Bz in X. change (size_chunk Mint16signed) with 2 in X.
      change (Ptrofs.unsigned Ptrofs.zero) with 0 in X. lia. }
    assert (I1 : forall k, In k (wentries rFI 0 (g_nx g1) ws16) -> In k l)
      by (intros k Ik; apply in_or_app; left; exact Ik).
    assert (I2 : forall k, In k (wentries rMS 0 (g_nx g2) ws32) -> In k l)
      by (intros k Ik; apply in_or_app; right; apply in_or_app; left; exact Ik).
    assert (I3 : forall k, In k (wentries rCL 0 (g_nx g3) ws16) -> In k l)
      by (intros k Ik; apply in_or_app; right; apply in_or_app; right; exact Ik).
    pose proof (KW _ _ _ 0 I1 Bi ltac:(left; reflexivity)) as W1.
    pose proof (KW _ _ _ 0 I2 Bq ltac:(left; reflexivity)) as W2.
    pose proof (KW _ _ _ 2 I2 Bq ltac:(right; left; reflexivity)) as W2'.
    pose proof (KW _ _ _ 0 I3 Br ltac:(left; reflexivity)) as W3.
    pose proof (C rA ltac:(left; reflexivity)) as X. unfold rng_disj in X. rewrite Sa, EB, EBs, Ba in X.
    change (Ptrofs.unsigned Ptrofs.zero) with 0 in X.
    eapply Mem.load_unchanged_on_1; [exact U | exact V |].
    intros i Hi. split.
    - intros (Eb & Ro). destruct X as [X | X]; [congruence |].
      pose proof (Ptrofs.unsigned_range o). change Ptrofs.max_unsigned with (Ptrofs.modulus - 1) in Ho. lia.
    - intros gg n Hin Hs Rn. cbn [cnts In] in Hin. clear - Hin Hs Rn Hi W1 W2 W2' W3 Hsi Hsq' Hsr.
      change (lp_ge lp) with G in Hs.
      destruct Hin as [Hin | [Hin | [Hin | []]]]; injection Hin as <- <-.
      + destruct W1 as [W1 | W1]; [congruence | lia].
      + destruct W2 as [W2 | W2]; [congruence |]. destruct W2' as [W2' | W2']; [congruence | lia].
      + destruct W3 as [W3 | W3]; [congruence | lia]. }
  assert (HL : forall r0 o0 ch sv, In (r0, o0, ch, sv) l ->
            sok nbase (g_nx g4) sv /\ Mem.load ch m' (e_blk E3 r0) (addr E3 r0 o0) = den G m0 E3 sv).
  { intros r0 o0 ch sv I. unfold addr. rewrite EB, EBs.
    apply in_app_iff in I as [I | I]; [| apply in_app_iff in I as [I | I]].
    - destruct (wentries_in rFI _ ws16 (g_nx g1) g1 _ eq_refl I) as (d & ch' & k & Eq & Iw & K1 & K2).
      injection Eq as -> -> <- ->. fold g2 in K2. change (length ws16) with 1%nat in K2. fold g2 in K2.
      split; [split; [exact (Plt_Ple_trans _ _ _ K2 (Ple_trans _ _ _ P23 P34)) | exact Logic.I] |].
      cbn [SymExec2.den]. rewrite Bi. change (Ptrofs.unsigned Ptrofs.zero) with 0.
      unfold E3. rewrite updw_other by exact (Plt_Ple_trans _ _ _ K2 P23).
      unfold E2. rewrite updw_other by exact K2.
      unfold E1. rewrite (updw_den (e_blk E rFI) 0 m' ws16 E (g_nx g1) _ rFI d ch k I ND16). reflexivity.
    - destruct (wentries_in rMS _ ws32 (g_nx g2) g2 _ eq_refl I) as (d & ch' & k & Eq & Iw & K1 & K2).
      injection Eq as -> -> <- ->. change (length ws32) with 2%nat in K2. fold g3 in K2.
      split; [split; [exact (Plt_Ple_trans _ _ _ K2 P34) | exact Logic.I] |].
      cbn [SymExec2.den]. rewrite Bq. change (Ptrofs.unsigned Ptrofs.zero) with 0.
      unfold E3. rewrite updw_other by exact K2.
      unfold E2. rewrite (updw_den (e_blk E rMS) 0 m' ws32 E1 (g_nx g2) _ rMS d ch k I ND32). reflexivity.
    - destruct (wentries_in rCL _ ws16 (g_nx g3) g3 _ eq_refl I) as (d & ch' & k & Eq & Iw & K1 & K2).
      injection Eq as -> -> <- ->. change (length ws16) with 1%nat in K2. fold g4 in K2.
      split; [split; [exact K2 | exact Logic.I] |].
      cbn [SymExec2.den]. rewrite Br. change (Ptrofs.unsigned Ptrofs.zero) with 0.
      unfold E3. rewrite (updw_den (e_blk E rCL) 0 m' ws16 E2 (g_nx g3) _ rCL d ch k I ND16). reflexivity. }
  assert (CLS : forall rc, In rc [rA] -> In rc (g_cl g4) /\ exists sz, r0_size R0 rc = Some sz).
  { intros rc [<- | []]. split; [left; reflexivity | eauto]. }
  assert (NCL : forall e, In e (g_sm g4) -> ~ In (sreg e) [rA]).
  { intros e Ie [Ic | []]. pose proof (proj1 (forallb_forall _ _) NCLb e Ie) as X.
    cbv beta in X. rewrite <- Ic, Pos.eqb_refl in X. discriminate X. }
  destruct (sstores_havoc_cl G nbase R0 gtab kv m0 uf gp gp_old [rA] E3 m g4 l g' m'
              M3 CLS NCL S HL HD NB1
              ltac:(intros b oo k q Hb; exact (iff_sym (P1 b oo k q (Plt_Ple_trans _ _ _ Hb NXm)))))
    as (M' & NXg & LCg' & _).
  exists (g', Sconst Vundef). split; [left; reflexivity |].
  exists E3. split; [exact (Rx_Ext _ _ _ RX) |]. split; [exact M' |].
  split; [cbn [SymExec2.den]; f_equal; symmetry; eapply AudioBodies.void_ret; [| exact Hev]; reflexivity |].
  split; [split; [exact Logic.I | reflexivity] |].
  split; [rewrite NXg; exact (Ple_trans _ _ _ P12 (Ple_trans _ _ _ P23 P34)) | rewrite LCg'; exact LCg].
Qed.
End SND.
