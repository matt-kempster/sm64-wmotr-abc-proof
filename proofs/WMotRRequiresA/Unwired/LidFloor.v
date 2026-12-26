(* ======================================================================= *)
(* LidFloor.v -- the platform link of clause H: after a real                 *)
(* update_mario_platform, gMarioPlatform does NOT name the pool slot of a    *)
(* cannon lid freed in this frame (mplat_lid).                               *)
(* update_objects calls it AFTER unload_deactivated_objects, when the freed  *)
(* lid is no longer in the ring, so H is not asked of the call's memory m    *)
(* (it would say nothing there) but of an earlier m0, before the unload;     *)
(* fl_same ge m0 m is what the unload has to keep: Mario's object position   *)
(* and the floor lists' surfaces.  That it does: LidUnl.unl_fl_same.        *)
(*   MplatRun.mplat_run_at   find_floor is called at gMarioObject's position *)
(*                           and the stored value is NULL or floor->object   *)
(*   FloorHeight.ff_pair     the floor reported is NULL or a floor-list hit  *)
(*                           at the s16 casts of that position               *)
(*   LidPlat.lid_floor       under H no such hit is a freed lid's surface    *)
(* Premises: obj_w at m, H at m0, fl_same, and that the globals are allocated. *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events.
From SM64.Generated Require platform_displacement surface_collision object_list_processor.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList FloorHeight MplatRun.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PlatformKeep ObjLoop MplatKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidPlat.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

(* the position H reads is gMarioObject's *)
Lemma view_pos : forall ge m v bg pool k, rd_view ge m = Some v ->
  Genv.find_symbol ge object_list_processor._gMarioObject = Some bg ->
  0 <= k < OW.NSLOT -> Mem.load Mint32 m bg 0 = Some (OW.slot_v pool k) ->
  Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSX) = Some (Vsingle (v_ox v))
  /\ Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSZ) = Some (Vsingle (v_oz v)).
Proof.
  intros ge m v bg pool k R Hg Hk L. unfold rd_view in R.
  repeat match type of R with
    | match ?x with Some _ => _ | None => None end = Some _ =>
        lazymatch x with
        | gl _ _ _ _ _ => fail
        | _ => let E := fresh "E" in destruct x eqn:E; [ | discriminate R ]
        end
    end.
  unfold gl at 1 in R. rewrite Hg, CM.load_eq, L in R. unfold OW.slot_v in R. cbv iota beta in R.
  rewrite Ptrofs.unsigned_repr in R
    by (unfold OW.OSZ, OW.NSLOT in *; change Ptrofs.max_unsigned with 4294967295; lia).
  rewrite !CM.load_eq in R.
  destruct (Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSX)) as [[]|]; cbn [fs] in R; try discriminate R.
  destruct (Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSZ)) as [[]|]; cbn [fs] in R; try discriminate R.
  repeat match type of R with
    | match ?x with Some _ => _ | None => None end = Some _ => destruct x; [ | discriminate R ]
    end.
  injection R as <-. split; reflexivity.
Qed.

(* from m0 to m: every floor hit of m was one of m0, on the same object, and
   gMarioObject's position is the same *)
Definition fl_same (ge : genv) (m0 m : mem) : Prop :=
  (forall hd s x z h, floor_head ge m hd -> on_list m hd s -> ffl_hit16 m s x z h ->
     floor_head ge m0 hd /\ on_list m0 hd s /\ ffl_hit16 m0 s x z h /\ sobj m0 s = sobj m s)
  /\ forall bg pool k, Genv.find_symbol ge object_list_processor._gMarioObject = Some bg ->
       0 <= k < OW.NSLOT -> Mem.load Mint32 m bg 0 = Some (OW.slot_v pool k) ->
       Mem.load Mint32 m0 bg 0 = Some (OW.slot_v pool k)
       /\ Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSX) = Mem.load Mfloat32 m0 pool (k * OW.OSZ + O_POSX)
       /\ Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSZ) = Mem.load Mfloat32 m0 pool (k * OW.OSZ + O_POSZ).

Section LF.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.

  (* the value stored: NULL, or the object of a floor hit at Mario's object *)
  Theorem mplat_hit : forall m t m' vr pool bgmo k xx xz,
    eval_funcall function_entry2 G m (Internal PD.f_update_mario_platform) [] t m' vr ->
    Ple (Genv.genv_next G) (Mem.nextblock m) -> OW.obj_w G bm m ->
    Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
    Genv.find_symbol G object_list_processor._gMarioObject = Some bgmo ->
    0 <= k < OW.NSLOT -> Mem.load Mint32 m bgmo 0 = Some (OW.slot_v pool k) ->
    Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSX) = Some (Vsingle xx) ->
    Mem.load Mfloat32 m pool (k * OW.OSZ + O_POSZ) = Some (Vsingle xz) ->
    forall bgp, Genv.find_symbol G PD._gMarioPlatform = Some bgp ->
      Mem.load Mint32 m' bgp 0 = Some (Vint Int.zero)
      \/ exists hd s h x, floor_head G m hd /\ on_list m hd s
           /\ ffl_hit16 m s (ycast (Vsingle xx)) (ycast (Vsingle xz)) h
           /\ sobj m s = Some x /\ Mem.load Mint32 m' bgp 0 = Some x.
  Proof.
    intros m t m' vr pool0 bgmo k xx xz Hev Hgn How Pl Hgmo Rk Lg Lx Lz bgp Hgp.
    pose proof How as (pool & la & fl & gol & gmo & sdp & gdi & rs & fss & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Pl in S1. injection S1 as ->.
    change (Genv.find_symbol G PD._gMarioObject = Some bgmo) in Hgmo.
    pose proof (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C) as (P & no & spo & HP & _ & _ & _ & SW).
    assert (Gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b)
      by exact (glob_valid_of_nextbound lp m Hgn).
    destruct (mplat_run_at G (PlatformKeep.plat_cenv lp H12) bgp bgmo Hgp Hgmo
                (MplatKeep.ffr lp H12) (MplatKeep.abr lp H12) m t m' vr Hev)
      as (bF & bX & mA & m1 & m3 & A1 & A2 & FLs & Tr).
    pose proof (Mem.fresh_block_alloc _ _ _ _ _ A1) as FbF.
    assert (FbX : ~ Mem.valid_block m bX)
      by (intro V; exact (Mem.fresh_block_alloc _ _ _ _ _ A2 (Mem.valid_block_alloc _ _ _ _ _ A1 _ V))).
    assert (V1 : forall b, Mem.valid_block m b -> Mem.valid_block m1 b)
      by (intros b V; exact (Mem.valid_block_alloc _ _ _ _ _ A2 _ (Mem.valid_block_alloc _ _ _ _ _ A1 _ V))).
    assert (L1 : forall ch b z, Mem.valid_block m b -> Mem.load ch m1 b z = Mem.load ch m b z).
    { intros ch b z Hv.
      rewrite (Mem.load_alloc_unchanged _ _ _ _ _ A2 _ _ _ (Mem.valid_block_alloc _ _ _ _ _ A1 _ Hv)).
      exact (Mem.load_alloc_unchanged _ _ _ _ _ A1 _ _ _ Hv). }
    destruct Tr as [(_ & Nn) | (fx & fy & fz & t1 & m2 & vff & X1 & m2a & pb2 & po2 & X2 & EVf
                                & (mb & mo & Lmo & Lfx & Lfz) & St1 & Lg2 & St2 & XX)].
    { exfalso. apply (Nn pool (Ptrofs.repr (k * OW.OSZ))). rewrite (L1 _ _ _ (Gv _ _ Hgmo)). exact Lg. }
    (* the call is at the position H reads *)
    rewrite (L1 _ _ _ (Gv _ _ Hgmo)), Lg in Lmo. unfold OW.slot_v in Lmo. injection Lmo as <- <-.
    rewrite MplatKeep.uadd in Lfx, Lfz by (unfold OW.OSZ, OW.NSLOT in *; change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite (L1 _ _ _ (Gv _ _ Pl)) in Lfx. rewrite (L1 _ _ _ (Gv _ _ Pl)) in Lfz.
    change O_POSX with 160 in Lx. change O_POSZ with 168 in Lz.
    rewrite Lx in Lfx. rewrite Lz in Lfz. injection Lfx as <-. injection Lfz as <-.
    (* find_floor's contract *)
    set (avoid := fun b => is_static G b \/ b = bF).
    assert (Vsym : forall b, is_static G b -> Mem.valid_block m b)
      by (intros b (id & _ & Hs); exact (Gv _ _ Hs)).
    assert (SnF : forall b, is_static G b -> b <> bF) by (intros b Hs ->; exact (FbF (Vsym _ Hs))).
    assert (VbF1 : Mem.valid_block m1 bF)
      by exact (Mem.valid_block_alloc _ _ _ _ _ A2 _ (Mem.valid_new_block _ _ _ _ _ A1)).
    assert (PHb : forall hd, part_head G m1 hd -> part_head G m hd).
    { intros hd (id & bp & o & Hi & Hs & Ld). exists id, bp, o. split; [ exact Hi | split; [ exact Hs | ] ].
      cbn [Mem.loadv] in *. rewrite (L1 _ _ _ (Gv _ _ Hs)) in Ld. exact Ld. }
    assert (PHm : forall hd, part_head G m hd ->
              exists l, OW.swalk P no m OW.SFUEL hd = Some l /\ Forall (OW.surf_obj_at P spo pool m) l).
    { intros hd (id & bp & o & Hi & Hs & Ld). exact (SW id bp _ hd Hi Hs Ld). }
    assert (NsP : ~ is_static G P)
      by (intros (id & _ & Hs); pose proof (Genv.genv_symb_range _ _ Hs); unfold Plt, Ple in *; lia).
    assert (PnS : Mem.valid_block m P -> ~ avoid P)
      by (intros Hv [Hs | E]; [ exact (NsP Hs) | rewrite E in Hv; exact (FbF Hv) ]).
    assert (Wm : forall hd, part_head G m hd -> wf_list m avoid hd).
    { intros hd PH. destruct (PHm hd PH) as (l0 & Hw & _). exact (MplatKeep.swalk_wf2 P no m avoid PnS _ _ _ Hw). }
    assert (UA : Mem.unchanged_on (keep m avoid) m m1)
      by exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ A1)
                  (Mem.alloc_unchanged_on _ _ _ _ _ _ A2)).
    assert (OLb : forall hd s, part_head G m hd -> on_list m1 hd s -> on_list m hd s)
      by (intros hd s PH OL; exact (on_list_back m avoid hd (Wm hd PH) m1 s UA OL)).
    assert (SF : forall hd s, part_head G m hd -> on_list m hd s ->
              exists o, s = Vptr P o /\ Mem.valid_block m P /\ u (Ptrofs.add o (Ptrofs.repr 44)) = u o + 44).
    { intros hd s PH OL. destruct (PHm hd PH) as (l0 & Hw & Fa).
      pose proof (OW.swalk_on_list P no m hd s OL _ _ Hw) as Hi.
      rewrite Forall_forall in Fa. destruct (Fa _ Hi) as (o & -> & Hsp & Hobj). exists o. split; [ reflexivity | split ].
      - destruct Hobj as [Hl | (k' & _ & Hl & _)];
          apply Mem.load_valid_access in Hl; eapply Mem.valid_access_valid_block;
          (eapply Mem.valid_access_implies; [ exact Hl | constructor ]).
      - pose proof (OW.in_sp_lim _ _ Hsp) as Sm. unfold OW.SURF_SZ in Sm. pose proof (Ptrofs.unsigned_range o).
        unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr 44) by (change Ptrofs.max_unsigned with 4294967295; lia).
        apply Ptrofs.unsigned_repr. lia. }
    assert (Hpart : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp ->
              Mem.valid_block m1 bp /\ ~ avoid bp).
    { intros id bp Hi Hs. split; [ exact (V1 _ (Gv _ _ Hs)) | ].
      intros [Hst | E].
      - exact (MplatKeep.part_static id Hi (MplatKeep.static_ids lp bp id Hst Hs)).
      - subst bp. exact (FbF (Gv _ _ Hs)). }
    assert (Hwf : forall hd, part_head G m1 hd -> wf_list m1 avoid hd).
    { intros hd PH. apply (MplatKeep.wf_list_move m m1 avoid avoid hd (Wm hd (PHb hd PH)) V1 L1).
      intros b _ N. exact N. }
    destruct (ff_value_contract G avoid (MplatKeep.cenv_G lp H12) (MplatKeep.ffl_pin lp H12) m1 _ _ _ bF Ptrofs.zero t1 m2 vff
                (or_intror eq_refl) VbF1 (fun b Hs => conj (or_introl Hs) (SnF b Hs)) Hpart Hwf EVf)
      as (_ & _ & _ & (U & _) & _ & _).
    destruct (ff_pair G (MplatKeep.cenv_G lp H12) (MplatKeep.ffl_pin lp H12) m1 _ _ _ bF Ptrofs.zero t1 m2 vff VbF1
                (fun id b _ Hs => V1 _ (Gv id b Hs))
                (fun id bp Hi Hs => conj (proj1 (Hpart id bp Hi Hs))
                   (conj (fun S => proj2 (Hpart id bp Hi Hs) (or_introl S))
                         (fun E => proj2 (Hpart id bp Hi Hs) (or_intror E))))
                Hwf
                (fun hd s PH OL =>
                   match SF hd s (PHb hd PH) (OLb hd s (PHb hd PH) OL) with
                   | ex_intro _ o (conj E (conj V _)) =>
                       ex_intro _ P (ex_intro _ o (conj E (conj (V1 _ V)
                         (conj NsP (fun E' => PnS V (or_intror E'))))))
                   end)
                (fun id b Hi Hs => SnF b (ex_intro _ id (conj Hi Hs))) EVf)
      as (h & _ & _ & FF).
    (* gMarioPlatform after the call *)
    assert (BgF : bgp <> bF) by (intros ->; exact (FbF (Gv _ _ Hgp))).
    assert (BgX : bgp <> bX) by (intros ->; exact (FbX (Gv _ _ Hgp))).
    rewrite (MplatKeep.fl_load_other _ _ _ _ _ _ FLs)
      by (intros lo hi [E | [E | []]]; injection E as E _ _; [ exact (BgX (eq_sym E)) | exact (BgF (eq_sym E)) ]).
    assert (NgoS : ~ is_static G bgmo) by exact (MplatKeep.not_static lp _ _ Hgmo ltac:(vm_compute; reflexivity)).
    assert (Ngo : bgmo <> bgp) by exact (MplatKeep.sym_ne lp _ _ _ _ Hgmo Hgp ltac:(vm_compute; reflexivity)).
    assert (Npl : pool <> bgp) by exact (MplatKeep.sym_ne lp _ _ _ _ Pl Hgp ltac:(vm_compute; reflexivity)).
    assert (L2 : forall ch b z, Mem.valid_block m b -> ~ is_static G b -> b <> bF ->
              Mem.load ch m2 b z = Mem.load ch m1 b z).
    { intros ch b z Hv Hs Hf. eapply Mem.load_unchanged_on_1; [ exact U | exact (V1 _ Hv) | ].
      intros i _. split; [ exact (V1 _ Hv) | ].
      intros [(E & _) | (id & sz & Hi & Hs' & _)]; [ exact (Hf E) | ].
      apply Hs. exists id. split; [ | exact Hs' ].
      unfold ff_cells in Hi. cbn [In] in Hi. unfold ff_statics. cbn [In].
      destruct Hi as [E | [E | [E | []]]]; injection E as <- _; auto. }
    rewrite (Mem.load_store_other _ _ _ _ _ _ St1) in Lg2 by (left; exact Ngo).
    rewrite (L2 _ _ _ (Gv _ _ Hgmo) NgoS (fun E => FbF (eq_ind _ (Mem.valid_block m) (Gv _ _ Hgmo) _ E))),
      (L1 _ _ _ (Gv _ _ Hgmo)), Lg in Lg2.
    unfold OW.slot_v in Lg2. injection Lg2 as <- <-.
    rewrite (Mem.load_store_other _ _ _ _ _ _ St2) by (left; exact (not_eq_sym Npl)).
    rewrite (Mem.load_store_same _ _ _ _ _ _ St1).
    destruct XX as [(-> & _) | (sb & so & _ & _ & Lf & Lx1 & _)]; [ left; reflexivity | ].
    assert (LR : Val.load_result Mint32 X1 = X1).
    { pose proof (Mem.load_cast _ _ _ _ _ Lx1) as K0. cbn in K0. pose proof (Mem.load_type _ _ _ _ _ Lx1) as T0.
      destruct X1; cbn in T0 |- *; try reflexivity; destruct T0. }
    destruct (FF (Vptr sb so)) as [[N | N] | (hd & FH & OL & Hit)]; [ exact Lf | discriminate N | discriminate N | ].
    assert (FHm : floor_head G m hd).
    { destruct FH as (id & bp & z & x & Hi & Hs & Rz & Rx & Ld). exists id, bp, z, x.
      do 4 (split; [ assumption | ]). cbn [Mem.loadv] in *. rewrite (L1 _ _ _ (Gv _ _ Hs)) in Ld. exact Ld. }
    pose proof (floor_head_part _ _ _ FHm) as PH. pose proof (OLb hd _ PH OL) as OLm.
    destruct (SF hd _ PH OLm) as (o & E & VP & Uo). injection E as -> ->.
    right. exists hd, (Vptr P o), h, X1. split; [ exact FHm | split; [ exact OLm | ] ].
    split; [ exact (hit16_transfer m1 m P o _ _ h (fun ch z => L1 ch P z VP) Hit) | ].
    split; [ | rewrite LR; reflexivity ]. cbn [sobj Mem.loadv].
    rewrite (L2 _ _ _ VP NsP (fun E => PnS VP (or_intror E))), (L1 _ _ _ VP) in Lx1. exact Lx1.
  Qed.

  Theorem mplat_lid : forall m0 m t m' vr v pool l,
    eval_funcall function_entry2 G m (Internal PD.f_update_mario_platform) [] t m' vr ->
    Ple (Genv.genv_next G) (Mem.nextblock m) -> OW.obj_w G bm m ->
    hold G m0 -> rd_view G m0 = Some v -> fl_same G m0 m ->
    Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
    In l (v_lids v) -> live l = false ->
    forall bgp, Genv.find_symbol G PD._gMarioPlatform = Some bgp ->
      Mem.load Mint32 m' bgp 0 <> Some (OW.slot_v pool (l_k l)).
  Proof.
    intros m0 m t m' vr v pool0 l Hev Hgn How HH RV (FS & MS) Pl Hin Dead bgp Hgp EX.
    pose proof How as (pool & la & fl & gol & gmo & sdp & gdi & rs & fss & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
    rewrite Pl in S1. injection S1 as ->.
    destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & Hk & Lg & _).
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Cr.
    assert (H0 : (0 < OW.NLIST)%nat) by (unfold OW.NLIST; lia).
    destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ Cr 0 H0)) as (_ & Hall).
    destruct (Hall k Hk) as (Rk & _).
    destruct (MS gmo pool k S5 Rk Lg) as (Lg0 & Ex & Ez).
    destruct (view_pos G m0 v gmo pool k RV S5 Rk Lg0) as (Lx & Lz). rewrite <- Ex in Lx. rewrite <- Ez in Lz.
    destruct (mplat_hit m t m' vr pool gmo k _ _ Hev Hgn How Pl S5 Rk Lg Lx Lz bgp Hgp) as [E | (hd & s & h & x & FH & OL & Hit & So & E)];
      rewrite E in EX; [ discriminate EX | injection EX as -> ].
    destruct (FS hd s _ _ h FH OL Hit) as (F0 & O0 & H1 & Es).
    apply (lid_floor G m0 v pool l HH RV Pl Hin Dead hd s h F0 O0 H1). rewrite Es. exact So.
  Qed.
End LF.
