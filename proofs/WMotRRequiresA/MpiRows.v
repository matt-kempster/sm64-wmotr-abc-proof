(* ======================================================================= *)
(* MpiRows (GOAL 2, 2026-12-24): mario_process_interactions, one row per   *)
(* handler WMotR's objects can reach.                                      *)
(*                                                                         *)
(* W c0 m is the state carried through the real body (MpiSplit walks it):  *)
(* GOAL 1's mem_ok, the frame world, the row's staged precondition         *)
(* (mpi_in), the floor clause, and cells reached from c0 by catalog Moves. *)
(* hrow says one real handler, called on Mario and a collided object,      *)
(* keeps it.  PROVED here from the generated bodies:                       *)
(*   interact_coin        no Move (the value cells are untouched),         *)
(*   interact_pole        a grab is S_pend: ACT_GRAB_POLE_SLOW / _FAST,    *)
(*                        vel[1] = +0, pos[1] kept, usedObj a LOW pole,    *)
(*   interact_cannon_base S_pend: ACT_IN_CANNON, usedObj the cannon.       *)
(* Neither of the last two checks a distance; the credit after them is 0.  *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Reals Lra Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep.
From SM64.Generated Require mario level_update object_list_processor interaction.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame Taint.
From SM64.Proofs Require Import NoAImpliesNoFlyLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim.
From SM64.Proofs.WMotRRequiresA Require AnimWorld InteractFoot InteractPole MpiKeep CollWalk.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.
Local Open Scope Z_scope.

Module IF := InteractFoot.
Module IP := InteractPole.
Module MK := MpiKeep.
Module INT := interaction.

Notation MCh := (MoveChain wmotr_floor wmotr_pole wmotr_cannon).
Definition AUD : list ident := FfWorld.aud_ls_ids.

Section MR.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Variable MWF : mem -> Prop.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.

  Notation mem_ok := (mem_ok_lp bm MWF).
  Notation slotv k := (Vptr pb (Ptrofs.repr (k * 608))).

  (* the floor clause of post_of *)
  Definition FR (m : mem) : Prop := floor_null bm m \/ fresh bm m.

  (* what a call leaves, from the cells c before it *)
  (* tk: it may start a dialog (interact_text) *)
  Definition OUT (tk : Prop) (m m' : mem) (c : cells) : Prop :=
    @MarioFoot.MFtg tk True ge bm m m' /\
    fworld lp bm m' /\ mpi_in bm m' /\ FR m' /\ exists c', read_cells bm m' c' /\ MCh c c' /\ c_posy c' = c_posy c.

  (* Mario's object is slot km; his collided list holds NULL or other slots *)
  Definition AT (km : Z) (m : mem) : Prop :=
    0 <= km < 240 /\ Mem.load Mint32 m bm 136 = Some (slotv km)
    /\ forall i v, 0 <= i < 4 -> Mem.load Mint32 m pb (km * 608 + 120 + 4 * i) = Some v ->
         v = Vint Int.zero \/ exists k, 0 <= k < 240 /\ k <> km /\ v = slotv k.

  Lemma us : forall k, 0 <= k < 240 -> Ptrofs.unsigned (Ptrofs.repr (k * 608)) = k * 608.
  Proof. intros k Hk. apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu. lia. Qed.

  Lemma at_ : forall m, fworld lp bm m -> coll_slots bm m -> exists km, AT km m.
  Proof.
    intros m (_ & _ & _ & _ & (_ & (d & F) & _) & _) (Hs & _).
    pose proof (ff_Lo _ _ _ _ F) as Lo. pose proof (ff_Spool _ _ _ _ F) as Sp.
    pose proof (ff_Cd _ _ _ _ F) as Cd. rewrite Hpb in Sp. injection Sp as Ep. rewrite <- Ep in *.
    destruct (Hs _ _ Lo) as ((km & Hkm & Eo) & Hl). rewrite Eo in *. exists km.
    unfold SLOTS, OBJ_SPAN in *.
    split; [exact Hkm |]. split; [exact Lo |]. intros i v Hi Lv.
    rewrite <- (us km Hkm) in Lv. change 120 with COLL_OFF in Lv.
    destruct (Hl i v Hi Lv) as [E | (k & Hk & E)]; [left; exact E |]. right. exists k.
    split; [exact Hk |]. split; [| exact E]. intros ->. subst v.
    pose proof (Cd i _ _ Hi Lv) as X. unfold SZ_OBJECT, OBJ_SPAN in X. rewrite !(us km Hkm) in X. lia.
  Qed.

  Lemma w_gn : forall m, fworld lp bm m -> Ple (Genv.genv_next ge) (Mem.nextblock m).
  Proof. intros m (_ & _ & _ & _ & (H & _) & _). exact H. Qed.
  Lemma w_ww : forall m, fworld lp bm m -> wmotr_world bm m.
  Proof. intros m (_ & H & _). exact H. Qed.
  Lemma w_lvl : forall m, fworld lp bm m -> lvl_w ge m.
  Proof. intros m (_ & _ & _ & _ & _ & _ & _ & H). exact H. Qed.
  Lemma w_act : forall m, fworld lp bm m -> action_sat R_noA m bm.
  Proof. intros m (H & _). exact H. Qed.
  Lemma w_held : forall m, fworld lp bm m -> Mem.load Mint32 m bm 124 = Some Vnullptr.
  Proof. intros m (_ & (_ & _ & _ & H & _) & _). exact H. Qed.
  Lemma w_ridden : forall m, fworld lp bm m -> Mem.load Mint32 m bm 132 = Some Vnullptr.
  Proof. intros m (_ & (_ & _ & _ & _ & H & _) & _). exact H. Qed.

  (* closedness across a step, as MpiKeep asks it *)
  Definition CLK (m m' : mem) : Prop :=
    forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp'.

  Lemma clk_call : forall fd m t m' vr vargs, eval_funcall function_entry2 ge m fd vargs t m' vr ->
    (forall v, In v vargs -> match v with Vptr b _ => b = bm \/ b = pb | _ => True end) -> CLK m m'.
  Proof.
    intros fd m t m' vr vargs Hev Hv gp HC HS HM.
    assert (Hvok : Forall (vok gp) vargs).
    { apply Forall_forall. intros v Hin. pose proof (Hv v Hin) as X.
      destruct v; try constructor. apply vok_mk_ptr. apply (closed_mapped_flat _ _ _ HC).
      destruct X as [-> | ->]; [exact HM | exact (HS _ _ Hpb)]. }
    destruct (funcall_closed ge m _ _ t m' vr gp Hev HC HS Hvok) as (gp' & I & HC' & HS' & _).
    exists gp'. split; [| exact (conj HC' HS')].
    intros b Hb'. destruct (gp b) as [[b1 d]|] eqn:E0; [| congruence].
    rewrite (I _ _ _ E0). discriminate.
  Qed.

  Lemma h_args : forall (ty : int) k v, In v [Vptr bm Ptrofs.zero; Vint ty; slotv k] ->
    match v with Vptr b _ => b = bm \/ b = pb | _ => True end.
  Proof. intros ty k v [<- | [<- | [<- | []]]]; auto. Qed.

  (* his action is kept: no dialog starts (MarioFoot.mf_dlg) *)
  Lemma dlg_c {tk : Prop} : forall m m' c, read_cells bm m c -> read_cells bm m' c -> @MarioFoot.dlg_ok tk bm m m'.
  Proof.
    intros m m' c (L & _) (L' & _). change OFS_ACTION with 12 in L, L'.
    apply (MarioFoot.dlg_act bm m m' _ L'). intros _. left. exact L.
  Qed.

  (* a step that keeps the value cells *)
  Lemma same_out {tk : Prop} : forall km m m' c, AT km m -> fworld lp bm m -> mpi_in bm m -> FR m -> read_cells bm m c ->
    IF.Inv lp bm pb km m AUD 1 m' -> CLK m m' -> OUT tk m m' c.
  Proof.
    intros km m m' c (Hkm & Hmo & _) FW (CS & SK) HF Hc HI HK.
    destruct (MK.ms_all1 lp bm pb Hbm Hpb km 1 m m' Hkm Hmo CS FW HI HK eq_refl) as (A & B & C & D & E).
    split; [exact (MK.mk_MF lp bm pb Hbm Hpb km 1 m m' Hkm Hmo FW HI (proj2 B) (MK.ms_use1 lp bm pb Hbm Hpb km 1 m m' Hkm Hmo FW HI eq_refl True) _ (dlg_c m m' c Hc (C c Hc))) |].
    split; [exact A |]. split; [exact (conj B (D SK)) |]. split; [exact (E SK HF) |].
    exists c. split; [exact (C c Hc) | split; [apply rt_refl | reflexivity]].
  Qed.

  (* ONE HANDLER'S ROW: the real body, on Mario and a collided object of a
     type the table sends to it *)
  Definition hrow (tk : Prop) (hid : ident) (f : Clight.function) : Prop :=
    forall km k ty m t m' vr c,
      mem_ok m -> fworld lp bm m -> mpi_in bm m -> FR m -> AT km m ->
      IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
      In (Int.unsigned ty, hid) IF.live_h -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m (Internal f) [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr ->
      OUT tk m m' c.

  (* his object's x y z, his x and z, and the oInteractStatus of every slot but Mario's and the handler's own, are kept.  Said of the five handlers below, not of
     interact_text (nobody asks) *)
  Definition OTH (k : Z) (m m' : mem) : Prop := (forall km ch d, AT km m -> 160 <= d -> d + size_chunk ch <= 172 ->
      Mem.load ch m' pb (km * 608 + d) = Mem.load ch m pb (km * 608 + d))
    /\ (forall d, d = 60 \/ d = 68 -> Mem.load Mfloat32 m' bm d = Mem.load Mfloat32 m bm d)
    /\ forall km j, AT km m -> 0 <= j < 240 -> j <> km -> j <> k ->
    Mem.load Mint32 m' pb (j * 608 + 308) = Mem.load Mint32 m pb (j * 608 + 308).
  Definition hrowO (hid : ident) (f : Clight.function) : Prop :=
    forall km k ty m t m' vr c,
      mem_ok m -> fworld lp bm m -> mpi_in bm m -> FR m -> AT km m ->
      IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
      In (Int.unsigned ty, hid) IF.live_h -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m (Internal f) [Vptr bm Ptrofs.zero; Vint ty; slotv k] t m' vr ->
      OTH k m m'.

  Lemma out_y {tk : Prop} : forall m m' c, OUT tk m m' c -> read_cells bm m c -> Mem.load Mfloat32 m' bm 64 = Mem.load Mfloat32 m bm 64.
  Proof.
    intros m m' c (_ & _ & _ & _ & c' & (_ & _ & _ & Y' & _) & _ & E) (_ & _ & _ & Y & _). change OFS_POSY with 64 in Y, Y'.
    rewrite Y, Y', E. reflexivity.
  Qed.

  Lemma at_uniq : forall m a b, AT a m -> AT b m -> a = b.
  Proof.
    intros m a b (Ha & La & _) (Hb & Lb & _). assert (E : Ptrofs.repr (a * 608) = Ptrofs.repr (b * 608)) by congruence.
    pose proof (f_equal Ptrofs.unsigned E) as E1. rewrite !Ptrofs.unsigned_repr in E1 by (rewrite CollWalk.maxu; lia). lia.
  Qed.
  Lemma own1 : forall km m k, 0 <= k -> IF.coll_at pb km m k -> IF.own_at pb km m (- 1 - k) k.
  Proof. intros km m k R H. split; [exact H | intros _; lia]. Qed.
  Lemma bx1 : forall k, 0 <= k -> (- 1 - k <=? 0) = true.
  Proof. intros k R. apply Z.leb_le. lia. Qed.
  Lemma oth_inv : forall km k m m', 0 <= k -> fworld lp bm m -> AT km m -> IF.Inv lp bm pb km m AUD (- 1 - k) m' -> OTH k m m'.
  Proof.
    intros km k m m' Rk FW HA (U & _). split.
    { intros km' ch d HA' D1 D2. rewrite <- (at_uniq m km km' HA HA'). apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hpb) (w_gn m FW)).
      - intros i Hi. replace i with (km * 608 + (i - km * 608)) by lia. pose proof (size_chunk_pos ch).
        apply (IF.nfp_slot lp bm pb km m AUD (- 1 - k) Hbm Hpb (proj1 HA) (w_gn m FW)); [change IF.SLOT with 608; lia | unfold IF.slot_prot; lia]. }
    split.
    { intros d Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hbm) (w_gn m FW)).
      - intros i Hi. cbn [size_chunk] in Hi. apply (IF.nfp_bm lp bm pb km m AUD (- 1 - k) Hbm Hpb (proj1 HA) (w_gn m FW)). unfold IF.bm_prot. lia. }
    intros km' j HA' Rj N1 N2. rewrite <- (at_uniq m km km' HA HA') in N1. clear km' HA'.
    apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    { exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hpb) (w_gn m FW)). }
    intros i Hi. cbn [size_chunk] in Hi. replace i with (j * 608 + (i - j * 608)) by lia.
    apply (IF.nfp_own lp bm pb km m AUD (- 1 - k) Hbm Hpb (proj1 HA) (w_gn m FW)); [change IF.SLOT with 608; lia | exact N1 |].
    intros (_ & X). specialize (X ltac:(lia)). lia.
  Qed.

  (* check_kick_or_punch_wall's row (proved in MpiWall) *)
  Definition ckpw_row : Prop :=
    forall m t m' vr c, mem_ok m -> fworld lp bm m -> mpi_in bm m -> FR m -> mem_ok m' ->
      read_cells bm m c -> budget_ok c ->
      eval_funcall function_entry2 ge m (Internal INT.f_check_kick_or_punch_wall) [Vptr bm Ptrofs.zero] t m' vr ->
      OUT False m m' c.

  (* ==================================================================== *)
  Lemma coin_row : hrow False INT._interact_coin INT.f_interact_coin.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt _ _ Hc _ Hev.
    pose proof HA as (Hkm & Hmo & Hcl).
    apply (same_out km m m' c HA FW HIn HF Hc); [| exact (clk_call _ _ _ _ _ _ Hev (h_args ty k))].
    exact (proj1 (IF.coin_hcon lp H12 bm pb km m AUD 1 Hbm Hpb Hkm (w_gn m FW) Hcl (w_lvl m FW)
                    m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (IF.own0 _ _ _ 1 k eq_refl Hk) Lt Hev)).
  Qed.

  (* ==================================================================== *)
  (* the pole / cannon the call stores in usedObj, for MarioFoot.mf_use *)
  Lemma use_coll : forall km k m m' ty, AT km m -> IF.coll_at pb km m k -> Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
    Int.unsigned ty = INTERACT_POLE \/ Int.unsigned ty = INTERACT_CANNON_BASE ->
    Mem.load Mint32 m' bm USED_OFF = Some (Vptr pb (Ptrofs.repr (k * 608))) -> @MarioFoot.use_ok True bm m m'.
  Proof.
    intros km k m m' ty (Hkm & Hmo & Hcl) Hk Lt Ty LU a _ _. right. split; [exact Logic.I |].
    pose proof (IF.coll_ne pb km m Hcl k Hk) as Nk. destruct Hk as (Rk & n & i & Ln & Hi & Hi4 & Li). change IF.NSL with 240 in *. change IF.SLOT with 608 in *.
    exists pb, (Ptrofs.repr (km * 608)), k, ty. split; [exact Hmo | split; [exact Rk | split; [unfold MarioFoot.apart_mo; rewrite (us km Hkm); lia |]]].
    split; [| exact (conj Lt (conj Ty LU))]. exists n, i. rewrite (us km Hkm). unfold NUMCOLL_OFF, COLL_OFF. auto.
  Qed.

  (* a collided object's own data *)
  Lemma coll_ok : forall km k m ty, fworld lp bm m -> AT km m -> IF.coll_at pb km m k ->
    Mem.load Mint32 m pb (k * 608 + 304) = Some (Vint ty) ->
    (Int.unsigned ty = INTERACT_POLE -> coll_pole_ok m pb (k * 608))
    /\ (Int.unsigned ty = INTERACT_CANNON_BASE -> cannon_obj_ok m pb (k * 608)).
  Proof.
    intros km k m ty FW (Hkm & Hmo & _) (Hk & n & i & Ln & Hi & Hi4 & Li) Lt.
    destruct (IF.w_objs bm pb km m Hkm Hmo (w_ww m FW)) as (n' & Ln' & _ & Hall).
    rewrite Ln in Ln'. injection Ln' as <-.
    destruct (Hall i _ Hi Li) as (b & o & t & E & Lt' & _ & Hp & Hc). injection E as <- <-.
    change IF.SLOT with 608 in *. rewrite (us k Hk) in *.
    change O_INTERACT_TYPE with 304 in Lt'. rewrite Lt in Lt'. injection Lt' as <-. exact (conj Hp Hc).
  Qed.

  Lemma cells_range : forall c, budget_ok c -> (-11000 <= R2 (c_posy c) <= 1000000)%R.
  Proof.
    intros c ((_ & _ & _ & A & _) & B & _).
    pose proof (credit_nonneg (c_action c) (state_of c) (timer_of c) (R2 (c_vely c))) as Hcn.
    fold (credit_of c) in Hcn. unfold PHI_K, PHI_A in B. lra.
  Qed.

  Lemma f32_zero : F32 Float32.zero = true /\ R2 Float32.zero = 0%R.
  Proof. split; reflexivity. Qed.

  Lemma pole_row : hrow False INT._interact_pole INT.f_interact_pole.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev.
    pose proof HA as (Hkm & Hmo & Hcl). pose proof HIn as (CS & SK).
    pose proof (w_gn m FW) as Hgn. pose proof (w_held m FW) as Hhe. pose proof (w_ridden m FW) as Hri.
    pose proof (w_act m FW) as Hac.
    pose proof (IF.Inv_refl lp bm pb km m AUD 0) as I0.
    pose proof (clk_call _ _ _ _ _ _ Hev (h_args ty k)) as HK.
    assert (HI : IF.Inv lp bm pb km m AUD 0 m').
    { exact (proj1 (IF.pole_hcon lp H12 bm pb km m AUD 0 Hbm Hpb Hkm Hgn Hmo Hcl (incl_refl _) eq_refl Hhe Hri Hac
                      m k ty t m' vr I0 (IF.own0 _ _ _ 0 k eq_refl Hk) Lt Hev)). }
    destruct (IP.pole_val lp H12 bm pb km m AUD Hbm Hpb Hkm Hgn Hmo Hhe Hri Hac Hcl m k ty t m' vr I0 Hk Hev)
      as [(-> & _) | (_ & G)].
    { split; [apply MarioFoot.MFt_refl | split; [exact FW | split; [exact HIn | split; [exact HF |]]]]. exists c. split; [exact Hc | split; [apply rt_refl | reflexivity]]. }
    assert (Ety : Int.unsigned ty = INTERACT_POLE).
    { unfold IF.live_h in Hh. cbn [In] in Hh.
      destruct Hh as [E | [E | [E | [E | [E | [E | []]]]]]]; pose proof (f_equal snd E) as E1;
        pose proof (f_equal fst E) as E2; cbn [fst snd] in E1, E2; try discriminate E1. exact (eq_sym E2). }
    pose proof (proj1 (coll_ok km k m ty FW HA Hk Lt) Ety) as Hcp.
    pose proof (IF.coll_ne pb km m Hcl k Hk) as Nk. pose proof (proj1 Hk) as Hkr.
    pose proof (MK.mk_mo lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI) as Lmo.
    change MARIOOBJ_OFF with 136 in Lmo.
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & C6 & bo & oo & C7 & C8).
    destruct (IP.grab_used bm pb km m m' k (not_eq_sym (IF.bm_pb lp bm pb Hbm Hpb)) Hkm Hkr Nk G Hcp)
      as ((w & Hw & LA) & LU & Hlow & Hap & Hpp & Hv); [| exact Lmo |].
    { intros p1 Lp. change 64 with OFS_POSY in Lp. rewrite C4 in Lp. injection Lp as <-.
      split; [exact (proj1 (proj1 Hb)) | exact (cells_range c Hb)]. }
    destruct G as (w' & _ & (LA' & S0a & S0b) & _ & LV & _ & U).
    assert (KY : Mem.load Mfloat32 m' bm OFS_POSY = Mem.load Mfloat32 m bm OFS_POSY).
    { rewrite C4. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ C4). unfold OFS_POSY. cbn [size_chunk].
      intros i Hi. split; [right; lia |]. intros (E & _). exact (IF.bm_pb lp bm pb Hbm Hpb E). }
    assert (Wp : In w pole_acts /\ Int.unsigned (Int.repr w) = w /\ is_pend (Int.repr w) = true
                 /\ ~ In w AnimWorld.anim_acts /\ w <> ACT_IN_CANNON_Z).
    { destruct Hw as [-> | ->]; (split; [cbn; tauto |]); (split; [reflexivity |]); (split; [reflexivity |]);
        (split; [cbn; lia | discriminate]). }
    destruct Wp as (Wp & Uw & Pw & Aw & Cw).
    split.
    { apply (MK.mk_MF lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI).
      { intros a La _. exists pb, (Ptrofs.repr (km * 608)), k. split; [exact Hkr | split; [exact Lmo | exact LU]]. }
      { exact (use_coll km k m m' ty HA Hk Lt (or_introl Ety) LU). }
      apply (MarioFoot.dlg_none bm m m' _ LA). destruct Hw as [-> | ->]; vm_compute; reflexivity. }
    split.
    { apply (MK.mk_fworld lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI HK).
      - intros a La. rewrite LA in La. injection La as <-. rewrite Uw. split; [| intros E; contradiction].
        intros _. exists pb, (Ptrofs.repr (k * 608)).
        split; [exact LU | split; [exact Hlow | split; [exact Hap | split; [exact Hpp | exact Hv]]]].
      - intros a La Ia. rewrite LA in La. injection La as <-. rewrite Uw in Ia. contradiction. }
    split.
    { split; [split |].
      - exact (MK.mk_mlist lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI).
      - intros a La _. exists pb, (Ptrofs.repr (km * 608)), k. split; [exact Hkr | split; [exact Lmo | exact LU]].
      - exact (MK.mk_slack lp bm pb Hbm Hpb km 0 m m' Hkm FW HI SK KY). }
    split; [exact (MK.mk_fresh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI HF KY SK) |].
    exists (mkCells (Int.repr w) Int.zero Int.zero (c_posy c) Float32.zero (c_floorh c) (c_gfxy c)).
    change OFS_MARIOOBJ with 136 in C7. change Mptr with Mint32 in C7. rewrite Hmo in C7. injection C7 as <- <-.
    split.
    { split; [exact LA |]. split; [exact S0a |]. split; [exact S0b |].
      split; [cbn [c_posy]; rewrite KY; exact C4 |]. split; [exact LV |].
      split; [cbn [c_floorh]; rewrite (MK.mk_floorh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI); exact C6 |].
      exists pb, (Ptrofs.repr (km * 608)). split; [exact Lmo |]. cbn [c_gfxy].
      rewrite (MK.mk_gfxy lp bm pb Hbm Hpb km 0 m m' Hkm FW HI). exact C8. }
    split; [| reflexivity]. apply rt_step. split.
    - destruct Hb as ((R1 & _ & R3 & R4 & R5 & R6 & _) & _). destruct f32_zero as (Z1 & Z2).
      unfold InRange. cbn [c_posy c_vely c_gfxy c_floorh].
      split; [exact R1 | split; [exact Z1 | split; [exact R3 | split; [exact R4 | split; [exact R5 |
        split; [exact R6 | rewrite Z2; lra]]]]]].
    - apply S_pend; cbn; first [exact Pw | reflexivity | left; reflexivity].
  Qed.

  (* ==================================================================== *)
  Lemma cannon_row : hrow False INT._interact_cannon_base INT.f_interact_cannon_base.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev.
    pose proof HA as (Hkm & Hmo & Hcl). pose proof HIn as (CS & SK).
    pose proof (w_gn m FW) as Hgn. pose proof (w_held m FW) as Hhe. pose proof (w_ridden m FW) as Hri.
    pose proof (w_act m FW) as Hac.
    pose proof (IF.Inv_refl lp bm pb km m AUD 0) as I0.
    pose proof (clk_call _ _ _ _ _ _ Hev (h_args ty k)) as HK.
    assert (HI : IF.Inv lp bm pb km m AUD 0 m').
    { exact (proj1 (IF.cannon_hcon lp H12 bm pb km m AUD 0 Hbm Hpb Hkm Hgn Hmo Hcl (incl_refl _) eq_refl Hhe Hri Hac
                      m k ty t m' vr I0 (IF.own0 _ _ _ 0 k eq_refl Hk) Lt Hev)). }
    destruct (IP.cannon_val lp H12 bm pb km m AUD Hbm Hpb Hkm Hgn Hmo Hhe Hri Hac m k ty t m' vr I0 Hk Hev)
      as [-> | ((LA & S0a & S0b) & LU & U)].
    { split; [apply MarioFoot.MFt_refl | split; [exact FW | split; [exact HIn | split; [exact HF |]]]]. exists c. split; [exact Hc | split; [apply rt_refl | reflexivity]]. }
    assert (Ety : Int.unsigned ty = INTERACT_CANNON_BASE).
    { unfold IF.live_h in Hh. cbn [In] in Hh.
      destruct Hh as [E | [E | [E | [E | [E | [E | []]]]]]]; pose proof (f_equal snd E) as E1;
        pose proof (f_equal fst E) as E2; cbn [fst snd] in E1, E2; try discriminate E1. exact (eq_sym E2). }
    destruct (proj2 (coll_ok km k m ty FW HA Hk Lt) Ety) as (yy & Iy & Ly).
    pose proof (IF.coll_ne pb km m Hcl k Hk) as Nk. pose proof (proj1 Hk) as Hkr.
    change IF.NSL with 240 in *. change IF.SLOT with 608 in *.
    pose proof (MK.mk_mo lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI) as Lmo.
    change MARIOOBJ_OFF with 136 in Lmo.
    pose proof (MK.mk_mlist lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI) as ML.
    pose proof (IF.bm_pb lp bm pb Hbm Hpb) as Nbp.
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & C6 & bo & oo & C7 & C8).
    assert (KB : forall ch d v, 32 <= d -> d + size_chunk ch <= 120 ->
               Mem.load ch m bm d = Some v -> Mem.load ch m' bm d = Some v).
    { intros ch d v H1 H2 L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ L).
      intros i Hi. split; [right; lia |]. intros (E & _). exact (Nbp E). }
    assert (LY : Mem.load Mfloat32 m' bm OFS_POSY = Some (Vsingle (c_posy c)))
      by (apply KB; [unfold OFS_POSY; lia | unfold OFS_POSY; cbn [size_chunk]; lia | exact C4]).
    assert (LV : Mem.load Mfloat32 m' bm OFS_VELY = Some (Vsingle (c_vely c)))
      by (apply KB; [unfold OFS_VELY; lia | unfold OFS_VELY; cbn [size_chunk]; lia | exact C5]).
    assert (KY : Mem.load Mfloat32 m' bm OFS_POSY = Mem.load Mfloat32 m bm OFS_POSY) by congruence.
    assert (UW : Int.unsigned (Int.repr 4977) = 4977) by reflexivity.
    split.
    { apply (MK.mk_MF lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI).
      { intros a La _. exists pb, (Ptrofs.repr (km * 608)), k. split; [exact Hkr | split; [exact Lmo | exact LU]]. }
      { exact (use_coll km k m m' ty HA Hk Lt (or_intror Ety) LU). }
      apply (MarioFoot.dlg_none bm m m' _ LA). vm_compute. reflexivity. }
    split.
    { apply (MK.mk_fworld lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI HK).
      - intros a La. rewrite LA in La. injection La as <-. rewrite UW. split.
        { intros X. exfalso. cbn in X. lia. }
        intros _. exists pb, (Ptrofs.repr (k * 608)). split; [exact LU |].
        rewrite (us k Hkr). split; [| split; [split |]].
        + exists yy. split; [exact Iy |]. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ Ly).
          unfold O_POSY, RAW_OFF. cbn [size_chunk]. intros i Hi. split; [left; exact (not_eq_sym Nbp) |].
          intros (_ & X). change IF.SLOT with 608 in X. lia.
        + exact (not_eq_sym Nbp).
        + intros mb mo L. change MARIOOBJ_OFF with 136 in L. rewrite Lmo in L. injection L as <- <-. right.
          rewrite (us k Hkr), (us km Hkm). unfold OBJ_SPAN. lia.
        + split; [rewrite (us k Hkr); unfold OBJ_SPAN; change Ptrofs.modulus with 4294967296; lia |].
          intros mb mo L. pose proof L as L0. change MARIOOBJ_OFF with 136 in L. rewrite Lmo in L. injection L as <- <-.
          split; [reflexivity |]. intros i cb co Hi Li.
          destruct (proj2 (ML _ _ L0) i _ Hi Li) as [E | (k2 & Hk2 & E)]; [discriminate E |].
          injection E as -> ->. unfold SLOTS in Hk2. unfold OBJ_SPAN.
          rewrite (us k Hkr), (us k2 Hk2). destruct (Z.eq_dec k2 k) as [-> | N]; [left; reflexivity | right; lia].
      - intros a La Ia. rewrite LA in La. injection La as <-. rewrite UW in Ia. exfalso. cbn in Ia. lia. }
    split.
    { split; [split; [exact ML |] |].
      - intros a La _. exists pb, (Ptrofs.repr (km * 608)), k. split; [exact Hkr | split; [exact Lmo | exact LU]].
      - exact (MK.mk_slack lp bm pb Hbm Hpb km 0 m m' Hkm FW HI SK KY). }
    split; [exact (MK.mk_fresh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI HF KY SK) |].
    exists (mkCells (Int.repr 4977) Int.zero Int.zero (c_posy c) (c_vely c) (c_floorh c) (c_gfxy c)).
    change OFS_MARIOOBJ with 136 in C7. change Mptr with Mint32 in C7. rewrite Hmo in C7. injection C7 as <- <-.
    split.
    { split; [exact LA |]. split; [exact S0a |]. split; [exact S0b |].
      split; [exact LY |]. split; [exact LV |].
      split; [cbn [c_floorh]; rewrite (MK.mk_floorh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI); exact C6 |].
      exists pb, (Ptrofs.repr (km * 608)). split; [exact Lmo |]. cbn [c_gfxy].
      rewrite (MK.mk_gfxy lp bm pb Hbm Hpb km 0 m m' Hkm FW HI). exact C8. }
    split; [| reflexivity]. apply rt_step. split; [exact (proj1 Hb) |].
    apply S_pend; cbn; first [reflexivity | left; reflexivity].
  Qed.
  Lemma coin_oth : hrowO INT._interact_coin INT.f_interact_coin.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev. pose proof HA as (Hkm & Hmo & Hcl).
    apply (oth_inv km k m m' (proj1 (proj1 Hk)) FW HA).
    exact (proj1 (IF.coin_hcon lp H12 bm pb km m AUD (- 1 - k) Hbm Hpb Hkm (w_gn m FW) Hcl (w_lvl m FW)
                    m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (own1 km m k (proj1 (proj1 Hk)) Hk) Lt Hev)).
  Qed.
  Lemma pole_oth : hrowO INT._interact_pole INT.f_interact_pole.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev. pose proof HA as (Hkm & Hmo & Hcl).
    apply (oth_inv km k m m' (proj1 (proj1 Hk)) FW HA).
    exact (proj1 (IF.pole_hcon lp H12 bm pb km m AUD (- 1 - k) Hbm Hpb Hkm (w_gn m FW) Hmo Hcl (incl_refl _) (bx1 k (proj1 (proj1 Hk))) (w_held m FW) (w_ridden m FW) (w_act m FW)
                    m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (own1 km m k (proj1 (proj1 Hk)) Hk) Lt Hev)).
  Qed.
  Lemma cannon_oth : hrowO INT._interact_cannon_base INT.f_interact_cannon_base.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev. pose proof HA as (Hkm & Hmo & Hcl).
    apply (oth_inv km k m m' (proj1 (proj1 Hk)) FW HA).
    exact (proj1 (IF.cannon_hcon lp H12 bm pb km m AUD (- 1 - k) Hbm Hpb Hkm (w_gn m FW) Hmo Hcl (incl_refl _) (bx1 k (proj1 (proj1 Hk))) (w_held m FW) (w_ridden m FW) (w_act m FW)
                    m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (own1 km m k (proj1 (proj1 Hk)) Hk) Lt Hev)).
  Qed.
  Lemma breakable_oth : hrowO INT._interact_breakable INT.f_interact_breakable.
  Proof.
    intros km k ty m t m' vr c Hok FW HIn HF HA Hk Lt Hh _ Hc Hb Hev. pose proof HA as (Hkm & Hmo & Hcl).
    apply (oth_inv km k m m' (proj1 (proj1 Hk)) FW HA).
    exact (proj1 (IF.breakable_hcon lp H12 bm pb km m AUD (- 1 - k) Hbm Hpb Hkm (w_gn m FW) Hmo Hcl (incl_refl _) (bx1 k (proj1 (proj1 Hk))) (w_held m FW) (w_ridden m FW) (w_act m FW)
                    m k ty t m' vr (IF.Inv_refl _ _ _ _ _ _ _) (own1 km m k (proj1 (proj1 Hk)) Hk) Lt Hev)).
  Qed.
End MR.
