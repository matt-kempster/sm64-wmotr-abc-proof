(* CoinKeep.v -- bhvRedCoin@10, bhv_red_coin_loop (GOAL 2 objects): the coin adds one to its parent's word 27 before it marks itself
   done, so obj_w's count holds, from that store to the last one, of the memory with that word set back (CoinDelay.Dl); there the
   ghost takes the coin's two stores and then the parent's (CoinMid, OW.rc_loop_step). *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script level_update mario obj_behaviors object_helpers audio_external.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFrame PollKeep ClearKeep BhvStep ObjFamily ObjInv ObjRows ObjCensus SpawnRow SpawnOw StepFree PostKeep NativeSpawn NativeSweep NativeBulk
  NativeRun CtrCall SndXc LidReal NvTab.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require StarKeep CoinDelay CoinOwn CoinMid CoinRun CoinStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OB := SM64.Generated.obj_behaviors.
Module OH := SM64.Generated.object_helpers.
Module AX := SM64.Generated.audio_external.
Module SK := StarKeep.
Module NS := NativeSpawn.
Module SR := SpawnRow.
Module CD := CoinDelay.
Module CS := CoinStep.
Module CM' := CoinMid.

Definition coin_sites : list NativeSweep.site := [(OW.REDS, 10%nat, OB._bhv_red_coin_loop)].
Lemma dm_loop : (prog_defmap OB.prog) ! OB._bhv_red_coin_loop = Some (Gfun (Internal OB.f_bhv_red_coin_loop)). Proof. vm_compute. reflexivity. Qed.
Lemma rd_plain : SK.plain OW.REDS = true. Proof. vm_compute. reflexivity. Qed.
Lemma rd_nsp : existsb (Pos.eqb OW.REDS) SK.mpc = false. Proof. vm_compute. reflexivity. Qed.
Lemma rd_n12 : existsb (Pos.eqb OW.REDS) ObjCensus.live12 = false. Proof. vm_compute. reflexivity. Qed.
Lemma rd_nt : existsb (Pos.eqb OW.REDS) [OW.BOXS; OW.LIDS; OW.COINF] = false. Proof. vm_compute. reflexivity. Qed.
Lemma nin : forall x l, existsb (Pos.eqb x) l = false -> ~ In x l.
Proof. intros x l E I. assert (existsb (Pos.eqb x) l = true) by (apply existsb_exists; exists x; exact (conj I (Pos.eqb_refl x))). congruence. Qed.
Lemma sg_ne : forallb (fun id => negb (Pos.eqb id OLP._gObjectPool) && negb (Pos.eqb id BS._gCurrentObject) && negb (Pos.eqb id BS._gCurBhvCommand))
  (AX._sSoundRequests :: SndXc.ps_globals) = true. Proof. vm_compute. reflexivity. Qed.
Lemma rq_in : In AX._sSoundRequests SndXc.ps_globals. Proof. vm_compute. tauto. Qed.

(* HSafeB_snd below does not clash with the hypotheses that put blocks in SafeB *)
Lemma rq_out : CensusV2.mem_id AX._sSoundRequests NvTab.gsv = false /\ CensusV2.mem_id AX._sSoundRequests SpawnBodies.sb_gs = false
  /\ existsb (Pos.eqb AX._sSoundRequests) (map v_s vm_tab) = false.
Proof. vm_compute. repeat split. Qed.

Section COIN.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, CensusV2.mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Hypothesis HSafeB_snd : forall b, Genv.find_symbol G AX._sSoundRequests = Some b -> ~ SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In k (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In k (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool k X.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  (* P20: a listed red coin's parent slot is not Mario's, and is listed if it runs bhvHiddenRedCoinStar *)
  Hypothesis HP20 : forall m, Pobjc m -> forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs ->
    forall i j, In i (concat rs) -> OW.runs G pool m i OW.REDS = true -> 0 <= j < OW.NSLOT ->
    Mem.load Mint32 m pool (i * OW.OSZ + OW.O_PARENT) = Some (OW.slot_v pool j) ->
    OW.runs G pool m j OW.MARIOS = false /\ (OW.runs G pool m j OW.HSTARS = true -> In j (concat rs)).
  Notation oc := (k * OW.OSZ).
  Notation INV := (ObjInv.INVk lp bm bc0 oc0 SafeB go pool oc bcc st0 nb0 X).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation mid_ok := (SK.mid_ok lp bm bc0 oc0 SafeB pool).

  Lemma Npg : pool <> go. Proof using Hgo Hp. exact (ClearKeep.symne_b _ _ _ _ _ Hgo Hp ltac:(vm_compute; reflexivity)). Qed.

  Section CORE.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis E0 : v_s st0 = OW.REDS.
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation CH := (NS.CH lp pool k).
  Variables (dl : bool) (j0 : Z) (c0 c1 : int) (mR : mem) (pv : val) (i0 : int).
  Hypothesis Hj0 : 0 <= j0 < OW.NSLOT.
  Hypothesis Njk : dl = true -> j0 <> k.
  Notation L := (j0 * OW.OSZ + OW.O_HSCOUNT).
  Notation Dl := (CD.Dl pool L c0 c1).
  Notation Kf := (CD.Kf lp pool j0).
  Definition BY (m : mem) : Prop := forall o, L <= o < L + 4 -> ZMap.get o ((Mem.mem_contents m) !! pool) = ZMap.get o ((Mem.mem_contents mR) !! pool).
  Definition DD (m mh : mem) : Prop := if dl then Dl m mh /\ BY m else mh = m.
  Definition Cells (m : mem) : Prop := Mem.load Mint32 m pool (oc + 104) = Some pv /\ Mem.load Mint32 m pool (oc + 308) = Some (Vint i0).
  Definition JJ (m : mem) : Prop := exists mh g, DD m mh /\ JSg g mh /\ (dl = true -> Kf mh) /\ Cells mh.
  Definition KK (i : Z) (m : mem) : Prop := (dl = true -> i <> j0) /\ forall mh, DD m mh -> CH i mh.
  Definition away (ch : memory_chunk) (b : block) (z : Z) : Prop := dl = true -> b <> pool \/ z + size_chunk ch <= L \/ L + 4 <= z.

  Lemma dd_fun : forall m a b, DD m a -> DD m b -> a = b.
  Proof using All. intros m a b. unfold DD. destruct dl; [ intros ((S1 & _) & _) ((S2 & _) & _); congruence | congruence ]. Qed.
  Lemma dd_ld : forall m mh ch b z, DD m mh -> away ch b z -> Mem.load ch mh b z = Mem.load ch m b z.
  Proof using All. intros m mh ch b z D A. unfold DD in D. unfold away in A. destruct dl; [ exact (CD.d_ld _ _ _ _ _ _ (proj1 D) ch b z (A eq_refl)) | rewrite D; reflexivity ]. Qed.
  Lemma aw_k : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> away ch pool (oc + d).
  Proof using All. intros ch d A B E. specialize (Njk E). right. unfold OW.O_HSCOUNT, RAW_OFF, OW.OSZ in *. lia. Qed.

  Lemma kf_g : forall g mh, JSg g mh -> dl = true -> (Kf g <-> Kf mh).
  Proof using All.
    intros g mh HJ Ed. unfold CD.Kf.
    assert (E1 : OW.runs G pool mh j0 OW.HSTARS = OW.runs G pool g j0 OW.HSTARS).
    { unfold OW.runs, OW.ld32. rewrite !OW.CM.load_eq.
      rewrite (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 j0 OW.O_CMD HJ); [ reflexivity | .. ];
        [ unfold OW.O_CMD; cbn [size_chunk]; lia .. | left; exact (Njk Ed) ]. }
    rewrite E1. split; intros (A & B); (split; [ exact A | ]); intros la rs Sl R; apply (B la rs Sl); rewrite <- R;
      [ symmetry | ]; exact (CS.gl_rings lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh la HJ Sl).
  Qed.

  (* one store, on the memory and on the ghost *)
  Lemma step : forall m m1 mh g ch b z v, DD m mh -> JSg g mh -> CS.place lp go pool bcc ch b z -> away ch b z ->
    (forall g1, Mem.store ch g b z v = Some g1 -> mid_ok g g1) -> Mem.store ch m b z v = Some m1 ->
    exists mh1 g1, DD m1 mh1 /\ Mem.store ch g b z v = Some g1 /\ JSg g1 mh1 /\ (forall j, CH j mh -> CH j mh1)
      /\ (dl = true -> Kf mh -> Kf mh1) /\ (forall ch' b' z', b' <> b \/ z' + size_chunk ch' <= z \/ z + size_chunk ch <= z' ->
          forall w, Mem.load ch' mh b' z' = Some w -> Mem.load ch' mh1 b' z' = Some w).
  Proof using All.
    intros m m1 mh g ch b z v D HJ Pl Aw Mid S.
    assert (A : exists mh1 mh2, DD m1 mh1 /\ Mem.store ch mh b z v = Some mh2 /\ CS.eqm mh2 mh1).
    { unfold DD in *. unfold away in Aw. destruct dl.
      - destruct D as (D & B). destruct (CS.d_put pool L c0 c1 m mh ch b z v m1 D (Aw eq_refl) S) as (mh1 & mh2 & D1 & S2 & Q).
        exists mh1, mh2. split; [ split; [ exact D1 | ] | exact (conj S2 Q) ]. intros o Ho. rewrite <- (B o Ho).
        apply (CS.st_get _ _ _ _ _ _ pool o S). intros (E & H). subst b. destruct (Aw eq_refl) as [N | N]; [ exact (N eq_refl) | lia ].
      - subst mh. exists m1, m1. split; [ reflexivity | split; [ exact S | ] ]. split; [ reflexivity | split; [ intros; apply iff_refl | reflexivity ] ]. }
    destruct A as (mh1 & mh2 & D1 & S2 & Q).
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g mh ch b z v mh2 HJ Pl Mid S2) as (g1 & Sg & J2 & C2).
    destruct (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g1 mh2 mh1 J2 (CS.eqm_un _ _ _ Q)) as (J3 & C3).
    exists mh1, g1. split; [ exact D1 | split; [ exact Sg | split; [ exact J3 | split; [ intros j H; exact (C3 j (C2 j H)) | split ] ] ] ].
    - intros Ed K. apply (proj1 (kf_g g1 mh1 J3 Ed)). apply (proj2 (kf_g g mh HJ Ed)) in K. destruct K as (K1 & K2). destruct (Mid g1 Sg) as (_ & Rng & Cmd & _).
      split; [ unfold OW.runs in *; rewrite Cmd; exact K1 | ]. intros la rs Sl R. rewrite (Rng la Sl) in R. exact (K2 la rs Sl R).
    - intros ch' b' z' N w Lw. apply (Mem.load_unchanged_on (fun _ _ => True) mh2 mh1 ch' b' z' w (CS.eqm_un _ _ _ Q)); [ intros; exact I | ].
      rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by exact N. exact Lw.
  Qed.
  Lemma jj_step : forall m m1 ch b z v, JJ m -> CS.place lp go pool bcc ch b z -> away ch b z ->
    (b <> pool \/ exists i d, 0 <= i < OW.NSLOT /\ i <> k /\ z = i * OW.OSZ + d /\ 0 <= d /\ d + size_chunk ch <= 608) ->
    (forall mh g g1, DD m mh -> JSg g mh -> Mem.store ch g b z v = Some g1 -> mid_ok g g1) -> Mem.store ch m b z v = Some m1 ->
    JJ m1 /\ forall i, KK i m -> KK i m1.
  Proof using All.
    intros m m1 ch b z v (mh & g & D & HJ & K & (C1 & C2)) Pl Aw Nk Mid S.
    destruct (step m m1 mh g ch b z v D HJ Pl Aw (fun g1 => Mid mh g g1 D HJ) S) as (mh1 & g1 & D1 & _ & J1 & M & K1 & LD).
    assert (Dj : forall d, 0 <= d -> d + 4 <= 608 -> pool <> b \/ oc + d + size_chunk Mint32 <= z \/ z + size_chunk ch <= oc + d).
    { intros d A B. destruct Nk as [N | (i & e & Ri & Ni & -> & E1 & E2)]; [ left; exact (not_eq_sym N) | right ]. cbn [size_chunk]. unfold OW.OSZ in *. lia. }
    split.
    - exists mh1, g1. split; [ exact D1 | split; [ exact J1 | split; [ intros E; exact (K1 E (K E)) | split ] ] ];
        (apply LD; [ apply Dj; lia | assumption ]).
    - intros i (N & Ci). split; [ exact N | ]. intros mhx Dx. rewrite (dd_fun _ _ _ Dx D1). exact (M i (Ci mh D)).
  Qed.

  Lemma jj_low : forall m m1, JJ m -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1 -> JJ m1 /\ forall i, KK i m -> KK i m1.
  Proof using All.
    intros m m1 (mh & g & D & HJ & K & (C1 & C2)) U.
    assert (Vp : Plt pool nb0).
    { pose proof HJ as (_ & _ & _ & _ & Hgn & _). exact (Plt_Ple_trans _ _ _ (CS.vsg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st g mh _ _ HJ Hp) Hgn). }
    assert (A : exists mh1, DD m1 mh1 /\ Mem.unchanged_on (fun b _ => Plt b nb0) mh mh1).
    { unfold DD in *. destruct dl; [ | subst mh; exists m1; exact (conj eq_refl U) ]. destruct D as (D & B).
      assert (Vm : Mem.valid_block m pool).
      { unfold Mem.valid_block. rewrite <- (CD.d_nb _ _ _ _ _ _ D). exact (Plt_Ple_trans _ _ _ Vp (proj1 HJ)). }
      destruct (CD.d_ex pool L c0 c1 m mh m1 D) as (mh1 & D1).
      { intros o _. exact (proj1 (Mem.unchanged_on_perm _ _ _ U pool o Cur Writable Vp Vm)). }
      { apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros; exact Vp | exact (proj2 D) ]. }
      exists mh1. split; [ split; [ exact D1 | ] | exact (CD.d_un _ _ _ _ _ _ _ _ _ D D1 U) ].
      intros o Ho. rewrite <- (B o Ho). apply (Mem.unchanged_on_contents _ _ _ U pool o Vp).
      exact (proj1 (Mem.load_valid_access _ _ _ _ _ (proj2 D)) o Ho). }
    destruct A as (mh1 & D1 & U1).
    destruct (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g mh mh1 HJ U1) as (J1 & M).
    split.
    - exists mh1, g. split; [ exact D1 | split; [ exact J1 | split ] ].
      + intros E. apply (proj1 (kf_g g mh1 J1 E)), (proj2 (kf_g g mh HJ E)), (K E).
      + split; (apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros; exact Vp | assumption ]).
    - intros i (N & Ci). split; [ exact N | ]. intros mhx Dx. rewrite (dd_fun _ _ _ Dx D1). exact (M i (Ci mh D)).
  Qed.

  Lemma jj_go : forall m, JJ m -> Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc)).
  Proof using All.
    intros m (mh & g & D & HJ & _). pose proof HJ as (_ & Hc & _). rewrite <- (dd_ld m mh Mint32 go 0 D); [ exact Hc | ]. intros _. left. exact (not_eq_sym Npg).
  Qed.
  Lemma jj_pv : forall m, JJ m -> Mem.load Mint32 m pool (oc + 104) = Some pv.
  Proof using All.
    intros m (mh & g & D & _ & _ & (C1 & _)). rewrite <- (dd_ld m mh Mint32 pool (oc + 104) D); [ exact C1 | ]. apply aw_k; cbn [size_chunk]; lia.
  Qed.

  Lemma jj_spawn : forall m mdl c b t m' vr, JJ m -> NS.kidc c = true -> Genv.find_symbol G c = Some b ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pool (Ptrofs.repr oc); Vint mdl; Vptr b Ptrofs.zero] t m' vr ->
    JJ m' /\ exists i, vr = OW.slot_v pool i /\ 0 <= i < OW.NSLOT /\ KK i m'.
  Proof using All.
    intros m mdl c b t m' vr (mh & g & D & HJ & K & (C1 & C2)) Kid Hb Ev.
    assert (N12 : ~ In (v_s st0) ObjCensus.live12) by (rewrite E0; exact (nin _ _ rd_n12)).
    assert (HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 -> Vo g st0 -> Vo g1 st0).
    { intros g' g1' U' V'. refine (PostKeep.vo_un lp pool oc g' g1' st0 _ U' V'). destruct Hst0 as (s & <- & I). exact (PollKeep.vm_depth s I). }
    pose proof (fun g' la' rs' HX' Sl' R' => proj1 (HXr g' la' rs' HX' Sl' R')) as HXr'.
    assert (Js : JS mh) by exact (proj2 (CS.js_g lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st mh) (ex_intro _ g HJ)).
    unfold JJ, KK, DD in *. destruct dl.
    - destruct D as (D & B).
      destruct (CD.spawn_d lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs HXr' HVo N12 HXn
                  j0 c0 c1 Hj0 (Njk eq_refl) m mh k mdl c b t m' vr D Js (K eq_refl) Hk Hb Kid Ev) as (mh' & D' & J' & K' & O' & B' & i & -> & Ci & Ni & _).
      apply CS.js_g in J' as (g' & J'). split.
      + exists mh', g'. split; [ split; [ exact D' | intros o Ho; rewrite (B' o Ho); exact (B o Ho) ] | split; [ exact J' | split; [ intros _; exact K' | ] ] ].
        split; rewrite (O' k _ _ (or_introl eq_refl)); try assumption; right; cbn [size_chunk]; lia.
      + exists i. split; [ reflexivity | split; [ exact (proj1 Ci) | split; [ intros _; exact Ni | ] ] ].
        intros mhx ((Sx & _) & _). pose proof (proj1 D') as Sy. rewrite Sy in Sx. injection Sx as <-. exact Ci.
    - subst mh.
      destruct (NS.spawn_step lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs HXr' HVo N12 HXn
                  m k mdl c b t m' vr Js Hk Hb Kid Ev) as (J' & i & -> & Ci & _).
      pose proof (CoinOwn.spawn_own lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst HXs HXr' HVo N12 HXn
                    m k mdl c b t m' _ Js Hk Hb Kid Ev) as O'.
      apply CS.js_g in J' as (g' & J'). split.
      + exists m', g'. split; [ reflexivity | split; [ exact J' | split; [ intros E; discriminate E | ] ] ]. split; rewrite O' by (cbn [size_chunk]; lia); assumption.
      + exists i. split; [ reflexivity | split; [ exact (proj1 Ci) | split; [ intros E; discriminate E | ] ] ]. intros mhx ->. exact Ci.
  Qed.

  Lemma noter : forall g, Pobjc g -> Vo g st0 -> X g -> ClearKeep.pflag = false.
  Proof using All.
    intros g HP HV HX. destruct ClearKeep.pflag eqn:Pf; [ exfalso | reflexivity ].
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct (proj2 (HXr g la rs HX S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) eq_refl) as (i & Hi & Hin).
    assert (R : forall x, OW.runs G pool g k x = true -> v_s st0 = x) by (intros x E; exact (proj1 (CtrCall.runs_Vo lp pool k g st0 x HV) E)).
    apply (nin _ _ rd_nt). rewrite <- E0. destruct (proj1 (proj2 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C)) i k Hi Hin) as [E | [E | E]]; rewrite (R _ E);
      [ left | right; left | right; right; left ]; reflexivity.
  Qed.

  Lemma jj_kid : forall m i d ch v m1, JJ m -> KK i m -> NativeRun.okd d (size_chunk ch) = true -> NativeBulk.nptr ch v ->
    Mem.store ch m pool (i * OW.OSZ + d) v = Some m1 -> JJ m1 /\ KK i m1.
  Proof using All.
    intros m i d ch v m1 HJ HK Od Nv S. destruct (NativeRun.okd_ok _ _ Od) as (D1 & D2 & _ & D4).
    assert (Ci : 0 <= i < OW.NSLOT /\ i <> k) by (destruct HJ as (mh & g & D & _); destruct (proj2 HK mh D) as (A & B & _); exact (conj A B)).
    destruct Ci as (Ri & Ni).
    refine (let Q := jj_step m m1 ch pool (i * OW.OSZ + d) v HJ _ _ _ _ S in conj (proj1 Q) (proj2 Q i HK)).
    - left. split; [ reflexivity | exists i, d ]. exact (conj Ri (conj eq_refl (conj D1 (conj D2 D4)))).
    - intros E. right. pose proof (proj1 HK E). unfold OW.O_HSCOUNT, RAW_OFF, OW.OSZ in *. lia.
    - right. exists i, d. exact (conj Ri (conj Ni (conj eq_refl (conj D1 D2)))).
    - intros mh g g1 D HG Sg. pose proof HG as (_ & _ & _ & (HP & HV & HX) & _).
      destruct (proj2 HK mh D) as (_ & _ & (c & bs & Kid & Hbs & L1 & L2) & Ln).
      refine (CM'.kid_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp go g g1 i d ch v c bs Hgo Ri (noter g HP HV HX) Kid Hbs _ _ _ Od Nv Sg HP).
      + rewrite <- L1. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 i OW.O_CMD HG); [ unfold OW.O_CMD; cbn [size_chunk]; lia .. | left; exact Ni ].
      + rewrite <- L2. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 i OW.O_SIDX HG); [ unfold OW.O_SIDX; cbn [size_chunk]; lia .. | left; exact Ni ].
      + intros la rs Sl R. apply (Ln la rs Sl). rewrite <- R. exact (CS.gl_rings lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh la HG Sl).
  Qed.
  Lemma jj_snd : forall m ch b z v m1, JJ m -> CM'.snd_ok lp SndXc.ps_globals AX._sSoundRequests ch b v -> Mem.store ch m b z v = Some m1 -> JJ m1.
  Proof using All.
    intros m ch b z v m1 HJ Ok S.
    assert (Hs : exists id, In id (AX._sSoundRequests :: SndXc.ps_globals) /\ Genv.find_symbol G id = Some b).
    { destruct Ok as [((id & I & Hs) & _) | (Hs & _)]; [ exists id; exact (conj (or_intror I) Hs) | exists AX._sSoundRequests; exact (conj (or_introl eq_refl) Hs) ]. }
    destruct Hs as (id & I & Hs). pose proof (proj1 (forallb_forall _ _) sg_ne id I) as N. cbv beta in N.
    apply andb_prop in N as (N & N3). apply andb_prop in N as (N1 & N2). apply negb_true_iff in N1, N2, N3.
    pose proof (CS.sneq lp _ _ _ _ Hs Hp N1) as M1. pose proof (CS.sneq lp _ _ _ _ Hs Hgo N2) as M2. pose proof (CS.sneq lp _ _ _ _ Hs Hbcc N3) as M3.
    refine (proj1 (jj_step m m1 ch b z v HJ (or_intror (conj M1 (conj M2 (conj M3 (ex_intro _ id Hs))))) (fun _ => or_introl M1) (or_introl M1) _ S)).
    intros mh g g1 D HG Sg. pose proof HG as (_ & _ & _ & (HP & HV & HX) & _).
    exact (CM'.snd_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp SndXc.ps_globals AX._sSoundRequests CM'.ps_good rq_in HSafeB_snd k Hk
             g g1 ch b z v HP (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) (SK.rx_S lp pool k st0 OW.REDS E0 rd_nsp g HV) Ok Sg).
  Qed.

  Lemma jj_low3 : (forall i m ch b z v m1, JJ m -> KK i m -> Ple nb0 b -> Mem.store ch m b z v = Some m1 -> JJ m1 /\ KK i m1)
    /\ (forall i m lo hi m1 b, JJ m -> KK i m -> Mem.alloc m lo hi = (m1, b) -> (JJ m1 /\ KK i m1) /\ Ple nb0 b)
    /\ (forall i m b lo hi m1, JJ m -> KK i m -> Ple nb0 b -> Mem.free m b lo hi = Some m1 -> JJ m1 /\ KK i m1).
  Proof using All.
    split; [ | split ].
    - intros i m ch b z v m1 HJ HK Hb S. destruct (jj_low m m1 HJ) as (J1 & M); [ | exact (conj J1 (M i HK)) ].
      apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S). intros o _ H. unfold Plt, Ple in *. lia.
    - intros i m lo hi m1 b HJ HK A. destruct (jj_low m m1 HJ (Mem.alloc_unchanged_on _ _ _ _ _ _ A)) as (J1 & M). split; [ exact (conj J1 (M i HK)) | ].
      rewrite (Mem.alloc_result _ _ _ _ _ A). destruct HJ as (mh & g & D & (Hn & _) & _). unfold DD in D. destruct dl; [ | subst mh; exact Hn ].
      rewrite <- (CD.d_nb _ _ _ _ _ _ (proj1 D)). exact Hn.
    - intros i m b lo hi m1 HJ HK Hb F. destruct (jj_low m m1 HJ) as (J1 & M); [ | exact (conj J1 (M i HK)) ].
      apply (Mem.free_unchanged_on _ _ _ _ _ _ F). intros o _ H. unfold Plt, Ple in *. lia.
  Qed.

  (* the coin's two last stores, and then the parent's word on the ghost *)
  Lemma pl_pool : forall ch j d, 0 <= j < OW.NSLOT -> 0 <= d -> d + size_chunk ch <= 460 -> CS.place lp go pool bcc ch pool (j * OW.OSZ + d).
  Proof using All. intros ch j d Rj A B. left. split; [ reflexivity | exists j, d; repeat split; first [ lia | reflexivity ] ]. Qed.
  Lemma jj_fin : forall mB mC m1, JJ mB -> Int.and i0 OW.INTERACTED <> Int.zero ->
    (dl = true -> pv = OW.slot_v pool j0 /\ c1 = Int.add c0 Int.one /\ exists m0, Mem.store Mint32 m0 pool L (Vint c1) = Some mR) ->
    Mem.store Mint16signed mB pool (oc + 116) (Vint Int.zero) = Some mC -> Mem.store Mint32 mC pool (oc + 308) (Vint Int.zero) = Some m1 ->
    exists g, JSg g m1.
  Proof using All.
    intros mB mC m1 (mh & g & D & HJ & K & (C1 & C2)) Hit Hd S1 S2.
    pose proof HJ as (_ & _ & _ & (HP & HV & HX) & _).
    pose proof (SK.run_S1 lp pool k st0 OW.REDS E0 g HV) as Rk.
    assert (Lis : Mem.load Mint32 g pool (oc + OW.O_INTSTAT) = Some (Vint i0)).
    { rewrite <- C2. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 k 308 HJ); cbn [size_chunk]; lia. }
    assert (Z16 : Val.load_result Mint16signed (Vint Int.zero) = Vint Int.zero) by (cbn [Val.load_result]; f_equal; apply Int.same_if_eq; vm_compute; reflexivity).
    assert (Mid1 : forall g1, Mem.store Mint16signed g pool (oc + 116) (Vint Int.zero) = Some g1 -> mid_ok g g1).
    { intros g1 Sg. refine (CM'.coin_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g g1 k 116 Mint16signed Int.zero Hk (or_introl (conj eq_refl eq_refl)) Sg HP
        (or_introl eq_refl) Rk (fun la rs Sl R => proj1 (HXr g la rs HX Sl R)) (ex_intro _ i0 (conj Lis Hit)) _).
      change OW.O_FLAGS with 116. rewrite (Mem.load_store_same _ _ _ _ _ _ Sg), Z16. reflexivity. }
    destruct (step mB mC mh g Mint16signed pool (oc + 116) (Vint Int.zero) D HJ (pl_pool Mint16signed k 116 Hk ltac:(lia) ltac:(cbn [size_chunk]; lia))
                (aw_k Mint16signed 116 ltac:(lia) ltac:(cbn [size_chunk]; lia)) Mid1 S1) as (mh1 & g1 & D1 & Sg1 & J1 & _ & K1 & _).
    pose proof J1 as (_ & _ & _ & (HP1 & HV1 & HX1) & _).
    assert (Lf1 : Mem.load Mint16signed g1 pool (oc + OW.O_FLAGS) = Some (Vint Int.zero))
      by (change OW.O_FLAGS with 116; rewrite (Mem.load_store_same _ _ _ _ _ _ Sg1), Z16; reflexivity).
    assert (Lis1 : Mem.load Mint32 g1 pool (oc + OW.O_INTSTAT) = Some (Vint i0))
      by (rewrite (Mem.load_store_other _ _ _ _ _ _ Sg1); [ exact Lis | right; right; change OW.O_INTSTAT with 308; cbn [size_chunk]; lia ]).
    assert (Mid2 : forall g2, Mem.store Mint32 g1 pool (oc + 308) (Vint Int.zero) = Some g2 -> mid_ok g1 g2).
    { intros g2 Sg. refine (CM'.coin_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g1 g2 k 308 Mint32 Int.zero Hk (or_intror (conj (or_intror eq_refl) eq_refl)) Sg HP1
        (or_intror eq_refl) (SK.run_S1 lp pool k st0 OW.REDS E0 g1 HV1) (fun la rs Sl R => proj1 (HXr g1 la rs HX1 Sl R)) (ex_intro _ i0 (conj Lis1 Hit)) _).
      rewrite (Mem.load_store_other _ _ _ _ _ _ Sg); [ exact Lf1 | right; left; change OW.O_FLAGS with 116; cbn [size_chunk]; lia ]. }
    destruct (step mC m1 mh1 g1 Mint32 pool (oc + 308) (Vint Int.zero) D1 J1 (pl_pool Mint32 k 308 Hk ltac:(lia) ltac:(cbn [size_chunk]; lia))
                (aw_k Mint32 308 ltac:(lia) ltac:(cbn [size_chunk]; lia)) Mid2 S2) as (mh2 & g2 & D2 & Sg2 & J2 & _ & K2 & _).
    assert (Q : mh2 = m1 \/ dl = true /\ Dl mB mh /\ Dl m1 mh2 /\ BY m1).
    { clear - D D2. unfold DD in D, D2. destruct dl; [ right | left; exact D2 ]. exact (conj eq_refl (conj (proj1 D) D2)). }
    destruct Q as [-> | (Ed & Dg & Dg2 & B2)]; [ exists g2; exact J2 | ]. clear D D2. rename Dg into D. rename Dg2 into D2.
    destruct (Hd Ed) as (Epv & Ec & m0 & S0).
    pose proof (proj2 (kf_g g2 mh2 J2 Ed) (K2 Ed (K1 Ed (K Ed)))) as (R2 & Ls2).
    pose proof (Mid1 g1 Sg1) as (_ & Rng1 & Cmd1 & _). pose proof (Mid2 g2 Sg2) as (_ & Rng2 & Cmd2 & _).
    destruct (Mem.valid_access_store mh2 Mint32 pool L (Vint c1)) as (mE & SE).
    { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ (proj1 D2)) as (P & Al). split; [ intros o Ho; exact (proj2 (CD.d_perm _ _ _ _ _ _ D2 pool o Cur Writable) (P o Ho)) | exact Al ]. }
    assert (QE : CS.eqm mE m1).
    { split; [ | split ].
      - rewrite (Mem.nextblock_store _ _ _ _ _ _ SE). symmetry. exact (CD.d_nb _ _ _ _ _ _ D2).
      - intros x o kd p. rewrite (CS.st_perm _ _ _ _ _ _ SE), (CD.d_perm _ _ _ _ _ _ D2). apply iff_refl.
      - intros x o. destruct (CD.nl_dec pool L x o) as [(-> & I) | I].
        + rewrite (B2 o I). symmetry. exact (CS.st_in _ _ _ _ _ _ _ _ o SE S0 I).
        + rewrite (CS.st_get _ _ _ _ _ _ x o SE I). symmetry. exact (CD.d_off _ _ _ _ _ _ D2 x o I). }
    assert (Mid3 : forall g3, Mem.store Mint32 g2 pool L (Vint c1) = Some g3 -> mid_ok g2 g3).
    { intros g3 Sg3.
      pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl & _ & _ & _ & _ & _ & C)).
      rewrite Hp in X1. injection X1 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rg.
      pose proof (proj1 (HXr g la rs HX Sl Rg)) as Ik.
      pose proof (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ C) as ((q & Iq & (Rq & _ & _ & (f & Lfq & Ef) & (sq & Lsq & Es))) & RC & _).
      assert (Nq : q <> k) by (intros ->; rewrite Lis in Lsq; injection Lsq as <-; exact (Hit Es)).
      assert (LD : forall ch j d, 0 <= d -> d + size_chunk ch <= 608 -> (j <> k \/ (d + size_chunk ch <= 116 \/ 118 <= d) /\ (d + size_chunk ch <= 308 \/ 312 <= d)) ->
                (j <> j0 \/ d + size_chunk ch <= 244 \/ 248 <= d) -> Mem.load ch g3 pool (j * OW.OSZ + d) = Mem.load ch g pool (j * OW.OSZ + d)).
      { intros ch j d A1 A2 A3 A4.
        rewrite (Mem.load_store_other _ _ _ _ _ _ Sg3) by (right; cbn [size_chunk]; unfold OW.O_HSCOUNT, RAW_OFF, OW.OSZ in *; lia).
        rewrite (Mem.load_store_other _ _ _ _ _ _ Sg2) by (right; cbn [size_chunk]; unfold OW.OSZ in *; lia).
        rewrite (Mem.load_store_other _ _ _ _ _ _ Sg1) by (right; cbn [size_chunk]; unfold OW.OSZ in *; lia). reflexivity. }
      assert (RU : forall j id, OW.runs G pool g3 j id = OW.runs G pool g j id).
      { intros j id. unfold OW.runs, OW.ld32. rewrite !OW.CM.load_eq, LD; [ reflexivity | .. ]; unfold OW.O_CMD; cbn [size_chunk]; lia. }
      assert (Lc0 : Mem.load Mint32 g pool L = Some (Vint c0)).
      { rewrite <- (CD.d_cnt _ _ _ _ _ _ D). symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 j0 OW.O_HSCOUNT HJ);
          [ unfold OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia .. | left; exact (Njk Ed) ]. }
      assert (Lp : Mem.load Mint32 g pool (oc + OW.O_PARENT) = Some (OW.slot_v pool j0)).
      { rewrite <- Epv, <- C1. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g mh Mint32 k 104 HJ); cbn [size_chunk]; lia. }
      assert (RC3 : OW.rcount_ok G pool g3 rs).
      { refine (OW.rc_loop_step G pool g g3 rs k j0 c0 (NoDup_app_remove_r _ _ (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C))) RC Ik Rk (ex_intro _ i0 (conj Lis Hit)) Lp Lc0 _ _ _ _ (fun j => RU j _) (fun j => RU j _) _ _).
        - rewrite <- Ec. exact (Mem.load_store_same _ _ _ _ _ _ Sg3).
        - intros j Nj. apply LD; unfold OW.O_HSCOUNT, RAW_OFF; cbn [size_chunk]; lia.
        - rewrite (Mem.load_store_other _ _ _ _ _ _ Sg3) by (right; unfold OW.O_FLAGS, OW.O_HSCOUNT, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia).
          rewrite (Mem.load_store_other _ _ _ _ _ _ Sg2) by (right; unfold OW.O_FLAGS; cbn [size_chunk]; lia). exact Lf1.
        - rewrite (Mem.load_store_other _ _ _ _ _ _ Sg3) by (right; unfold OW.O_INTSTAT, OW.O_HSCOUNT, RAW_OFF, OW.OSZ; cbn [size_chunk]; lia).
          change OW.O_INTSTAT with 308. exact (Mem.load_store_same _ _ _ _ _ _ Sg2).
        - intros j. apply LD; unfold OW.O_PARENT; cbn [size_chunk]; lia.
        - intros j Nj. split; apply LD; unfold OW.O_FLAGS, OW.O_INTSTAT, RAW_OFF; cbn [size_chunk]; lia. }
      assert (Ij0 : In j0 (concat rs)).
      { apply (proj2 (proj2 (proj2 (OW.ow_fix _ _ _ _ _ _ _ _ _ _ _ _ C)) k j0 Ik Rk Hj0 Lp)). unfold OW.runs in *. rewrite Cmd2, Cmd1 in R2. exact R2. }
      refine (CM'.star_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g2 g3 j0 244 Mint32 c1 Hj0 (or_intror (conj (or_introl eq_refl) eq_refl)) Sg3
                (proj1 (proj1 (proj2 (proj2 (proj2 J2))))) eq_refl eq_refl eq_refl R2 _ Ls2 _).
      - refine (OW.rcount_lt8 G pool g3 rs q j0 c1 RC3 Iq _ _ Ij0 _ (Mem.load_store_same _ _ _ _ _ _ Sg3)).
        + rewrite RU. exact Rq.
        + exists f. split; [ | exact Ef ]. rewrite LD; [ exact Lfq | .. ]; unfold OW.O_FLAGS; cbn [size_chunk]; lia.
        + rewrite RU. unfold OW.runs in *. rewrite Cmd2, Cmd1 in R2. exact R2.
      - intros la' rs' Sl' R'. rewrite Sl in Sl'. injection Sl' as <-. rewrite (Rng2 la Sl), (Rng1 la Sl), Rg in R'. injection R' as <-. exact RC3. }
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g2 mh2 Mint32 pool L (Vint c1) mE J2
                (pl_pool Mint32 j0 244 Hj0 ltac:(lia) ltac:(cbn [size_chunk]; lia)) Mid3 SE) as (g3 & _ & J3 & _).
    exists g3. exact (proj1 (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g3 mE m1 J3 (CS.eqm_un _ _ _ QE))).
  Qed.
  End CORE.

  Lemma slinj : forall i j, 0 <= i < OW.NSLOT -> 0 <= j < OW.NSLOT -> OW.slot_v pool i = OW.slot_v pool j -> i = j.
  Proof using Type.
    intros i j Hi Hj E. pose proof (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end) E) as Q. cbv beta iota delta [OW.slot_v] in Q.
    rewrite !Ptrofs.unsigned_repr in Q by (change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia). unfold OW.OSZ in Q. lia.
  Qed.

  Section ENTRY.
  Variable st : vst.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis E0 : v_s st0 = OW.REDS.
  Notation JSg := (CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation JJ := (JJ st).
  Notation L j := (j * OW.OSZ + OW.O_HSCOUNT).
  Variables (m g : mem) (pv : val) (i0 : int).
  Hypothesis HJ : JSg g m.
  Hypothesis C1 : Mem.load Mint32 m pool (oc + 104) = Some pv.
  Hypothesis C2 : Mem.load Mint32 m pool (oc + 308) = Some (Vint i0).
  (* the parent's store, whatever the parent is *)
  Lemma entry : (pv = Vint Int.zero \/ exists j, 0 <= j < OW.NSLOT /\ pv = OW.slot_v pool j) ->
    exists dl j0 c0 c1 mR, 0 <= j0 < OW.NSLOT /\ (dl = true -> j0 <> k)
      /\ (dl = true -> pv = OW.slot_v pool j0 /\ c1 = Int.add c0 Int.one /\ exists m0, Mem.store Mint32 m0 pool (L j0) (Vint c1) = Some mR)
      /\ (pv = Vint Int.zero -> JJ dl j0 c0 c1 mR pv i0 m)
      /\ (forall j c mA, 0 <= j < OW.NSLOT -> pv = OW.slot_v pool j -> Mem.load Mint32 m pool (j * OW.OSZ + 244) = Some (Vint c) ->
            Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one)) = Some mA -> JJ dl j0 c0 c1 mR pv i0 mA).
  Proof using All.
    pose proof HJ as (_ & _ & _ & (HP & HV & HX) & _).
    pose proof (SK.run_S1 lp pool k st0 OW.REDS E0 g HV) as Rk.
    intros [Epv | (j & Hj & Epv)].
    { exists false, k, Int.zero, Int.zero, m. split; [ exact Hk | split; [ intros E; discriminate E | split; [ intros E; discriminate E | split ] ] ].
      - intros _. exists m, g. split; [ reflexivity | split; [ exact HJ | split; [ intros E; discriminate E | exact (conj C1 C2) ] ] ].
      - intros j c mA _ E. rewrite Epv in E. discriminate E. }
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl & _ & _ & _ & _ & _ & C)).
    rewrite Hp in X1. injection X1 as <-. pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Rg.
    assert (Lp : Mem.load Mint32 g pool (oc + OW.O_PARENT) = Some (OW.slot_v pool j)).
    { rewrite <- Epv, <- C1. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 k 104 HJ); cbn [size_chunk]; lia. }
    destruct (HP20 g HP la rs Sl Rg k j (proj1 (HXr g la rs HX Sl Rg)) Rk Hj Lp) as (NM & HL).
    assert (V0 : pv = Vint Int.zero -> False) by (intros E; rewrite Epv in E; discriminate E).
    destruct (OW.runs G pool g j OW.HSTARS) eqn:Rj.
    2: { exists false, k, Int.zero, Int.zero, m. split; [ exact Hk | split; [ intros E; discriminate E | split; [ intros E; discriminate E | split ] ] ].
      - intros E. destruct (V0 E).
      - intros j' c mA Hj' E _ S. rewrite Epv in E. rewrite <- (slinj _ _ Hj Hj' E) in S. clear j' Hj' E.
        destruct (step st Hst E0 false k Int.zero Int.zero m pv i0 Hk ltac:(intros E; discriminate E) m mA m g Mint32 pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one)) eq_refl HJ
                    (pl_pool st Hst E0 false k Int.zero Int.zero m pv i0 Hk ltac:(intros E; discriminate E) Mint32 j 244 Hj ltac:(lia) ltac:(cbn [size_chunk]; lia)) ltac:(intros E; discriminate E)) as (mh1 & g1 & D1 & _ & J1 & _ & _ & LD);
          [ | exact S | ].
        + intros g1 Sg. exact (CM'.par_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g g1 j 244 Mint32 _ Hj (or_intror (conj (or_introl eq_refl) eq_refl)) Sg HP eq_refl eq_refl NM Rj).
        + exists mh1, g1. split; [ exact D1 | split; [ exact J1 | split; [ intros E; discriminate E | ] ] ].
          split; (apply LD; [ right; cbn [size_chunk]; unfold OW.OSZ; lia | assumption ]). }
    specialize (HL eq_refl).
    assert (Njk : j <> k) by (intros ->; pose proof (SK.run_S lp pool k st0 OW.REDS E0 g _ HV Rj) as Q; vm_compute in Q; discriminate Q).
    assert (Vac : (forall c mA, Mem.load Mint32 m pool (j * OW.OSZ + 244) = Some (Vint c) -> Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one)) = Some mA -> False)
      \/ exists c mA, Mem.load Mint32 m pool (j * OW.OSZ + 244) = Some (Vint c) /\ Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one)) = Some mA).
    { destruct (Mem.load Mint32 m pool (j * OW.OSZ + 244)) as [[ | c | | | | ] |]; try (left; intros ? ? E; discriminate E).
      destruct (Mem.store Mint32 m pool (j * OW.OSZ + 244) (Vint (Int.add c Int.one))) as [mA |] eqn:SA.
      - right. exists c, mA. exact (conj eq_refl SA).
      - left. intros c' mA E S. injection E as <-. congruence. }
    destruct Vac as [Vac | (c & mA & Lc & SA)].
    { exists false, k, Int.zero, Int.zero, m. split; [ exact Hk | split; [ intros E; discriminate E | split; [ intros E; discriminate E | split ] ] ].
      - intros E. destruct (V0 E).
      - intros j' c mA Hj' E Lc S. rewrite Epv in E. rewrite <- (slinj _ _ Hj Hj' E) in S, Lc. destruct (Vac c mA Lc S). }
    exists true, j, c, (Int.add c Int.one), mA. split; [ exact Hj | split; [ intros _; exact Njk | split; [ intros _; split; [ exact Epv | split; [ reflexivity | exists m; exact SA ] ] | split ] ] ].
    { intros E. destruct (V0 E). }
    intros j' c' mA' Hj' E Lc' S. rewrite Epv in E. rewrite <- (slinj _ _ Hj Hj' E) in S, Lc'. rewrite Lc in Lc'. injection Lc' as <-. rewrite SA in S. injection S as <-. clear j' Hj' E.
    assert (Lcg : Mem.load Mint32 g pool (j * OW.OSZ + 244) = Some (Vint c)).
    { rewrite <- Lc. symmetry. apply (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 j 244 HJ); [ cbn [size_chunk]; lia .. | left; exact Njk ]. }
    destruct (Mem.store_valid_access_3 _ _ _ _ _ _ SA) as (PA & AA).
    destruct (Mem.valid_access_store m Mint32 pool (j * OW.OSZ + 244) (Vint c)) as (mN & SN); [ exact (conj PA AA) | ].
    destruct (Mem.valid_access_store mA Mint32 pool (j * OW.OSZ + 244) (Vint c)) as (mh & SH);
      [ split; [ intros o Ho; exact (proj2 (CS.st_perm _ _ _ _ _ _ SA pool o Cur Writable) (PA o Ho)) | exact AA ] | ].
    assert (QE : CS.eqm mN mh).
    { split; [ | split ].
      - rewrite (Mem.nextblock_store _ _ _ _ _ _ SN), (Mem.nextblock_store _ _ _ _ _ _ SH). exact (Mem.nextblock_store _ _ _ _ _ _ SA).
      - intros x o kd p. rewrite (CS.st_perm _ _ _ _ _ _ SN), (CS.st_perm _ _ _ _ _ _ SH). exact (CS.st_perm _ _ _ _ _ _ SA x o kd p).
      - intros x o. destruct (CS.st_dec x pool o (j * OW.OSZ + 244) (size_chunk Mint32)) as [(-> & I) | I].
        + exact (CS.st_in _ _ _ _ _ _ _ _ o SH SN I).
        + rewrite (CS.st_get _ _ _ _ _ _ x o SN I), (CS.st_get _ _ _ _ _ _ x o SH I). exact (CS.st_get _ _ _ _ _ _ x o SA I). }
    destruct (OW.coin2_lt8 _ _ _ _ (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ C)) as (q & _ & _ & Lt8).
    pose proof (proj1 (proj2 (OW.ow_coin2 _ _ _ _ _ _ _ _ _ _ _ _ C))) as RC.
    assert (Mid : forall g1, Mem.store Mint32 g pool (j * OW.OSZ + 244) (Vint c) = Some g1 -> mid_ok g g1).
    { intros g1 Sg.
      assert (LD : forall i d, 0 <= d -> d + 4 <= 608 -> Mem.load Mint32 g1 pool (i * OW.OSZ + d) = Mem.load Mint32 g pool (i * OW.OSZ + d) \/ i = j /\ 240 < d < 248).
      { intros i d A B. destruct (Z.eq_dec i j) as [-> | N]; [ destruct (Z_lt_dec 240 d); [ destruct (Z_lt_dec d 248); [ right; split; [ reflexivity | lia ] | ] | ] | ];
          left; apply (Mem.load_store_other _ _ _ _ _ _ Sg); right; cbn [size_chunk]; unfold OW.OSZ in *; lia. }
      assert (LQ : forall i, Mem.load Mint32 g1 pool (i * OW.OSZ + OW.O_HSCOUNT) = Mem.load Mint32 g pool (i * OW.OSZ + OW.O_HSCOUNT)).
      { intros i. change OW.O_HSCOUNT with 244. destruct (Z.eq_dec i j) as [-> | N].
        - rewrite Lcg. exact (Mem.load_store_same _ _ _ _ _ _ Sg).
        - destruct (LD i 244 ltac:(lia) ltac:(lia)) as [E | (E & _)]; [ exact E | destruct (N E) ]. }
      assert (LX : forall i d, (0 <= d /\ d + 4 <= 240) \/ (248 <= d /\ d + 4 <= 608) -> Mem.load Mint32 g1 pool (i * OW.OSZ + d) = Mem.load Mint32 g pool (i * OW.OSZ + d))
        by (intros i d H; destruct (LD i d ltac:(lia) ltac:(lia)) as [E | (_ & E)]; [ exact E | lia ]).
      assert (RU : forall i id, OW.runs G pool g1 i id = OW.runs G pool g i id)
        by (intros i id; unfold OW.runs, OW.ld32; rewrite !OW.CM.load_eq, LX; [ reflexivity | unfold OW.O_CMD; lia ]).
      refine (CM'.star_mid lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv pool Hp g g1 j 244 Mint32 c Hj (or_intror (conj (or_introl eq_refl) eq_refl)) Sg
                HP eq_refl eq_refl eq_refl Rj (Lt8 j c HL Rj Lcg) _ _).
      - intros la' rs' Sl' R'. rewrite Sl in Sl'. injection Sl' as <-. rewrite Rg in R'. injection R' as <-. exact HL.
      - intros la' rs' Sl' R'. rewrite Sl in Sl'. injection Sl' as <-. rewrite Rg in R'. injection R' as <-.
        apply (OW.rcount_ext G pool g g1 rs rs (incl_refl _) (fun i => RU i _) LQ); [ | exact RC ].
        intros i. apply OW.filter_len_mono. intros y _ E. rewrite <- E. symmetry. apply OW.rc_pend_ext; [ exact (RU y _) | .. ].
        + apply LX. unfold OW.O_PARENT. lia.
        + apply (Mem.load_store_other _ _ _ _ _ _ Sg). right. unfold OW.O_FLAGS, OW.OSZ. cbn [size_chunk]. lia.
        + apply LX. unfold OW.O_INTSTAT, RAW_OFF. lia. }
    destruct (CS.jsg_put lp H12 bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc Hk st0 nb0 X st Hst0 Hst HXt g m Mint32 pool (j * OW.OSZ + 244) (Vint c) mN HJ
                (pl_pool st Hst E0 true j c c m pv i0 Hj (fun _ => Njk) Mint32 j 244 Hj ltac:(lia) ltac:(cbn [size_chunk]; lia)) Mid SN) as (g1 & Sg & J1 & _).
    pose proof (proj1 (CS.jsg_low lp bm bc0 oc0 SafeB go pool bcc k Hgo Hp Hbcc st0 nb0 X st g1 mN mh J1 (CS.eqm_un _ _ _ QE))) as J2.
    assert (LK : forall d w, (d = 104 \/ d = 308) -> Mem.load Mint32 m pool (oc + d) = Some w -> Mem.load Mint32 mh pool (oc + d) = Some w).
    { intros d w Hd Lw. rewrite (Mem.load_store_other _ _ _ _ _ _ SH) by (right; cbn [size_chunk]; unfold OW.OSZ; lia).
      rewrite (Mem.load_store_other _ _ _ _ _ _ SA) by (right; cbn [size_chunk]; unfold OW.OSZ; lia). exact Lw. }
    exists mh, g1. split; [ split; [ split; [ exact SH | exact (Mem.load_store_same _ _ _ _ _ _ SA) ] | intros o _; reflexivity ] | split; [ exact J2 | split ] ].
    - intros _. apply (proj1 (kf_g st Hst E0 true j c c m pv i0 Hj (fun _ => Njk) g1 mh J2 eq_refl)). split.
      + unfold OW.runs, OW.ld32 in *. rewrite !OW.CM.load_eq in *. rewrite (Mem.load_store_other _ _ _ _ _ _ Sg); [ exact Rj | right; unfold OW.O_CMD; cbn [size_chunk]; lia ].
      + intros la' rs' Sl' R'. rewrite Sl in Sl'. injection Sl' as <-. rewrite (proj1 (proj2 (Mid g1 Sg)) la Sl), Rg in R'. injection R' as <-. exact HL.
    - split; apply LK; auto.
  Qed.
  End ENTRY.

  Theorem coin_keep : BhvStep.native_res_on lp pool oc bcc INV (ObjFamily.Qfam (v_s st0)) coin_sites.
  Proof using All.
    intros m st w fid bfn fd t m1 vres Hn HI HV Hst HQ _ _ _ _ Hs Hff Hev.
    apply NativeSweep.nsite_in_ex in Hn. destruct Hn as [E | []]. injection E as Es Ei Ef. symmetry in Es. subst fid.
    assert (E0 : v_s st0 = OW.REDS) by exact (proj1 (ObjFamily.Qfam_tab (v_s st0) st OW.REDS ltac:(do 3 right; left; reflexivity) HQ) Es).
    destruct (SK.s_open lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X OW.REDS E0 rd_plain st m Es HI) as (Hnb & Hc & g & HG & Hgr).
    assert (Ff : fd = Internal OB.f_bhv_red_coin_loop) by exact (LidReal.is_fn_of lp _ _ _ (linked12_LO_obj_behaviors lp H12) dm_loop bfn fd Hs Hff). subst fd.
    pose proof (ex_intro (fun s => s = st /\ In s vm_tab) st (conj eq_refl Hst)) as Hst'.
    assert (HJ : CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st g m) by exact (conj Hnb (conj Hc (conj HV (conj HG Hgr)))).
    pose proof HG as (HP & _).
    assert (Fin : (exists g1, CS.JSg lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st g1 m1) ->
      (forall l st', succs st = Some l -> In st' l -> INV st' m1) /\ BhvStep.vmc G bcc pool oc m1 st).
    { intros (g1 & A1 & A2 & A3 & A4 & A5). split; [ | exact A3 ]. intros l st' Hl Hin.
      refine (SK.s_close lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X OW.REDS E0 rd_plain st' m1 g1 _ A1 A2 A4 A5).
      intros Ip. destruct (ObjInv.P_back st l st' Hst Hl Hin Ip) as (E & _). rewrite Es in E. vm_compute in E. discriminate E. }
    apply Fin. clear Fin.
    assert (Par : exists pv, Mem.load Mint32 m pool (oc + 104) = Some pv /\ (pv = Vint Int.zero \/ exists j, 0 <= j < OW.NSLOT /\ pv = OW.slot_v pool j)).
    { pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & X1 & Sl0 & _ & _ & _ & _ & _ & C)).
      rewrite Hp in X1. injection X1 as <-. pose proof (proj1 (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) k (proj1 (HXr g la rs (proj2 (proj2 HG)) Sl0 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)))) as Q. change OW.O_PARENT with 104 in Q.
      rewrite <- (CS.gl_pool lp bm bc0 oc0 SafeB go pool bcc k Hp Hbcc st0 nb0 X st g m Mint32 k 104 HJ) in Q by (cbn [size_chunk]; lia).
      destruct Q as [Q | (j & Hj & Q)]; [ exists (Vint Int.zero); split; [ exact Q | left; reflexivity ] | exists (OW.slot_v pool j); split; [ exact Q | right; exists j; exact (conj Hj eq_refl) ] ]. }
    destruct Par as (pv & C1 & Dpv).
    assert (I0 : exists i0, forall i, Mem.load Mint32 m pool (oc + 308) = Some (Vint i) -> i = i0).
    { destruct (Mem.load Mint32 m pool (oc + 308)) as [[ | i | | | | ] |]; [ exists Int.zero; intros ? E; discriminate E | exists i; intros ? E; injection E as <-; reflexivity | exists Int.zero; intros ? E; discriminate E .. ]. }
    destruct I0 as (i0 & I0).
    assert (Hoc : 0 <= oc /\ oc + 608 <= 4294967295) by (unfold OW.OSZ, OW.NSLOT in *; lia).
    assert (Hit : Mem.load Mint32 m pool (oc + 308) = Some (Vint i0) \/ forall i, Mem.load Mint32 m pool (oc + 308) <> Some (Vint i)).
    { destruct (Mem.load Mint32 m pool (oc + 308)) as [[ | i | | | | ] |]; try (right; intros ? E; discriminate E). left. rewrite (I0 i eq_refl). reflexivity. }
    destruct Hit as [C2 | N2].
    - destruct (entry st Hst' E0 m g pv i0 HJ C1 C2 Dpv) as (dl & j0 & c0 & c1 & mR & Hj0 & Njk & Hd & JN & JP).
      destruct (jj_low3 st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk) as (Lo & Al & Fr).
      destruct (CoinRun.loop_run lp H12 go pool oc Hgo Hoc (fun c => NS.kidc c = true) (fun _ H => H) (JJ st dl j0 c0 c1 mR pv i0) (KK dl j0 c0 c1 mR) (fun b => Ple nb0 b)
                  (jj_go st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk)
                  (fun m2 mdl c b t1 m2' vr => jj_spawn st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk m2 mdl c b t1 m2' vr)
                  (fun m2 i d ch v m3 J2 K2 Od => jj_kid st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk m2 i d ch v m3 J2 K2 (CoinRun.okf_okd _ _ Od))
                  (fun m2 ch b z v m3 => jj_snd st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk m2 ch b z v m3)
                  Lo Al Fr m pv t m1 vres (not_eq_sym (Npg)) Hc C1 (jj_pv st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk) Dpv (fun _ => JN) (fun _ => JP) Hev)
        as [-> | ((i & Li & Ni) & mB & mC & JB & S1 & S2)]; [ exists g; exact HJ | ].
      rewrite (I0 i Li) in Ni. exact (jj_fin st Hst' E0 dl j0 c0 c1 mR pv i0 Hj0 Njk mB mC m1 JB Ni Hd S1 S2).
    - assert (Nh : (exists i, Mem.load Mint32 m pool (oc + 308) = Some (Vint i) /\ Int.and i (Int.repr 32768) <> Int.zero) -> False)
        by (intros (i & Li & _); exact (N2 i Li)).
      destruct (CoinRun.loop_run lp H12 go pool oc Hgo Hoc (fun c => NS.kidc c = true) (fun _ H => H) (fun _ => False) (fun _ _ => False) (fun _ => False)
                  (fun m2 F => match F with end) (fun m2 mdl c b t1 m2' vr F => match F with end)
                  (fun m2 i d ch v m3 F => match F with end) (fun m2 ch b z v m3 F => match F with end)
                  (fun i m2 ch b z v m3 F => match F with end) (fun i m2 lo hi m3 b F => match F with end) (fun i m2 b lo hi m3 F => match F with end)
                  m pv t m1 vres (not_eq_sym Npg) Hc C1 (fun m2 F => match F with end) Dpv (fun H => match Nh H with end) (fun H => match Nh H with end) Hev)
        as [-> | (H & _)]; [ exists g; exact HJ | destruct (Nh H) ].
  Qed.
End COIN.
