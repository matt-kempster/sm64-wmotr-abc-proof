(* CoinDelay.v -- a spawn while ONE counter cell of slot j0 is ahead of the ghost (bhv_red_coin_loop adds to the hidden star's
   counter first, spawns, and only then marks the coin done, so obj_w's count holds of the memory with the OLD counter).
     Dl          the memory with that cell set back
     took_ghost_w  SpawnRow.took_ghost asking of the eviction only what it uses (no run of unload_object)
     spawn_d     NativeSpawn.spawn_step for the memory set back                                                      *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree FloorList.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
From SM64.Proofs.WMotRRequiresA Require NativeSpawn UnloadPc UnloadSharp CapAudio.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.

Module NS := NativeSpawn.
Module FP := FullPool.

Lemma hs_n12 : existsb (Pos.eqb OW.HSTARS) ObjCensus.live12 = false.
Proof. vm_compute. reflexivity. Qed.
Lemma setN_same : forall vl p q c c', p <= q < p + Z.of_nat (List.length vl) -> ZMap.get q (Mem.setN vl p c) = ZMap.get q (Mem.setN vl p c').
Proof.
  induction vl as [| v vl IH]; intros p q c c' H; cbn [List.length] in H; [ lia | ]. cbn [Mem.setN].
  destruct (zeq p q) as [-> | N]; [ rewrite !Mem.setN_outside by lia; rewrite !ZMap.gss; reflexivity | apply IH; lia ].
Qed.

Section DL.
  Variables (pool : block) (L : Z) (c0 c1 : int).
  Definition Dl (m mh : mem) : Prop := Mem.store Mint32 m pool L (Vint c0) = Some mh /\ Mem.load Mint32 m pool L = Some (Vint c1).
  Definition NL (b : block) (z : Z) : Prop := ~ (b = pool /\ L <= z < L + 4).
  Variables (m mh : mem).
  Hypothesis D : Dl m mh.
  Lemma d_nb : Mem.nextblock mh = Mem.nextblock m. Proof. exact (Mem.nextblock_store _ _ _ _ _ _ (proj1 D)). Qed.
  Lemma d_perm : forall b o k p, Mem.perm mh b o k p <-> Mem.perm m b o k p.
  Proof. intros b o k p. split; [ exact (Mem.perm_store_2 _ _ _ _ _ _ (proj1 D) b o k p) | exact (Mem.perm_store_1 _ _ _ _ _ _ (proj1 D) b o k p) ]. Qed.
  Lemma d_off : forall b o, NL b o -> ZMap.get o ((Mem.mem_contents mh) !! b) = ZMap.get o ((Mem.mem_contents m) !! b).
  Proof.
    intros b o N. rewrite (Mem.store_mem_contents _ _ _ _ _ _ (proj1 D)). rewrite PMap.gsspec. destruct (peq b pool) as [-> | Nb]; [ | reflexivity ].
    apply Mem.setN_outside. rewrite encode_val_length. cbn. destruct (zlt o L); [ left; assumption | ].
    destruct (zle (L + 4) o); [ right; lia | exfalso; apply N; split; [ reflexivity | lia ] ].
  Qed.
  Lemma d_un1 : Mem.unchanged_on NL m mh.
  Proof. constructor; [ rewrite d_nb; apply Ple_refl | intros; symmetry; apply d_perm | intros b o N _; exact (d_off b o N) ]. Qed.
  Lemma d_un2 : Mem.unchanged_on NL mh m.
  Proof. constructor; [ rewrite d_nb; apply Ple_refl | intros; apply d_perm | intros b o N _; symmetry; exact (d_off b o N) ]. Qed.
  Lemma d_ld : forall ch b z, b <> pool \/ z + size_chunk ch <= L \/ L + 4 <= z -> Mem.load ch mh b z = Mem.load ch m b z.
  Proof. intros ch b z H. apply (Mem.load_store_other _ _ _ _ _ _ (proj1 D)). exact H. Qed.
  Lemma d_cnt : Mem.load Mint32 mh pool L = Some (Vint c0).
  Proof. rewrite (Mem.load_store_same _ _ _ _ _ _ (proj1 D)). reflexivity. Qed.
End DL.
Section DL2.
  Variables (pool : block) (L : Z) (c0 c1 : int).
  Notation Dl := (Dl pool L c0 c1).
  Lemma d_ct : forall m mh m' mh' b o, Dl m mh -> Dl m' mh' -> b = pool /\ L <= o < L + 4 ->
    ZMap.get o ((Mem.mem_contents mh') !! b) = ZMap.get o ((Mem.mem_contents mh) !! b).
  Proof.
    intros m mh m' mh' b o (S1 & _) (S2 & _) (-> & H). rewrite (Mem.store_mem_contents _ _ _ _ _ _ S1), (Mem.store_mem_contents _ _ _ _ _ _ S2), !PMap.gss.
    apply setN_same. rewrite encode_val_length. exact H.
  Qed.
  Lemma nl_dec : forall b o, {b = pool /\ L <= o < L + 4} + {NL pool L b o}.
  Proof.
    intros b o. unfold NL. destruct (peq b pool); [ | right; intros (E & _); contradiction ].
    destruct (zle L o); [ destruct (zlt o (L + 4)); [ left; split; [ assumption | lia ] | right; intros (_ & H); lia ] | right; intros (_ & H); lia ].
  Qed.
  Lemma d_un : forall P m mh m' mh', Dl m mh -> Dl m' mh' -> Mem.unchanged_on P m m' -> Mem.unchanged_on P mh mh'.
  Proof.
    intros P m mh m' mh' D1 D2 U. constructor.
    - rewrite (d_nb _ _ _ _ _ _ D1), (d_nb _ _ _ _ _ _ D2). exact (Mem.unchanged_on_nextblock _ _ _ U).
    - intros b o k p Pb V. rewrite (d_perm _ _ _ _ _ _ D1), (d_perm _ _ _ _ _ _ D2). apply (Mem.unchanged_on_perm _ _ _ U b o k p Pb).
      unfold Mem.valid_block in *. rewrite <- (d_nb _ _ _ _ _ _ D1). exact V.
    - intros b o Pb Pe. destruct (nl_dec b o) as [I | N]; [ exact (d_ct _ _ _ _ _ _ D1 D2 I) | ].
      rewrite (d_off _ _ _ _ _ _ D1 b o N), (d_off _ _ _ _ _ _ D2 b o N). apply (Mem.unchanged_on_contents _ _ _ U b o Pb).
      apply (d_perm _ _ _ _ _ _ D1). exact Pe.
  Qed.
  Lemma d_ni : forall S m mh m' mh', Dl m mh -> Dl m' mh' -> SpawnNv.NI S m m' -> SpawnNv.NI S mh mh'.
  Proof.
    intros S m mh m' mh' D1 D2 ((A & B) & C). split; [ split | ].
    - rewrite (d_nb _ _ _ _ _ _ D1), (d_nb _ _ _ _ _ _ D2). exact A.
    - intros b o V Pe N. destruct (nl_dec b o) as [I | Nn]; [ destruct (N (d_ct _ _ _ _ _ _ D1 D2 I)) | ].
      rewrite (d_nb _ _ _ _ _ _ D1) in V. rewrite (d_off _ _ _ _ _ _ D1 b o Nn), (d_off _ _ _ _ _ _ D2 b o Nn) in N. rewrite (d_off _ _ _ _ _ _ D2 b o Nn).
      apply (B b o V); [ exact (proj1 (d_perm _ _ _ _ _ _ D2 b o Cur Readable) Pe) | exact N ].
    - intros b o k p V. rewrite (d_nb _ _ _ _ _ _ D1) in V. rewrite (d_perm _ _ _ _ _ _ D1), (d_perm _ _ _ _ _ _ D2). exact (C b o k p V).
  Qed.
  Lemma d_ex : forall m mh m', Dl m mh -> (forall o, L <= o < L + 4 -> Mem.perm m pool o Cur Writable -> Mem.perm m' pool o Cur Writable) -> Mem.load Mint32 m' pool L = Some (Vint c1) -> exists mh', Dl m' mh'.
  Proof.
    intros m mh m' (S & _) P Lm. destruct (Mem.store_valid_access_3 _ _ _ _ _ _ S) as (R & Al).
    destruct (Mem.valid_access_store m' Mint32 pool L (Vint c0)) as (mh' & S'); [ split; [ intros o H; exact (P o H (R o H)) | exact Al ] | ].
    exists mh'. exact (conj S' Lm).
  Qed.
End DL2.

Section TK.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Notation scr := (BhvStep.scr_b lp).
  Variables (pool bcc la fl bpg : block) (kc : Z).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variable ws : list ident.
  Hypothesis Hws : SpawnPc.ws_ok ws = true.
  Hypothesis Hws2 : SR.ws_ok2 ws = true.
  Hypothesis Hcw : In BS._gCurBhvCommand ws.
  Hypothesis Hwu : forallb (fun x => negb (existsb (Pos.eqb x) LsContract.ls_ids)) ws = true.

  Definition evict_w (m : mem) (rs : list (list Z)) (m1 : mem) (rs1 : list (list Z)) (k : Z) : Prop :=
    exists l, nth 12%nat rs [] = k :: l /\ rs1 = ObjRing.upd rs 12 l
      /\ (Ple (Mem.nextblock m) (Mem.nextblock m1) /\ forall b o p q, Plt b (Mem.nextblock m) -> (Mem.perm m b o p q <-> Mem.perm m1 b o p q))
      /\ OW.rings m1 pool la = Some rs1 /\ OW.free_list m1 pool fl = Some [k] /\ OW.gfx_ok G pool m1
      /\ AudioInv.AudioInv G m1 /\ Mem.load Mint16signed m1 pool (k * OW.OSZ + OW.O_FLAGS) = Some (Vint Int.zero)
      /\ Mem.unchanged_on (UnloadSharp.USK pool la fl bpg (CapAudio.ak lp UnloadObj.ws_u) k) m m1.
  Definition took_w (m : mem) (rs : list (list Z)) (fs : list Z) (m1 : mem) (rs1 : list (list Z)) (k : Z) (fs1 : list Z) : Prop :=
    (fs = k :: fs1 /\ m1 = m /\ rs1 = rs) \/ (fs = [] /\ fs1 = [] /\ evict_w m rs m1 rs1 k).
  Theorem took_ghost_w : forall g m m1 m', Pobjc g -> Ple (Mem.nextblock g) (Mem.nextblock m) ->
    Mem.unchanged_on Pfr g m -> BhvStep.nvB scr g m ->
    (exists b o, scr b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)) ->
    (forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
      (forall b, scr b -> S b) ->
      SpawnNv.RC lp S m -> SpawnNv.NI S m m') ->
    forall rs fs rs1 k fs1 i c bsc, took_w m rs fs m1 rs1 k fs1 ->
    Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m1 ->
    Mem.unchanged_on (SR.KW lp pool la fl bpg ws k) m1 m' ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> k <> kc -> 0 <= k < OW.NSLOT ->
    (i < OW.NLIST)%nat -> SpawnOw.child_cls c i -> Genv.find_symbol G c = Some bsc ->
    (fs = k :: fs1 -> SpawnOw.no_surf_at G pool m k) ->
    OW.rings m' pool la = Some (ObjRing.upd rs1 i (nth i rs1 [] ++ [k])) -> OW.free_list m' pool fl = Some fs1 ->
    OW.gfx_ok G pool m' -> SpawnOw.spawned pool m' k bsc ->
    (forall a, In a OW.ANGV -> Mem.load Mint32 m' pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero)) ->
    SR.ghost_out lp bm bc0 oc0 SafeB pool bcc kc g m'.
  Proof.
    intros g m m1 m' HP Hle Ug Ng Hcur HN rs fs rs1 k fs1 i c bsc Tk U0 U Hr Hfl Nk Hk Hi Hc Hbsc Hfresh Hr1 Hf1 Hg1 Hsp Hav.
    apply (SpawnOw.child_at_cls G pool g m' k) in Hc.
    apply (SpawnOw.spawned_weak G pool m' k c bsc (proj1 (proj2 (proj1 Hc))) (proj1 (proj2 (proj2 (proj2 (proj1 Hc))))) Hbsc) in Hsp.
    destruct Tk as [(Ef & -> & ->) | (-> & -> & (l & E12 & Er & Hev & R1 & F1 & G1 & A1 & Z1 & U1))].
    - subst fs. pose proof Hws as Hw1. unfold SpawnPc.ws_ok in Hw1. apply andb_prop in Hw1 as [Hw1 _].
      eapply SR.ghost_of with (m := m) (ws := ws) (k := k) (rs := rs) (rs0 := rs); try eassumption; [ | left; reflexivity | ].
      + eapply SR.pobjc_pop; try eassumption; [ reflexivity | exact (Hfresh eq_refl) ].
      + eapply SR.k_new; try eassumption. reflexivity.
    - set (wsu := ws ++ UnloadObj.ws_u).
      assert (Su : forall b, ~ rgb lp wsu b -> ~ rgb lp ws b /\ ~ LsContract.gblk G UnloadObj.ws_u b).
      { intros b N. split; intros (id & Hid & Hs); apply N; exists id; (split; [ apply in_or_app; auto | exact Hs ]). }
      assert (Hw : SpawnPc.ws_ok1 wsu = true /\ SpawnPc.ws_lv wsu = true).
      { pose proof SpawnPc.wsu_ok as (A & B). exact (SR.ws_app ws UnloadObj.ws_u Hws A B). }
      destruct Hw as (Hw1 & Hlv).
      assert (Hw2 : SR.ws_ok2 wsu = true).
      { unfold wsu, SR.ws_ok2 in *. rewrite forallb_app, Hws2. vm_compute. reflexivity. }
      assert (Hcw' : In BS._gCurBhvCommand wsu) by (apply in_or_app; left; exact Hcw).
      assert (U1' : Mem.unchanged_on (SR.KW lp pool la fl bpg wsu k) m1 m').
      { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (B1 & B2 & B3) _.
        exact (conj B1 (conj B2 (proj1 (Su b B3)))). }
      assert (Uc : Mem.unchanged_on (SR.KW lp pool la fl bpg wsu k) m m').
      { refine (Mem.unchanged_on_trans _ _ _ _ _ U1'). apply (Mem.unchanged_on_implies _ _ _ _ U0).
        intros b z (B1 & B2 & B3) _. exact (conj B1 (conj B2 (proj2 (Su b B3)))). }
      destruct Hev as (NB & PP).
      assert (A' : AudioInv.AudioInv G m').
      { intros b ch z b' o Hb' L. apply (A1 b ch z b' o Hb'). rewrite <- L. symmetry.
        destruct Hb' as (id & Hid & Hs).
        assert (V1 : Plt b (Mem.nextblock m1)).
        { refine (Plt_Ple_trans _ _ _ (Plt_Ple_trans _ _ _ _ Hle) NB).
          exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id b HP Hs). }
        apply (Mem.load_unchanged_on_1 _ _ _ ch b z U V1).
        assert (Nx : forall x y, Genv.find_symbol G x = Some y -> existsb (Pos.eqb x) LsContract.ls_ids = false -> b <> y).
        { intros x y Hx Hn ->. assert (E : x = id) by (eapply Genv.genv_vars_inj; eassumption). subst x.
          assert (T : existsb (Pos.eqb id) LsContract.ls_ids = true)
            by (apply existsb_exists; exists id; split; [ exact Hid | apply Pos.eqb_refl ]). congruence. }
        pose proof (Nx _ _ Hp ltac:(vm_compute; reflexivity)) as N1. pose proof (Nx _ _ Hl ltac:(vm_compute; reflexivity)) as N2.
        pose proof (Nx _ _ Hf ltac:(vm_compute; reflexivity)) as N3. pose proof (Nx _ _ Hb ltac:(vm_compute; reflexivity)) as N4.
        intros j _. split; [ split | split; [ left; exact N1 | ] ].
        - intros [(E & _) | (E & _)]; [ exact (N1 E) | exact (N4 E) ].
        - intros [(E & _) | [E | E]]; [ exact (N1 E) | exact (N2 E) | exact (N3 E) ].
        - intros (x & Hx & Hsx). pose proof (proj1 (forallb_forall _ _) Hwu x Hx) as Q. cbv beta in Q. apply negb_true_iff in Q.
          exact (Nx x b Hsx Q eq_refl). }
      assert (Pm1 : forall b o p q, Plt b (Mem.nextblock m) -> (Mem.perm m1 b o p q <-> Mem.perm m b o p q))
        by (intros b o p q V; exact (iff_sym (PP b o p q V))).
      eapply SR.ghost_of with (m := m) (ws := wsu) (k := k) (rs := rs) (rs0 := rs1); try eassumption;
        [ | right; exists l; exact (conj E12 Er) | ].
      + eapply SR.pobjc_evict with (mm := m1) (l := l); try eassumption. intros b N. exact (proj2 (Su b N)).
      + eapply SR.k_new_e with (mm := m1) (l := l); eassumption.
  Qed.
End TK.
Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs).
  Hypothesis HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 ->
    Vo g st0 -> Vo g1 st0.
  (* the running script is none of the ring 12 scripts *)
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.

  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation CH := (NS.CH lp pool kc).
  (* no surface names a free slot (ObjStep.nxq, carried for every script) *)
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Lemma Fr : forall m la fl rs k fs', JS m -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    Genv.find_symbol G OLP._gFreeObjectList = Some fl -> OW.rings m pool la = Some rs ->
    OW.free_list m pool fl = Some (k :: fs') -> SpawnOw.fresh G pool m rs k.
  Proof using HXn Hp Hbcc.
    intros m la fl rs k fs' (_ & _ & _ & g & (HP & _ & HX) & _ & U & _) Sl Sf R F.
    exact (NS.fresh_of lp bm bc0 oc0 SafeB pool bcc kc Hp Hbcc g m la fl rs k fs' HP (HXn g HX) U Sl Sf R F).
  Qed.

  Lemma Hst : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Lemma NE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.

  (* the counter's slot j0, a listed hidden star *)
  Variables (j0 : Z) (c0 c1 : int).
  Hypothesis Hj0 : 0 <= j0 < OW.NSLOT.
  Hypothesis Njc : j0 <> kc.
  Notation L := (j0 * OW.OSZ + OW.O_HSCOUNT).
  Notation Dl := (Dl pool L c0 c1).
  Definition Kf (m : mem) : Prop := OW.runs G pool m j0 OW.HSTARS = true
    /\ forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In j0 (concat rs).
  Definition Own (m m' : mem) : Prop := forall i ch d, i = kc \/ i = j0 -> (20 <= d /\ d + size_chunk ch <= 96) \/ (104 <= d /\ d + size_chunk ch <= 608) ->
    Mem.load ch m' pool (i * OW.OSZ + d) = Mem.load ch m pool (i * OW.OSZ + d).

  Theorem spawn_d : forall m mh kp mdl c bsc t m' vr, Dl m mh -> JS mh -> Kf mh -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> NS.kidc c = true ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    exists mh', Dl m' mh' /\ JS mh' /\ Kf mh' /\ Own mh mh'
    /\ (forall o, L <= o < L + 4 -> ZMap.get o ((Mem.mem_contents m') !! pool) = ZMap.get o ((Mem.mem_contents m) !! pool))
    /\ exists k, vr = OW.slot_v pool k /\ CH k mh' /\ k <> j0 /\ forall j, CH j mh -> CH j mh'.
  Proof.
    intros m mh kp mdl c bsc t m' vr D HJ (Kr & Ki) Hkp Hbsc Kid Hev.
    destruct (NS.kidc_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    pose proof (SR.child_ok_cls c _ Hch) as Hcls.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false ->
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch mh x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (NE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (NE _ _ _ _ Hs Hp E2 E) ]. }
    (* the lists, at mh *)
    assert (Rm : OW.rings mh pool la = Some rs)
      by (rewrite (SR.t_rings lp pool bcc la kc Hp Hbcc Hl g mh Ug VS); exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : OW.free_list mh pool fl = Some fs)
      by (rewrite (SR.t_free lp pool bcc fl kc Hp Hbcc Hf g mh Ug VS); exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : OW.gfx_ok G pool mh).
    { intros x Hx. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SR.tslot lp pool bcc kc Hp Hbcc g mh Ug VS) by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SR.tsym lp pool bcc kc Hp Hbcc g mh Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 mh gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    (* the child script's first word *)
    assert (Hcv : In c (map BhvVM.v_s vm_tab)).
    { destruct Hcls as (_ & _ & (s & Is & Es & _) & _). rewrite <- Es. exact (in_map _ _ _ Is). }
    assert (Hcb : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false).
    { assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) T c Hcv) as E. apply andb_prop in E as [E1 E2].
      apply negb_true_iff in E1, E2. exact (conj E1 E2). }
    assert (Lw : Mem.load Mint32 mh bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Hcv Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G mh).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    (* the same, at the memory that runs *)
    assert (Vph : Mem.valid_block mh pool) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hp) (Ple_trans _ _ _ Hgn Hn)).
    pose proof (d_nb _ _ _ _ _ _ D) as Nbm.
    assert (Vpm : Mem.valid_block m pool) by (unfold Mem.valid_block in *; rewrite <- Nbm; exact Vph).
    pose proof (d_un1 _ _ _ _ _ _ D) as Ud1. pose proof (d_un2 _ _ _ _ _ _ D) as Ud2.
    assert (Npl : pool <> la) by exact (NE _ _ _ _ Hp Hl eq_refl). assert (Npf : pool <> fl) by exact (NE _ _ _ _ Hp Hf eq_refl).
    assert (Npb : pool <> bpg) by exact (NE _ _ _ _ Hp Hb eq_refl).
    assert (NLr : forall j i, 0 <= j < OW.NSLOT -> j * OW.OSZ + OW.O_NEXT <= i < j * OW.OSZ + OW.O_PREV + 4 -> NL pool L pool i).
    { intros j i Hj Hi (_ & H). clear - Hj Hi H Hj0. unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia. }
    assert (NLo : forall b i, b <> pool -> NL pool L b i) by (intros b i N (E & _); exact (N E)).
    assert (NLg : forall b z, ObjAlloc.GCELL pool bpg b z -> NL pool L b z).
    { intros b z [(-> & j & Hj & Hz) | (-> & _)]; [ | exact (NLo _ _ (not_eq_sym Npb)) ].
      intros (_ & H). clear - Hj Hz H Hj0. unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia. }
    assert (TR : forall a b rs0, Mem.unchanged_on (NL pool L) a b -> OW.rings a pool la = Some rs0 -> OW.rings b pool la = Some rs0)
      by (intros a b rs0 Ux; exact (ObjAlloc.rings_keep pool la _ NLr (fun i => NLo la i (not_eq_sym Npl)) a b rs0 Npl Ux)).
    assert (TF : forall a b fs0, Mem.unchanged_on (NL pool L) a b -> OW.free_list a pool fl = Some fs0 -> OW.free_list b pool fl = Some fs0)
      by (intros a b fs0 Ux; exact (ObjAlloc.free_keep pool fl _ NLr (fun i => NLo fl i (not_eq_sym Npf)) a b fs0 Ux)).
    assert (TG : forall a b, Mem.unchanged_on (NL pool L) a b -> OW.gfx_ok G pool a -> OW.gfx_ok G pool b).
    { intros a b Ux Gx. apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Npb G b Hb)).
      exact (ObjAlloc.gfx_keep pool bpg _ a b Ux NLg (proj1 (ObjAlloc.gfx_at_iff pool bpg Npb G a Hb) Gx)). }
    assert (TA : forall a b, (forall ch x z, x <> pool -> Mem.load ch b x z = Mem.load ch a x z) -> AudioInv.AudioInv G a -> AudioInv.AudioInv G b).
    { intros a b LD Ax x ch z b' o Hx Lx. rewrite LD in Lx; [ exact (Ax x ch z b' o Hx Lx) | ].
      destruct Hx as (id & Hid & Hs). intros ->. assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
      vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    assert (Rj : In j0 (concat rs)) by exact (Ki la rs Hl Rm).
    assert (Lw' : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { rewrite <- Lw. symmetry. apply (d_ld _ _ _ _ _ _ D). left. exact (NE _ _ _ _ Hbsc Hp (proj2 Hcb)). }
    assert (Glm' : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero))
      by (rewrite <- Glm; symmetry; apply (d_ld _ _ _ _ _ _ D); left; exact (NE _ _ _ _ Hgl Hp eq_refl)).
    assert (Au' : AudioInv.AudioInv G m) by (apply (TA mh m); [ intros ch x z Nx; symmetry; apply (d_ld _ _ _ _ _ _ D); left; exact Nx | exact Au ]).
    assert (Hge' : Ple (Genv.genv_next G) (Mem.nextblock m)) by (rewrite <- Nbm; exact Hge).
    destruct (NS.spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ mdl bsc Ptrofs.zero w t m' vr
                (TR _ _ _ Ud2 Rm) (TF _ _ _ Ud2 Fm) Nd (TG _ _ Ud2 Gm) Glm' Lw' (proj2 W13) W4 W5 W10 (fun _ => conj Au' Hge') Hev)
      as (m1 & rs1 & k & fs1 & Tk0 & Hk & Ev & R1' & F1' & G1' & Ur & HF).
    (* j0 is not the slot handed out *)
    assert (Nkj : j0 <> k).
    { intros <-. destruct Tk0 as [(E & _) | (Ef & _ & (l & t0 & r0 & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 j0 Nd j0 Rj eq_refl).
      - destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C j0 ltac:(rewrite E; left; reflexivity)) as (id & b & o & Hid & Hs & Lc).
        assert (Lc' : Mem.load Mint32 mh pool (j0 * OW.OSZ + OW.O_CMD) = Some (Vptr b o)).
        { rewrite <- Lc. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug (VS _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
          split; [ exact (NE _ _ _ _ Hp Hbcc eq_refl) | ]. intros (_ & Hz). clear - Hi Hz Hj0 Hkc Njc. unfold OW.O_CMD, OW.O_STK, OW.OSZ in *. lia. }
        unfold OW.runs, OW.ld32, OW.sym_is in Kr. rewrite OW.CM.load_eq, Lc' in Kr. destruct (Genv.find_symbol G OW.HSTARS) as [bh |] eqn:Sh; [ | discriminate Kr ].
        apply Pos.eqb_eq in Kr. subst bh. assert (Eh : OW.HSTARS = id) by exact (Genv.genv_vars_inj _ _ _ Sh Hs). subst id.
        exact (PollKeep.not_in_of_existsb _ _ hs_n12 Hid). }
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk0) as U0r.
    assert (Rcl : forall o, L <= o < L + 4 -> Mem.perm m pool o Cur Readable)
      by exact (proj1 (Mem.load_valid_access _ _ _ _ _ (proj2 D))).
    assert (REG : forall i, L <= i < L + 4 -> ObjAlloc.AKEEP pool la fl bpg pool i /\ ObjCreate.KP pool (k * OW.OSZ) pool i /\ ~ LsContract.gblk G UnloadObj.ws_u pool).
    { intros i Hi.
      unfold ObjAlloc.AKEEP, ObjAlloc.Gkeep, ObjAlloc.GCELL, ObjAlloc.RCELL, ObjCreate.KP.
      split; [ split | split; [ right; clear - Hi Hj0 Hk Nkj; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia | exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)) ] ].
      - intros [(_ & j & Hj & K) | (K & _)]; [ clear - K Hj Hi Hj0; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia | exact (Npb K) ].
      - intros [(_ & j & Hj & K) | [K | K]]; [ clear - K Hj Hi Hj0; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia | exact (Npl K) | exact (Npf K) ]. }
    assert (Lc1 : Mem.load Mint32 m1 pool L = Some (Vint c1))
      by (rewrite <- (proj2 D); exact (Mem.load_unchanged_on_1 _ _ _ Mint32 pool L U0r Vpm REG)).
    assert (Pm1 : Ple (Mem.nextblock m) (Mem.nextblock m1) /\ forall b o p q, Plt b (Mem.nextblock m) -> (Mem.perm m b o p q <-> Mem.perm m1 b o p q)).
    { destruct Tk0 as [(_ & -> & _) | (_ & _ & (l & t0 & r0 & _ & _ & Hun & _))]; [ split; [ apply Ple_refl | intros; apply iff_refl ] | ].
      pose proof (UnloadPc.PS_uo lp H12 m _ t0 m1 r0 Hun) as (NB & PP & _). exact (conj NB PP). }
    destruct (d_ex _ _ _ _ m mh m1 D (fun o _ => proj1 (proj2 Pm1 pool o Cur Writable Vpm)) Lc1) as (m1h & D1).
    assert (RGN : forall i, L <= i < L + 4 -> ObjAlloc.AKEEP pool la fl bpg pool i /\ ObjCreate.KP pool (k * OW.OSZ) pool i).
    { intros i Hi. unfold ObjAlloc.AKEEP, ObjAlloc.Gkeep, ObjAlloc.GCELL, ObjAlloc.RCELL, ObjCreate.KP.
      split; [ split | right; clear - Hi Hj0 Hk Nkj; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia ].
      - intros [(_ & j & Hj & K) | (K & _)]; [ clear - K Hj Hi Hj0; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia | exact (Npb K) ].
      - intros [(_ & j & Hj & K) | [K | K]]; [ clear - K Hj Hi Hj0; unfold OW.O_NEXT, OW.O_PREV, OW.G_PREV, OW.G_CHILD, OW.OSZ, OW.O_HSCOUNT, RAW_OFF in *; lia | exact (Npl K) | exact (Npf K) ]. }
    assert (Lc2 : Mem.load Mint32 m' pool L = Some (Vint c1)).
    { rewrite <- Lc1. exact (Mem.load_unchanged_on_1 _ _ _ Mint32 pool L Ur (Plt_Ple_trans _ _ _ Vpm (proj1 Pm1)) RGN). }
    assert (HNr : forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S mh -> SpawnNv.NI S m m').
    { intros S HS HSs HRCh.
      assert (HRC : SpawnNv.RC lp S m).
      { destruct HRCh as ((V7 & R7) & Cu7). split; [ split | ].
        - intros b Hb7. unfold Mem.valid_block. rewrite <- Nbm. exact (V7 b Hb7).
        - intros b o b' o' Hb7 Lx. apply (R7 b o b' o' Hb7). cbn [Mem.loadv] in *. destruct (peq b pool) as [-> | Nb]; [ | rewrite (d_ld _ _ _ _ _ _ D) by (left; exact Nb); exact Lx ].
          destruct (Z.eq_dec (Ptrofs.unsigned o) L) as [E | N]; [ rewrite E, (proj2 D) in Lx; discriminate Lx | ].
          rewrite (d_ld _ _ _ _ _ _ D); [ exact Lx | right ]. destruct (Mem.load_valid_access _ _ _ _ _ Lx) as (_ & (q & Eq)). cbn [size_chunk align_chunk] in *.
          clear - Eq N. unfold OW.O_HSCOUNT, RAW_OFF, OW.OSZ in *. lia.
        - intros b Sb. destruct (Cu7 b Sb) as (P7 & Q7). split; [ rewrite <- Nbm; exact P7 | ].
          intros v Lv. apply Q7. rewrite (d_ld _ _ _ _ _ _ D); [ exact Lv | left; exact (NE _ _ _ _ Sb Hp eq_refl) ]. }
      destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as (bf & Sf & Ff).
      refine (proj1 (SpawnNv.s2_spawn lp H12 S HS bf _ Sf Ff m m _ t m' vr Hev _ HRC (SpawnNv.NI_refl S m))).
      constructor; [ | constructor; [ | constructor; [ | constructor ] ] ]; intros b o E; try discriminate E; injection E as <- _.
      - apply (proj2 (proj1 HRCh) go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
        exact (HS BS._gCurrentObject go ltac:(vm_compute; reflexivity) Hgo).
      - apply HSs. exists c. exact (conj Hcv Hbsc). }
    destruct (d_ex _ _ _ _ m1 m1h m' D1 (fun o Ho => proj1 (Mem.unchanged_on_perm _ _ _ Ur pool o Cur Writable (RGN o Ho) (Plt_Ple_trans _ _ _ Vpm (proj1 Pm1)))) Lc2) as (mh' & D').
    assert (U : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z) m1h mh')
      by exact (d_un _ _ _ _ _ _ _ _ _ D1 D' Ur).
    assert (R1 := TR _ _ _ (d_un1 _ _ _ _ _ _ D') R1'). assert (F1 := TF _ _ _ (d_un1 _ _ _ _ _ _ D') F1'). assert (G1 := TG _ _ (d_un1 _ _ _ _ _ _ D') G1').
    assert (Tk : took_w lp pool la fl bpg mh rs fs m1h rs1 k fs1).
    { destruct Tk0 as [(E1 & E2 & E3) | (E1 & E2 & (l & t0 & r0 & X1 & X2 & _ & X4 & X5 & X6 & X7 & X8 & X9))]; [ left | right ].
      - split; [ exact E1 | split; [ | exact E3 ] ]. subst m1. pose proof (proj1 D1) as Q. rewrite (proj1 D) in Q. injection Q as <-. reflexivity.
      - split; [ exact E1 | split; [ exact E2 | ] ]. exists l. pose proof (d_un1 _ _ _ _ _ _ D1) as V1.
        split; [ exact X1 | split; [ exact X2 | split ] ].
        { rewrite Nbm, (d_nb _ _ _ _ _ _ D1). split; [ exact (proj1 Pm1) | ]. intros b o p q V. rewrite (d_perm _ _ _ _ _ _ D), (d_perm _ _ _ _ _ _ D1). exact (proj2 Pm1 b o p q V). }
        split; [ exact (TR _ _ _ V1 X4) | split; [ exact (TF _ _ _ V1 X5) | split; [ exact (TG _ _ V1 X6) | split ] ] ].
        { apply (TA m1 m1h); [ intros ch x z Nx; apply (d_ld _ _ _ _ _ _ D1); left; exact Nx | exact X7 ]. }
        split; [ | exact (d_un _ _ _ _ _ _ _ _ _ D D1 X9) ].
        rewrite (d_ld _ _ _ _ _ _ D1); [ exact X8 | right ]. clear - Nkj. unfold OW.O_FLAGS, OW.O_HSCOUNT, RAW_OFF, OW.OSZ. cbn [size_chunk]. lia. }
    (* the running slot is listed, and not in ring 12 *)
    assert (Hin : In kc (concat rs)) by exact (HXr g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (R12 : ~ In (v_s st0) ObjCensus.live12 -> ~ In kc (nth 12%nat rs [])).
    { intros N12' H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12'. exact (N12' Hid). }
    assert (Nk : k <> kc).
    { intros ->. destruct Tk as [(E & _) | (Ef & _ & (l & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 kc Nd kc Hin eq_refl).
      - apply (R12 N12). rewrite E. left. reflexivity. }
    destruct (SR.cells_spawned m' pool k kp bsc _ Hkp (SR.sc_cells _ _ _) HF) as (Hsp0 & Hav0).
    assert (LK : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> Mem.load ch mh' pool (k * OW.OSZ + d) = Mem.load ch m' pool (k * OW.OSZ + d)).
    { intros ch d A1 A2. apply (d_ld _ _ _ _ _ _ D'). right. clear - A1 A2 Nkj. unfold OW.O_HSCOUNT, RAW_OFF, OW.OSZ. lia. }
    assert (Hsp : SpawnOw.spawned pool mh' k bsc).
    { unfold SpawnOw.spawned. rewrite !LK by (unfold OW.O_CMD, OW.O_SIDX, OW.O_BHV, O_INTERACT_TYPE, OW.O_RTYPE, OW.O_NCOLL, OW.O_PARENT, RAW_OFF; cbn [size_chunk]; lia). exact Hsp0. }
    assert (Hav : forall a, In a OW.ANGV -> Mem.load Mint32 mh' pool (k * OW.OSZ + (136 + 4 * a)) = Some (Vint Int.zero)).
    { intros a Ha. rewrite LK; [ exact (Hav0 a Ha) | .. ]; unfold OW.ANGV in Ha; cbn [In] in Ha; cbn [size_chunk]; lia. }
    assert (Hws2 : SR.ws_ok2 SR.ws2 = true) by (vm_compute; reflexivity).
    assert (U' : Mem.unchanged_on (SR.KW lp pool la fl bpg SR.ws2 k) m1h mh').
    { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (A1 & A2 & _) _. exact (conj A1 A2). }
    assert (Hsc : exists b o, BhvStep.scr_b lp b /\ Mem.load Mint32 mh bcc 0 = Some (Vptr b o)).
    { destruct HV as ((bs & Hbs & Lcur) & _). exists bs, (Ptrofs.repr (4 * Z.of_nat (v_i st))).
      split; [ exact (BhvStep.scr_b_st lp st bs Hst Hbs) | exact Lcur ]. }
    assert (HN : forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S mh -> SpawnNv.NI S mh mh')
      by (intros S HS HSs HRC; exact (d_ni _ _ _ _ S _ _ _ _ D D' (HNr S HS HSs HRC))).
    pose proof (d_un _ _ _ _ _ _ _ _ _ D D1 U0r) as U0.
    destruct (took_ghost_w lp bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs pool bcc la fl bpg kc
                Hp Hbcc Hl Hf Hb Hkc SR.ws2 SpawnPc.ws2_ok Hws2 (or_introl eq_refl) ltac:(vm_compute; reflexivity)
                g mh m1h mh' HP (Ple_trans _ _ _ Hgn Hn) Ug NV Hsc HN
                rs fs rs1 k fs1 (Z.to_nat (ObjMake.bhv_list w)) c bsc Tk U0 U' Rm Fm Nk Hk ltac:(change OW.NLIST with 13%nat; lia) Hcls Hbsc
                (fun E => Fr mh la fl rs k fs1 HJ Hl Hf Rm (eq_trans Fm (f_equal Some E))) R1 F1 G1 Hsp Hav)
      as (g1 & HP1 & En & U1 & NV1 & Uw & KX).
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ ~ LsContract.gblk G UnloadObj.ws_u b) mh mh').
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 A2) ]. }
    (* cells of another slot *)
    assert (LE : forall ch j d, 0 <= j < OW.NSLOT -> j <> k -> (20 <= d /\ d + size_chunk ch <= 96) \/ (104 <= d /\ d + size_chunk ch <= 608) ->
              Mem.load ch mh' pool (j * OW.OSZ + d) = Mem.load ch mh pool (j * OW.OSZ + d)).
    { intros ch j d Hj Njk D12.
      assert (Vp : Mem.valid_block mh pool) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hp) (Ple_trans _ _ _ Hgn Hn)).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc Vp). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (NE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (NE _ _ _ _ Hp Hl eq_refl K) | exact (NE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    assert (LS : forall ch j d v, 0 <= j < OW.NSLOT -> j <> k -> 460 <= d -> d + size_chunk ch <= 524 ->
              Mem.load ch mh pool (j * OW.OSZ + d) = Some v -> Mem.load ch mh' pool (j * OW.OSZ + d) = Some v)
      by (intros ch j d v Hj Njk DA DB Lq; rewrite (LE ch j d Hj Njk); [ exact Lq | right; lia ]).
    assert (LG : forall id x ch z v, Genv.find_symbol G id = Some x -> x <> pool -> x <> la -> x <> fl -> x <> bpg ->
              ~ LsContract.gblk G UnloadObj.ws_u x -> Mem.load ch mh x z = Some v -> Mem.load ch mh' x z = Some v).
    { intros id x ch z v Hs N1 N2 N3 N4 N5 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Uc); [ | exact L ]. intros i _.
      split; [ split | split; [ left; exact N1 | exact N5 ] ].
      - intros [(K & _) | (K & _)]; [ exact (N1 K) | exact (N4 K) ].
      - intros [(K & _) | [K | K]]; [ exact (N1 K) | exact (N2 K) | exact (N3 K) ]. }
    assert (Len : (Z.to_nat (ObjMake.bhv_list w) < List.length rs1)%nat).
    { pose proof (proj1 (proj1 (ObjRing.rings_iff pool mh la rs (NE _ _ _ _ Hp Hl eq_refl)) Rm)) as E.
      assert (E1 : List.length rs1 = OW.NLIST).
      { destruct Tk as [(_ & _ & ->) | (_ & _ & (l & _ & -> & _))]; [ exact E | rewrite ObjRing.upd_length; exact E ]. }
      rewrite E1. change OW.NLIST with 13%nat. lia. }
    assert (Ink : forall i, In i (concat rs) -> i <> k -> In i (concat (ObjRing.upd rs1 (Z.to_nat (ObjMake.bhv_list w)) (nth (Z.to_nat (ObjMake.bhv_list w)) rs1 [] ++ [k])))).
    { intros i Ii Nik. apply NS.in_upd; [ | intros I'; apply in_or_app; left; exact I' ].
      destruct Tk as [(_ & _ & ->) | (_ & _ & (l & E12 & -> & _))]; [ exact Ii | ].
      apply NS.in_upd; [ exact Ii | ]. intros I'. rewrite E12 in I'. destruct I' as [E | I']; [ exfalso; exact (Nik (eq_sym E)) | exact I' ]. }
    exists mh'. split; [ exact D' | ].
    split; [ | split; [ | split; [ | split ] ] ].
    - split; [ exact (Ple_trans _ _ _ Hn (Mem.unchanged_on_nextblock _ _ _ Uc)) | split; [ | split ] ].
      + unfold BhvStep.cur in *.
        apply (LG _ go _ _ _ Hgo (NE _ _ _ _ Hgo Hp eq_refl) (NE _ _ _ _ Hgo Hl eq_refl) (NE _ _ _ _ Hgo Hf eq_refl) (NE _ _ _ _ Hgo Hb eq_refl)
                 (UnloadObj.gblk_not G UnloadObj.ws_u _ go Hgo ltac:(vm_compute; reflexivity)) Hcu).
      + destruct HV as ((b & Hbb & L) & L2 & K). split; [ | split ].
        * exists b. split; [ exact Hbb | ].
          apply (LG _ bcc _ _ _ Hbcc (NE _ _ _ _ Hbcc Hp eq_refl) (NE _ _ _ _ Hbcc Hl eq_refl) (NE _ _ _ _ Hbcc Hf eq_refl)
                   (NE _ _ _ _ Hbcc Hb eq_refl) (UnloadObj.gblk_not G UnloadObj.ws_u _ bcc Hbcc ltac:(vm_compute; reflexivity)) L).
        * apply (LS Mint32 kc OW.O_SIDX _ Hkc (fun E => Nk (eq_sym E))); [ .. | exact L2 ]; unfold OW.O_SIDX; cbn [size_chunk]; lia.
        * intros n f Hfn. specialize (K n f Hfn).
          pose proof (PollKeep.vm_depth st Hst) as Dp. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hfn; discriminate)) as Dp1.
          assert (Ez : Mem.load Mint32 mh' pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))
                       = Mem.load Mint32 mh pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))).
          { rewrite <- !Z.add_assoc. apply (LE Mint32 kc _ Hkc (fun E => Nk (eq_sym E))); right; unfold OW.O_STK; cbn [size_chunk]; lia. }
          rewrite Ez. exact K.
      + exists g1. split; [ | split; [ rewrite En; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split; [ | exact (KX X HXs HX) ] ].
        apply (HVo g g1); [ | exact HVg ].
        apply (Mem.unchanged_on_implies _ _ _ _ Uw). intros b o (E & R) _. split; [ exact E | ]. unfold OW.O_CMD in R. lia.
    - split.
      + unfold OW.runs, OW.ld32 in *. rewrite !OW.CM.load_eq in *. rewrite (LE Mint32 j0 OW.O_CMD Hj0 Nkj ltac:(right; unfold OW.O_CMD; cbn [size_chunk]; lia)). exact Kr.
      + intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-. exact (Ink j0 Rj Nkj).
    - intros i ch d [-> | ->] Hd; [ exact (LE ch kc d Hkc (fun E => Nk (eq_sym E)) Hd) | exact (LE ch j0 d Hj0 Nkj Hd) ].
    - intros o Ho. rewrite (Mem.unchanged_on_contents _ _ _ Ur pool o (RGN o Ho)).
      + exact (Mem.unchanged_on_contents _ _ _ U0r pool o (REG o Ho) (Rcl o Ho)).
      + exact (proj1 (proj2 Pm1 pool o Cur Readable Vpm) (Rcl o Ho)).
    - exists k. split; [ exact Ev | split; [ | split; [ exact (not_eq_sym Nkj) | ] ] ].
      + split; [ exact Hk | split; [ exact Nk | split ] ].
        * exists c, bsc. destruct Hsp as (L1 & L2 & _). exact (conj (proj1 (NS.kidc_kidf c Kid)) (conj Hbsc (conj L1 L2))).
        * intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
          apply (NS.in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
      + intros j (Hj & Njc' & (c' & b' & Lc & Sc & L1 & L2) & Rjj).
        destruct (Z.eq_dec j k) as [-> | Njk].
        * split; [ exact Hk | split; [ exact Nk | split ] ].
          -- exists c, bsc. destruct Hsp as (K1 & K2 & _). exact (conj (proj1 (NS.kidc_kidf c Kid)) (conj Hbsc (conj K1 K2))).
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             apply (NS.in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
        * split; [ exact Hj | split; [ exact Njc' | split ] ].
          -- exists c', b'. split; [ exact Lc | split; [ exact Sc | split ] ];
               (apply LS; [ exact Hj | exact Njk | .. | first [ exact L1 | exact L2 ] ]); unfold OW.O_CMD, OW.O_SIDX; cbn [size_chunk]; lia.
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             exact (Ink j (Rjj la rs Hl Rm) Njk).
  Qed.
End STEP.
