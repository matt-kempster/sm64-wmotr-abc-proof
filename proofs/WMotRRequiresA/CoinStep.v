(* CoinStep.v -- steps of a memory with an explicit ghost (JSg), while one counter cell of slot j0 may be ahead (CoinDelay.Dl).
     d_put      a store away from the counter, on the memory and on the one set back
     jsg_low    a change off the blocks below nb0
     jsg_put    a store the ghost follows by a fact about that one store (StarKeep.mid_ok) *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld PollKeep ClearKeep BhvStep ObjInv ObjRows SpawnRow StepFree PostKeep NativeSpawn NvTab.
From SM64.Proofs.WMotRRequiresA Require StarKeep CoinDelay.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module SK := StarKeep.
Module NS := NativeSpawn.
Module SR := SpawnRow.
Module CD := CoinDelay.

(* the same memory, but for the closed parts *)
Definition eqm (a b : mem) : Prop := Mem.nextblock b = Mem.nextblock a /\ (forall x o k p, Mem.perm b x o k p <-> Mem.perm a x o k p)
  /\ forall x o, ZMap.get o ((Mem.mem_contents b) !! x) = ZMap.get o ((Mem.mem_contents a) !! x).
Lemma eqm_sym : forall a b, eqm a b -> eqm b a.
Proof. intros a b (A & B & C). split; [ exact (eq_sym A) | split; [ intros; apply iff_sym, B | intros; symmetry; apply C ] ]. Qed.
Lemma eqm_un : forall (P : block -> Z -> Prop) a b, eqm a b -> Mem.unchanged_on P a b.
Proof. intros P a b (A & B & C). constructor; [ rewrite A; apply Ple_refl | intros; apply iff_sym, B | intros; apply C ]. Qed.
Lemma st_get : forall ch m b z v m1 x o, Mem.store ch m b z v = Some m1 -> ~ (x = b /\ z <= o < z + size_chunk ch) ->
  ZMap.get o ((Mem.mem_contents m1) !! x) = ZMap.get o ((Mem.mem_contents m) !! x).
Proof.
  intros ch m b z v m1 x o S N. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), PMap.gsspec. destruct (peq x b) as [-> | Nb]; [ | reflexivity ].
  apply Mem.setN_outside. rewrite encode_val_length, <- size_chunk_conv. destruct (zlt o z); [ left; assumption | right ].
  destruct (zle (z + size_chunk ch) o); [ lia | exfalso; apply N; split; [ reflexivity | lia ] ].
Qed.
Lemma st_in : forall ch m m' b z v m1 m1' o, Mem.store ch m b z v = Some m1 -> Mem.store ch m' b z v = Some m1' -> z <= o < z + size_chunk ch ->
  ZMap.get o ((Mem.mem_contents m1) !! b) = ZMap.get o ((Mem.mem_contents m1') !! b).
Proof.
  intros ch m m' b z v m1 m1' o S S' H. rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), (Mem.store_mem_contents _ _ _ _ _ _ S'), !PMap.gss.
  apply CD.setN_same. rewrite encode_val_length, <- size_chunk_conv. exact H.
Qed.
Lemma st_perm : forall ch m b z v m1, Mem.store ch m b z v = Some m1 -> forall x o k p, Mem.perm m1 x o k p <-> Mem.perm m x o k p.
Proof. intros ch m b z v m1 S x o k p. split; [ exact (Mem.perm_store_2 _ _ _ _ _ _ S x o k p) | exact (Mem.perm_store_1 _ _ _ _ _ _ S x o k p) ]. Qed.
Lemma st_dec : forall (x b : block) (o z n : Z), {x = b /\ z <= o < z + n} + {~ (x = b /\ z <= o < z + n)}.
Proof.
  intros x b o z n. destruct (peq x b) as [E |]; [ | right; intros (E & _); contradiction ].
  destruct (zle z o); [ destruct (zlt o (z + n)); [ left; split; [ exact E | lia ] | right; lia ] | right; lia ].
Qed.

Section DPUT.
  Variables (pool : block) (L : Z) (c0 c1 : int).
  Notation Dl := (CD.Dl pool L c0 c1).
  Lemma d_put : forall m mh ch b z v m1, Dl m mh -> b <> pool \/ z + size_chunk ch <= L \/ L + 4 <= z -> Mem.store ch m b z v = Some m1 ->
    exists mh1 mh2, Dl m1 mh1 /\ Mem.store ch mh b z v = Some mh2 /\ eqm mh2 mh1.
  Proof.
    intros m mh ch b z v m1 D N S. pose proof D as (Sd & Ld).
    destruct (CD.d_ex pool L c0 c1 m mh m1 D (fun o _ => proj2 (st_perm _ _ _ _ _ _ S pool o Cur Writable))) as (mh1 & D1).
    { rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Ld | ]. cbn [size_chunk]. destruct N as [N | [N | N]]; [ left; congruence | right; right; exact N | right; left; exact N ]. }
    destruct (Mem.store_valid_access_3 _ _ _ _ _ _ S) as (R & Al).
    destruct (Mem.valid_access_store mh ch b z v) as (mh2 & S2);
      [ split; [ intros o Ho; exact (proj2 (st_perm _ _ _ _ _ _ Sd b o Cur Writable) (R o Ho)) | exact Al ] | ].
    exists mh1, mh2. split; [ exact D1 | split; [ exact S2 | split; [ | split ] ] ].
    - rewrite (CD.d_nb _ _ _ _ _ _ D1), (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S). symmetry. exact (CD.d_nb _ _ _ _ _ _ D).
    - intros x o k p. rewrite (CD.d_perm _ _ _ _ _ _ D1), (st_perm _ _ _ _ _ _ S), (st_perm _ _ _ _ _ _ S2), (CD.d_perm _ _ _ _ _ _ D). apply iff_refl.
    - intros x o. destruct (CD.nl_dec pool L x o) as [I | I].
      + rewrite (CD.d_ct _ _ _ _ _ _ _ _ x o D D1 I). symmetry. apply (st_get _ _ _ _ _ _ x o S2). destruct I as (-> & I). intros (E & H). subst b. destruct N as [N | N]; [ exact (N eq_refl) | lia ].
      + rewrite (CD.d_off _ _ _ _ _ _ D1 x o I). destruct (st_dec x b o z (size_chunk ch)) as [(-> & H) | H].
        * exact (st_in _ _ _ _ _ _ _ _ o S S2 H).
        * rewrite (st_get _ _ _ _ _ _ x o S H), (st_get _ _ _ _ _ _ x o S2 H). symmetry. exact (CD.d_off _ _ _ _ _ _ D x o I).
  Qed.
End DPUT.

Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (k : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hk : 0 <= k < OW.NSLOT.
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst0 : exists s, s = st0 /\ In s vm_tab.
  Hypothesis Hst : exists s, s = st /\ In s vm_tab.
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Notation oc := (k * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc k st0 nb0 X st).
  Notation CH := (NS.CH lp pool k).
  Notation mid_ok := (SK.mid_ok lp bm bc0 oc0 SafeB pool).
  Definition JSg (g m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ BhvStep.cur go pool oc m /\ BhvStep.vmc G bcc pool oc m st
    /\ (Pobjc g /\ Vo g st0 /\ X g) /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Lemma js_g : forall m, JS m <-> exists g, JSg g m.
  Proof using Type.
    intros m. split; [ intros (A & B & C & g & D); exists g; exact (conj A (conj B (conj C D))) | intros (g & A & B & C & D); exact (conj A (conj B (conj C (ex_intro _ g D)))) ].
  Qed.

  Lemma sneq : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 -> Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.
  Lemma vsg : forall g m id x, JSg g m -> Genv.find_symbol G id = Some x -> Mem.valid_block g x.
  Proof using Type. intros g m id x (_ & _ & _ & (HP & _) & _) Hs. exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs). Qed.
  (* the ghost's cells *)
  Lemma gl_pool : forall g m ch j d, JSg g m -> 0 <= d -> d + size_chunk ch <= 608 -> (j <> k \/ d + size_chunk ch <= 460 \/ 502 <= d) ->
    Mem.load ch m pool (j * OW.OSZ + d) = Mem.load ch g pool (j * OW.OSZ + d).
  Proof using Hp Hbcc.
    intros g m ch j d HJ. pose proof HJ as (_ & _ & _ & _ & _ & U & _). exact (SR.tslot lp pool bcc k Hp Hbcc g m U (fun id x Hs => vsg g m id x HJ Hs) ch j d).
  Qed.
  Lemma gl_rings : forall g m la, JSg g m -> Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = OW.rings g pool la.
  Proof using Hp Hbcc.
    intros g m la HJ Sl. pose proof HJ as (_ & _ & _ & _ & _ & U & _). exact (SR.t_rings lp pool bcc la k Hp Hbcc Sl g m U (fun id x Hs => vsg g m id x HJ Hs)).
  Qed.

  Lemma jsg_low : forall g m m1, JSg g m -> Mem.unchanged_on (fun b _ => Plt b nb0) m m1 -> JSg g m1 /\ forall j, CH j m -> CH j m1.
  Proof using Hp Hgo Hbcc.
    intros g m m1 HJ U1. pose proof HJ as (Hn & Hcu & HV & (HP & HVg & HX) & Hgn & Ug & (PB & NC)).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Plt x nb0) by (intros id x Hs; exact (Plt_Ple_trans _ _ _ (vsg g m id x HJ Hs) Hgn)).
    assert (LD : forall id x ch z v, Genv.find_symbol G id = Some x -> Mem.load ch m x z = Some v -> Mem.load ch m1 x z = Some v)
      by (intros id x ch z v Hs L; apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U1); [ intros i _; exact (VS _ _ Hs) | exact L ]).
    assert (U2 : Mem.unchanged_on Pfr g m1).
    { constructor.
      - exact (Ple_trans _ _ _ (Mem.unchanged_on_nextblock _ _ _ Ug) (Mem.unchanged_on_nextblock _ _ _ U1)).
      - intros b o kd p Pb Vb. pose proof (Plt_Ple_trans _ _ _ Vb Hgn) as Lb.
        rewrite (Mem.unchanged_on_perm _ _ _ Ug b o kd p Pb Vb). exact (Mem.unchanged_on_perm _ _ _ U1 b o kd p Lb (Plt_Ple_trans _ _ _ Lb Hn)).
      - intros b o Pb Pe. pose proof (Mem.perm_valid_block _ _ _ _ _ Pe) as Vb. pose proof (Plt_Ple_trans _ _ _ Vb Hgn) as Lb.
        rewrite (Mem.unchanged_on_contents _ _ _ U1 b o Lb (proj1 (Mem.unchanged_on_perm _ _ _ Ug b o Cur Readable Pb Vb) Pe)).
        exact (Mem.unchanged_on_contents _ _ _ Ug b o Pb Pe). }
    assert (PM : forall b o kd p, Plt b (Mem.nextblock g) -> (Mem.perm m b o kd p <-> Mem.perm m1 b o kd p)).
    { intros b o kd p V. pose proof (Plt_Ple_trans _ _ _ V Hgn) as Lb. exact (Mem.unchanged_on_perm _ _ _ U1 b o kd p Lb (Plt_Ple_trans _ _ _ Lb Hn)). }
    assert (NV1 : BhvStep.nvB (BhvStep.scr_b lp) g m1).
    { split.
      - intros b o kd p V. rewrite <- (PM b o kd p V). exact (PB b o kd p V).
      - intros b o V Pe. pose proof (proj2 (PM b o Cur Readable V) Pe) as Pm.
        rewrite (Mem.unchanged_on_contents _ _ _ U1 b o (Plt_Ple_trans _ _ _ V Hgn) Pm). exact (NC b o V Pm). }
    split.
    - split; [ exact (Ple_trans _ _ _ Hn (Mem.unchanged_on_nextblock _ _ _ U1)) | split; [ exact (LD _ _ _ _ _ Hgo Hcu) | split ] ].
      + destruct HV as ((bb & Hbb & L) & L2 & K). split; [ exists bb; exact (conj Hbb (LD _ _ _ _ _ Hbcc L)) | split; [ exact (LD _ _ _ _ _ Hp L2) | ] ].
        intros n f Hf. pose proof (K n f Hf) as Q.
        match type of Q with OW.frame_ok _ _ (Mem.load Mint32 m pool ?z) => destruct (Mem.load Mint32 m pool z) as [vf |] eqn:Lf end.
        * rewrite (LD _ _ _ _ _ Hp Lf). exact Q.
        * exfalso. unfold OW.frame_ok in Q. destruct f; [ destruct Q as (? & _ & E); discriminate E | destruct Q as (? & E); discriminate E ].
      + exact (conj (conj HP (conj HVg HX)) (conj Hgn (conj U2 NV1))).
    - assert (VSg : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x) by (intros id x Hs; exact (vsg g m id x HJ Hs)).
      intros i (Hi & Ni & (c & bs & Kid & Hbs & L1 & L2) & Ri). split; [ exact Hi | split; [ exact Ni | split ] ].
      + exists c, bs. exact (conj Kid (conj Hbs (conj (LD _ _ _ _ _ Hp L1) (LD _ _ _ _ _ Hp L2)))).
      + intros la' rs' Sl R. apply (Ri la' rs' Sl). rewrite <- R.
        rewrite (SR.t_rings lp pool bcc la' k Hp Hbcc Sl g m Ug VSg), (SR.t_rings lp pool bcc la' k Hp Hbcc Sl g m1 U2 VSg). reflexivity.
  Qed.

  (* where a store may go: off the VM cells of a slot, or another symbol's block *)
  Definition place (ch : memory_chunk) (b : block) (z : Z) : Prop :=
    (b = pool /\ exists j d, 0 <= j < OW.NSLOT /\ z = j * OW.OSZ + d /\ 0 <= d /\ d + size_chunk ch <= 608 /\ (d + size_chunk ch <= 460 \/ 504 <= d))
    \/ (b <> pool /\ b <> go /\ b <> bcc /\ exists id, Genv.find_symbol G id = Some b).
  Definition placev (g : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
    (b = pool /\ exists j d, 0 <= j < OW.NSLOT /\ z = j * OW.OSZ + d /\ 0 <= d /\ d + size_chunk ch <= 608 /\ (d + size_chunk ch <= 460 \/ 504 <= d))
    \/ (b <> pool /\ b <> go /\ b <> bcc /\ Mem.valid_block g b).
  Theorem jsg_putv : forall g m ch b z v m1, JSg g m -> placev g ch b z ->
    (forall g1, Mem.store ch g b z v = Some g1 -> mid_ok g g1) -> Mem.store ch m b z v = Some m1 ->
    exists g1, Mem.store ch g b z v = Some g1 /\ JSg g1 m1 /\ forall j, CH j m -> CH j m1.
  Proof using All.
    intros g m ch b z v m1 HJ HW KG S. pose proof HJ as (Hn & Hcu & HV & (HP & HVg & HX) & Hgn & Ug & NV).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x) by (intros id x Hs; exact (vsg g m id x HJ Hs)).
    assert (Npg : pool <> go) by exact (sneq _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)).
    assert (Npb : pool <> bcc) by exact (sneq _ _ _ _ Hp Hbcc ltac:(vm_compute; reflexivity)).
    assert (Hv : Mem.valid_block g b) by (destruct HW as [(-> & _) | (_ & _ & _ & V)]; [ exact (VS _ _ Hp) | exact V ]).
    destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 Ug NV Hv S) as (g1 & Sg & U1 & NV1).
    pose proof (Mem.nextblock_store _ _ _ _ _ _ Sg) as NB.
    destruct (KG g1 Sg) as (HP1 & Rng & Cmd & Tsa & Sfr).
    assert (LP : forall j' d', 0 <= j' < OW.NSLOT -> 460 <= d' -> d' + 4 <= 504 ->
              Mem.load Mint32 m1 pool (j' * OW.OSZ + d') = Mem.load Mint32 m pool (j' * OW.OSZ + d')).
    { intros j' d' Hj' D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ S).
      destruct HW as [(-> & j1 & d & Hj1 & -> & E1 & E2 & E4) | (N & _)]; [ right | left; exact (not_eq_sym N) ]. cbn [size_chunk]. unfold OW.OSZ in *. lia. }
    assert (Ngo : go <> b) by (destruct HW as [(-> & _) | (_ & N & _)]; [ exact (not_eq_sym Npg) | exact (not_eq_sym N) ]).
    assert (Nbc : bcc <> b) by (destruct HW as [(-> & _) | (_ & _ & N & _)]; [ exact (not_eq_sym Npb) | exact (not_eq_sym N) ]).
    exists g1. split; [ exact Sg | ].
    assert (JG : JSg g1 m1).
    { split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
      + unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hcu | left; exact Ngo ].
      + destruct HV as ((bb & Hbb & L) & L2 & K). split; [ | split ].
        * exists bb. split; [ exact Hbb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left; exact Nbc ].
        * rewrite LP; [ exact L2 | exact Hk | unfold OW.O_SIDX; lia .. ].
        * intros n f Hf. assert (D : (List.length (v_k st) <= 8)%nat) by (destruct Hst as (s & <- & I); exact (PollKeep.vm_depth s I)).
          pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
          rewrite <- !Z.add_assoc. rewrite LP; [ | exact Hk | unfold OW.O_STK; lia .. ]. rewrite !Z.add_assoc. exact (K n f Hf).
      + split; [ | split; [ rewrite NB; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split; [ | exact (HXt g g1 HP HP1 Rng Cmd Tsa Sfr HX) ] ].
        apply (PostKeep.vo_un lp pool oc g g1 st0); [ destruct Hst0 as (s & <- & I); exact (PollKeep.vm_depth s I) | | exact HVg ].
        apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H).
        destruct HW as [(_ & j1 & d & Hj1 & -> & E1 & E2 & E4) | (N & _)]; [ | exact (N E) ]. unfold OW.O_CMD, OW.OSZ in *. lia. }
    split; [ exact JG | ].
    intros i (Hi & Ni & (c & bs & Kid & Hbs & L1 & L2) & Ri). split; [ exact Hi | split; [ exact Ni | split ] ].
    - exists c, bs. split; [ exact Kid | split; [ exact Hbs | ] ]. rewrite !LP by first [ exact Hi | unfold OW.O_CMD, OW.O_SIDX; lia ]. exact (conj L1 L2).
    - intros la' rs' Sl R. apply (Ri la' rs' Sl). rewrite (gl_rings g m la' HJ Sl), <- (Rng la' Sl), <- R. symmetry. exact (gl_rings g1 m1 la' JG Sl).
  Qed.
  Theorem jsg_put : forall g m ch b z v m1, JSg g m -> place ch b z ->
    (forall g1, Mem.store ch g b z v = Some g1 -> mid_ok g g1) -> Mem.store ch m b z v = Some m1 ->
    exists g1, Mem.store ch g b z v = Some g1 /\ JSg g1 m1 /\ forall j, CH j m -> CH j m1.
  Proof using All.
    intros g m ch b z v m1 HJ HW. apply (jsg_putv g m ch b z v m1 HJ).
    destruct HW as [HW | (A & B & C & (id & Hs))]; [ left; exact HW | right; exact (conj A (conj B (conj C (vsg g m id b HJ Hs)))) ].
  Qed.
End STEP.
