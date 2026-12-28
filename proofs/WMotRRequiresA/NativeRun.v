(* ======================================================================= *)
(* NativeRun.v -- the natives that spawn, cleared in bulk (GOAL 2 objects).  *)
(* A checker walks a native's generated body, and its callees' bodies, and   *)
(* accepts only runs whose steps all keep the ghost (NativeSpawn.JS):        *)
(*   - a store at a constant offset into the running slot or a slot this     *)
(*     native spawned, off obj_w's cells (okd), no pointer (put);            *)
(*   - a store into the random seed;                                         *)
(*   - spawn_object with the running or a spawned slot as parent and a       *)
(*     script of a harmless child (NativeSpawn.kidc) (spawn_step);           *)
(*   - calls of bodies already checked.                                      *)
(*   put        one such store keeps JS and the spawned slots (CH)           *)
(*   chk_ok     the checker is sound, for one body                           *)
(*   tab_all    for the table of bodies, callees first                       *)
(*   run_keep   native_res_on at NativeSweep.spawn_sites                     *)
(* Temps are sorted once per body: object pointers (KO), non-pointers (KI),  *)
(* script parameters (KS); every definition of a temp must fit its sort.     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario behavior_script object_helpers
  behavior_actions behavior_data obj_behaviors surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjMake PollKeep ClearKeep BhvStep ObjFamily ObjSelf ObjFrame NvTab GsfrKeep
  BhvKeep CtrCall ObjInv ObjRows ObjCensus ObjDroplet SpawnRow StepFree PostKeep NativeSweep NativeSpawn NativeBulk.
From SM64.Proofs Require SpawnBodies CameraModeBody RetSurface ActWriterSurface.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
From SM64.Proofs Require Interp.CMem.
Module CM := SM64.Proofs.Interp.CMem.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module PK := PollKeep.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module BA := SM64.Generated.behavior_actions.
Module OB := SM64.Generated.obj_behaviors.
Module SCO := SM64.Generated.surface_collision.
Module SR := SpawnRow.
Module NS := NativeSpawn.

Definition SEED : ident := BS._gRandomSeed16.
Notation mem_i := ObjSelf.mem_i.

(* ---- 1. the offsets a store may take ---- *)
Definition okd (d n : Z) : bool :=
  (0 <=? d) && (d + n <=? 608) && forallb (fun r => (d + n <=? fst r) || (snd r <=? d)) ObjFrame.XBn
  && ((d + n <=? 460) || (504 <=? d)).
Lemma okd_ok : forall d n, okd d n = true -> 0 <= d /\ d + n <= 608
  /\ (forall r, In r ObjFrame.XBn -> d + n <= fst r \/ snd r <= d) /\ (d + n <= 460 \/ 504 <= d).
Proof.
  intros d n H. unfold okd in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H2. split; [ exact H1 | split; [ exact H2 | split ] ].
  - intros r Hr. pose proof (proj1 (forallb_forall _ _) H3 r Hr) as K. cbv beta in K.
    apply orb_prop in K as [K | K]; apply Z.leb_le in K; [ left | right ]; exact K.
  - apply orb_prop in H4 as [K | K]; apply Z.leb_le in K; [ left | right ]; exact K.
Qed.

(* ---- 2. one store ---- *)
Section PUT.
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
  Hypothesis HSafeB_gsv : forall x b, CensusV2.mem_id x NvTab.gsv = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst0' : exists s, s = st0 /\ In s vm_tab.
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Lemma Hst0 : In st0 vm_tab.
  Proof using Hst0'. destruct Hst0' as (s & <- & H). exact H. Qed.
  Lemma Hstt : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Hypothesis HQ : ObjFamily.Qfam (v_s st0) st.
  Hypothesis Hgen : existsb (Pos.eqb (v_s st)) BhvStep.sp_scripts = false.
  Hypothesis Hncf : v_s st <> OW.COINF.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs)
    /\ (ClearKeep.pflag = true -> exists i, (i = 9 \/ i = 11)%nat /\ In kc (nth i rs [])).
  Hypothesis HXt : forall g g1, Pobjc g -> Pobjc g1 ->
    (forall la, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g1 pool la = OW.rings g pool la) ->
    (forall j, OW.ld32 g1 pool (j * OW.OSZ + OW.O_CMD) = OW.ld32 g pool (j * OW.OSZ + OW.O_CMD)) ->
    OW.tsa G g1 = OW.tsa G g -> StepFree.sfr G g g1 -> X g -> X g1.
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.
  (* the running script is none that runs in the terrain stage *)
  Hypothesis Hnt : ~ In (v_s st0) [OW.BOXS; OW.LIDS; OW.COINF].
  Notation JS := (NS.JS lp bm bc0 oc0 SafeB go pool bcc kc st0 nb0 X st).
  Notation CH := (NS.CH lp pool kc).

  Lemma NE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.
  Definition mono (m m1 : mem) : Prop := forall j, CH j m -> CH j m1.
  Lemma mono_refl : forall m, mono m m. Proof using Type. intros m j H. exact H. Qed.
  Lemma mono_tr : forall a b c, mono a b -> mono b c -> mono a c.
  Proof using Type. intros a b c H1 H2 j H. exact (H2 j (H1 j H)). Qed.

  (* the slots a store may go to: the running one, a spawned one *)
  Definition OBJ (m : mem) (k : Z) : Prop := k = kc \/ CH k m.
  Lemma obj_rng : forall m k, OBJ m k -> 0 <= k < OW.NSLOT.
  Proof using Hkc. intros m k [-> | (H & _)]; [ exact Hkc | exact H ]. Qed.

  (* no terrain stage here *)
  Lemma no_ter : forall g, Pobjc g -> BhvStep.Vo lp pool oc g st0 -> X g -> ClearKeep.pflag = false.
  Proof using HXr Hp Hnt.
    intros g HP HV HX. destruct ClearKeep.pflag eqn:Pf; [ exfalso | reflexivity ].
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct (proj2 (HXr g la rs HX S2 (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)) eq_refl) as (i & Hi & Hin).
    assert (R : forall x, OW.runs G pool g kc x = true -> v_s st0 = x).
    { intros x E. exact (proj1 (CtrCall.runs_Vo lp pool kc g st0 x HV) E). }
    apply Hnt. destruct (proj1 (proj2 (OW.ow_ter _ _ _ _ _ _ _ _ _ _ _ _ C)) i kc Hi Hin) as [E | [E | E]]; rewrite (R _ E);
      [ left | right; left | right; right; left ]; reflexivity.
  Qed.

  (* what gsfr_pc asks of slot j, at the ghost *)
  Definition GS (g : mem) (j : Z) : Prop := exists s0 s, BhvStep.Vo lp pool (j * OW.OSZ) g s0 /\ ObjFamily.Qfam (v_s s0) s
    /\ existsb (Pos.eqb (v_s s)) BhvStep.sp_scripts = false /\ v_s s <> OW.COINF
    /\ forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings g pool la = Some rs -> In j (concat rs).

  Definition where_ok (m : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop :=
    (exists j d, OBJ m j /\ b = pool /\ z = j * OW.OSZ + d /\ okd d (size_chunk ch) = true)
    \/ Genv.find_symbol G SEED = Some b.

  Theorem put : forall m ch b z v m1, JS m -> where_ok m ch b z -> NativeBulk.nptr ch v ->
    Mem.store ch m b z v = Some m1 -> JS m1 /\ mono m m1.
  Proof.
    intros m ch b z v m1 HJ HW Nv S. pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof (no_ter g HP HVg HX) as Pf.
    pose proof HP as (_ & _ & _ & _ & _ & (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & _ & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (Rm : forall la' , Genv.find_symbol G OLP._gObjectListArray = Some la' -> OW.rings m pool la' = OW.rings g pool la')
      by (intros la' Sl; exact (SR.t_rings lp pool bcc la' kc Hp Hbcc Sl g m Ug VS)).
    assert (Npg : pool <> go) by exact (NE _ _ _ _ Hp Hgo ltac:(vm_compute; reflexivity)).
    assert (Nsp : forall bs, Genv.find_symbol G SEED = Some bs -> bs <> pool /\ bs <> go /\ bs <> bcc).
    { intros bs Hs. repeat split; [ exact (NE _ _ _ _ Hs Hp ltac:(vm_compute; reflexivity)) | exact (NE _ _ _ _ Hs Hgo ltac:(vm_compute; reflexivity))
        | exact (NE _ _ _ _ Hs Hbcc ltac:(vm_compute; reflexivity)) ]. }
    (* every slot of OBJ is one gsfr_pc speaks about *)
    assert (GO : forall j, OBJ m j -> GS g j).
    { intros j [-> | (Hj & Nj & (c & bs & Kid & Hbs & L1 & L2) & Rj)].
      - exists st0, st. split; [ exact HVg | split; [ exact HQ | split; [ exact Hgen | split; [ exact Hncf | ] ] ] ].
        intros la' rs' Sl R. exact (proj1 (HXr g la' rs' HX Sl R)).
      - destruct (NS.kidc_ok c Kid) as (w & _ & _ & _ & _ & _ & Hch & Hs1 & Hs2).
        destruct (SR.child_ok_cls c _ Hch) as (Hlive & _ & (s & Is & Es & Ei & Ek) & _).
        exists s, s. rewrite Es. split; [ | split; [ exact (ObjFamily.Qfam_start c s Es Hlive) | split; [ exact Hs1 | split; [ exact Hs2 | ] ] ] ].
        + assert (Lg : forall d, d = OW.O_CMD \/ d = OW.O_SIDX -> Mem.load Mint32 g pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
          { intros d Hd. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Ug (VS _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
            split; [ exact (NE _ _ _ _ Hp Hbcc ltac:(vm_compute; reflexivity)) | ]. intros (_ & Hz).
            unfold OW.O_CMD, OW.O_SIDX, OW.O_STK, OW.OSZ in *. lia. }
          split; [ exists bs | split ].
          * rewrite Es, Ei. split; [ exact Hbs | ]. rewrite Lg by (left; reflexivity). exact L1.
          * rewrite Ek, Lg by (right; reflexivity). exact L2.
          * rewrite Ek. intros n f Hf. destruct n; discriminate Hf.
        + intros la' rs' Sl R. apply (Rj la' rs' Sl). rewrite (Rm la' Sl). exact R. }
    assert (Hv : Mem.valid_block g b).
    { destruct HW as [(j & d & _ & -> & _) | Hs]; [ exact (VS _ _ Hp) | exact (VS _ _ Hs) ]. }
    destruct (ObjRows.gr_store _ _ g m _ _ _ _ m1 Ug NV Hv S) as (g1 & Sg & U1 & NV1).
    (* the slot the frame is taken at *)
    assert (HS : exists j, GS g j /\ 0 <= j < OW.NSLOT /\ forall i, z <= i < z + size_chunk ch -> ~ BhvStep.SFPn lp go pool (j * OW.OSZ) g b i).
    { destruct HW as [(j & d & Hj & -> & -> & Hd) | Hs].
      - pose proof (obj_rng m j Hj) as Rj. exists j. split; [ exact (GO j Hj) | split; [ exact Rj | ] ].
        destruct (okd_ok _ _ Hd) as (D1 & D2 & D3 & _).
        intros i Hi H. unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB, ObjSelf.own, ObjSelf.obad in H.
        rewrite (PreKeep.Uj j Rj) in H. destruct H as [(_ & [H | (r & Hr & H)]) | [E | (E & _)]].
        + apply H. unfold OW.OSZ, ObjFrame.OSZ in *. lia.
        + destruct (D3 r Hr); lia.
        + exact (Npg E).
        + exact (E eq_refl).
      - exists kc. split; [ exact (GO kc (or_introl eq_refl)) | split; [ exact Hkc | ] ].
        intros i _ H. destruct (Nsp b Hs) as (N1 & N2 & _). unfold BhvStep.SFPn, ObjSelf.SFP, ObjSelf.PB in H.
        destruct H as [(E & _) | [E | (_ & _ & E)]]; [ exact (N1 E) | exact (N2 E) | ].
        apply E. exists SEED. split; [ | exact Hs ]. unfold ObjFrame.allow_n. right. right. left. reflexivity. }
    destruct HS as (j & (s0 & s & V0 & Q0 & G0 & C0 & R0) & Rj & Off).
    assert (NB : Mem.nextblock g1 = Mem.nextblock g) by exact (Mem.nextblock_store _ _ _ _ _ _ Sg).
    assert (U : Mem.unchanged_on (BhvStep.SFPn lp go pool (j * OW.OSZ) g) g g1) by exact (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg Off).
    assert (NVg : BhvStep.nvB (NvTab.PVr lp g) g g1) by exact (BhvStep.nvB_store_c _ _ _ _ _ _ _ Sg (Nv _)).
    assert (Hav : v_s s = OW.COINF -> Mem.unchanged_on (BhvStep.AVP pool (j * OW.OSZ)) g g1) by (intros E; destruct (C0 E)).
    assert (HP1 : Pobjc g1).
    { refine (GsfrKeep.gsfr_pc lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gsv
        go pool j s0 s Hp Rj g g1 HP V0 _ Q0 G0 U NVg Hav NB).
      intros la' rs' Sl R. split; [ exact (R0 la' rs' Sl R) | ]. intros E. rewrite Pf in E. discriminate E. }
    pose proof (GsfrKeep.rings1 lp go pool j s Hp Rj g g1 U Hav NB) as Rng.
    pose proof (GsfrKeep.cmd1 lp go pool j s Rj g g1 U Hav NB) as Cmd.
    (* the VM cells of every slot *)
    assert (LP : forall j' d', 0 <= j' < OW.NSLOT -> 460 <= d' -> d' + 4 <= 504 ->
              Mem.load Mint32 m1 pool (j' * OW.OSZ + d') = Mem.load Mint32 m pool (j' * OW.OSZ + d')).
    { intros j' d' Hj' D1 D2. apply (Mem.load_store_other _ _ _ _ _ _ S).
      destruct HW as [(j1 & d & Hj1 & -> & -> & Hd) | Hs]; [ right | left; exact (fun E => proj1 (Nsp b Hs) (eq_sym E)) ].
      destruct (okd_ok _ _ Hd) as (E1 & E2 & _ & E4). pose proof (obj_rng m j1 Hj1). cbn [size_chunk]. unfold OW.OSZ in *. lia. }
    assert (Nbo : forall x, x <> pool -> (forall bs, Genv.find_symbol G SEED = Some bs -> bs <> x) -> x <> b).
    { intros x N1 N2 E. destruct HW as [(_ & _ & _ & Eb & _) | Hs]; [ exact (N1 (eq_trans E Eb)) | exact (N2 b Hs (eq_sym E)) ]. }
    split.
    - split; [ rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact Hn | split; [ | split ] ].
      + unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Hcu | left ].
        exact (Nbo go (fun E => Npg (eq_sym E)) (fun bs Hs => proj1 (proj2 (Nsp bs Hs)))).
      + destruct HV as ((bb & Hbb & L) & L2 & K). split; [ | split ].
        * exists bb. split; [ exact Hbb | ]. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact L | left ].
          exact (Nbo bcc (NE _ _ _ _ Hbcc Hp ltac:(vm_compute; reflexivity)) (fun bs Hs => proj2 (proj2 (Nsp bs Hs)))).
        * rewrite LP; [ exact L2 | exact Hkc | unfold OW.O_SIDX; lia .. ].
        * intros n f Hf. pose proof (PK.vm_depth st Hstt) as D.
          pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hf; discriminate)) as D1.
          rewrite <- !Z.add_assoc. rewrite LP; [ | exact Hkc | unfold OW.O_STK; lia .. ]. rewrite !Z.add_assoc. exact (K n f Hf).
      + exists g1. split; [ | split; [ rewrite NB; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split ].
        * apply (PostKeep.vo_un lp pool oc g g1 st0 (PK.vm_depth st0 Hst0)); [ | exact HVg ].
          apply (Mem.store_unchanged_on _ _ _ _ _ _ _ Sg). intros i Hi (E & H).
          destruct HW as [(j1 & d & Hj1 & _ & -> & Hd) | Hs]; [ | exact (proj1 (Nsp b Hs) E) ].
          destruct (okd_ok _ _ Hd) as (E1 & E2 & _ & E4). pose proof (obj_rng m j1 Hj1).
          unfold OW.O_CMD, OW.OSZ in *. lia.
        * exact (HXt g g1 HP HP1 Rng Cmd (GsfrKeep.tsa1 lp go pool j Hp g g1 U NB)
                   (GsfrKeep.sfr1 lp go pool j Hp g g1 U NB bm (proj1 (proj2 HP))) HX).
    - intros i (Hi & Ni & (c & bs & Kid & Hbs & L1 & L2) & Ri).
      split; [ exact Hi | split; [ exact Ni | split ] ].
      + exists c, bs. split; [ exact Kid | split; [ exact Hbs | ] ].
        rewrite !LP by first [ exact Hi | unfold OW.O_CMD, OW.O_SIDX; lia ]. exact (conj L1 L2).
      + intros la' rs' Sl R. apply (Ri la' rs' Sl). rewrite (Rm la' Sl), <- (Rng la' Sl). rewrite <- R. symmetry.
        refine (SR.t_rings lp pool bcc la' kc Hp Hbcc Sl g1 m1 U1 _).
        intros id x Hs. exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g1 id x HP1 Hs).
  Qed.
End PUT.

(* ---- 3. the checker ---- *)
(* an operation whose result is no pointer *)
Definition npb (op : binary_operation) (t1 t2 : type) : bool :=
  match op with Omul | Odiv | Omod => true | _ => RetSurface.vint_binop op || CameraModeBody.never_ptr_binop op t1 t2 end.
Lemma npb_ok : forall op t1 t2, npb op t1 t2 = true -> forall ce v1 v2 m v, sem_binary_operation ce op v1 t1 v2 t2 m = Some v ->
  forall b o, v <> Vptr b o.
Proof.
  intros op t1 t2 H ce v1 v2 m v S b o.
  assert (K : (op = Omul \/ op = Odiv \/ op = Omod) \/ RetSurface.vint_binop op || CameraModeBody.never_ptr_binop op t1 t2 = true)
    by (destruct op; first [ right; exact H | left; auto ]).
  destruct K as [[-> | [-> | ->]] | K].
  - exact (ActWriterSurface.sem_mul_nonptr _ _ _ _ _ _ S b o).
  - exact (ActWriterSurface.sem_div_nonptr _ _ _ _ _ _ S b o).
  - exact (ActWriterSurface.sem_mod_nonptr _ _ _ _ _ _ S b o).
  - apply orb_prop in K as [K | K]; [ exact (RetSurface.sem_binop_vint_not_vptr _ _ _ _ _ _ _ _ K S b o) | ].
    intros ->. exact (CameraModeBody.never_ptr_binop_sound _ _ _ _ _ _ _ _ _ K S).
Qed.

(* a value's sort: an object of ours (or no pointer), no pointer, a 32-bit
   int, a harmless child's script, anything *)
Inductive kd := KO | KI | KM | KS | KA.
Definition ctab := list (ident * (list kd * kd)).
Fixpoint cfind (f : ident) (T : ctab) : option (list kd * kd) :=
  match T with [] => None | (g, c) :: T' => if Pos.eqb g f then Some c else cfind f T' end.
Definition intk (k : kd) : bool := match k with KI | KM => true | _ => false end.
Definition objk (k : kd) : bool := match k with KO | KI | KM => true | _ => false end.
Definition npch (ch : memory_chunk) : bool :=
  match ch with Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mfloat32 | Mfloat64 => true | _ => false end.
Definition is_i32 (ty : type) : bool := match ty with Tint I32 _ _ => true | _ => false end.
Definition is_ptr (ty : type) : bool := match ty with Tpointer _ _ => true | _ => false end.
Definition is_ref (ty : type) : bool := match access_mode ty with By_reference => true | _ => false end.

Section CHECK.
  Variable ce : composite_env.
  Variable T : ctab.
  Variables so si ss : list ident.
  Variable rk : kd.
  Definition valch (ty : type) : bool := match access_mode ty with By_value ch => npch ch | _ => false end.
  Fixpoint intv (a : expr) : bool :=
    match a with
    | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Eunop _ _ _ => true
    | Etempvar t _ => mem_i t si
    | Ebinop op a1 a2 _ => npb op (typeof a1) (typeof a2)
    | Ecast a1 _ => intv a1
    | Evar _ ty | Ederef _ ty | Efield _ _ ty => valch ty
    | _ => false
    end.
  Fixpoint objv (a : expr) : bool :=
    intv a || match a with
    | Etempvar t _ => mem_i t so
    | Ecast a1 _ => objv a1
    | Evar x ty => Pos.eqb x ObjSelf.GCO && ObjSelf.is_m32 ty
    | _ => false
    end.
  Definition scrv (a : expr) : bool :=
    match a with Evar c ty => is_ref ty && NS.kidc c | Etempvar t _ => mem_i t ss | _ => false end.
  Definition ck (k : kd) (ty : type) (a : expr) : bool :=
    match k with KO => objv a | KI => intv a | KM => intv a && is_i32 ty | KS => scrv a && is_ptr ty | KA => true end.
  Fixpoint argsk (ks : list kd) (tys : list type) (al : list expr) : bool :=
    match ks, tys, al with
    | [], [], [] => true
    | k :: ks', ty :: tys', a :: al' => ck k ty a && argsk ks' tys' al'
    | _, _, _ => false
    end.
  Definition imp (a b : bool) : bool := negb a || b.
  Definition setk (id : ident) (o i : bool) : bool := imp (mem_i id so) o && imp (mem_i id si) i && negb (mem_i id ss).
  Fixpoint chk (s : statement) : bool :=
    match s with
    | Sskip | Sbreak | Scontinue | Sreturn None => true
    | Sreturn (Some a) => match rk with KO => objv a | KI => intv a | KA => true | _ => false end
    | Sset id a => setk id (objv a) (intv a)
    | Sassign l r =>
        match access_mode (typeof l) with
        | By_value ch => (npch ch || intv r)
            && match ObjSelf.lad ce so l with
               | Some d => okd d (size_chunk ch)
               | None => match l with Evar x _ => Pos.eqb x SEED | _ => false end
               end
        | _ => false
        end
    | Scall oid (Evar f (Tfunction tys _ _)) al =>
        match cfind f T with
        | Some (ks, r) => argsk ks tys al && match oid with None => true | Some id => setk id (objk r) (intk r) end
        | None => false
        end
    | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => chk s1 && chk s2
    | _ => false
    end.
End CHECK.

(* the sorts of a body's temps: start from all, drop what a definition breaks *)
Fixpoint defs (T : ctab) (s : statement) : list (ident * (expr + kd)) :=
  match s with
  | Sset id a => [(id, inl a)]
  | Scall (Some id) (Evar f _) _ => [(id, inr (match cfind f T with Some (_, r) => r | None => KA end))]
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => defs T s1 ++ defs T s2
  | _ => []
  end.
Definition fits (ob : bool) (so si : list ident) (t : ident) (d : ident * (expr + kd)) : bool :=
  negb (Pos.eqb (fst d) t) || match snd d with
    | inl a => if ob then objv so si a else intv si a
    | inr r => if ob then objk r else intk r end.
Fixpoint sorts (n : nat) (ds : list (ident * (expr + kd))) (so si : list ident) : list ident * list ident :=
  match n with
  | O => (so, si)
  | S n' => sorts n' ds (filter (fun t => forallb (fits true so si t) ds) so) (filter (fun t => forallb (fits false so si t) ds) si)
  end.
Definition pick (P : kd -> bool) (ps : list ident) (ks : list kd) : list ident :=
  map fst (filter (fun x => P (snd x)) (combine ps ks)).
Definition isS (k : kd) : bool := match k with KS => true | _ => false end.
Definition all_sorts (T : ctab) (f : function) (ks : list kd) : list ident * list ident :=
  let ps := map fst (fn_params f) in let ts := map fst (fn_temps f) in
  sorts 12 (defs T (fn_body f)) (pick objk ps ks ++ ts) (pick intk ps ks ++ ts).
Fixpoint parsk (so si ss ps : list ident) (ks : list kd) : bool :=
  match ps, ks with
  | [], [] => true
  | p :: ps', k :: ks' => imp (mem_i p so) (objk k) && imp (mem_i p si) (intk k) && imp (mem_i p ss) (isS k) && parsk so si ss ps' ks'
  | _, _ => false
  end.
Definition chk_fun (ce : composite_env) (T : ctab) (f : function) (ks : list kd) (rk : kd) : bool :=
  let '(so, si) := all_sorts T f ks in
  let ss := pick isS (map fst (fn_params f)) ks in
  match rk with KO | KI | KA => true | _ => false end && match fn_vars f with [] => true | _ => false end
  && parsk so si ss (map fst (fn_params f)) ks
  && forallb (fun t => negb (mem_i (fst t) ss)) (fn_temps f)
  && chk ce T so si ss rk (fn_body f).

(* ---- values ---- *)
Lemma np_cast : forall v t1 t2 m w, sem_cast v t1 t2 m = Some w -> (forall b o, v <> Vptr b o) -> forall b o, w <> Vptr b o.
Proof. intros v t1 t2 m w H N b o ->. exact (N b o (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ H)). Qed.
Lemma i32_cast : forall v t1 s a m w, sem_cast v t1 (Tint I32 s a) m = Some w -> (forall b o, v <> Vptr b o) -> exists i, w = Vint i.
Proof.
  intros v t1 s a m w H N. unfold sem_cast in H.
  destruct (classify_cast t1 (Tint I32 s a)) eqn:C; destruct v; try discriminate H; try (destruct (N _ _ eq_refl));
    repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end;
    first [ injection H as <-; eexists; reflexivity
          | destruct t1 as [ | [ | | | ] [ | ] ? | [ | ] ? | [ | ] ? | | | | | ]; cbn in C; destruct s; discriminate C ].
Qed.
Lemma ptr_cast : forall b o t1 t a m w, sem_cast (Vptr b o) t1 (Tpointer t a) m = Some w -> w = Vptr b o.
Proof.
  intros b o t1 t a m w H. unfold sem_cast in H.
  destruct t1 as [ | [ | | | ] [ | ] ? | [ | ] ? | [ | ] ? | | | | | ]; cbn in H; congruence.
Qed.
Lemma un_np : forall op v t m w, sem_unary_operation op v t m = Some w -> forall b o, w <> Vptr b o.
Proof.
  intros op v t m w H b o ->. destruct op; cbn [sem_unary_operation] in H; unfold sem_notbool, sem_notint, sem_neg, sem_absfloat in H;
    repeat match type of H with
      | option_map _ ?x = _ => destruct x as [ [ | ] | ]; cbn in H
      | match ?x with _ => _ end = _ => destruct x; try discriminate H end; try discriminate H.
Qed.
Lemma load_np : forall ch m b z v, npch ch = true -> Mem.load ch m b z = Some v -> forall b' o', v <> Vptr b' o'.
Proof.
  intros ch m b z v N L b' o' ->. pose proof (Mem.load_type _ _ _ _ _ L) as Ty. pose proof (Mem.load_cast _ _ _ _ _ L) as C.
  destruct ch; try discriminate N; cbn in Ty, C; first [ discriminate C | exact Ty | destruct Ty ].
Qed.

Section SOUND.
  Variable lp : Clight.program.
  Notation G := (lp_ge lp).
  Variables (go pool : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation OBJ := (OBJ lp pool kc).
  Notation mono := (mono lp pool kc).
  Variable J : mem -> Prop.
  Hypothesis Jcur : forall m, J m -> BhvStep.cur go pool (kc * OW.OSZ) m.
  Hypothesis Jput : forall m ch b z v m1, J m -> where_ok lp pool kc m ch b z -> NativeBulk.nptr ch v ->
    Mem.store ch m b z v = Some m1 -> J m1 /\ mono m m1.
  Variable ce : composite_env.
  Hypothesis Hce : forall id co, ce ! id = Some co -> (genv_cenv G) ! id = Some co.

  Definition kval (k : kd) (m : mem) (v : val) : Prop :=
    match k with
    | KO => forall b o, v = Vptr b o -> b = pool /\ exists j, OBJ m j /\ o = Ptrofs.repr (j * OW.OSZ)
    | KI => forall b o, v <> Vptr b o
    | KM => exists i, v = Vint i
    | KS => exists c b, NS.kidc c = true /\ Genv.find_symbol G c = Some b /\ v = Vptr b Ptrofs.zero
    | KA => True
    end.
  Definition Good (f : ident) (ks : list kd) (rk : kd) : Prop := forall b fd m args t m' vr,
    Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> J m ->
    Forall2 (fun k v => kval k m v) ks args -> eval_funcall function_entry2 G m fd args t m' vr ->
    J m' /\ mono m m' /\ kval rk m' vr.
  Definition TG (T : ctab) : Prop := forall f ks rk, cfind f T = Some (ks, rk) -> Good f ks rk.

  Lemma kval_mono : forall k m m1 v, mono m m1 -> kval k m v -> kval k m1 v.
  Proof using Type.
    intros k m m1 v M H. destruct k; try exact H. intros b o E. destruct (H b o E) as (Eb & j & Hj & Eo).
    split; [ exact Eb | exists j; split; [ | exact Eo ] ]. destruct Hj as [-> | Hj]; [ left; reflexivity | right; exact (M j Hj) ].
  Qed.
  Lemma ki_ko : forall m v, kval KI m v -> kval KO m v.
  Proof using Type. intros m v H b o E. destruct (H b o E). Qed.
  Lemma objk_ko : forall k m v, objk k = true -> kval k m v -> kval KO m v.
  Proof using Type.
    intros k m v Hk H. destruct k; try discriminate Hk; [ exact H | exact (ki_ko m v H) | ].
    destruct H as (i & ->). intros b o E. discriminate E.
  Qed.
  Lemma intk_ki : forall k m v, intk k = true -> kval k m v -> kval KI m v.
  Proof using Type. intros k m v Hk H. destruct k; try discriminate Hk; [ exact H | ]. destruct H as (i & ->). intros b o E. discriminate E. Qed.

  Section BODY.
  Variable T : ctab.
  Hypothesis HT : TG T.
  Variables so si ss : list ident.
  Variable rk : kd.
  Definition TI (m : mem) (le : temp_env) : Prop := forall t v, le ! t = Some v ->
    (mem_i t so = true -> kval KO m v) /\ (mem_i t si = true -> kval KI m v) /\ (mem_i t ss = true -> kval KS m v).
  Lemma ti_mono : forall m m1 le, mono m m1 -> TI m le -> TI m1 le.
  Proof using Type.
    intros m m1 le M H t v L. destruct (H t v L) as (H1 & H2 & H3).
    split; [ exact (fun E => kval_mono KO m m1 v M (H1 E)) | exact (conj H2 H3) ].
  Qed.
  Lemma imp_ok : forall a b, imp a b = true -> a = true -> b = true.
  Proof using Type. intros a b H ->. exact H. Qed.
  Lemma ti_set : forall m le id v o i, TI m le -> setk so si ss id o i = true ->
    (o = true -> kval KO m v) -> (i = true -> kval KI m v) -> TI m (PTree.set id v le).
  Proof using Type.
    intros m le id v o i H S Ho Hi t w L. rewrite PTree.gsspec in L. destruct (peq t id) as [-> | N]; [ | exact (H t w L) ].
    injection L as <-. unfold setk in S. apply andb_prop in S as [S S3]. apply andb_prop in S as [S1 S2].
    split; [ exact (fun E => Ho (imp_ok _ _ S1 E)) | split; [ exact (fun E => Hi (imp_ok _ _ S2 E)) | ] ].
    intros E. rewrite E in S3. discriminate S3.
  Qed.

  Section EV.
  Variables (le : temp_env) (m : mem).
  Hypothesis HJ : J m.
  Hypothesis HTI : TI m le.
  Notation ev := (eval_expr G empty_env le m).

  Lemma lv_np : forall ty b o bf v, valch ty = true -> deref_loc ty m b o bf v -> kval KI m v.
  Proof using Type.
    intros ty b o bf v V D b' o'. unfold valch in V. inv D.
    - rewrite H in V. exact (load_np _ _ _ _ _ V H0 b' o').
    - rewrite H in V. discriminate V.
    - rewrite H in V. discriminate V.
    - match goal with L : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv L end. discriminate.
  Qed.
  Lemma intv_ok : forall a v, ev a v -> intv si a = true -> kval KI m v.
  Proof using HTI.
    induction a; intros v E H; cbn [intv] in H; try discriminate H; inv E;
      try (match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [ inv L ] end);
      try (intros b o; discriminate);
      first
        [ match goal with D : deref_loc _ _ _ _ _ _ |- _ => exact (lv_np _ _ _ _ _ H D) end
        | match goal with L : _ ! _ = Some _ |- _ => exact (proj1 (proj2 (HTI _ _ L)) H) end
        | match goal with S : sem_unary_operation _ _ _ _ = _ |- _ => exact (un_np _ _ _ _ _ S) end
        | match goal with S : sem_binary_operation _ _ _ _ _ _ _ = _ |- _ =>
            exact (npb_ok _ _ _ H _ _ _ _ _ S) end
        | match goal with IH : forall _, eval_expr _ _ _ _ ?x _ -> _, K : sem_cast _ _ _ _ = Some _, V : eval_expr _ _ _ _ ?x _ |- _ => exact (np_cast _ _ _ _ _ K (IH _ V H)) end
        | match goal with |- ?g => idtac "LEFT" g; fail 1 end ].
  Qed.
  Lemma objv_ok : forall a v, ev a v -> objv so si a = true -> kval KO m v.
  Proof using HTI HJ Jcur Hgo Hkc.
    induction a; intros v E H; cbn [objv] in H; apply orb_prop in H as [H | H]; try (exact (ki_ko m v (intv_ok _ v E H))); try discriminate H.
    - apply andb_prop in H as [H1 H2]. apply Pos.eqb_eq in H1. subst i. intros b o ->.
      inv E. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      { match goal with K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K end. }
      match goal with K : Genv.find_symbol _ ObjSelf.GCO = Some ?x |- _ => assert (Eg : x = go) by (change (Genv.find_symbol G BS._gCurrentObject = Some x) in K; congruence); subst x end.
      unfold ObjSelf.is_m32 in H2.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
        match goal with A : access_mode _ = _ |- _ => rewrite A in H2 | _ => idtac end; try discriminate H2.
      destruct chunk; try discriminate H2.
      match goal with L : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in L; rewrite Ptrofs.unsigned_zero in L; pose proof (Jcur m HJ) as C; unfold BhvStep.cur in C; rewrite C in L; injection L as <- <- end.
      split; [ reflexivity | exists kc; split; [ left; reflexivity | reflexivity ] ].
    - inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with L : _ ! _ = Some _ |- _ => exact (proj1 (HTI _ _ L) H) end.
    - inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with K : sem_cast _ _ _ _ = Some _, V : eval_expr _ _ _ _ a _ |- _ =>
        intros b o ->; pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ K) as E1; exact (IHa _ V H b o E1) end.
  Qed.
  Lemma scrv_ok : forall a v, ev a v -> scrv ss a = true -> kval KS m v.
  Proof using HTI.
    intros a v E H. destruct a; try discriminate H; cbn [scrv] in H.
    - apply andb_prop in H as [H1 H2]. inv E. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      { match goal with K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K end. }
      unfold is_ref in H1. match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
        match goal with A : access_mode _ = _ |- _ => rewrite A in H1 | _ => idtac end; try discriminate H1.
      exists i. eexists. split; [ exact H2 | split; [ eassumption | reflexivity ] ].
    - inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
      match goal with L : _ ! _ = Some _ |- _ => exact (proj2 (proj2 (HTI _ _ L)) H) end.
  Qed.
  Lemma ck_ok : forall k ty a v w, ck so si ss k ty a = true -> ev a v -> sem_cast v (typeof a) ty m = Some w -> kval k m w.
  Proof using HTI HJ Jcur Hgo Hkc.
    intros k ty a v w H E C. destruct k; cbn [ck] in H.
    - intros b o ->. exact (objv_ok a v E H b o (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ C)).
    - exact (np_cast _ _ _ _ _ C (intv_ok a v E H)).
    - apply andb_prop in H as [H1 H2]. destruct ty as [ | [ | | | ] sg at0 | | | | | | | ]; try discriminate H2.
      exact (i32_cast _ _ _ _ _ _ C (intv_ok a v E H1)).
    - apply andb_prop in H as [H1 H2]. destruct ty; try discriminate H2.
      destruct (scrv_ok a v E H1) as (c & b & K & S & ->). apply ptr_cast in C. subst w. exists c, b. exact (conj K (conj S eq_refl)).
    - exact I.
  Qed.
  Lemma argsk_ok : forall al ks tys vs, argsk so si ss ks tys al = true -> eval_exprlist G empty_env le m al tys vs ->
    Forall2 (fun k v => kval k m v) ks vs.
  Proof using HTI HJ Jcur Hgo Hkc.
    induction al as [| a al IH]; intros [| k ks] [| ty tys] vs H E; try discriminate H; inv E; [ constructor | ].
    cbn [argsk] in H. apply andb_prop in H as [H1 H2]. constructor; [ | exact (IH _ _ _ H2 ltac:(eassumption)) ].
    eapply ck_ok; eassumption.
  Qed.
  Lemma lad_ok : forall l b o bf d, eval_lvalue G empty_env le m l b o bf -> ObjSelf.lad ce so l = Some d ->
    b = pool /\ bf = Full /\ exists j, OBJ m j /\ o = Ptrofs.add (Ptrofs.repr (j * OW.OSZ)) (Ptrofs.repr d).
  Proof using HTI Hp Hgo Hce.
    intros l b o bf d Hl Hd.
    assert (T0 : ObjSelf.TI None G pool pool go Ptrofs.zero [] [] le).
    { intros t v _. split; intros E; discriminate E. }
    assert (E0 : ObjSelf.EI None G pool pool go [] empty_env).
    { split; [ intros y b' ty E; rewrite PTree.gempty in E; discriminate E | intros y E; discriminate E ]. }
    destruct (proj2 (ObjSelf.pad_gen None G pool pool go Ptrofs.zero Hp Hgo ce Hce [] [] empty_env le m T0
                       [] E0 so (fun o' => exists j, OBJ m j /\ o' = Ptrofs.repr (j * OW.OSZ))
                       (fun t v L Ht b' o' E => proj1 (HTI t v L) Ht b' o' E)) l b o bf Hl d Hd)
      as (-> & (o0 & (j & Hj & ->) & ->) & ->).
    split; [ reflexivity | split; [ reflexivity | exists j; exact (conj Hj eq_refl) ] ].
  Qed.
  End EV.

  Definition OutOk (m : mem) (out : outcome) : Prop :=
    match out with Out_return (Some (v, _)) => kval rk m v | _ => True end.

  Theorem chk_ok : forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out ->
    e = empty_env -> chk ce T so si ss rk s = true -> J m -> TI m le ->
    J m' /\ mono m m' /\ TI m' le' /\ OutOk m' out.
  Proof.
    induction 1; intros Ee C HJ HTI; subst; cbn [chk] in C; try discriminate C.
    - (* skip *) exact (conj HJ (conj (mono_refl _ _ _ _) (conj HTI I))).
    - (* assign *)
      destruct (access_mode (typeof a1)) as [ch | | |] eqn:Am; try discriminate C. apply andb_prop in C as [C1 C2].
      assert (Bf : bf = Full /\ where_ok lp pool kc m ch loc (Ptrofs.unsigned ofs)).
      { destruct (ObjSelf.lad ce so a1) as [d |] eqn:Ld.
        - destruct (lad_ok le m HTI _ _ _ _ _ H Ld) as (-> & -> & (j & Hj & ->)). split; [ reflexivity | left ].
          exists j, d. split; [ exact Hj | split; [ reflexivity | split; [ | exact C2 ] ] ].
          pose proof (obj_rng lp pool kc Hkc m j Hj) as Rj. destruct (okd_ok _ _ C2) as (D1 & D2 & _). pose proof (size_chunk_pos ch).
          assert (Mx : Ptrofs.max_unsigned = 4294967295) by reflexivity. unfold OW.OSZ, OW.NSLOT in *.
          rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try reflexivity; rewrite ?Ptrofs.unsigned_repr; lia.
        - destruct a1; try discriminate C2. apply Pos.eqb_eq in C2. subst i. inv H.
          { match goal with K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K end. }
          split; [ reflexivity | right; assumption ]. }
      destruct Bf as (-> & W).
      match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A end;
        match goal with A : access_mode _ = _ |- _ => rewrite Am in A; inv A | _ => idtac end.
      assert (Nv : NativeBulk.nptr chunk v).
      { intros P. apply orb_prop in C1 as [C1 | C1]; [ destruct chunk; try discriminate C1; exact I | ].
        pose proof (np_cast _ _ _ _ _ H1 (intv_ok le m HTI _ _ H0 C1)) as N. unfold BhvStep.cvok, BhvStep.pvok.
        destruct chunk; try exact I; destruct v; try exact I; destruct (N _ _ eq_refl). }
      match goal with S : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in S; destruct (Jput _ _ _ _ _ _ HJ W Nv S) as (J1 & M1) end.
      exact (conj J1 (conj M1 (conj (ti_mono _ _ _ M1 HTI) I))).
    - (* set *)
      split; [ exact HJ | split; [ exact (mono_refl _ _ _ _) | split; [ | exact I ] ] ].
      exact (ti_set _ _ _ _ _ _ HTI C (objv_ok le m HJ HTI _ _ H) (intv_ok le m HTI _ _ H)).
    - (* call *)
      destruct a; try discriminate C. destruct t0; try discriminate C.
      destruct (cfind i T) as [[ks r] |] eqn:F; [ | discriminate C ]. apply andb_prop in C as [C1 C2].
      cbn [typeof classify_fun] in H. injection H as <- <- <-.
      match goal with E : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv E end.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
      { match goal with K : empty_env ! _ = Some _ |- _ => rewrite PTree.gempty in K; discriminate K end. }
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => cbn [typeof] in D; inv D end;
        match goal with A : access_mode _ = _ |- _ => try discriminate A | _ => idtac end.
      assert (Fa : Forall2 (fun k v => kval k m v) ks vargs) by (eapply (argsk_ok le m HJ HTI); eassumption).
      destruct (HT _ _ _ F _ _ _ _ _ _ _ ltac:(eassumption) ltac:(eassumption) HJ Fa ltac:(eassumption)) as (J1 & M1 & Kr).
      split; [ exact J1 | split; [ exact M1 | split; [ | exact I ] ] ]. pose proof (ti_mono _ _ _ M1 HTI) as HTI1.
      destruct optid as [id |]; cbn [set_opttemp]; [ | exact HTI1 ].
      exact (ti_set _ _ _ _ _ _ HTI1 C2 (fun E => objk_ko r _ _ E Kr) (fun E => intk_ki r _ _ E Kr)).
    - (* seq *)
      apply andb_prop in C as [C1 C2]. destruct (IHexec_stmt1 eq_refl C1 HJ HTI) as (J1 & M1 & T1 & _).
      destruct (IHexec_stmt2 eq_refl C2 J1 T1) as (J2 & M2 & T2 & O2). exact (conj J2 (conj (mono_tr _ _ _ _ _ _ M1 M2) (conj T2 O2))).
    - apply andb_prop in C as [C1 C2]. exact (IHexec_stmt eq_refl C1 HJ HTI).
    - (* if *) apply andb_prop in C as [C1 C2]. apply (IHexec_stmt eq_refl); [ destruct b; assumption | exact HJ | exact HTI ].
    - exact (conj HJ (conj (mono_refl _ _ _ _) (conj HTI I))).
    - (* return *) split; [ exact HJ | split; [ exact (mono_refl _ _ _ _) | split; [ exact HTI | ] ] ]. cbn [OutOk].
      destruct rk; try discriminate C; [ exact (objv_ok le m HJ HTI _ _ H C) | exact (intv_ok le m HTI _ _ H C) | exact I ].
    - exact (conj HJ (conj (mono_refl _ _ _ _) (conj HTI I))).
    - exact (conj HJ (conj (mono_refl _ _ _ _) (conj HTI I))).
    - (* loop, stop 1 *) pose proof C as C0. apply andb_prop in C as [C1 C2]. destruct (IHexec_stmt eq_refl C1 HJ HTI) as (J1 & M1 & T1 & O1).
      split; [ exact J1 | split; [ exact M1 | split; [ exact T1 | ] ] ]. match goal with B : out_break_or_return _ _ |- _ => inv B end; [ exact I | exact O1 ].
    - (* loop, stop 2 *) apply andb_prop in C as [C1 C2]. destruct (IHexec_stmt1 eq_refl C1 HJ HTI) as (J1 & M1 & T1 & _).
      destruct (IHexec_stmt2 eq_refl C2 J1 T1) as (J2 & M2 & T2 & O2).
      split; [ exact J2 | split; [ exact (mono_tr _ _ _ _ _ _ M1 M2) | split; [ exact T2 | ] ] ].
      match goal with B : out_break_or_return _ _ |- _ => inv B end; [ exact I | exact O2 ].
    - (* loop, again *) pose proof C as C0. apply andb_prop in C as [C1 C2]. destruct (IHexec_stmt1 eq_refl C1 HJ HTI) as (J1 & M1 & T1 & _).
      destruct (IHexec_stmt2 eq_refl C2 J1 T1) as (J2 & M2 & T2 & _).
      destruct (IHexec_stmt3 eq_refl C0 J2 T2) as (J3 & M3 & T3 & O3).
      exact (conj J3 (conj (mono_tr _ _ _ _ _ _ M1 (mono_tr _ _ _ _ _ _ M2 M3)) (conj T3 O3))).
  Qed.
  End BODY.

  Lemma undef_in : forall ts t v, (create_undef_temps ts) ! t = Some v -> v = Vundef /\ In t (map fst ts).
  Proof using Type.
    induction ts as [| [x ty] ts IH]; intros t v H; cbn [create_undef_temps] in H; [ rewrite PTree.gempty in H; discriminate H | ].
    rewrite PTree.gsspec in H. destruct (peq t x) as [-> | N].
    - injection H as <-. split; [ reflexivity | left; reflexivity ].
    - destruct (IH t v H) as (E & I). exact (conj E (or_intror I)).
  Qed.
  Lemma bind_ok : forall so si ss m ps ks vs le le', TI so si ss m le -> parsk so si ss (map fst ps) ks = true ->
    Forall2 (fun k v => kval k m v) ks vs -> bind_parameter_temps ps vs le = Some le' -> TI so si ss m le'.
  Proof using Type.
    intros so si ss m. induction ps as [| [p ty] ps IH]; intros [| k ks] vs le le' H P F B; try discriminate P; inv F.
    - injection B as <-. exact H.
    - cbn [bind_parameter_temps] in B. cbn [parsk map fst] in P. apply andb_prop in P as [P P4]. apply andb_prop in P as [P P3]. apply andb_prop in P as [P1 P2].
      refine (IH ks _ _ le' _ P4 ltac:(eassumption) B). intros t w L. rewrite PTree.gsspec in L. destruct (peq t p) as [-> | N]; [ | exact (H t w L) ].
      injection L as <-. split; [ | split ]; intros E.
      + eapply objk_ko; [ exact (imp_ok _ _ P1 E) | eassumption ].
      + eapply intk_ki; [ exact (imp_ok _ _ P2 E) | eassumption ].
      + pose proof (imp_ok _ _ P3 E) as Ek. destruct k; try discriminate Ek. assumption.
  Qed.

  Theorem fun_ok : forall T f fn ks rk, TG T -> is_fn G f fn -> chk_fun ce T fn ks rk = true -> Good f ks rk.
  Proof.
    intros T f fn ks rk HT Hfn C b fd m args t m' vr Sb Ff HJ Fa Hev.
    rewrite (Hfn b fd Sb Ff) in Hev. unfold chk_fun in C. destruct (all_sorts T fn ks) as [so si].
    set (ss := pick isS (map fst (fn_params fn)) ks) in *.
    apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3]. apply andb_prop in C as [C C2]. apply andb_prop in C as [C0 C1].
    destruct (fn_vars fn) eqn:Fv; [ | discriminate C1 ].
    inv Hev. match goal with E : function_entry2 _ _ _ _ _ _ _ |- _ => inv E end.
    match goal with A : alloc_variables _ _ _ _ _ _ |- _ => rewrite Fv in A; inv A end.
    match goal with R : Mem.free_list _ _ = Some _ |- _ => cbn in R; injection R as <- end.
    match goal with B : bind_parameter_temps _ _ _ = Some ?l0, _ : J ?m0 |- _ =>
      rename B into Bd; assert (T0 : TI so si ss m0 l0) end.
    { refine (bind_ok so si ss _ _ ks _ _ _ _ C2 Fa Bd). intros x v L.
      destruct (undef_in _ _ _ L) as (-> & Ix). split; [ intros _ b0 o0 E0; discriminate E0 | split; [ intros _ b0 o0 E0; discriminate E0 | ] ].
      intros E. exfalso. apply in_map_iff in Ix as (y & Ey & Iy). pose proof (proj1 (forallb_forall _ _) C3 y Iy) as K. cbv beta in K.
      rewrite Ey, E in K. discriminate K. }
    match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (chk_ok T HT so si ss rk _ _ _ _ _ _ _ _ X eq_refl C4 HJ T0) as (J1 & M1 & _ & O1) end.
    split; [ exact J1 | split; [ exact M1 | ] ].
    match goal with |- kval _ ?mz _ => set (me := mz) in * end.
    assert (Ku : kval rk me Vundef)
      by (destruct rk; try discriminate C0; [ intros b0 o0 E; discriminate E | intros b0 o0 E; discriminate E | exact I ]).
    match goal with O : outcome_result_value _ _ _ _ |- _ => rename O into Or end.
    destruct out as [ | | | [[v ty] |] ]; cbn [outcome_result_value] in Or; try contradiction.
    1, 3: destruct (fn_return fn); try contradiction; match goal with E : _ = Vundef |- _ => rewrite E end; exact Ku.
    assert (Cs : exists ty', sem_cast v ty ty' me = Some vr) by (destruct (fn_return fn); destruct Or as (_ & E); eexists; exact E).
    destruct Cs as (ty' & Cs). cbn [OutOk] in O1. destruct rk; try discriminate C0.
    - intros b0 o0 ->. exact (O1 b0 o0 (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Cs)).
    - exact (np_cast _ _ _ _ _ Cs O1).
    - exact I.
  Qed.
End SOUND.
