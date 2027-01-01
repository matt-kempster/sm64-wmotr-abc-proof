(* ======================================================================= *)
(* MpiKeep (GOAL 2, 2026-12-24): InteractFoot's footprint keeps the frame  *)
(* world.                                                                  *)
(*                                                                         *)
(* HoleX for mario_process_interactions: the change allowed is             *)
(* InteractFoot.Inv from the memory m of the call -- Mario's state outside *)
(* the cells fworld reads (bm_prot), Mario's and the collided objects'     *)
(* rawData outside slot_prot, every global outside mpi_kept_a (safe_ids    *)
(* and the audio heap are in it).  fworld's parts that read the action,    *)
(* usedObj and vel[1] (used_ok, anim_w's pole states) are the caller's:    *)
(* mk_fworld takes them, mk_same (BX = 1, those cells kept too) proves     *)
(* them.  The collided objects are pool slots (CollSlots.coll_slots).      *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require mario level_update object_list_processor area game_init interaction.
From SM64.Proofs Require Import AGates SymbolicLinking RealFrameValue RealFrameLinked ActionValueFrame.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec FfWorld CollSlots.
From SM64.Proofs.WMotRRequiresA Require MarioFoot.
From SM64.Proofs.WMotRRequiresA Require AnimWorld AnimKeep HoleX InteractFoot CollWalk.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
Import ListNotations.
Local Open Scope Z_scope.

Module IF := InteractFoot.

Section MK.
  Variable lp : Clight.program.
  Variable bm pb : block.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.

  (* the globals the footprint may change *)
  Definition XGL : list ident :=
    filter (fun id => negb (existsb (Pos.eqb id) IF.mpi_kept_a))
           (map fst (PTree.elements (Genv.genv_symb ge))).

  Lemma safe_kept : forall id, existsb (Pos.eqb id) HoleX.safe_ids = true ->
    existsb (Pos.eqb id) IF.mpi_kept_a = true.
  Proof.
    intros id H. apply existsb_exists in H as (x & Hx & E). apply existsb_exists. exists x.
    split; [ | exact E ]. unfold IF.mpi_kept_a, IF.mpi_kept. rewrite !in_app_iff. auto.
  Qed.

  Lemma XGLok : forallb (fun id => negb (existsb (Pos.eqb id) HoleX.safe_ids)
                                   || existsb (Pos.eqb id) HoleX.warp_ids) XGL = true.
  Proof.
    apply forallb_forall. intros id H. unfold XGL in H. apply filter_In in H as (_ & H).
    destruct (existsb (Pos.eqb id) HoleX.safe_ids) eqn:E; [ | reflexivity ].
    rewrite (safe_kept _ E) in H. discriminate H.
  Qed.

  Definition cg (b : block) : Prop := HoleX.xg lp XGL b.

  Lemma cg_kept : forall id b, Genv.find_symbol ge id = Some b ->
    existsb (Pos.eqb id) IF.mpi_kept_a = true -> ~ cg b.
  Proof.
    intros id b Hs T (id' & Hin & Hs').
    assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact Hs' | exact Hs ]). subst id'.
    unfold XGL in Hin. apply filter_In in Hin as (_ & N). rewrite T in N. discriminate N.
  Qed.

  Lemma ncg_in : forall id b, Genv.find_symbol ge id = Some b -> ~ cg b -> In id IF.mpi_kept_a.
  Proof.
    intros id b Hs N. destruct (existsb (Pos.eqb id) IF.mpi_kept_a) eqn:E.
    - apply existsb_exists in E as (x & Hx & Ex). apply Pos.eqb_eq in Ex. subst x. exact Hx.
    - exfalso. apply N. exists id. split; [ | exact Hs ]. unfold XGL. apply filter_In.
      split; [ | rewrite E; reflexivity ].
      apply in_map_iff. exists (id, b). split; [ reflexivity | ]. apply PTree.elements_correct. exact Hs.
  Qed.

  Lemma cg_dyn : forall b, Ple (Genv.genv_next ge) b -> ~ cg b.
  Proof. exact (HoleX.xg_dyn lp XGL). Qed.

  (* a block lvl_w reads, the audio blocks included, is not changed *)
  Lemma cg_rd : forall m b, lvl_w ge m ->
    lw_blk ge m b \/ Genv.find_symbol ge mario._gMarioAnimsBuf = Some b -> ~ cg b.
  Proof.
    intros m b Hl Hb. destruct (lvl_rd_cases ge m b Hl Hb) as [(id & Hin & Hs) | NG].
    - apply (cg_kept id b Hs).
      assert (I : forallb (fun x => existsb (Pos.eqb x) IF.mpi_kept_a) lvl_rd_ids = true)
        by (vm_compute; reflexivity).
      rewrite forallb_forall in I. exact (I id Hin).
    - intros (id & _ & Hs). exact (NG id Hs).
  Qed.

  Section STEP.
    Variable km : Z.
    Variable BX : Z.
    Variables m m' : mem.
    Hypothesis Hkm : 0 <= km < 240.
    Hypothesis Hmo : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pb (Ptrofs.repr (km * 608))).
    Hypothesis CS : coll_slots bm m.
    Hypothesis FW : fworld lp bm m.
    Hypothesis HI : IF.Inv lp bm pb km m aud_ls_ids BX m'.
    Hypothesis CLK : forall gp, closed_by gp m -> syms_mapped ge gp -> gp bm <> None ->
      exists gp', (forall b, gp b <> None -> gp' b <> None) /\ closed_by gp' m' /\ syms_mapped ge gp'.

    Notation oo0 := (Ptrofs.repr (km * 608)).
    Notation prot := (IF.slot_prot pb km m BX).

    Lemma us : forall k, 0 <= k < 240 -> Ptrofs.unsigned (Ptrofs.repr (k * 608)) = k * 608.
    Proof. intros k Hk. apply Ptrofs.unsigned_repr. rewrite CollWalk.maxu. lia. Qed.

    Lemma Hgn : Ple (Genv.genv_next ge) (Mem.nextblock m).
    Proof. destruct FW as (_ & _ & _ & _ & (H & _) & _). exact H. Qed.

    Lemma sv : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m).
    Proof. intros id b H. eapply Plt_Ple_trans; [ exact (Genv.genv_symb_range _ _ H) | exact Hgn ]. Qed.

    Lemma NBO : bm <> pb.
    Proof. exact (IF.bm_pb lp bm pb Hbm Hpb). Qed.

    Lemma UL : forall ch b z, Plt b (Mem.nextblock m) ->
      (forall i, z <= i < z + size_chunk ch -> ~ IF.FP lp bm pb km m aud_ls_ids BX b i) ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof. intros ch b z V H. exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 HI) V H). Qed.

    Lemma LXz : forall ch b z, b <> bm -> b <> pb -> ~ cg b -> Plt b (Mem.nextblock m) ->
      Mem.load ch m' b z = Mem.load ch m b z.
    Proof.
      intros ch b z N1 N2 N3 V. apply (UL ch b z V). intros i _ [(E & _) | [(E & _) | [(id & Hs & K1 & K2) | F]]].
      - exact (N1 E).
      - exact (N2 E).
      - pose proof (ncg_in id b Hs N3) as I. unfold IF.mpi_kept_a in I. apply in_app_or in I. tauto.
      - exact (F V).
    Qed.

    Lemma LXm : forall ch z, (forall j, z <= j < z + size_chunk ch -> IF.bm_prot BX j) ->
      Mem.load ch m' bm z = Mem.load ch m bm z.
    Proof.
      intros ch z H. apply (UL ch bm z (sv _ _ Hbm)). intros i Hi.
      exact (IF.nfp_bm lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn i (H i Hi)).
    Qed.

    Lemma LXo : forall ch k d, 0 <= k < 240 -> 0 <= d -> d + size_chunk ch <= 608 ->
      (forall j, d <= j < d + size_chunk ch -> prot k j) ->
      Mem.load ch m' pb (Ptrofs.unsigned (Ptrofs.repr (k * 608)) + d)
      = Mem.load ch m pb (Ptrofs.unsigned (Ptrofs.repr (k * 608)) + d).
    Proof.
      intros ch k d Hk H0 H1 H. rewrite (us k Hk).
      apply (UL ch pb _ (sv _ _ Hpb)). intros i Hi.
      replace i with (k * IF.SLOT + (i - k * 608)) by (unfold IF.SLOT; lia).
      apply (IF.nfp_slot lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn); [ unfold IF.SLOT; lia | apply H; lia ].
    Qed.

    Ltac hxm := rewrite LXm by (intros ? ?; unfold IF.bm_prot, MARIOOBJ_OFF, FLOOR_OFF, HELD_OFF, RIDDEN_OFF,
      QSD_OFF, WALL_OFF, CEIL_OFF, FFW_OBJ, FFW_ANIM, FFW_AREA, FFW_CTL, FFW_PCS, FFW_BODY, FFW_FLOOR, FFW_WALL,
      FFW_CEIL, OFS_FLOORH, WL_OFF in *; cbn [size_chunk] in *; lia).
    Ltac hxm_in H := rewrite LXm in H by (intros ? ?; unfold IF.bm_prot, MARIOOBJ_OFF, FLOOR_OFF, HELD_OFF, RIDDEN_OFF,
      QSD_OFF, WALL_OFF, CEIL_OFF, FFW_OBJ, FFW_ANIM, FFW_AREA, FFW_CTL, FFW_PCS, FFW_BODY, FFW_FLOOR, FFW_WALL,
      FFW_CEIL, OFS_FLOORH, WL_OFF in *; cbn [size_chunk] in *; lia).
    Ltac pr_t := let j := fresh "j" in let Hj := fresh "Hj" in
      intros j Hj; unfold IF.slot_prot, O_INTERACT_STATUS, NUMCOLL_OFF, COLL_OFF, FFW_COLL, FFW_THROW, FFW_HD, FFW_HH,
        OFS_GFXY, O_POSY, HITBOX_H_OFF, HITBOX_DOWN_OFF, RAW_OFF in *; cbn [size_chunk] in *; lia.
    Ltac hxo k := rewrite (LXo _ k) by
      first [ exact Hkm | assumption
            | (unfold O_INTERACT_STATUS, NUMCOLL_OFF, COLL_OFF, FFW_COLL, FFW_THROW, FFW_HD, FFW_HH,
                 OFS_GFXY, O_POSY, HITBOX_H_OFF, HITBOX_DOWN_OFF, RAW_OFF; cbn [size_chunk]; lia)
            | pr_t ].

    Lemma pb_ncg : ~ cg pb.
    Proof. apply (cg_kept _ _ Hpb). vm_compute. reflexivity. Qed.

    (* the entries of Mario's collided list *)
    Lemma coll_k : forall i v, 0 <= i < 4 ->
      Mem.load Mint32 m pb (Ptrofs.unsigned oo0 + COLL_OFF + 4 * i) = Some v ->
      v = Vint Int.zero \/ exists k, 0 <= k < 240 /\ v = Vptr pb (Ptrofs.repr (k * 608)).
    Proof. intros i v Hi L. exact (proj2 (proj1 CS pb oo0 Hmo) i v Hi L). Qed.

    Lemma coll_keep : forall i, 0 <= i < 4 ->
      Mem.load Mint32 m' pb (Ptrofs.unsigned oo0 + COLL_OFF + 4 * i)
      = Mem.load Mint32 m pb (Ptrofs.unsigned oo0 + COLL_OFF + 4 * i).
    Proof. intros i Hi. rewrite <- Z.add_assoc. hxo km. reflexivity. Qed.

    Lemma mk_mlist : mlist_slots bm m'.
    Proof.
      intros mb mo L. hxm_in L. pose proof L as L0. rewrite Hmo in L0. injection L0 as <- <-.
      split; [ exact (proj1 (proj1 CS pb oo0 Hmo)) | ].
      intros i v Hi Lv. rewrite (coll_keep i Hi) in Lv. exact (proj2 (proj1 CS pb oo0 Hmo) i v Hi Lv).
    Qed.

    (* the world's pointers are off the changes *)
    Lemma mk_facts : ffw ge bm m ->
      (forall sb so, Mem.load Mint32 m bm FLOOR_OFF = Some (Vptr sb so) ->
         sb <> bm /\ sb <> pb /\ ~ cg sb /\ Plt sb (Mem.nextblock m))
      /\ (forall bc oc, Mem.load Mint32 m bm FFW_CTL = Some (Vptr bc oc) ->
         bc <> bm /\ bc <> pb /\ ~ cg bc /\ Plt bc (Mem.nextblock m)).
    Proof.
      intros (_ & EX & _). ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite Hmo in Lo'. injection Lo' as E1 E2. subst bo oo.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff rl b z n -> b <> bm /\ b <> pb).
      { intros b z n Hn. split.
        - intros ->. apply (wreg_off _ _ _ _ Hn). exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros ->. apply (wreg_off _ _ _ _ Hn). exact (ffw_wregF_bo _ _ _ _ FWF). }
      split.
      - intros sb so Hl. change FLOOR_OFF with FFW_FLOOR in Hl. pose proof (Spl sb so Hl) as P.
        rewrite Lf in Hl. injection Hl as ->.
        destruct Wf as [(b' & o' & E & V & _ & _ & Nr) | E]; [ | discriminate E ]. injection E as <- _.
        destruct (NR sb _ _ Nr) as (A & B). split; [ exact A | split; [ exact B | split; [ exact (cg_dyn sb P) | exact V ] ] ].
      - intros bc oc Hl. rewrite Lc in Hl. injection Hl as ->.
        destruct Wc as (b' & o' & E & V & _ & _ & Nr). injection E as <- _.
        destruct (NR bc _ _ Nr) as (A & B). split; [ exact A | split; [ exact B | split; [ | exact V ] ] ].
        apply (cg_kept _ _ (Sctl bc oc eq_refl)). vm_compute. reflexivity.
    Qed.

    Lemma mk_ffw : ffw ge bm m -> ffw ge bm m'.
    Proof.
      intros Hf. pose proof Hf as (_ & EX & FD).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite Hmo in Lo'. injection Lo' as E1 E2. subst bo oo.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff (rl ++ HoleX.xgl lp XGL) b z n -> b <> bm /\ b <> pb /\ ~ cg b).
      { intros b z n Hn. split; [| split].
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exact (ffw_wregF_bo _ _ _ _ FWF).
        - intros X. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_r. exact (HoleX.xgl_wreg lp XGL b X). }
      pose proof (Mem.unchanged_on_nextblock _ _ _ (proj1 HI)) as NB.
      assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
        by (intros b ofs k p _ Hp; exact (proj2 (proj2 HI) b ofs k p Hp)).
      assert (Hld : keepR (rl ++ HoleX.xgl lp XGL) m m').
      { intros ch b z V Nr. destruct (NR b _ _ Nr) as (A & B & C). exact (LXz ch b z A B C V). }
      assert (W1 : Wff ge m gp SZ_SURFACE (rl ++ HoleX.xgl lp XGL))
        by exact (HoleX.Wff_xgl lp XGL XGLok m gp rl W).
      destruct (CLK gp HC HS HM) as (gp' & Hinc & HC' & HS').
      assert (W2 : Wff ge m' gp' SZ_SURFACE (rl ++ HoleX.xgl lp XGL))
        by exact (Wff_keep2 ge m m' (rl ++ HoleX.xgl lp XGL) NB Hperm Hld gp gp' Hinc W1).
      assert (Nab : ab <> bm) by exact (AnimKeep.symne_ids ge _ _ _ _ S5 Hbm eq_refl).
      assert (Cab : ~ cg ab) by (apply (cg_kept _ _ S5); vm_compute; reflexivity).
      assert (Nabo : ab <> pb) by exact (proj1 (D4 ab ltac:(left; cbn; auto 10))).
      assert (WK : wptr_kept ge m m').
      { intros id b Hin Hs. apply LXz; [ | | | exact (sv _ _ Hs) ].
        - intros ->. unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [exact (AnimKeep.symne_ids ge _ _ _ _ Hs Hbm eq_refl eq_refl) |]). destruct Hin.
        - intros ->. unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [exact (AnimKeep.symne_ids ge _ _ _ _ Hs Hpb eq_refl eq_refl) |]). destruct Hin.
        - unfold wptr_ids in Hin. cbn [In] in Hin.
          repeat (destruct Hin as [<- | Hin]; [apply (cg_kept _ _ Hs); vm_compute; reflexivity |]). destruct Hin. }
      apply (ffw_rebuild_hh ge bm m m' _ gp' FWF (Ple_trans _ _ _ Hgn NB) NB Hinc HC' WK).
      - exact (AnimWorld.Wff_app_l ge m' gp' SZ_SURFACE rl (HoleX.xgl lp XGL) (HoleX.xgl_hd lp XGL) W2).
      - exact (floor_data_keep2 ge m m' (rl ++ HoleX.xgl lp XGL) NB Hperm Hld gp W1 WK FD).
      - intros ch b z Hr Nh. ffw_read_split Hr;
          first [ solve [hxm; reflexivity]
                | solve [exact (LXz Mint32 ab 8 Nab Nabo Cab (sv _ _ S5))]
                | solve [rewrite <- Z.add_assoc; hxo km; reflexivity]
                | solve [hxo km; reflexivity]
                | solve [exfalso; apply Nh; split; [reflexivity |]; split; reflexivity] ].
      - destruct HHt as (h & L & H). ffw_simpl_in L. exists h. split; [ | exact H ].
        hxo km. exact L.
      - apply (ffw_surf_ok_kept ge bm m m' _ FWF). intros z ch Hin.
        unfold ffw_surf_cells in Hin. cbn [In] in Hin.
        destruct Hin as [E | [E | [E | []]]]; injection E as <- <-; hxm; reflexivity.
    Qed.

    (* a collided object keeps its type and pole / cannon cells *)
    Lemma mk_coll : forall k, 0 <= k < 240 -> IF.coll_at pb km m k ->
      coll_obj_ok m (Vptr pb (Ptrofs.repr (k * 608))) -> coll_obj_ok m' (Vptr pb (Ptrofs.repr (k * 608))).
    Proof.
      intros k Hk Ck (b & o & t & E & Lt & Hin & Hp & Hc). injection E as <- <-.
      assert (KT : forall ch, size_chunk ch = 4 ->
                Mem.load ch m' pb (Ptrofs.unsigned (Ptrofs.repr (k * 608)) + O_INTERACT_TYPE)
                = Mem.load ch m pb (Ptrofs.unsigned (Ptrofs.repr (k * 608)) + O_INTERACT_TYPE)).
      { intros ch Hs. apply LXo; [ exact Hk | unfold O_INTERACT_TYPE, RAW_OFF; lia | unfold O_INTERACT_TYPE, RAW_OFF; lia | ].
        intros j Hj. right. left. split; [ exact Ck | ]. unfold O_INTERACT_TYPE, RAW_OFF in Hj. lia. }
      exists pb, (Ptrofs.repr (k * 608)), t. split; [reflexivity |].
      split; [rewrite KT by reflexivity; exact Lt |].
      split; [exact Hin |]. split.
      - intros Ht. destruct (Hp Ht) as (base & top & Hi & P1 & P2 & P3).
        exists base, top. split; [exact Hi |].
        split; [ hxo k; exact P1 | split; [ hxo k; exact P2 | hxo k; exact P3 ] ].
      - intros Ht. destruct (Hc Ht) as (y & Hi & P1).
        exists y. split; [exact Hi |]. hxo k. exact P1.
    Qed.

    Lemma mk_world : ffw ge bm m -> wmotr_world bm m -> wmotr_world bm m'.
    Proof.
      intros Hf (Hw & Hc & Hfl & Hh & Hr & Hq & Ho).
      destruct (mk_facts Hf) as (As & _).
      split; [exact I | split; [exact I | split; [| split; [| split; [| split]]]]].
      - intros v Hl. hxm_in Hl. destruct (Hfl v Hl) as [Hn0 | (b & o & t & -> & Lt & Hin)]; [left; exact Hn0 | right].
        exists b, o, t. split; [reflexivity |]. split; [| exact Hin].
        destruct (As b o Hl) as (N1 & N2 & N3 & V).
        rewrite LXz by assumption. exact Lt.
      - hxm. exact Hh.
      - hxm. exact Hr.
      - hxm. exact Hq.
      - destruct Ho as (mb & mo & s & n & Hl & Ls & Hs & Ln & Hn & Hall).
        rewrite Hmo in Hl. injection Hl as <- <-.
        exists pb, oo0, s, n. split; [hxm; exact Hmo |].
        split; [hxo km; exact Ls |]. split; [exact Hs |].
        split; [hxo km; exact Ln |]. split; [exact Hn |].
        intros i v Hi Hl2. assert (Hi4 : 0 <= i < 4) by lia.
        rewrite (coll_keep i Hi4) in Hl2.
        pose proof (Hall i v Hi Hl2) as Hok.
        destruct (coll_k i v Hi4 Hl2) as [-> | (k & Hk & ->)].
        { destruct Hok as (? & ? & ? & E & _). discriminate E. }
        apply mk_coll; [exact Hk | | exact Hok].
        split; [exact Hk |]. exists n, i. rewrite (us km Hkm) in Ln, Hl2.
        split; [exact Ln | split; [lia | split; [lia | exact Hl2]]].
    Qed.


    Lemma mk_mobj : mobj_apart bm m -> mobj_apart bm m'.
    Proof.
      intros Hm mb mo Hl. hxm_in Hl.
      assert (Hl0 := Hl). rewrite Hmo in Hl0. injection Hl0 as <- <-.
      destruct (Hm pb oo0 Hl) as (P1 & P2 & P3).
      split; [exact P1 |]. split.
      - intros off sb so Hoff Hl'.
        destruct Hoff as [-> | [-> | ->]]; hxm_in Hl';
          [exact (P2 WALL_OFF sb so (or_introl eq_refl) Hl')
          | exact (P2 CEIL_OFF sb so (or_intror (or_introl eq_refl)) Hl')
          | exact (P2 FLOOR_OFF sb so (or_intror (or_intror eq_refl)) Hl')].
      - intros i cb co Hi Hl'. rewrite (coll_keep i Hi) in Hl'. exact (P3 i cb co Hi Hl').
    Qed.

    Lemma mk_adown : ffw ge bm m -> a_down_real bm m' = a_down_real bm m.
    Proof.
      intros Hf. destruct (mk_facts Hf) as (_ & Ac).
      unfold a_down_real. change Mptr with Mint32. hxm.
      destruct (Mem.load Mint32 m bm 156) as [[] |] eqn:E; try reflexivity.
      destruct (Ac _ _ E) as (N1 & N2 & N3 & V).
      rewrite LXz by assumption. reflexivity.
    Qed.

    Lemma mk_fresh : (floor_null bm m \/ fresh bm m) ->
      Mem.load Mfloat32 m' bm OFS_POSY = Mem.load Mfloat32 m bm OFS_POSY -> fl_slack bm m ->
      floor_null bm m' \/ fresh bm m'.
    Proof.
      intros [N | (H & I & N)] KY SK; [ left | right ].
      - unfold floor_null in *. hxm. exact N.
      - split.
        + intros y fh Ly Lf. rewrite KY in Ly. hxm_in Lf.
          destruct (H y fh Ly Lf) as (A & _). split; [exact A |]. right. exact (SK y fh Ly Lf).
        + split; [apply (inputs_ok_keep bm m m'); [hxm; reflexivity | hxm; reflexivity | exact I] |].
          apply (floor_nn_keep bm m m'); [hxm; reflexivity | exact N].
    Qed.

    Lemma mk_slack : fl_slack bm m ->
      Mem.load Mfloat32 m' bm OFS_POSY = Mem.load Mfloat32 m bm OFS_POSY -> fl_slack bm m'.
    Proof. intros SK KY y fh Ly Lf. rewrite KY in Ly. hxm_in Lf. exact (SK y fh Ly Lf). Qed.

    Lemma mk_anim_w : ffw ge bm m -> AnimWorld.anim_w ge bm m ->
      (forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) AnimWorld.anim_acts ->
         Mem.load Mint32 m bm 12 = Some (Vint a)) ->
      AnimWorld.anim_w ge bm m'.
    Proof.
      intros Hf AW HA. pose proof Hf as (_ & EX & FD).
      ffw_unpack EX.
      assert (Lo' : Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr bo oo)) by exact Lo.
      rewrite Hmo in Lo'. injection Lo' as E1 E2. subst bo oo.
      destruct AW as (ab' & bga & bauc & btab & otab & bt' & ot' & mb' & mo' & B & ST).
      pose proof B as (Sab & Sga & Sau & L0 & L8 & Lm & Sy & Q1 & Q2 & Q3 & Q4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
      assert (ab' = ab) by congruence. subst ab'.
      rewrite Lb in L8. injection L8 as <- <-.
      change 136 with MARIOOBJ_OFF in Lm. rewrite Hmo in Lm. injection Lm as <- <-.
      match type of W with Wff _ _ _ _ ?rl0 => set (rl := rl0) in * end.
      assert (NR : forall b z n, roff (rl ++ HoleX.xgl lp XGL) b z n -> b <> bm /\ b <> pb /\ ~ cg b).
      { intros b z n Hn. split; [| split].
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exact (ffw_wregF_bm _ _ _ _ FWF).
        - intros ->. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_l. exact (ffw_wregF_bo _ _ _ _ FWF).
        - intros X. apply (wreg_off _ _ _ _ Hn). apply HoleX.hx_app_r. exact (HoleX.xgl_wreg lp XGL b X). }
      pose proof (Mem.unchanged_on_nextblock _ _ _ (proj1 HI)) as NB.
      assert (Hperm : forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p)
        by (intros b ofs k p _ Hp; exact (proj2 (proj2 HI) b ofs k p Hp)).
      assert (Hld : keepR (rl ++ HoleX.xgl lp XGL) m m').
      { intros ch b z V Nr. destruct (NR b _ _ Nr) as (A & Bc & C). exact (LXz ch b z A Bc C V). }
      assert (W1 : Wff ge m gp SZ_SURFACE (rl ++ HoleX.xgl lp XGL))
        by exact (HoleX.Wff_xgl lp XGL XGLok m gp rl W).
      assert (NT : forall id b, Genv.find_symbol ge id = Some b -> b <> btab)
        by (intros id b H; exact (proj1 (Sy id b H))).
      pose proof (AnimKeep.tab_roff ge bm m _ _ _ _ _ FWF B) as Ntab0. ffw_simpl_in Ntab0.
      assert (Ntab : roff (rl ++ HoleX.xgl lp XGL) btab (Ptrofs.unsigned otab) AnimData.TABSZ).
      { apply (proj2 (roff_app _ _ _ _ _ (HoleX.xgl_hd lp XGL))). split; [exact Ntab0 |].
        apply roff_nblk. intros Hr1. destruct (HoleX.rblk_xgl lp XGL _ Hr1) as (id & _ & Hs). exact (NT id btab Hs eq_refl). }
      assert (Nga : ~ rblk (rl ++ HoleX.xgl lp XGL) bga).
      { pose proof (proj2 (Sy _ _ Sga)) as Gbt.
        intros Hr. destruct (HoleX.hx_app_or _ _ _ Hr) as [Hr1 | Hr1].
        - revert Hr1.
          refine (ffw_rl_not_sym ge bm m _ _ bga FWF Sga ltac:(vm_compute; reflexivity) _ _ _);
            cbn [fw_bo fw_bt];
            first [ congruence | exact (AnimKeep.symne_ids ge _ _ _ _ Sga Hbm eq_refl)
                  | exact (not_eq_sym (AnimKeep.symne_ids ge _ _ _ _ Hbm Sga eq_refl)) ].
        - refine (cg_kept _ _ Sga _ (HoleX.rblk_xgl lp XGL _ Hr1)). vm_compute. reflexivity. }
      assert (Nab : ab <> bm) by exact (AnimKeep.symne_ids ge _ _ _ _ S5 Hbm eq_refl).
      assert (Cab : ~ cg ab) by (apply (cg_kept _ _ S5); vm_compute; reflexivity).
      assert (Nabo : ab <> pb) by exact (proj1 (D4 ab ltac:(left; cbn; auto 10))).
      assert (KA : forall z, Mem.load Mint32 m' ab z = Mem.load Mint32 m ab z)
        by (intros z; exact (LXz Mint32 ab z Nab Nabo Cab (sv _ _ S5))).
      pose proof (AnimWorld.anim_base_keep ge bm m m' gp (rl ++ HoleX.xgl lp XGL) ab bga bauc btab otab bt ot pb oo0 B W1 Ntab Nga
                    NB Hperm Hld (LXm Mint32 136 ltac:(unfold IF.bm_prot; cbn [size_chunk]; intros; lia)) (KA 0) (KA 8)
                    (LXm Mint32 144 ltac:(unfold IF.bm_prot; cbn [size_chunk]; intros; lia))
                    (LXm Mint32 156 ltac:(unfold IF.bm_prot; cbn [size_chunk]; intros; lia))) as B'.
      exists ab, bga, bauc, btab, otab, bt, ot, pb, oo0. split; [exact B' |].
      intros a La0 Ia. pose proof (ST a (HA a La0 Ia) Ia) as Sa.
      assert (Vbt : Plt bt (Mem.nextblock m)).
      { assert (Gab : gp ab <> None) by exact (HS _ _ S5).
        pose proof (closed_load gp m _ _ _ _ HC Gab Lb) as Gb. cbn in Gb.
        destruct (gp bt) as [x|] eqn:E; [exact (closed_old gp m bt x HC E) | congruence]. }
      apply (AnimWorld.anim_st_keep m m' ab bga bt ot pb oo0 Sa (KA 4)).
      - intros o ch Hin. destruct Hin as [E | [E | [E | [E | []]]]]; injection E as <- <-; hxo km; reflexivity.
      - intros k rel ch v0 _ _. exact (LXz ch bt _ D2 D3 (cg_dyn bt Dbt) Vbt).
    Qed.

    Lemma mk_lvl : ffw ge bm m -> AnimWorld.anim_w ge bm m -> lvl_w ge m -> lvl_w ge m'.
    Proof.
      intros Hf AW Hl.
      apply (AnimKeep.lvl_w_keep_ne ge m m' (fun b => b <> bm /\ b <> pb /\ ~ cg b /\ Plt b (Mem.nextblock m)));
        [ | intros ch b z (A & B & C & V); exact (LXz ch b z A B C V) | exact Hl ].
      intros b Hb. split; [exact (AnimKeep.lvl_rd_ne_bm ge bm m b AW Hl Hb) |].
      split; [exact (lvl_rd_not_sym ge m b _ _ Hl Hb Hpb ltac:(vm_compute; reflexivity)) |].
      split; [exact (cg_rd m b Hl Hb) |].
      destruct Hb as [Hb | Hb]; [| exact (sv _ _ Hb)].
      destruct (lw_blk_cases ge m b Hl Hb) as [(id & _ & Hs) | [(id & _ & Hs) | [(id & _ & Hs) | (_ & V)]]];
        first [exact (sv _ _ Hs) | exact V].
    Qed.

    (* THE KEEPER: the caller gives used_ok after, and says a pole action
       with an animation state is the action before *)
    Theorem mk_fworld : used_ok bm m' ->
      (forall a, Mem.load Mint32 m' bm 12 = Some (Vint a) -> In (Int.unsigned a) AnimWorld.anim_acts ->
         Mem.load Mint32 m bm 12 = Some (Vint a)) ->
      fworld lp bm m'.
    Proof.
      intros HU HA. pose proof FW as (Ha & Hw & Hm & Hd & Hf & _ & Haw & Hl).
      split.
      { intros v Lv. destruct (proj1 (proj1 (proj2 HI)) v Lv) as [L | I]; [exact (Ha v L) | exact (IF.mpi_acts_noA _ I)]. }
      split; [exact (mk_world Hf Hw) |].
      split; [exact (mk_mobj Hm) |]. split; [rewrite (mk_adown Hf); exact Hd |].
      split; [exact (mk_ffw Hf) |]. split; [exact HU |].
      split; [exact (mk_anim_w Hf Haw HA) |]. exact (mk_lvl Hf Haw Hl).
    Qed.

    (* the height cells besides the ones the handler sets *)
    Lemma mk_gfxy : Mem.load Mfloat32 m' pb (Ptrofs.unsigned oo0 + OFS_GFXY)
                    = Mem.load Mfloat32 m pb (Ptrofs.unsigned oo0 + OFS_GFXY).
    Proof. hxo km. reflexivity. Qed.
    Lemma mk_floorh : Mem.load Mfloat32 m' bm OFS_FLOORH = Mem.load Mfloat32 m bm OFS_FLOORH.
    Proof. hxm. reflexivity. Qed.
    Lemma mk_mo : Mem.load Mint32 m' bm MARIOOBJ_OFF = Some (Vptr pb oo0).
    Proof. hxm. exact Hmo. Qed.

    (* THE SAME-CELLS CASE: the value cells of Mario's state and his object's
       oMarioPolePos are kept (BX = 1 gives both: ms_all1) *)
    Definition same_bm : Prop := forall ch z, (forall j, z <= j < z + size_chunk ch ->
          12 <= j < 16 \/ 24 <= j < 28 \/ 64 <= j < 68 \/ 76 <= j < 80 \/ 128 <= j < 132 \/ IF.bm_prot 0 j) ->
        Mem.load ch m' bm z = Mem.load ch m bm z.
    Definition same_pp : Prop :=
      Mem.load Mfloat32 m' pb (Ptrofs.unsigned oo0 + POLEPOS_OFF)
      = Mem.load Mfloat32 m pb (Ptrofs.unsigned oo0 + POLEPOS_OFF).

    Section SAME.
      Hypothesis ms_bm : same_bm.
      Hypothesis KP : same_pp.

      Ltac sb := rewrite ms_bm by (intros ? ?; unfold IF.bm_prot, OFS_ACTION, OFS_ASTATE, OFS_ATIMER, OFS_POSY,
        OFS_VELY, OFS_FLOORH, OFS_MARIOOBJ, USED_OFF, MARIOOBJ_OFF in *; cbn [size_chunk] in *; lia).

      Lemma ms_cells : forall c, read_cells bm m c -> read_cells bm m' c.
      Proof.
        intros c (H1 & H2 & H3 & H4 & H5 & H6 & bo & oo & H7 & H8).
        split; [sb; exact H1 |]. split; [sb; exact H2 |]. split; [sb; exact H3 |].
        split; [sb; exact H4 |]. split; [sb; exact H5 |]. split; [sb; exact H6 |].
        exists bo, oo. change OFS_MARIOOBJ with MARIOOBJ_OFF in *. change Mptr with Mint32 in *.
        rewrite Hmo in H7. injection H7 as <- <-.
        split; [exact mk_mo | rewrite mk_gfxy; exact H8].
      Qed.

      Lemma ms_used_slot : used_slot bm m'.
      Proof.
        intros a La Ha. rewrite ms_bm in La by (intros ? ?; cbn [size_chunk] in *; lia).
        destruct (proj2 CS a La Ha) as (b & o & k & Hk & Lm & Lu).
        exists b, o, k. split; [exact Hk |]. split; [hxm; exact Lm |]. sb. exact Lu.
      Qed.

      Lemma ms_used : used_ok bm m -> used_ok bm m'.
      Proof.
        intros U a La. pose proof La as La0.
        rewrite ms_bm in La by (intros ? ?; cbn [size_chunk] in *; lia).
        assert (Ap : forall ub uo, used_apart bm m ub uo -> used_apart bm m' ub uo).
        { intros ub uo A. split; [exact (proj1 A) |]. intros mb mo Hl. rewrite mk_mo in Hl. rewrite <- Hmo in Hl.
          exact (proj2 A mb mo Hl). }
        destruct (U a La) as (U1 & U2). split.
        - intros Hp. destruct (proj2 CS a La (or_intror Hp)) as (sb & so & k & Hk & Lsb & Lu0).
          destruct (U1 Hp) as (ub & uo & Lu & (base & top & Hin & Ht & P1 & P2 & P3) & A & (S & PP) & V).
          pose proof Hmo as Hmo'. rewrite Lsb in Hmo'. injection Hmo' as -> _.
          rewrite Lu in Lu0. injection Lu0 as -> ->.
          exists pb, (Ptrofs.repr (k * 608)). split; [sb; exact Lu |].
          split; [| split; [exact (Ap _ _ A) | split]].
          + exists base, top. split; [exact Hin |]. split; [exact Ht |].
            split; [hxo k; exact P1 | split; [hxo k; exact P2 | hxo k; exact P3]].
          + split; [exact S |]. intros mb mo Hl. rewrite mk_mo in Hl. injection Hl as <- <-.
            destruct (PP pb oo0 Hmo) as (_ & p & Lp & Fp). split; [reflexivity |].
            exists p. unfold same_pp in KP. rewrite KP. exact (conj Lp Fp).
          + intros v Lv. rewrite ms_bm in Lv
              by (intros ? ?; unfold OFS_VELY in *; cbn [size_chunk] in *; lia). exact (V v Lv).
        - intros Hcn. destruct (proj2 CS a La (or_introl (eq_sym Hcn))) as (sb & so & k & Hk & Lsb & Lu0).
          destruct (U2 Hcn) as (ub & uo & Lu & (y & Hin & P1) & A & (S & CP)).
          pose proof Hmo as Hmo'. rewrite Lsb in Hmo'. injection Hmo' as -> _.
          rewrite Lu in Lu0. injection Lu0 as -> ->.
          exists pb, (Ptrofs.repr (k * 608)). split; [sb; exact Lu |].
          split; [| split; [exact (Ap _ _ A) |]].
          + exists y. split; [exact Hin |]. hxo k. exact P1.
          + split; [exact S |]. intros mb mo Hl. rewrite mk_mo in Hl. injection Hl as <- <-.
            split; [reflexivity |]. intros i cb co Hi Hl2. rewrite (coll_keep i Hi) in Hl2.
            exact (proj2 (CP pb oo0 Hmo) i cb co Hi Hl2).
      Qed.

      (* the action and usedObj are the entry's *)
      Lemma ms_use : forall mk : Prop, @MarioFoot.use_ok mk bm m m'.
      Proof.
        intros mk a La Ha. left. rewrite ms_bm in La by (intros ? ?; cbn [size_chunk] in *; lia). split; [exists a; exact (conj La Ha) |].
        unfold MarioFoot.same. sb. reflexivity.
      Qed.

      Theorem ms_all :
        fworld lp bm m' /\ coll_slots bm m'
        /\ (forall c, read_cells bm m c -> read_cells bm m' c)
        /\ (fl_slack bm m -> fl_slack bm m')
        /\ (fl_slack bm m -> floor_null bm m \/ fresh bm m -> floor_null bm m' \/ fresh bm m').
      Proof.
        pose proof FW as (_ & _ & _ & _ & _ & Hu & _).
        split; [| split; [exact (conj mk_mlist ms_used_slot) | split; [exact ms_cells | split]]].
        - apply mk_fworld; [exact (ms_used Hu) |].
          intros a La _. rewrite ms_bm in La by (intros ? ?; cbn [size_chunk] in *; lia). exact La.
        - intros SK. apply (mk_slack SK). sb. reflexivity.
        - intros SK H. refine (mk_fresh H _ SK). sb. reflexivity.
      Qed.
    End SAME.

    Lemma ms_use1 : BX = 1 -> forall mk : Prop, @MarioFoot.use_ok mk bm m m'.
    Proof. intros B1. apply ms_use. intros ch z H. apply LXm. intros j Hj. specialize (H j Hj). unfold IF.bm_prot in *. lia. Qed.

    Theorem ms_all1 : BX = 1 ->
        fworld lp bm m' /\ coll_slots bm m'
        /\ (forall c, read_cells bm m c -> read_cells bm m' c)
        /\ (fl_slack bm m -> fl_slack bm m')
        /\ (fl_slack bm m -> floor_null bm m \/ fresh bm m -> floor_null bm m' \/ fresh bm m').
    Proof.
      intros B1. apply ms_all.
      - intros ch z H. apply LXm. intros j Hj. specialize (H j Hj). unfold IF.bm_prot in *. lia.
      - apply LXo; [exact Hkm | unfold POLEPOS_OFF, RAW_OFF; lia | unfold POLEPOS_OFF, RAW_OFF; cbn; lia |].
        intros j Hj. unfold IF.slot_prot. lia.
    Qed.

    (* Mario's footprint: a slot he collides may change its oInteractStatus, no other cell of another object moves *)
    Lemma mk_MF : used_slot bm m' -> @MarioFoot.use_ok True bm m m' -> forall tk : Prop, @MarioFoot.dlg_ok tk bm m m' -> @MarioFoot.MFtg tk True ge bm m m'.
    Proof.
      intros US USE tk DLG. pose proof FW as (_ & _ & _ & _ & Hf & _ & _ & HL).
      pose proof (us km Hkm) as Uk. pose proof HI as (U & _).
      assert (Nbp : bm <> pb) by exact (IF.bm_pb lp bm pb Hbm Hpb).
      assert (KP : forall k d ch, 0 <= d -> d + size_chunk ch <= 608 ->
                (forall i, d <= i < d + size_chunk ch -> prot k i) -> MarioFoot.same m m' ch pb (k * 608 + d)).
      { intros k d ch D1 D2 P. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ Hpb)). intros i Hi.
        replace i with (k * 608 + (i - k * 608)) by lia.
        apply (IF.nfp_slot lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn); [change IF.SLOT with 608; lia | apply P; lia]. }
      assert (GL : forall id b ch z, In id IF.mpi_kept -> Genv.find_symbol ge id = Some b -> b <> bm -> b <> pb ->
                MarioFoot.same m m' ch b z).
      { intros id b ch z I S N1 N2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ S)). intros i _.
        exact (IF.nfp_kept lp bm pb km m aud_ls_ids BX Hgn id b i I S N1 N2). }
      assert (OBJ : MarioFoot.same m m' Mint32 bm MARIOOBJ_OFF).
      { apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ Hbm)). intros i Hi.
        apply (IF.nfp_bm lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn). unfold IF.bm_prot, MARIOOBJ_OFF in *. cbn [size_chunk] in Hi. lia. }
      split; [| intros b S; apply (GL MarioFoot.TSS b);
                 [ unfold IF.mpi_kept; rewrite !in_app_iff; do 3 right; left; left; reflexivity | exact S | |];
                 intros ->; [pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X | pose proof (Genv.genv_vars_inj _ _ _ S Hpb) as X];
                 vm_compute in X; discriminate X].
      apply (MarioFoot.mf_dyn ge bm m m' pb oo0 Hf HL (Mem.unchanged_on_nextblock _ _ _ U) Hmo).
      - intros ch b z V G. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _.
        assert (NS : forall id, Genv.find_symbol ge id <> Some b)
          by (intros id S; pose proof (Genv.genv_symb_range _ _ S); unfold Plt, Ple in *; lia).
        intros [(E & _) | [(E & _) | [(id & S & _) | N]]].
        + rewrite E in NS. exact (NS _ Hbm).
        + rewrite E in NS. exact (NS _ Hpb).
        + exact (NS _ S).
        + exact (N V).
      - intros id b ch z I S. apply (GL id b ch z); [exact (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl I)))))) | exact S | |];
          intros ->; revert I; [rewrite (Genv.genv_vars_inj _ _ _ S Hbm) | rewrite (Genv.genv_vars_inj _ _ _ S Hpb)];
          apply MarioFoot.mf_not_in; vm_compute; reflexivity.
      - intros b S. left. apply (GL camera._sObjectCutscene b).
        + apply in_or_app. right. apply in_or_app. left.
          assert (T : existsb (Pos.eqb camera._sObjectCutscene) HoleX.safe_ids = true) by (vm_compute; reflexivity).
          apply existsb_exists in T as (x & Hx & E). apply Pos.eqb_eq in E. subst x. exact Hx.
        + exact S.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X. vm_compute in X. discriminate X.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hpb) as X. vm_compute in X. discriminate X.
      - exact OBJ.
      - rewrite Uk. apply KP; unfold NUMCOLL_OFF; cbn [size_chunk]; [lia | lia |]. intros i Hi. unfold IF.slot_prot. lia.
      - intros i Hi. rewrite Uk, <- Z.add_assoc. apply KP; unfold COLL_OFF; cbn [size_chunk]; [lia | lia |].
        intros j Hj. unfold IF.slot_prot. lia.
      - rewrite Uk. apply KP; cbn [size_chunk]; [lia | lia |]. intros i Hi. unfold IF.slot_prot. lia.
      - split; [intros _; exact US | split; intros _; [exact DLG | exact USE]].
      - intros _ k d ch Rk N I. pose proof (MarioFoot.mf_cells_in _ _ I) as (D1 & D2).
        assert (Nk : k <> km) by (unfold MarioFoot.apart_mo in N; rewrite Uk in N; lia).
        assert (D3 : d + size_chunk ch <= 308 \/ 312 <= d).
        { clear - I. unfold MarioFoot.mf_cells in I. cbn [In] in I.
          repeat (destruct I as [I | I]; [injection I as <- <-; unfold O_POSY, HITBOX_DOWN_OFF; cbn; lia |]). destruct I. }
        apply KP; [exact D1 | exact D2 |]. intros i Hi. unfold IF.slot_prot.
        do 9 right. left. split; [exact Nk | lia].
      - intros _ k Rk N. assert (Nk : k <> km) by (unfold MarioFoot.apart_mo in N; rewrite Uk in N; lia).
        destruct (Classical_Prop.classic (IF.coll_at pb km m k)) as [(_ & n & i & Ln & Hi & Hi4 & Li) | NC].
        + right. split; [left | left; exact I]. exists n, i. rewrite Uk. unfold NUMCOLL_OFF, COLL_OFF. change IF.SLOT with 608 in *. auto.
        + left. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ Hpb)). intros i Hi.
          replace i with (k * 608 + (i - k * 608)) by lia. unfold MarioFoot.MF_IST in Hi. cbn [size_chunk] in Hi.
          apply (IF.nfp_other lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn); [change IF.SLOT with 608; lia | exact Nk | exact NC].
      - intros _ k d ch Rk N (D1 & D2 & D3). assert (Nk : k <> km) by (unfold MarioFoot.apart_mo in N; rewrite Uk in N; lia).
        unfold MarioFoot.MF_IST in D3. apply KP; [exact D1 | exact D2 |]. intros i Hi. unfold IF.slot_prot. do 9 right. left. split; [exact Nk | lia].
      - intros d ch I. rewrite Uk.
        assert (B : (0 <= d /\ d + size_chunk ch <= 136) \/ (304 <= d /\ d + size_chunk ch <= 308) \/ (332 <= d /\ d + size_chunk ch <= 336) \/ (140 <= d /\ d + size_chunk ch <= 144) \/ (460 <= d /\ d + size_chunk ch <= 504)
                    \/ (524 <= d /\ d + size_chunk ch <= 528) \/ (604 <= d /\ d + size_chunk ch <= 608) \/ (160 <= d /\ d + size_chunk ch <= 172)).
        { clear - I. unfold FfKeepCheck.own_cells in I. cbn [In] in I.
          repeat (destruct I as [I | I]; [injection I as <- <-; cbn [size_chunk]; lia |]). destruct I. }
        apply KP; [lia | lia |]. intros i Hi. unfold IF.slot_prot. lia.
      - apply MarioFoot.flg_same. intros b S. apply (GL camera._gCameraMovementFlags b).
        + unfold IF.mpi_kept. rewrite !in_app_iff. do 4 right. left. reflexivity.
        + exact S.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X. vm_compute in X. discriminate X.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hpb) as X. vm_compute in X. discriminate X.
      - apply MarioFoot.tnum_same. intros b S. apply (GL MarioFoot.TSS b).
        + unfold IF.mpi_kept. rewrite !in_app_iff. do 3 right. left. left. reflexivity.
        + exact S.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X. vm_compute in X. discriminate X.
        + intros ->. pose proof (Genv.genv_vars_inj _ _ _ S Hpb) as X. vm_compute in X. discriminate X.
      - intros pool mo z M I. rewrite Hmo in M. injection M as <- <-. unfold MarioFoot.ST_CELLS in I. cbn [In] in I.
        assert (KB : z = 124 \/ z = 132 -> MarioFoot.same m m' Mint32 bm z).
        { intros Z. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ Hbm)). intros i Hi.
          apply (IF.nfp_bm lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn). unfold IF.bm_prot. cbn [size_chunk] in Hi. lia. }
        assert (KO : z = 120 \/ z = 128 -> MarioFoot.same m m' Mint32 bm z \/ exists k, 0 <= k < 240 /\ Mem.load Mint32 m' bm z = Some (Vptr pb (Ptrofs.repr (k * 608)))).
        { intros Z. destruct (proj2 (proj1 (proj2 HI)) z Z) as [E | (k & C & L)]; [left; exact E | right; exists k; exact (conj (proj1 C) L)]. }
        destruct I as [<- | [<- | [<- | [<- | []]]]]; [apply KO; auto | left; apply KB; auto | apply KO; auto | left; apply KB; auto].
      - intros b S. split; (apply (GL mario._gMarioAnimsBuf b);
          [ apply in_or_app; right; apply in_or_app; left;
            assert (T : existsb (Pos.eqb mario._gMarioAnimsBuf) HoleX.safe_ids = true) by (vm_compute; reflexivity);
            apply existsb_exists in T as (x & Hx & E); apply Pos.eqb_eq in E; subst x; exact Hx
          | exact S
          | intros ->; pose proof (Genv.genv_vars_inj _ _ _ S Hbm) as X; vm_compute in X; discriminate X
          | intros ->; pose proof (Genv.genv_vars_inj _ _ _ S Hpb) as X; vm_compute in X; discriminate X ]).
      - apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (sv _ _ Hbm)). intros i Hi.
        apply (IF.nfp_bm lp bm pb km m aud_ls_ids BX Hbm Hpb Hkm Hgn). unfold IF.bm_prot, FFW_BODY in *. cbn [size_chunk] in Hi. lia.
    Qed.
  End STEP.
End MK.
