(* ======================================================================= *)
(* MpiVal (GOAL 2, 2026-12-25): tools for the handler rows of MpiRows.     *)
(*                                                                         *)
(* KV m m': the call kept the value cells of Mario's state (action,        *)
(* actionState / actionTimer, pos[1], vel[1], usedObj) and the bytes PX of *)
(* gObjectPool (none, or Mario's own slot).                                *)
(*   vg_of_kg  a callee InteractFoot walked as a globals-only callee (KG)  *)
(*             keeps them, whatever its arguments;                         *)
(*   vm_body   a body f(m, ..) whose stores all miss them (computed check  *)
(*             vk_chk over the generated body) keeps them.                 *)
(* fin_other: a handler that keeps InteractFoot's footprint and pos[1],    *)
(* ends in an action other than the pole / cannon ones, and moves the      *)
(* cells by catalog Moves, meets MpiRows' OUT.                             *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool Reals Lra Relations.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Globalenvs Events Ctypes Cop
  Clight ClightBigstep Clightdefs Errors.
From SM64.Generated Require mario level_update object_list_processor interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs Require Import HeightInvariant HeightMoveCatalog WMotRWorld NoAActions FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld CollSlots RenderAnim MpiRows.
From SM64.Proofs.WMotRRequiresA Require AnimWorld InteractFoot InteractPole MpiKeep CollWalk.
From SM64.Proofs Require AudioBodies SaveFileBody MtxfBody.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Definition VRL : list (Z * Z) := [(12, 16); (24, 28); (64, 68); (76, 80); (128, 132)].
Definition VR (ofs : Z) : Prop := exists p, In p VRL /\ fst p <= ofs < snd p.
Definition vr_out (lo len : Z) : bool := forallb (fun p => (lo + len <=? fst p) || (snd p <=? lo)) VRL.

Lemma vr_out_ok : forall lo len, vr_out lo len = true -> forall i, lo <= i < lo + len -> ~ VR i.
Proof.
  intros lo len H i Hi (p & Hp & Hr). unfold vr_out in H. rewrite forallb_forall in H. specialize (H p Hp).
  apply orb_true_iff in H as [H | H]; apply Z.leb_le in H; lia.
Qed.

(* ---- the checks ---- *)
Definition vk_mf (lv : expr) : bool :=
  match IF.mfld lv with
  | Some (f, ty) =>
      match access_mode ty, IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f with
      | By_value ch, Some d => vr_out d (size_chunk ch) && (0 <=? d) && (d <? 1024)
      | _, _ => false
      end
  | None => false
  end.
Definition vk_marr (lv : expr) : bool :=
  match lv with
  | Ederef (Ebinop Oadd b (Econst_int i ti) pt) ety =>
      match IF.mfld b with
      | Some (f, Tarray ety' n a) =>
          IF.teq ety' ety && IF.teq ti tint && (0 <? IF.esz ety) && (0 <=? Int.signed i)
          && match access_mode ety, IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f with
             | By_value ch, Some d =>
                 Z.eqb (size_chunk ch) (IF.esz ety) && (0 <=? d) && (d + IF.esz ety * Int.signed i + IF.esz ety <=? 1024)
                 && vr_out (d + IF.esz ety * Int.signed i) (size_chunk ch)
             | _, _ => false
             end
      | _ => false
      end
  | _ => false
  end.
Definition vk_store (lv rhs : expr) : bool := vk_mf lv || vk_marr lv || IF.gw_store_ok lv rhs.
Definition vk_set (x : ident) (a : expr) : bool := negb (Pos.eqb x INT._m).
Definition vk_call (vg vm : list ident) (o : option ident) (a : expr) (al : list expr) : bool :=
  match o with None => true | Some x => negb (Pos.eqb x INT._m) end
  && match a with
     | Evar fid (Tfunction targs _ _) =>
         IF.imem fid vg
         || (IF.imem fid vm
             && match targs, al with
                | t :: _, Etempvar x tx :: _ => Pos.eqb x INT._m && IF.teq t (tptr IF.tMSx) && IF.teq tx (tptr IF.tMSx)
                | _, _ => false
                end)
     | _ => false
     end.
Definition vk_chk (vg vm : list ident) (s : statement) : bool :=
  AudioBodies.lw_chk vk_set vk_store (vk_call vg vm) s.

Lemma bind_nin : forall ps vs le le1 x, bind_parameter_temps ps vs le = Some le1 ->
  ~ In x (map fst ps) -> le1 ! x = le ! x.
Proof.
  induction ps as [| (y, ty) ps IH]; intros vs le le1 x H N; destruct vs; cbn in H; try discriminate H.
  - injection H as <-. reflexivity.
  - cbn in N. rewrite (IH _ _ _ x H) by tauto. apply PTree.gso. intros ->. tauto.
Qed.

Section VK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Variables bm pb : block.
  Notation ge := (lp_ge lp).
  Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
  Hypothesis Hpb : Genv.find_symbol ge object_list_processor._gObjectPool = Some pb.

  Variable PX : Z -> Prop.

  Definition KV (m m' : mem) : Prop :=
    Mem.unchanged_on (fun b ofs => (b = bm /\ VR ofs) \/ (b = pb /\ PX ofs)) m m'.
  Definition GN (m : mem) : Prop := Ple (Genv.genv_next ge) (Mem.nextblock m).

  Lemma kv_refl : forall m, KV m m.
  Proof. intros m. apply Mem.unchanged_on_refl. Qed.
  Lemma kv_trans : forall a b c, KV a b -> KV b c -> KV a c.
  Proof. intros a b c. apply Mem.unchanged_on_trans. Qed.
  Lemma kv_gn : forall m m', KV m m' -> GN m -> GN m'.
  Proof. intros m m' H G. exact (Ple_trans _ _ _ G (Mem.unchanged_on_nextblock _ _ _ H)). Qed.

  Lemma kv_load : forall m m' ch d v, KV m m' -> (forall i, d <= i < d + size_chunk ch -> VR i) ->
    Mem.load ch m bm d = Some v -> Mem.load ch m' bm d = Some v.
  Proof.
    intros m m' ch d v H Hr L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ H _ L).
    intros i Hi. left. exact (conj eq_refl (Hr i Hi)).
  Qed.

  Lemma kv_inv : forall km KX m m', 0 <= km < 240 -> (forall o, PX o -> km * 608 <= o < km * 608 + 608) ->
    GN m -> IF.Inv lp bm pb km m KX 1 m' -> KV m m'.
  Proof.
    intros km KX m m' Hkm HP G (U & _). apply (Mem.unchanged_on_implies _ _ _ _ U).
    intros b ofs [(-> & (p & Hp & Hr)) | (-> & Ho)] _.
    2: { specialize (HP _ Ho). replace ofs with (km * IF.SLOT + (ofs - km * 608)) by (unfold IF.SLOT; lia).
         apply (IF.nfp_slot lp bm pb km m KX 1 Hbm Hpb Hkm G); [unfold IF.SLOT; lia |].
         unfold IF.slot_prot. repeat right. split; [lia | reflexivity]. }
    apply (IF.nfp_bm lp bm pb km m KX 1 Hbm Hpb Hkm G). unfold IF.bm_prot.
    unfold VRL in Hp. cbn [In] in Hp.
    destruct Hp as [<- | [<- | [<- | [<- | [<- | []]]]]]; cbn [fst snd] in Hr; lia.
  Qed.

  Lemma kv_store_out : forall m ch b d v m', Mem.store ch m b d v = Some m' ->
    b <> bm \/ vr_out d (size_chunk ch) = true ->
    b <> pb \/ (forall o, ~ PX o) -> KV m m'.
  Proof.
    intros m ch b d v m' S H H2. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ S).
    intros i Hi [(E & Hr) | (E & Hr)]; [| destruct H2 as [N | N]; [exact (N E) | exact (N _ Hr)]].
    destruct H as [N | N]; [exact (N E) | exact (vr_out_ok _ _ N i Hi Hr)].
  Qed.

  (* ---- the callees ---- *)
  Definition VG (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall m vargs t m' vr, GN m -> eval_funcall function_entry2 ge m fd vargs t m' vr -> KV m m'.
  Definition VM (fid : ident) : Prop :=
    forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      forall m rest t m' vr, GN m ->
      eval_funcall function_entry2 ge m fd (Vptr bm Ptrofs.zero :: rest) t m' vr -> KV m m'.

  Lemma vg_of_kg : forall km fid, 0 <= km < 240 -> (forall o, PX o -> km * 608 <= o < km * 608 + 608) ->
    (forall m, GN m -> IF.KG lp bm pb km m [] 1 fid) -> VG fid.
  Proof.
    intros km fid Hkm HP H b fd Hs Hf m vargs t m' vr G Hev.
    refine (kv_inv km [] m m' Hkm HP G (proj1 (H m G b fd Hs Hf _ m vargs t m' vr (conj _ eq_refl) Hev))).
    apply IF.Inv_refl.
  Qed.

  Lemma vk_store_sound : forall lv rhs le m t le' m' out, vk_store lv rhs = true ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) ->
    exec_stmt function_entry2 ge empty_env le m (Sassign lv rhs) t le' m' out -> KV m m'.
  Proof.
    intros lv rhs le m t le' m' out Hok Hm Hx. unfold vk_store in Hok.
    apply orb_true_iff in Hok as [Hok | Hg]; [apply orb_true_iff in Hok as [Ha | Ha] |].
    - unfold vk_mf in Ha. destruct (IF.mfld lv) as [[f ty] |] eqn:Em; [| discriminate Ha].
      apply IF.mfld_ok in Em. subst lv.
      destruct (IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f) as [d |] eqn:Ef;
        destruct (access_mode ty) as [ch | | |] eqn:Ea; try discriminate Ha.
      apply (IF.fo_get_ok lp H12) in Ef.
      apply andb_prop in Ha as [Ha H2]. apply andb_prop in Ha as [Hr H1]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
      apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
      destruct (lv_fld ge empty_env m le INT._m INT._MarioState f ty b o bf d Ef Hl) as (o0 & Hm' & -> & ->).
      rewrite Hm in Hm'. injection Hm' as <- <-. cbn [typeof] in As.
      apply (store_by_value ge ty _ _ _ _ _ _ ch Ea eq_refl) in As.
      rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in As by (rewrite CollWalk.maxu; lia).
      exact (kv_store_out _ _ _ _ _ _ As (or_intror Hr) (or_introl (IF.bm_pb lp bm pb Hbm Hpb))).
    - unfold vk_marr in Ha. destruct lv as [| | | | | | a0 ety | | | | | | |]; try discriminate Ha.
      destruct a0 as [| | | | | | | | | op b0 e2 pt | | | |]; try discriminate Ha.
      destruct op; try discriminate Ha. destruct e2 as [i ti | | | | | | | | | | | | |]; try discriminate Ha.
      destruct (IF.mfld b0) as [[f fty] |] eqn:Em; [| discriminate Ha].
      destruct fty as [| | | | | ety' n a | | |]; try discriminate Ha.
      apply IF.mfld_ok in Em. subst b0.
      apply andb_prop in Ha as [Ha Hc]. apply andb_prop in Ha as [Ha H2]. apply andb_prop in Ha as [Ha H1].
      apply andb_prop in Ha as [E1 E2]. apply IF.teq_ok in E1. apply IF.teq_ok in E2. subst ety' ti.
      apply Z.ltb_lt in H1. apply Z.leb_le in H2.
      destruct (IF.fo_get_ce (prog_comp_env INT.prog) INT._MarioState f) as [d |] eqn:Ef;
        destruct (access_mode ety) as [ch | | |] eqn:Ea; try discriminate Hc.
      apply (IF.fo_get_ok lp H12) in Ef.
      apply andb_prop in Hc as [Hc Hr]. apply andb_prop in Hc as [Hc H5]. apply andb_prop in Hc as [_ H4].
      apply Z.leb_le in H4. apply Z.leb_le in H5.
      apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
      destruct (IF.lv_marr lp bm le m f ety n a i pt b o bf d Ef Hm H4 H1 H2 H5 Hl) as (-> & Eo & ->).
      cbn [typeof] in As. apply (store_by_value ge ety _ _ _ _ _ _ ch Ea eq_refl) in As. rewrite Eo in As.
      exact (kv_store_out _ _ _ _ _ _ As (or_intror Hr) (or_introl (IF.bm_pb lp bm pb Hbm Hpb))).
    - unfold IF.gw_store_ok in Hg. destruct (SaveFileBody.groot_l lv) as [g |] eqn:Eg; [| discriminate Hg].
      apply andb_prop in Hg as [Hk Hb]. apply negb_true_iff, IF.imem_nin in Hk.
      apply assign_inv in Hx as (b & o & bf & v2 & v & Hl & _ & _ & As & _ & _).
      pose proof (SaveFileBody.groot_l_blk _ _ _ _ _ _ _ _ Eg Hl) as Hs.
      assert (Nb : b <> bm).
      { intros ->. apply Hk. rewrite (IF.sym_inj lp _ _ _ Hs Hbm). unfold IF.mpi_kept_a, IF.mpi_kept.
        cbn [app In]. tauto. }
      assert (Np : b <> pb).
      { intros ->. apply Hk. rewrite (IF.sym_inj lp _ _ _ Hs Hpb). unfold IF.mpi_kept_a, IF.mpi_kept.
        cbn [app In]. tauto. }
      unfold IF.byval in Hb. destruct (access_mode (typeof lv)) as [ch | | |] eqn:Ea; try discriminate Hb.
      inv As.
      + match goal with St : Mem.storev _ _ _ _ = Some _ |- _ =>
          unfold Mem.storev in St; exact (kv_store_out _ _ _ _ _ _ St (or_introl Nb) (or_introl Np)) end.
      + congruence.
      + match goal with Hbf : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end.
        match goal with St : Mem.storev _ _ _ _ = Some _ |- _ =>
          unfold Mem.storev in St; exact (kv_store_out _ _ _ _ _ _ St (or_introl Nb) (or_introl Np)) end.
  Qed.

  Lemma vk_call_sound : forall vg vm, (forall g, In g vg -> VG g) -> (forall g, In g vm -> VM g) ->
    forall o a al le m t le' m' out, vk_call vg vm o a al = true ->
    le ! INT._m = Some (Vptr bm Ptrofs.zero) -> GN m ->
    exec_stmt function_entry2 ge empty_env le m (Scall o a al) t le' m' out ->
    KV m m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero).
  Proof.
    intros vg vm HG HM o a al le m t le' m' out Hok Hm G Hx.
    unfold vk_call in Hok. apply andb_prop in Hok as [Ho Hok].
    destruct a; try discriminate Hok. destruct t0; try discriminate Hok.
    apply call_inv in Hx as (tya & tyr & cco & vf & vargs & fd & vres & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
    cbn in Hcf. injection Hcf as <- <- <-.
    destruct (CollWalk.evf ge m le i _ vf Evf eq_refl) as (bf & Hsf & ->).
    split.
    - apply orb_true_iff in Hok as [Hi | Hi].
      + exact (HG _ (IF.imem_in _ _ Hi) bf fd Hsf Hff m vargs t m' vres G Hcall).
      + apply andb_prop in Hi as [Hi Ha]. inv Eal; [discriminate Ha |].
        destruct a; try discriminate Ha.
        apply andb_prop in Ha as [Ha T2]. apply andb_prop in Ha as [T0 T1].
        apply Pos.eqb_eq in T0. apply IF.teq_ok in T1. apply IF.teq_ok in T2. subst.
        match goal with E1 : eval_expr _ _ _ _ (Etempvar _ _) _, C1 : sem_cast _ _ _ _ = Some _ |- _ =>
          apply ev_temp in E1; rewrite Hm in E1; injection E1 as <-; cbn in C1; injection C1 as <- end.
        exact (HM _ (IF.imem_in _ _ Hi) bf fd Hsf Hff m _ t m' vres G Hcall).
    - destruct o as [x |]; cbn [set_opttemp]; [| exact Hm].
      apply negb_true_iff, Pos.eqb_neq in Ho. rewrite PTree.gso by congruence. exact Hm.
  Qed.

  Lemma vk_walk : forall vg vm, (forall g, In g vg -> VG g) -> (forall g, In g vm -> VM g) ->
    forall le m s t le' m' out, exec_stmt function_entry2 ge empty_env le m s t le' m' out ->
    vk_chk vg vm s = true -> le ! INT._m = Some (Vptr bm Ptrofs.zero) -> GN m ->
    KV m m' /\ le' ! INT._m = Some (Vptr bm Ptrofs.zero).
  Proof.
    intros vg vm HG HM le m s t le' m' out Hx Hc Hm G.
    destruct (AudioBodies.lw_walk ge empty_env (fun m1 => KV m m1 /\ GN m1)
                (fun le1 => le1 ! INT._m = Some (Vptr bm Ptrofs.zero)) vk_set vk_store (vk_call vg vm)) with
      (e1 := empty_env) (le := le) (m := m) (s := s) (t := t) (le' := le') (m' := m') (out := out)
      as ((A & _) & B); auto.
    - intros id a le0 m1 v Hs P _ _. unfold vk_set in Hs. apply negb_true_iff, Pos.eqb_neq in Hs.
      rewrite PTree.gso by congruence. exact P.
    - intros lv rhs le0 m1 t0 le1 m2 out0 Hok P Hx0 (A & B).
      pose proof (vk_store_sound _ _ _ _ _ _ _ _ Hok P Hx0) as C. exact (conj (kv_trans _ _ _ A C) (kv_gn _ _ C B)).
    - intros o a al le0 m1 t0 le1 m2 out0 Hok P Hx0 (A & B).
      destruct (vk_call_sound vg vm HG HM _ _ _ _ _ _ _ _ _ Hok P B Hx0) as (C & D).
      split; [exact (conj (kv_trans _ _ _ A C) (kv_gn _ _ C B)) | exact D].
    - split; [apply kv_refl | exact G].
  Qed.

  Lemma vm_body : forall vg vm fid f ps,
    (forall b fd, Genv.find_symbol ge fid = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
       fd = Internal f) ->
    fn_vars f = nil -> fn_params f = (INT._m, tptr IF.tMSx) :: ps -> IF.imem INT._m (map fst ps) = false ->
    vk_chk vg vm (fn_body f) = true -> (forall g, In g vg -> VG g) -> (forall g, In g vm -> VM g) -> VM fid.
  Proof.
    intros vg vm fid f ps Hfd Hv Hp Hn Hc HG HM b fd Hs Hf m rest t m' vr G H.
    rewrite (Hfd b fd Hs Hf) in H.
    destruct (IF.fentry_r lp _ _ _ _ _ _ H Hv) as (le & le' & out & Hb & Hx & _).
    rewrite Hp in Hb. cbn [bind_parameter_temps] in Hb.
    refine (proj1 (vk_walk vg vm HG HM _ _ _ _ _ _ _ Hx Hc _ G)).
    rewrite (bind_nin _ _ _ _ INT._m Hb (IF.imem_nin _ _ Hn)). apply PTree.gss.
  Qed.

  (* ==================================================================== *)
  (* The finish: MpiRows' OUT for a handler ending in a plain action.      *)
  (* ==================================================================== *)
  Lemma used_act_dec : forall a, In a AnimWorld.anim_acts -> In a used_acts.
  Proof. clear PX. intros a H. unfold AnimWorld.anim_acts, used_acts, pole_acts in *. cbn [In] in *. tauto. Qed.

  Lemma fin_other {tk : Prop} : forall km m m' c a' s' t' v', AT bm pb km m -> fworld lp bm m -> mpi_in bm m -> FR bm m ->
    read_cells bm m c -> IF.Inv lp bm pb km m AUD 0 m' -> CLK lp bm m m' ->
    Mem.load Mint32 m' bm 12 = Some (Vint a') -> Mem.load Mint16unsigned m' bm 24 = Some (Vint s') ->
    Mem.load Mint16unsigned m' bm 26 = Some (Vint t') ->
    Mem.load Mfloat32 m' bm 64 = Some (Vsingle (c_posy c)) -> Mem.load Mfloat32 m' bm 76 = Some (Vsingle v') ->
    ~ In (Int.unsigned a') used_acts ->
    MCh c (mkCells a' s' t' (c_posy c) v' (c_floorh c) (c_gfxy c)) ->
    (In (Int.unsigned a') FfKeepCheck.dlg_acts -> a' = c_action c \/ (tk /\ MarioFoot.talked bm m)) -> OUT lp bm tk m m' c.
  Proof.
    clear PX. intros km m m' c a' s' t' v' (Hkm & Hmo & Hcl) FW HIn HF Hc HI HK La Ls Lt Ly Lv Nu HM HD.
    pose proof HIn as (CS & SK).
    pose proof Hc as (C1 & C2 & C3 & C4 & C5 & C6 & bo & oo & C7 & C8).
    pose proof (MK.mk_mo lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI) as Lmo.
    assert (KY : Mem.load Mfloat32 m' bm OFS_POSY = Mem.load Mfloat32 m bm OFS_POSY)
      by (rewrite C4; exact Ly).
    split.
    { apply (MK.mk_MF lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI).
      { intros a L Ia. rewrite La in L. injection L as <-. exfalso. exact (Nu Ia). }
      { intros a L Ia. rewrite La in L. injection L as <-. exfalso. exact (Nu Ia). }
      apply (MarioFoot.dlg_act bm m m' a' La). intros I. destruct (HD I) as [-> | T]; [left; exact C1 | right; exact T]. }
    split.
    { apply (MK.mk_fworld lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI HK).
      - exact (used_ok_other bm m' a' La Nu).
      - intros a L Ia. rewrite La in L. injection L as <-. exfalso. exact (Nu (used_act_dec _ Ia)). }
    split.
    { split; [split |].
      - exact (MK.mk_mlist lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI).
      - intros a L Ia. rewrite La in L. injection L as <-. exfalso. exact (Nu Ia).
      - exact (MK.mk_slack lp bm pb Hbm Hpb km 0 m m' Hkm FW HI SK KY). }
    split; [exact (MK.mk_fresh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI HF KY SK) |].
    exists (mkCells a' s' t' (c_posy c) v' (c_floorh c) (c_gfxy c)). split; [| exact (conj HM eq_refl)].
    change OFS_MARIOOBJ with 136 in C7. change Mptr with Mint32 in C7. rewrite Hmo in C7. injection C7 as <- <-.
    split; [exact La |]. split; [exact Ls |]. split; [exact Lt |]. split; [exact Ly |]. split; [exact Lv |].
    split; [cbn [c_floorh]; rewrite (MK.mk_floorh lp bm pb Hbm Hpb km 0 m m' Hkm FW HI); exact C6 |].
    exists pb, (Ptrofs.repr (km * 608)). split; [exact Lmo |]. cbn [c_gfxy].
    rewrite (MK.mk_gfxy lp bm pb Hbm Hpb km 0 m m' Hkm FW HI). exact C8.
  Qed.

  (* the finish when every value cell and Mario's object are kept, any action *)
  Lemma fin_kv {tk : Prop} : forall km m m' c, AT bm pb km m -> fworld lp bm m -> mpi_in bm m -> FR bm m ->
    read_cells bm m c -> IF.Inv lp bm pb km m AUD 0 m' -> CLK lp bm m m' ->
    (forall o, km * 608 <= o < km * 608 + 608 -> PX o) -> KV m m' -> OUT lp bm tk m m' c.
  Proof.
    intros km m m' c (Hkm & Hmo & _) FW (CS & SK) HF Hc HI HK HP K.
    pose proof (w_gn lp bm m FW) as G.
    assert (Vb : forall id b, Genv.find_symbol ge id = Some b -> Mem.valid_block m b)
      by (intros id b Hs; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hs) G)).
    assert (S1 : MK.same_bm bm m m').
    { intros ch z H.
      assert (U : Mem.unchanged_on (fun b i => b = bm /\ (VR i \/ IF.bm_prot 0 i)) m m').
      { constructor.
        - exact (Mem.unchanged_on_nextblock _ _ _ K).
        - intros b i k p (-> & [Hv | Hp]) V.
          + exact (Mem.unchanged_on_perm _ _ _ K bm i k p (or_introl (conj eq_refl Hv)) V).
          + exact (Mem.unchanged_on_perm _ _ _ (proj1 HI) bm i k p (IF.nfp_bm lp bm pb km m AUD 0 Hbm Hpb Hkm G i Hp) V).
        - intros b i (-> & [Hv | Hp]) P.
          + exact (Mem.unchanged_on_contents _ _ _ K bm i (or_introl (conj eq_refl Hv)) P).
          + exact (Mem.unchanged_on_contents _ _ _ (proj1 HI) bm i (IF.nfp_bm lp bm pb km m AUD 0 Hbm Hpb Hkm G i Hp) P). }
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Vb _ _ Hbm)). intros i Hi. split; [reflexivity |].
      unfold VR, VRL. destruct (H i Hi) as [X | [X | [X | [X | [X | X]]]]];
        [left; exists (12, 16) | left; exists (24, 28) | left; exists (64, 68) | left; exists (76, 80)
        | left; exists (128, 132) | right; exact X]; (split; [cbn; tauto | cbn [fst snd]; lia]). }
    assert (S2 : MK.same_pp pb km m m').
    { apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ K (Vb _ _ Hpb)). intros i Hi. right. split; [reflexivity |].
      apply HP. rewrite (us km Hkm) in Hi. unfold POLEPOS_OFF, RAW_OFF in Hi. cbn in Hi. lia. }
    destruct (MK.ms_all lp bm pb Hbm Hpb km 0 m m' Hkm Hmo CS FW HI HK S1 S2) as (A & B & C & D & E).
    split; [exact (MK.mk_MF lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI (proj2 B) (MK.ms_use lp bm pb Hbm Hpb km 0 m m' Hkm Hmo FW HI S1 True) _ (dlg_c bm m m' c Hc (C c Hc))) |].
    split; [exact A |]. split; [exact (conj B (D SK)) |]. split; [exact (E SK HF) |].
    exists c. split; [exact (C c Hc) | split; [apply rt_refl | reflexivity]].
  Qed.

  (* the action change the attack handlers make: ACT_PUNCHING -> ACT_MOVE_PUNCHING *)
  Lemma punch_move : forall c, budget_ok c -> c_action c = Int.repr 8389504 ->
    MCh c (mkCells (Int.repr 8389719) (c_state c) (c_timer c) (c_posy c) (c_vely c) (c_floorh c) (c_gfxy c)).
  Proof.
    clear PX. intros c Hb E. apply rt_step. split; [exact (proj1 Hb) |].
    assert (G : mode_of c = M_Ground).
    { unfold mode_of. rewrite E. reflexivity. }
    apply (S_attach _ _ _ _ _ (R2 (c_posy c))).
    - left. split; [exact G | lra].
    - cbn [c_posy]. lra.
    - right. split; [reflexivity | exact G].
    - unfold launch_cap, mode_of. cbn. exact I.
    - cbn [c_action]. intros X. exfalso. discriminate X.
  Qed.
End VK.
