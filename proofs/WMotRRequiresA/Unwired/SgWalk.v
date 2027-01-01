(* SgWalk.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- SpawnWalk's walk with its switch SKeep on: the natives that *)
(* spawn keep SlotGfx.SG over every slot, list 12 and the free ones too.                                                                 *)
(*   T1, X2     OtherTab's two layers (and all of LinkWalk's table) with the model arguments of kind KMat; tab_lost: what does not pass     *)
(*   set_w      cur_obj_set_model as a leaf (SetMdl.set_store)                                                                         *)
(*   nat_sg     a body of either layer, run on a slot that is not Mario's, keeps SpawnWalk's invariant and SG                             *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor area object_helpers math_util behavior_actions.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require SpawnNv.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SetBhv OrientLeaf OtherTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx SetMdl PrevNull.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Module SX := SlotGfx.
Module MI := ModelIds.
Local Instance sk_l : SKeep | 0 := Some MI.LOADED.
Definition SETM : ident := object_helpers._cur_obj_set_model.

(* ---- 1. the tables ---- *)
Fixpoint mk_at (f : ident) (n : nat) (ks : list ak) : list ak :=
  match ks with [] => [] | k :: r => (if MI.at_pos f n then AK KMat else k) :: mk_at f (S n) r end.
Definition mk (T : list (ident * nat * list ak)) : list (ident * nat * list ak) := map (fun c : ident * nat * list ak => let '(f, i, ks) := c in (f, i, mk_at f 0 ks)) T.
Definition lvs (W : list (Z * Z)) : atab := (SPAWN, [any; any; mdk; AB]) :: (if wx W then [] else [(SETM, [AK KMat])]) ++ l_leaves.
Definition tofS (W : list (Z * Z)) (T : list (ident * nat * list ak)) : atab := map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) T ++ lvs W.
Definition entS (W : list (Z * Z)) (tab : atab) (c : ident * nat * list ak) : bool :=
  let '(fid, i, ks) := c in match s_body fid i with Some (ce, f) => w_fun W bset ce tab lrft (mem_i fid lrft) ks f | None => false end.
Definition tab2S (T : list (ident * nat * list ak)) : atab := (CPF, [any]) :: (SetBhv.SBH, [AG SetBhv.YC]) :: (OrientLeaf.ORI, [AK KSelf; any; any; any]) :: tofS [] T.
Definition tabxS (T X : list (ident * nat * list ak)) : atab := map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) X ++ tab2S T.
Fixpoint layS (T X : list (ident * nat * list ak)) : bool :=
  match X with
  | [] => true
  | (fid, i, ks) :: r => negb (mem_i fid lrft) && match s_body fid i with Some (ce, f) => c_fun bset ce (tabxS T r) lrft ks f | None => false end && layS T r
  end.
Fixpoint shS (n : nat) (T : list (ident * nat * list ak)) : list (ident * nat * list ak) := match n with O => T | S n => shS n (filter (entS [] (tofS [] T)) T) end.
Definition T0 : list (ident * nat * list ak) := Eval vm_compute in filter (fun c : ident * nat * list ak => negb (Pos.eqb (fst (fst c)) SETM)) (mk OtherTab.otab).
Definition T1 : list (ident * nat * list ak) := Eval vm_compute in shS 6 T0.
(* each over the kept ones after it, as layS asks *)
Fixpoint keepX (T X : list (ident * nat * list ak)) : list (ident * nat * list ak) :=
  match X with
  | [] => []
  | (fid, i, ks) :: r => let r' := keepX T r in
      if match s_body fid i with Some (ce, f) => c_fun bset ce (tabxS T r') lrft ks f | None => false end then (fid, i, ks) :: r' else r'
  end.
Definition X2 : list (ident * nat * list ak) := Eval vm_compute in keepX T1 (mk OtherTab.xtab_p).
Definition names (T : list (ident * nat * list ak)) : list string := map (fun c : ident * nat * list ak => string_of_ident (fst (fst c))) T.
Definition minus (A B : list (ident * nat * list ak)) : list string := names (filter (fun c : ident * nat * list ak => negb (existsb (fun d : ident * nat * list ak => Pos.eqb (fst (fst d)) (fst (fst c))) B)) A).
Lemma T1_ok : forallb (entS [] (tofS [] T1)) T1 = true. Proof. vm_compute. reflexivity. Qed.
Lemma X2_ok : layS T1 X2 = true. Proof. vm_compute. reflexivity. Qed.
(* the two apply_drag bodies and their caller store through a pointer to a cell; the others take the model from a SpawnParticlesInfo *)
Lemma tab_lost : (List.length T0, minus T0 T1, minus OtherTab.xtab_p X2) =
  (135%nat, ["bhv_star_key_collection_puff_spawner_loop"; "spawn_mist_from_global"; "apply_drag_to_value"; "cur_obj_apply_drag_xz"; "bhv_white_puff_exploding_loop";
    "cur_obj_spawn_particles"; "spawn_mist_particles_variable"]%string, ["bhv_pound_white_puffs_init"; "bhv_ground_snow_init"; "bhv_ground_sand_init"]%string).
Proof. vm_compute. reflexivity. Qed.
Lemma cpfS_ok : match s_body CPF 9 with Some (ce, f) => c_fun bset ce [] [] [any] f | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* ---- 2. on the real program ---- *)
Section SGW.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol ln tb : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Hypothesis Sn : Genv.find_symbol G SX.LGN = Some ln.
  Hypothesis St : Genv.find_symbol G SX.LGT = Some tb.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WON := (WInv lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation WOFF := (WInv (SK := None) lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation WSEM W := (w_sem lp pool gB la fl gol k0 nb0 Q W L9 L4).
  Notation WR W := (WRel lp pool k0 nb0 Q W).
  Lemma won_off : forall m, WON m -> WOFF m.
  Proof. intros m [A B C D E F I _]. constructor; try assumption. intros L X. discriminate X. Qed.
  Lemma woff_on : forall m, WOFF m -> SGL lp pool MI.LOADED m -> WON m.
  Proof. intros m [A B C D E F I _] S. constructor; try assumption. intros L X. injection X as <-. exact S. Qed.
  Lemma won_sgl : forall m, WON m -> SGL lp pool MI.LOADED m.
  Proof. intros m H. exact (j_s _ _ _ _ _ _ _ _ _ _ _ m H _ eq_refl). Qed.
  Lemma vg : forall m g b, WOFF m -> Genv.find_symbol G g = Some b -> Mem.valid_block m b.
  Proof. intros m g b H S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) (Ple_trans _ _ _ Hnb0 (w_nb (SK := None) _ _ _ _ _ _ _ _ _ _ _ m H))). Qed.

  Lemma set_w : forall b fd, Genv.find_symbol G SETM = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM [] fd [AK KMat] false.
  Proof.
    intros b fd Hs Hff m va t m' vr Hev Hva H.
    assert (Efd : fd = Internal object_helpers.f_cur_obj_set_model) by (refine (is_fn lp H12 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity). subst fd.
    inversion Hva as [| ? v1 ? l1 P1 F1]; subst. inversion F1; subst. destruct P1 as (L & z & E & Iz & Rz & ->). injection E as <-.
    destruct (won_sgl m H) as ((ln' & tb' & Sn' & St' & T) & C & N). change (Genv.find_symbol G SX.LGN = Some ln') in Sn'. change (Genv.find_symbol G SX.LGT = Some tb') in St'.
    rewrite Sn in Sn'. injection Sn' as <-. rewrite St in St'. injection St' as <-.
    pose proof (i_co _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ m H)) as Co.
    destruct (SetMdl.set_store lp H12 pool gB tb k0 z m t m' vr Hp HgB St ltac:(intros ln' Sn'; change (Genv.find_symbol G SX.LGN = Some ln') in Sn'; rewrite Sn in Sn'; injection Sn' as <-; exact T) Hk0 Co Rz Hev) as (v & Lv & S).
    pose proof (won_off m H) as H0.
    assert (Go : forall g b0 y, Genv.find_symbol G g = Some b0 -> Pos.eqb g OLP._gObjectPool = false -> Mem.load Mint32 m' b0 y = Mem.load Mint32 m b0 y).
    { intros g b0 y S0 Ne. apply (Mem.load_store_other _ _ _ _ _ _ S). left. intros ->. apply Pos.eqb_neq in Ne. exact (Ne (Genv.genv_vars_inj G _ _ S0 Hp)). }
    assert (I : WOFF m' /\ WR [] m m').
    { eapply (w_inv (SK := None)); try eassumption; try reflexivity. eapply Mem.store_unchanged_on; [ exact S | ]. cbn [size_chunk]. intros i Hi.
      eapply (dfx_off (SK := None) lp pool gB Hp HgB k0 nb0 Q [] k0 20 4 i Hk0); [ lia | vm_compute; discriminate | reflexivity | reflexivity | exact Hi | ].
      apply (qc_off pool k0 Q [] eq_refl k0 20 4 i HQ ltac:(intros X; discriminate X)); [ lia | vm_compute; discriminate | exact Hi ]. }
    destruct I as (I & R). split; [ | split; [ exact R | discriminate ] ]. apply (woff_on m' I). split; [ | split ].
    - exists ln, tb. split; [ exact Sn | split; [ exact St | rewrite (Go _ ln 0 Sn eq_refl); exact T ] ].
    - intros j Hj. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact (C j Hj) | right; cbn [size_chunk]; unfold OW.OSZ; lia ].
    - intros j Hj. destruct (Z.eq_dec j k0) as [-> | Nj].
      + exists v. split; [ | right; exists tb, z; split; [ exact St | split; [ exact Iz | rewrite (Go _ tb _ St eq_refl); exact Lv ] ] ].
        rewrite (Mem.load_store_same _ _ _ _ _ _ S). f_equal. pose proof (Mem.load_type _ _ _ _ _ Lv) as E. destruct v; try (destruct E; fail); reflexivity.
      + destruct (N j Hj) as (w & Lw & D). exists w. split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact Lw | right; cbn [size_chunk]; unfold OW.OSZ; lia ] | ].
        destruct D as [D | (tb0 & y & S0 & Iy & Ly)]; [ left; exact D | right ]. exists tb0, y. split; [ exact S0 | split; [ exact Iy | rewrite (Go _ tb0 _ S0 eq_refl); exact Ly ] ].
  Qed.

  Section TAB.
  Variable W : list (Z * Z).
  Hypothesis HW : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W = true.
  Variable T : list (ident * nat * list ak).
  Hypothesis Tok : forallb (entS W (tofS W T)) T = true.
  Lemma tofS_good : forall f ks, a_find f (tofS W T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_good lp pool gB la fl gol k0 nb0 Q W L9 L4 (tofS W T) lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. destruct (a_find_split T (lvs W) f ks H) as [(i & Hin) | Hl'].
    - pose proof (proj1 (forallb_forall _ _) Tok _ Hin) as Hc. unfold entS in Hc. destruct (s_body f i) as [(ce, fn) |] eqn:B; [ | discriminate Hc ].
      destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & Hce). left. exists fn, ce. auto.
    - right. unfold a_find, lvs in Hl'. cbn [find fst app] in Hl'.
      destruct (Pos.eqb SPAWN f) eqn:E1; [ apply Pos.eqb_eq in E1; subst f; injection Hl' as <-;
        exact (spawn_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HW eq_refl b fd Hs Hff) | ].
      assert (Hl2 : (W = [] /\ f = SETM /\ ks = [AK KMat]) \/ a_find f l_leaves = Some ks).
      { destruct W as [| r W']; cbn [wx app] in Hl'; [ | right; exact Hl' ]. cbn [find fst] in Hl'. destruct (Pos.eqb SETM f) eqn:E2; [ | right; exact Hl' ].
        left. apply Pos.eqb_eq in E2. injection Hl' as <-. auto. }
      destruct Hl2 as [(W0 & -> & ->) | Hl2]; [ rewrite W0; exact (set_w b fd Hs Hff) | ]. clear Hl'.
      unfold a_find, l_leaves in Hl2. cbn [find fst] in Hl2. rewrite E1 in Hl2.
      destruct (Pos.eqb math_util._sqrtf f) eqn:E2; [ apply Pos.eqb_eq in E2; subst f; injection Hl2 as <-;
        exact (sqrtf_w lp H12 Hsq pool gB la fl gol k0 nb0 Q W L9 L4 b fd Hs Hff) | ].
      destruct (Pos.eqb math_util._mtxf_rotate_zxy_and_translate f) eqn:E3; [ apply Pos.eqb_eq in E3; subst f; injection Hl2 as <-;
        exact (rot_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HW b fd Hs Hff) | ].
      discriminate Hl2.
  Qed.
  Theorem tofS_sem : forall f ks, a_find f (tofS W T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM W fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff.
    exact (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HQ HW (tofS W T) lrft tofS_good fd ks _ (tofS_good f ks H b fd Hs Hff)).
  Qed.
  End TAB.

  Section TAB2.
  Variable T : list (ident * nat * list ak).
  Hypothesis Tok : forallb (entS [] (tofS [] T)) T = true.
  Lemma tab2S_sem : forall f ks, a_find f (tab2S T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM [] fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. unfold a_find, tab2S in H. cbn [find fst] in H. destruct (Pos.eqb CPF f) eqn:E.
    - apply Pos.eqb_eq in E. subst f. cbn [option_map snd] in H. injection H as <-. pose proof cpfS_ok as C. destruct (s_body CPF 9) as [(ce, fn) |] eqn:B; [ | discriminate C ].
      destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & Hce). change (mem_i CPF lrft) with false.
      refine (c_fun_ok lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl [] [] _ eq_refl ce [any] fn Hce C).
      intros f ks H. discriminate H.
    - destruct (Pos.eqb SetBhv.SBH f) eqn:E2.
      { apply Pos.eqb_eq in E2. subst f. cbn [option_map snd] in H. injection H as <-. change (mem_i SetBhv.SBH lrft) with false.
        exact (SetBhv.sbh_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ b fd Hs Hff). }
      destruct (Pos.eqb OrientLeaf.ORI f) eqn:E3.
      { apply Pos.eqb_eq in E3. subst f. cbn [option_map snd] in H. injection H as <-. change (mem_i OrientLeaf.ORI lrft) with false.
        exact (OrientLeaf.ori_w lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ b fd Hs Hff). }
      exact (tofS_sem [] eq_refl T Tok f ks H b fd Hs Hff).
  Qed.
  Theorem xS_sem : forall X, layS T X = true -> forall f i ks, In (f, i, ks) X -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM [] fd ks false.
  Proof.
    induction X as [| ((g & j) & kg) r IH]; intros Ok f i ks I b fd Hs Hff; [ destruct I | ]. cbn [layS] in Ok.
    apply andb_prop in Ok as (Ok & Or). apply andb_prop in Ok as (Nr & C).
    destruct I as [E | I]; [ | exact (IH Or f i ks I b fd Hs Hff) ]. injection E as -> -> ->.
    destruct (s_body f i) as [(ce, fn) |] eqn:B; [ | discriminate C ]. destruct (body_at lp H12 _ _ _ _ _ _ B Hs Hff) as (-> & Hce).
    refine (c_fun_ok lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl (tabxS T r) lrft _ eq_refl ce ks fn Hce C).
    intros f1 ks1 F b1 fd1 S1 F1. right. destruct (a_find_split r (tab2S T) f1 ks1 F) as [(i1 & I1) | F2]; [ | exact (tab2S_sem f1 ks1 F2 b1 fd1 S1 F1) ].
    replace (mem_i f1 lrft) with false; [ exact (IH Or f1 i1 ks1 I1 b1 fd1 S1 F1) | ].
    clear -Or I1. induction r as [| ((g2 & j2) & k2) r IHr]; [ destruct I1 | ]. cbn [layS] in Or. apply andb_prop in Or as (O1 & O2). apply andb_prop in O1 as (O1 & _).
    destruct I1 as [E | I1]; [ injection E as -> -> ->; symmetry; apply negb_true_iff; exact O1 | exact (IHr O2 I1) ].
  Qed.
  End TAB2.

  (* ---- 3. SG ---- *)
  Lemma sgl_of : forall m, SX.SG G m -> SGL lp pool MI.LOADED m.
  Proof.
    intros m [T C N _]. split; [ exists ln, tb; split; [ exact Sn | split; [ exact St | exact (T ln tb Sn St) ] ] | split ].
    - intros k Hk. exact (C pool k Hp Hk).
    - intros k Hk. exact (N pool k Hp Hk).
  Qed.
  Lemma sg_of : forall m, SGL lp pool MI.LOADED m -> PrevNull.prev_null G m -> SX.SG G m.
  Proof.
    intros m ((l1 & t1 & S1 & S2 & T) & C & N) P. constructor; [ | | | exact P ].
    - intros b0 b1 X Y. unfold SX.LGN in X. unfold SX.LGT in Y. rewrite S1 in X. rewrite S2 in Y. injection X as <-. injection Y as <-. exact T.
    - intros p k S Hk. change (Genv.find_symbol G OLP._gObjectPool = Some p) in S. rewrite Hp in S. injection S as <-. exact (C k Hk).
    - intros p k S Hk. change (Genv.find_symbol G OLP._gObjectPool = Some p) in S. rewrite Hp in S. injection S as <-. exact (N k Hk).
  Qed.
  (* Mario's slot is tracked, or it is the running one and W has its prevObj *)
  Definition mar_in (W : list (Z * Z)) (m : mem) : Prop := forall gmo k, Genv.find_symbol G OLP._gMarioObject = Some gmo -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) ->
    Q k \/ (k = k0 /\ exists r, In r W /\ fst r <= 108 /\ 112 <= snd r).
  Lemma prev_keep : forall W m m', WOFF m -> WR W m m' -> mar_in W m -> PrevNull.prev_null G m -> PrevNull.prev_null G m'.
  Proof.
    intros W m m' H (R & U & _) MQ P p gmo k S1 S2 Hk L. change (Genv.find_symbol G OLP._gObjectPool = Some p) in S1. rewrite Hp in S1. injection S1 as <-.
    rewrite (x_ld lp pool Hp k0 nb0 Hnb0 Mint32 m m' _ gmo 0 (w_nb (SK := None) _ _ _ _ _ _ _ _ _ _ _ m H) R S2 eq_refl eq_refl) in L.
    rewrite <- (P pool gmo k Hp S2 Hk L). change PrevNull.O_PREV with 108. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (vg m _ _ H Hp)).
    intros i Hi. cbn [size_chunk] in Hi. split; [ reflexivity | ]. destruct (MQ gmo k S2 Hk L) as [Qk | (-> & rg & Ir & A1 & A2)]; [ left | right; exists rg; split; [ exact Ir | lia ] ].
    exists k, (i - k * OW.OSZ). split; [ exact Qk | split; [ exact Hk | split; [ | lia ] ] ].
    unfold Dq. right. right. left. split; [ reflexivity | lia ].
  Qed.
  Theorem sem_sg : forall W fd ks rf, WSEM W fd ks rf -> forall m va t m' vr, eval_funcall function_entry2 G m fd va t m' vr ->
    Forall2 (akw lp pool gB k0 nb0 Q W) ks va -> WOFF m -> mar_in W m -> SX.SG G m -> WOFF m' /\ WR W m m' /\ SX.SG G m'.
  Proof.
    intros W fd ks rf S m va t m' vr Ev Va H MQ S0. destruct (S m va t m' vr Ev Va (woff_on m H (sgl_of m S0))) as (I & R & _).
    split; [ exact (won_off m' I) | split; [ exact R | ] ]. exact (sg_of m' (won_sgl m' I) (prev_keep W m m' H R MQ (SX.sg_prv G m S0))).
  Qed.
  Theorem nat_sg : forall f i ks b fd, In (f, i, ks) X2 \/ a_find f (tofS [] T1) = Some ks -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m va t m' vr, eval_funcall function_entry2 G m fd va t m' vr -> Forall2 (akw lp pool gB k0 nb0 Q []) ks va -> WOFF m -> mar_in [] m -> SX.SG G m ->
    WOFF m' /\ WR [] m m' /\ SX.SG G m'.
  Proof.
    intros f i ks b fd [I | I] Hs Hff; eapply sem_sg; [ exact (xS_sem T1 T1_ok X2 X2_ok f i ks I b fd Hs Hff) | exact (tofS_sem [] eq_refl T1 T1_ok f ks I b fd Hs Hff) ].
  Qed.
End SGW.
