(* ======================================================================= *)
(* SpawnHold.v -- A SPAWN KEEPS CLAUSE H, for any native SpawnWalk accepts.  *)
(*   w_tab_sem   every body of LinkWalk's table (spawn_object, the particle  *)
(*               spawners, the box's action 1, the lid's natives, the coin   *)
(*               formation's init ...) keeps WInv / WRel                     *)
(*   s_tab_sem   the bodies that only write slots they spawned also keep the *)
(*               running slot's own cells W0s (all but 392..396)               *)
(*   contents_w  exclamation_box_spawn_contents keeps W0; raw 1 (140..144)   *)
(*               stays or gains the bit 1 << 14 (star_run)                   *)
(*   trk, winv_mk   the tracked slots: the lists of Mario, the buddies and   *)
(*               the surface objects, but the running one; WInv from obj_w's *)
(*               and lvl_w's clauses                                         *)
(*   keep_hk, keep_sd   WRel gives OtherKeep.Hk and the surface half SDk     *)
(*   tab_hold    a native of a walked table keeps H and its own RSL cells,    *)
(*               if its slot is no lid, buddy or box; spawn_hold: at ltab    *)
(* Free slot and eviction (the pool full) both: ObjOrigin.origin_real.       *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util camera surface_load behavior_script mario level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing Tabs ObjMake RenderAnim FfWorld BhvVM ObjAlloc ObjLoop SpawnNv LsContract UnloadObj
  SurfXf SurfObj WpKit.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk LinkBox.
From SM64.Proofs.WMotRRequiresA Require Import SpawnWalk.
From SM64.Proofs.WMotRRequiresA Require OrientLeaf SetBhv.
From SM64.Proofs.WMotRRequiresA Require BoxSpawn LidReal.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidPlace LidUpd LidSurf OtherKeep SurfMore.
Import ListNotations.
Local Open Scope Z_scope.
Module RA := RenderAnim.
Module OLP := object_list_processor.

(* ---- 1. the tables ---- *)
Definition w_ent_ok (W : list (Z * Z)) (tab : atab) (c : ident * nat * list ak) : bool :=
  let '(fid, i, ks) := c in
  match s_body fid i with Some (ce, f) => w_fun W bset ce tab lrft (mem_i fid lrft) ks f | None => false end.
Definition tof (T : list (ident * nat * list ak)) : atab := map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) T ++ l_leaves.
(* the second layer: clear_particle_flags as a leaf, and bodies with a clear of their own *)
Definition CPF : ident := BO._clear_particle_flags.
Definition tab2 (T : list (ident * nat * list ak)) : atab := (CPF, [any]) :: (SetBhv.SBH, [AG SetBhv.YC]) :: (OrientLeaf.ORI, [AK KSelf; any; any; any]) :: tof T.
(* a list of such bodies, each checked over the ones after it *)
Definition tabx (T X : list (ident * nat * list ak)) : atab := map (fun c : ident * nat * list ak => let '(g, _, ks) := c in (g, ks)) X ++ tab2 T.
Fixpoint lay_ok {PK : PKeep} (T X : list (ident * nat * list ak)) : bool :=
  match X with
  | [] => true
  | (fid, i, ks) :: r => negb (mem_i fid lrft) && match s_body fid i with Some (ce, f) => c_fun bset ce (tabx T r) lrft ks f | None => false end && lay_ok T r
  end.
Lemma cpf_ok : forall PK : PKeep, match s_body CPF 9 with Some (ce, f) => c_fun bset ce [] [] [any] f | None => false end = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.
Lemma all_ok : forallb (w_ent_ok [] (tof ltab)) ltab = true.
Proof. vm_compute. reflexivity. Qed.
(* the running slot's cells: all but the links, gfx's first words, 140..144 (raw 1) and 392..396 (raw 64) *)
Definition W0 : list (Z * Z) := [(16, 96); (104, 140); (144, 392); (396, 608)].
(* the same with raw 1, which only the star's branch of the box's contents touches *)
Definition W0s : list (Z * Z) := [(16, 96); (104, 392); (396, 608)].
Definition snames : list ident := [object_helpers._obj_copy_pos; object_helpers._obj_copy_angle; object_helpers._obj_copy_pos_and_angle;
  object_helpers._obj_scale_xyz; object_helpers._obj_scale; object_helpers._random_u16; object_helpers._random_float; object_helpers._random_f32_around_zero;
  object_helpers._spawn_object; BO._spawn_triangle_break_particles; object_helpers._cur_obj_spawn_particles; BO._create_sound_spawner; BO._spawn_mist_particles_variable].
Definition stab : list (ident * nat * list ak) := filter (fun c => mem_i (fst (fst c)) snames) ltab.
Lemma stab_ok : forallb (w_ent_ok W0s (tof stab)) stab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma W0_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W0 = true.
Proof. reflexivity. Qed.
Lemma W0s_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W0s = true.
Proof. reflexivity. Qed.
(* cur_obj_set_model: gfx's sharedChild *)
Definition W1 : list (Z * Z) := [(24, 96); (104, 608)].
Lemma W1_ok : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W1 = true.
Proof. reflexivity. Qed.
Definition mtab : list (ident * nat * list ak) := filter (fun c => Pos.eqb (fst (fst c)) object_helpers._cur_obj_set_model) ltab.
Lemma mtab_ok : forallb (w_ent_ok W1 (tof mtab)) mtab = true.
Proof. vm_compute. reflexivity. Qed.

Notation sself := [BO._t'13; BO._t'7; BO._t'8; BO._t'4; BO._t'5].
Notation sfr := ([BO._t'1; BO._contentsObj], @nil ident).
Notation CEB := (prog_comp_env BO.prog).
Notation cty := (Tstruct BO._ExclamationBoxContents noattr).
Notation fld f ty := (Efield (Ederef (Etempvar BO._contents (tptr cty)) cty) f ty).
Notation OBT := (tptr (Tstruct BO._Object noattr)).
Notation wchk sb s := (w_chk W0s bset CEB (tof stab) lrft sself [] sfr sb [] [] false s).
Lemma chk_call : wchk [BO._t'15] CALLS = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_set13 : wchk [] (Sset BO._t'13 (Evar BO._gCurrentObject OBT)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_mid : wchk [] (snd_s (fst_s BR)) = true. Proof. vm_compute. reflexivity. Qed.
(* what follows the spawn: four stores, the star's branch, break *)
Definition r0 : statement := snd_s BR.
Definition r1 := snd_s r0. Definition r2 := snd_s r1. Definition r3 := snd_s r2. Definition r4 := snd_s r3.
Lemma chk_r : wchk [] (fst_s r0) = true /\ wchk [] (fst_s r1) = true /\ wchk [] (fst_s r2) = true /\ wchk [] (fst_s r3) = true /\ wchk [] (fst_s (fst_s r4)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- 2. on the real program ---- *)
Section BOX.
  Context {PK : PKeep}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Variable Q : Z -> Prop.
  Variables L9 L4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Notation WSEM W := (w_sem lp pool gB la fl gol k0 nb0 Q W L9 L4).
  Notation INV := (WInv lp pool gB la fl gol k0 nb0 Q L9 L4).
  Notation TM := (Tw lp pool gB k0 nb0 Q W0s).
  Lemma i_tb' : forall m, INV m -> TABS G m.
  Proof. intros m H. exact (i_tb _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

  Section TAB.
  Variable W : list (Z * Z).
  Hypothesis HW : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W = true.
  Variable T : list (ident * nat * list ak).
  Hypothesis Tok : forallb (w_ent_ok W (tof T)) T = true.
  Lemma tof_good : forall f ks, a_find f (tof T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_good lp pool gB la fl gol k0 nb0 Q W L9 L4 (tof T) lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. destruct (a_find_split T l_leaves f ks H) as [(i & Hin) | Hl'].
    - pose proof (proj1 (forallb_forall _ _) Tok _ Hin) as Hc. unfold w_ent_ok, s_body in Hc.
      destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
      destruct ((prog_defmap p) ! f) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hc.
      left. exists fn, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
      + exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i p Hn) Edm Hs Hff).
      + intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
    - right. unfold a_find, l_leaves in Hl'. cbn [find fst] in Hl'.
      destruct (Pos.eqb SPAWN f) eqn:E1; [ apply Pos.eqb_eq in E1; subst f; injection Hl' as <-;
        exact (spawn_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HW eq_refl b fd Hs Hff) | ].
      destruct (Pos.eqb math_util._sqrtf f) eqn:E2; [ apply Pos.eqb_eq in E2; subst f; injection Hl' as <-;
        exact (sqrtf_w lp H12 Hsq pool gB la fl gol k0 nb0 Q W L9 L4 b fd Hs Hff) | ].
      destruct (Pos.eqb math_util._mtxf_rotate_zxy_and_translate f) eqn:E3; [ apply Pos.eqb_eq in E3; subst f; injection Hl' as <-;
        first [ exact (rot_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HW b fd Hs Hff) | exact (rot_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HQ HW b fd Hs Hff) | exact (rot_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HQ b fd Hs Hff) | exact (rot_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4  b fd Hs Hff) ] | discriminate Hl' ].
  Qed.
  Theorem tof_sem : forall f ks, a_find f (tof T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM W fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff.
    exact (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W L9 L4 HQ HW (tof T) lrft tof_good fd ks _ (tof_good f ks H b fd Hs Hff)).
  Qed.
  End TAB.
  (* THE SAME TABLE BY LinkWalk's WALK, when its check passes too: LRel keeps the running slot's parentObj *)
  Section LTAB.
  Variable T : list (ident * nat * list ak).
  Hypothesis Lok : forallb (l_ent_ok (tof T)) T = true.
  Lemma lof_good : forall f ks, a_find f (tof T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> l_good lp pool gB la fl gol k0 nb0 (tof T) lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. destruct (a_find_split T l_leaves f ks H) as [(i & Hin) | Hl'].
    - pose proof (proj1 (forallb_forall _ _) Lok _ Hin) as Hc. unfold l_ent_ok, s_body in Hc.
      destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate Hc ].
      destruct ((prog_defmap p) ! f) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hc.
      left. exists fn, (prog_comp_env p). split; [ | split; [ | exact Hc ] ].
      + exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i p Hn) Edm Hs Hff).
      + intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
    - right. unfold a_find, l_leaves in Hl'. cbn [find fst] in Hl'.
      destruct (Pos.eqb SPAWN f) eqn:E1; [ apply Pos.eqb_eq in E1; subst f; injection Hl' as <-;
        exact (spawn_leaf lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 eq_refl b fd Hs Hff) | ].
      destruct (Pos.eqb math_util._sqrtf f) eqn:E2; [ apply Pos.eqb_eq in E2; subst f; injection Hl' as <-;
        exact (sqrtf_leaf lp H12 Hsq pool gB la fl gol k0 nb0 b fd Hs Hff) | ].
      destruct (Pos.eqb math_util._mtxf_rotate_zxy_and_translate f) eqn:E3; [ apply Pos.eqb_eq in E3; subst f; injection Hl' as <-;
        exact (LinkBox.rot_leaf lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 b fd Hs Hff) | discriminate Hl' ].
  Qed.
  Theorem lof_sem : forall f ks, a_find f (tof T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> l_sem lp pool gB la fl gol k0 nb0 fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff.
    exact (l_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 (tof T) lrft lof_good fd ks _ (lof_good f ks H b fd Hs Hff)).
  Qed.
  Lemma l_par : forall m m' v, Ple nb0 (Mem.nextblock m) -> LRel lp pool k0 nb0 m m' ->
    Mem.load Mint32 m pool (k0 * OW.OSZ + 104) = Some v -> Mem.load Mint32 m' pool (k0 * OW.OSZ + 104) = Some v.
  Proof.
    intros m m' v N R L. rewrite <- L. refine (r_ld_s lp pool Hp k0 nb0 Hnb0 Mint32 m m' 104 N R _). cbn [size_chunk]. unfold RSL. cbn [In]. tauto.
  Qed.
  End LTAB.
  (* any native of the table, and the bodies that leave the running slot alone *)
  (* the bodies of the second layer *)
  Section TAB2.
  Variable T : list (ident * nat * list ak).
  Hypothesis Tok : forallb (w_ent_ok [] (tof T)) T = true.
  Lemma body_at : forall f i b fd ce fn, s_body f i = Some (ce, fn) -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    fd = Internal fn /\ cext G ce.
  Proof.
    intros f i b fd ce fn H Hs Hff. unfold s_body in H. destruct (nth_error lprogs i) as [p|] eqn:Hn; [ | discriminate H ].
    destruct ((prog_defmap p) ! f) as [[[fn0|ef]|v]|] eqn:Edm; try discriminate H. injection H as <- <-.
    split; [ exact (SpawnNv.pin lp _ _ _ _ _ (oLO lp H12 i p Hn) Edm Hs Hff) | ].
    intros id co Hco. exact (linkorder_comp_env_extends lp p id co (oLO lp H12 i p Hn) Hco).
  Qed.
  Lemma tab2_good : forall f ks, a_find f (tab2 T) = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_good lp pool gB la fl gol k0 nb0 Q [] L9 L4 (tab2 T) lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. right. unfold a_find, tab2 in H. cbn [find fst] in H. destruct (Pos.eqb CPF f) eqn:E.
    - apply Pos.eqb_eq in E. subst f. cbn [option_map snd] in H. injection H as <-. pose proof (cpf_ok PK) as C. destruct (s_body CPF 9) as [(ce, fn) |] eqn:B; [ | discriminate C ].
      destruct (body_at _ _ _ _ _ _ B Hs Hff) as (-> & Hce). change (mem_i CPF lrft) with false.
      refine (c_fun_ok lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl [] [] _ eq_refl ce [any] fn Hce C).
      intros f ks H. discriminate H.
    - destruct (Pos.eqb SetBhv.SBH f) eqn:E2.
      { apply Pos.eqb_eq in E2. subst f. cbn [option_map snd] in H. injection H as <-. change (mem_i SetBhv.SBH lrft) with false.
        exact (SetBhv.sbh_w lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ b fd Hs Hff). }
      destruct (Pos.eqb OrientLeaf.ORI f) eqn:E3.
      { apply Pos.eqb_eq in E3. subst f. cbn [option_map snd] in H. injection H as <-. change (mem_i OrientLeaf.ORI lrft) with false.
        exact (OrientLeaf.ori_w lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q L9 L4 HQ b fd Hs Hff). }
      exact (tof_sem [] eq_refl T Tok f ks H b fd Hs Hff).
  Qed.
  Theorem x_sem : forall X, lay_ok T X = true -> forall f i ks, In (f, i, ks) X -> forall b fd, Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> WSEM [] fd ks false.
  Proof.
    induction X as [| ((g & j) & kg) r IH]; intros Ok f i ks I b fd Hs Hff; [ destruct I | ]. cbn [lay_ok] in Ok.
    apply andb_prop in Ok as (Ok & Or). apply andb_prop in Ok as (Nr & C).
    destruct I as [E | I]; [ | exact (IH Or f i ks I b fd Hs Hff) ]. injection E as -> -> ->.
    destruct (s_body f i) as [(ce, fn) |] eqn:B; [ | discriminate C ]. destruct (body_at _ _ _ _ _ _ B Hs Hff) as (-> & Hce).
    refine (c_fun_ok lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl (tabx T r) lrft _ eq_refl ce ks fn Hce C).
    intros f1 ks1 F b1 fd1 S1 F1. destruct (a_find_split r (tab2 T) f1 ks1 F) as [(i1 & I1) | F2]; [ | ].
    - right. replace (mem_i f1 lrft) with false; [ exact (IH Or f1 i1 ks1 I1 b1 fd1 S1 F1) | ].
      clear -Or I1. induction r as [| ((g2 & j2) & k2) r IHr]; [ destruct I1 | ]. cbn [lay_ok] in Or. apply andb_prop in Or as (O1 & O2). apply andb_prop in O1 as (O1 & _).
      destruct I1 as [E | I1]; [ injection E as -> -> ->; symmetry; apply negb_true_iff; exact O1 | exact (IHr O2 I1) ].
    - destruct (tab2_good f1 ks1 F2 b1 fd1 S1 F1) as [(fn1 & ce1 & _ & _ & W) | L]; [ | right; exact L ].
      right. exact (w_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q [] L9 L4 HQ eq_refl (tab2 T) lrft tab2_good _ _ _ (tab2_good f1 ks1 F2 b1 fd1 S1 F1)).
  Qed.
  End TAB2.
  Definition w_tab_sem := tof_sem [] eq_refl ltab all_ok.
  Definition s_tab_sem := tof_sem W0s W0s_ok stab stab_ok.
  Definition m_tab_sem := tof_sem W1 W1_ok mtab mtab_ok.

  (* ---- the contents: WRel at W0, and raw 1 kept but for the star's bit ---- *)
  Notation oo := (k0 * OW.OSZ).
  Notation star f := (Int.or f (Int.shl (Int.repr 1) (Int.repr 14))).
  Definition ST (m m' : mem) : Prop := forall f, Mem.load Mint32 m pool (oo + 140) = Some (Vint f) ->
    exists f', Mem.load Mint32 m' pool (oo + 140) = Some (Vint f') /\ (f' = f \/ f' = star f).
  Definition RELS (m m' : mem) : Prop := WRel lp pool k0 nb0 Q W0 m m' /\ ST m m'.
  Lemma rels_refl : forall m, RELS m m.
  Proof. intros m. split; [ apply wrel_refl | intros f L; exists f; auto ]. Qed.
  Lemma rels_trans : forall a b c, RELS a b -> RELS b c -> RELS a c.
  Proof.
    intros a b c (A1 & A2) (B1 & B2). split; [ exact (wrel_trans _ _ _ _ _ _ _ _ _ A1 B1) | ]. intros f L.
    destruct (A2 f L) as (f1 & L1 & E1). destruct (B2 f1 L1) as (f2 & L2 & E2). exists f2. split; [ exact L2 | ].
    destruct E1 as [-> | ->]; destruct E2 as [-> | ->]; auto. right. rewrite Int.or_assoc, Int.or_idem. reflexivity.
  Qed.
  Lemma rels_of : forall m m', INV m -> WRel lp pool k0 nb0 Q W0s m m' -> RELS m m'.
  Proof.
    intros m m' H (R & U & X). split; [ split; [ exact R | split; [ | exact X ] ] | ].
    - refine (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => _)). destruct Hz as (E & [Hz | (r & Ir & Hz)]); (split; [ exact E | ]); [ left; exact Hz | right ].
      cbn [W0 In] in Ir. destruct Ir as [<- | [<- | [<- | [<- | []]]]]; cbn [fst snd] in Hz;
        [ exists (16, 96) | exists (104, 392) | exists (104, 392) | exists (396, 608) ]; (split; [ cbn; tauto | cbn [fst snd]; lia ]).
    - intros f L. exists f. split; [ | left; reflexivity ].
      refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ Hp) (w_nb _ _ _ _ _ _ _ _ _ _ _ _ H)) _) L).
      intros z Hz. split; [ reflexivity | right ]. exists (104, 392). split; [ cbn; tauto | cbn [fst snd size_chunk] in *; lia ].
  Qed.
  Lemma walk_s : forall le m s t le' m' out, exec_stmt function_entry2 G empty_env le m s t le' m' out ->
    forall ce ss sn sf sb kc lv rf, cext G ce -> w_chk W0s bset ce (tof stab) lrft ss sn sf sb kc lv rf s = true ->
      Tw lp pool gB k0 nb0 Q W0s ss sn sf sb kc le -> EI XA4 G nb0 pool gB lv empty_env -> INV m -> INV m' /\ RELS m m' /\ Tw lp pool gB k0 nb0 Q W0s ss sn sf sb kc le'.
  Proof.
    intros le m s t le' m' out Hx ce ss sn sf sb kc lv rf Hce Hc T0 HE HI.
    destruct (w_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 Q W0s L9 L4 HQ W0s_ok (tof stab) lrft (tof_good W0s W0s_ok stab stab_ok)
      empty_env le m s t le' m' out Hx ce ss sn sf sb kc lv rf Hce Hc T0 HE HI) as (A & B & C).
    exact (conj A (conj (rels_of m m' HI B) C)).
  Qed.
  Lemma star_ok : forall le m t le' m' out, INV m -> exec_stmt function_entry2 G empty_env le m (then_s (snd_s (fst_s r4))) t le' m' out -> INV m' /\ RELS m m'.
  Proof.
    intros le m t le' m' out HI Hx. change (then_s (snd_s (fst_s r4))) with BoxSpawn.STB in Hx.
    destruct (BoxSpawn.star_run G (LidReal.Hcs lp H12) pool gB oo HgB ltac:(change OW.OSZ with 608; change OW.NSLOT with 240 in Hk0; lia)
      (ne_g lp _ _ _ _ HgB Hp eq_refl)
      m le t le' m' out (i_co _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ _ HI)) Hx) as (v & S & V).
    assert (X : INV m' /\ WRel lp pool k0 nb0 Q W0 m m').
    { eapply w_inv; try eassumption; try exact W0_ok. eapply Mem.store_unchanged_on; [ exact S | ]. cbn [size_chunk]. intros i Hi.
      eapply (dfx_off lp pool gB Hp HgB k0 nb0 Q W0 k0 140 4 i Hk0); [ lia | vm_compute; discriminate | reflexivity | reflexivity | lia | ].
      apply (qc_self pool k0 Q W0 HQ 140 4 i); [ lia | vm_compute; discriminate | reflexivity | lia ]. }
    destruct X as (I' & R'). split; [ exact I' | split; [ exact R' | ] ]. intros f L. rewrite (V f L) in S. exists (star f). split; [ | right; reflexivity ].
    exact (Mem.load_store_same _ _ _ _ _ _ S).
  Qed.

  Lemma ceb_ext : cext G CEB.
  Proof. intros id co Hco. exact (linkorder_comp_env_extends lp _ id co (oLO lp H12 9 BO.prog eq_refl) Hco). Qed.
  Lemma ei0 : EI XA4 G nb0 pool gB [] empty_env.
  Proof. split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ]. Qed.

  (* ---- the loop of exclamation_box_spawn_contents ---- *)
  Variable tb : block.
  Hypothesis Htb : Genv.find_symbol G BO._sExclamationBoxContents = Some tb.
  Definition at_n (n : nat) (le : temp_env) : Prop :=
    (n <= 15)%nat /\ le ! BO._contents = Some (Vptr tb (Ptrofs.repr (8 * Z.of_nat n))) /\ TM sself [] sfr [] [] le.

  Lemma fo_c : forall f d, RA.fo_ok CEB BO._ExclamationBoxContents f d = true ->
    forall co, (genv_cenv G) ! BO._ExclamationBoxContents = Some co -> field_offset G f (co_members co) = Errors.OK (d, Full).
  Proof. intros f d H. exact (RA.fo_ok_lift CEB _ _ _ _ H ceb_ext). Qed.
  Lemma off_n : forall n d, (n <= 15)%nat -> 0 <= d < 8 ->
    Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (8 * Z.of_nat n)) (Ptrofs.repr d)) = 8 * Z.of_nat n + d.
  Proof.
    intros n d Hn Hd. rewrite ptrofs_add_repr. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Lemma tset : forall le id v, TM sself [] sfr [] [] le -> mem_i id (sself ++ fst sfr) = false -> TM sself [] sfr [] [] (PTree.set id v le).
  Proof.
    intros le id v T H. rewrite mem_i_app in H. apply orb_false_iff in H as [H1 H2].
    apply (SpawnWalk.tm_set lp pool gB k0 nb0 Q W0s _ _ _ _ _ le T id v eq_refl); intros Hm; try congruence; discriminate Hm.
  Qed.
  Lemma id_load : forall le m n v, INV m -> at_n n le -> eval_expr G empty_env le m (fld BO._id tuchar) v ->
    exists i, v = Vint i /\ ((n < 15)%nat -> Int.eq i (Int.repr 99) = false) /\ (n = 15%nat -> i = Int.repr 99).
  Proof.
    intros le m n v HI (Hn & Hc & _) Hev.
    destruct (RA.ev_fld G empty_env _ _ _ _ _ _ _ Mint8unsigned 0 (fo_c BO._id 0 ltac:(vm_compute; reflexivity)) (eq_refl (access_mode tuchar)) Hev) as (b & o & Eb & L).
    rewrite Hc in Eb. assert (Q0 : b = tb /\ o = Ptrofs.repr (8 * Z.of_nat n)) by (split; congruence). destruct Q0 as (-> & ->). unfold Mem.loadv in L. rewrite (off_n n 0 Hn ltac:(lia)), Z.add_0_r in L.
    destruct (cont_cells n Hn) as (i & Hin & A & B).
    pose proof (Tabs.read_cell G m (i_tb' m HI) BO._sExclamationBoxContents CL tb _ _ ltac:(right; right; right; left; reflexivity) Htb Hin) as C.
    cbn [Tabs.cell_val] in C. rewrite L in C. injection C as ->. exists (Int.zero_ext 8 i).
    split; [ reflexivity | split; [ intros X; exact (proj1 (A X)) | exact B ] ].
  Qed.

  Lemma seq_w : forall a r, wchk [] a = true ->
    (forall le m t le' m' out, TM sself [] sfr [] [] le -> INV m -> exec_stmt function_entry2 G empty_env le m r t le' m' out -> INV m' /\ RELS m m') ->
    forall le m t le' m' out, TM sself [] sfr [] [] le -> INV m -> exec_stmt function_entry2 G empty_env le m (Ssequence a r) t le' m' out -> INV m' /\ RELS m m'.
  Proof.
    intros a r Ck N le m t le' m' out T HI Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)];
      destruct (walk_s _ _ _ _ _ _ _ X1 CEB sself [] sfr [] [] [] false ceb_ext Ck T ei0 HI) as (I1 & R1 & T1); [ | exact (conj I1 R1) ].
    destruct (N _ _ _ _ _ _ T1 I1 X2) as (I2 & R2). exact (conj I2 (rels_trans _ _ _ R1 R2)).
  Qed.
  Lemma rest_ok : forall le m t le' m' out, TM sself [] sfr [] [] le -> INV m -> exec_stmt function_entry2 G empty_env le m (snd_s BR) t le' m' out -> INV m' /\ RELS m m'.
  Proof.
    destruct chk_r as (C0 & C1 & C2 & C3 & C4).
    change (snd_s BR) with (Ssequence (fst_s r0) (Ssequence (fst_s r1) (Ssequence (fst_s r2) (Ssequence (fst_s r3) (Ssequence (fst_s r4) Sbreak))))).
    apply (seq_w _ _ C0). apply (seq_w _ _ C1). apply (seq_w _ _ C2). apply (seq_w _ _ C3).
    assert (B : forall le m t le' m' out, TM sself [] sfr [] [] le -> INV m -> exec_stmt function_entry2 G empty_env le m (fst_s r4) t le' m' out -> INV m' /\ RELS m m').
    { change (fst_s r4) with (Ssequence (fst_s (fst_s r4)) (snd_s (fst_s r4))). apply (seq_w _ _ C4). intros le m t le' m' out _ HI Hx.
      match type of Hx with exec_stmt _ _ _ _ _ ?s _ _ _ _ => let s' := eval hnf in s in change s with s' in Hx end.
      apply RA.if_inv in Hx as (vc & b & _ & _ & Hx). destruct b; [ exact (star_ok _ _ _ _ _ _ HI Hx) | inv Hx; exact (conj HI (rels_refl _)) ]. }
    intros le m t le' m' out T HI Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)]; [ | exact (B _ _ _ _ _ _ T HI X1) ].
    destruct (B _ _ _ _ _ _ T HI X1) as (I1 & R1). inv X2. exact (conj I1 R1).
  Qed.

  Lemma br_ok : forall le m n t le' m' out, INV m -> at_n n le -> (n < 15)%nat ->
    exec_stmt function_entry2 G empty_env le m BR t le' m' out -> INV m' /\ RELS m m'.
  Proof.
    intros le m n t le' m' out HI (Hn & Hc & T) Hlt Hx.
    pose proof walk_s as W.
    assert (PR : forall le m t le' m' out, INV m -> at_n n le -> exec_stmt function_entry2 G empty_env le m PRE3 t le' m' out ->
              INV m' /\ RELS m m' /\ TM sself [] sfr [] [] le').
    { clear le m t le' m' out HI Hc T Hx Hn. intros le m t le' m' out HI (Hn & Hc & T) Hx. rewrite pre3_eq in Hx.
      apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)];
        [ | apply RA.set_inv in X1 as (_ & _ & _ & _ & E); contradiction ].
      destruct (W _ _ _ _ _ _ _ X1 CEB sself [] sfr [] [] [] false ceb_ext chk_set13 T ei0 HI) as (_ & _ & T1).
      apply RA.set_inv in X1 as (v1 & _ & E1 & -> & _).
      assert (Hc1 : le1 ! BO._contents = Some (Vptr tb (Ptrofs.repr (8 * Z.of_nat n))))
        by (rewrite E1, PTree.gso by RA.neq; exact Hc).
      clear E1. apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)];
        [ | apply RA.set_inv in X3 as (_ & _ & _ & _ & E); contradiction ].
      apply RA.set_inv in X3 as (v3 & _ & -> & -> & _).
      apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)];
        [ | apply RA.set_inv in X5 as (_ & _ & _ & _ & E); contradiction ].
      apply RA.set_inv in X5 as (v5 & E5 & -> & -> & _).
      destruct (RA.ev_fld G empty_env _ _ _ _ _ _ _ Mint32 4 (fo_c BO._behavior 4 ltac:(vm_compute; reflexivity)) (eq_refl (access_mode (tptr tuint))) E5) as (b & o & Eb & L).
      rewrite PTree.gso in Eb by RA.neq. rewrite Hc1 in Eb. assert (Q0 : b = tb /\ o = Ptrofs.repr (8 * Z.of_nat n)) by (split; congruence). destruct Q0 as (-> & ->). unfold Mem.loadv in L. rewrite (off_n n 4 Hn ltac:(lia)) in L.
      destruct (cont_cells n Hn) as (i & _ & A & _). destruct (A Hlt) as (_ & s & Hin & Hs).
      pose proof (Tabs.read_cell G m (i_tb' m HI) BO._sExclamationBoxContents CL tb _ _ ltac:(right; right; right; left; reflexivity) Htb Hin) as C.
      destruct C as (w & Lw & (bs & Sbs & ->)). rewrite L in Lw. injection Lw as ->.
      assert (T5 : TM sself [] sfr [BO._t'15] [] (PTree.set BO._t'15 (Vptr bs Ptrofs.zero) (PTree.set BO._t'14 v3 le1))).
      { pose proof (tset _ BO._t'15 (Vptr bs Ptrofs.zero) (tset _ BO._t'14 v3 T1 eq_refl) eq_refl) as [Q1 Q2 Q3 _ Q5].
        constructor; try assumption. intros t0 v0 Hg Hm. cbn [mem_i existsb] in Hm. rewrite orb_false_r in Hm. apply Pos.eqb_eq in Hm. subst t0.
        rewrite PTree.gss in Hg. injection Hg as <-. exists s, bs. auto. }
      destruct (W _ _ _ _ _ _ _ X6 CEB sself [] sfr [BO._t'15] [] [] false ceb_ext chk_call T5 ei0 HI) as (I6 & R6 & T6).
      refine (conj I6 (conj R6 _)). destruct T6 as [Q1 Q2 Q3 _ Q5]. constructor; try assumption. intros t0 v0 _ Hm. discriminate Hm. }
    rewrite br_eq in Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)].
    - assert (A1 : INV m1 /\ RELS m m1 /\ TM sself [] sfr [] [] le1).
      { apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | contradiction ].
        destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & T3).
        destruct (W _ _ _ _ _ _ _ X4 CEB sself [] sfr [] [] [] false ceb_ext chk_mid T3 ei0 I3) as (I4 & R4 & T4).
        exact (conj I4 (conj (rels_trans _ _ _ R3 R4) T4)). }
      destruct A1 as (I1 & R1 & T1).
      destruct (rest_ok _ _ _ _ _ _ T1 I1 X2) as (I2 & R2).
      exact (conj I2 (rels_trans _ _ _ R1 R2)).
    - apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & _)].
      + destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & T3).
        destruct (W _ _ _ _ _ _ _ X4 CEB sself [] sfr [] [] [] false ceb_ext chk_mid T3 ei0 I3) as (I4 & R4 & T4).
        exact (conj I4 (rels_trans _ _ _ R3 R4)).
      + destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & _). exact (conj I3 R3).
  Qed.

  Lemma body_ok : forall le m n t le' m' out, INV m -> at_n n le ->
    exec_stmt function_entry2 G empty_env le m BODY t le' m' out ->
    INV m' /\ RELS m m' /\ (out = Out_break \/ (out = Out_normal /\ (n < 15)%nat /\ at_n (S n) le')).
  Proof.
    intros le m n t le' m' out HI A Hx. rewrite body_eq in Hx.
    (* the end mark *)
    assert (HD : forall t1 le1 m1 o1, exec_stmt function_entry2 G empty_env le m
        (Ssequence (Sset BO._t'16 (fld BO._id tuchar))
          (Sifthenelse (Ebinop One (Etempvar BO._t'16 tuchar) (Econst_int (Int.repr 99) tint) tint) Sskip Sbreak)) t1 le1 m1 o1 ->
        m1 = m /\ (o1 = Out_break \/ (o1 = Out_normal /\ (n < 15)%nat /\ at_n n le1))).
    { clear Hx. intros t1 le1 m1 o1 Hx.
      apply RA.seq_inv in Hx as [(t2 & le2 & m2 & t3 & X1 & X2) | (X1 & Hne)];
        [ | apply RA.set_inv in X1 as (_ & _ & _ & _ & E); contradiction ].
      apply RA.set_inv in X1 as (v & Ev & -> & -> & _). destruct (id_load le m n v HI A Ev) as (i & -> & A1 & A2).
      destruct A as (Hn & Hc & T).
      apply RA.if_inv in X2 as (vc & b & Ec & Bv & X2).
      apply RA.ev_binop in Ec as (u1 & u2 & U1 & U2 & U3). apply RA.ev_temp in U1. rewrite PTree.gss in U1. injection U1 as <-.
      apply RA.ev_const in U2. subst u2.
      assert (Evc : vc = Val.of_bool (negb (Int.eq i (Int.repr 99)))) by (cbn in U3; injection U3 as <-; reflexivity).
      subst vc. assert (Eb : b = negb (Int.eq i (Int.repr 99))).
      { destruct (negb (Int.eq i (Int.repr 99))); cbn in Bv; injection Bv as <-; reflexivity. }
      subst b. destruct (Nat.eq_dec n 15) as [E15 | N15].
      - rewrite (A2 E15) in X2. change (negb (Int.eq (Int.repr 99) (Int.repr 99))) with false in X2. cbv iota in X2. inv X2.
        split; [ reflexivity | left; reflexivity ].
      - rewrite (A1 ltac:(lia)) in X2. cbn [negb] in X2. inv X2. split; [ reflexivity | right ].
        split; [ reflexivity | split; [ lia | ] ]. split; [ exact Hn | split; [ rewrite PTree.gso by RA.neq; exact Hc | exact (tset _ BO._t'16 _ T eq_refl) ] ]. }
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
    2:{ destruct (HD _ _ _ _ X1) as (-> & [-> | (-> & _)]); [ | contradiction ].
        split; [ exact HI | split; [ apply rels_refl | left; reflexivity ] ]. }
    destruct (HD _ _ _ _ X1) as (-> & [E | (_ & Hlt & A1)]); [ discriminate E | ]. clear HD X1 A le.
    (* the match *)
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)].
    - (* no match: the next row *)
      apply RA.seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)]; [ | contradiction ].
      apply RA.set_inv in X5 as (v & _ & -> & -> & _). destruct A1 as (Hn & Hc & T).
      apply RA.if_inv in X6 as (vc & b & _ & _ & X6). destruct b.
      { pose proof (brk_out G BR _ _ _ _ _ _ _ X6 brk_br) as E. discriminate E. }
      inv X6. unfold INC in X4. apply RA.set_inv in X4 as (w & Ew & -> & -> & ->).
      split; [ exact HI | split; [ apply rels_refl | right ] ]. split; [ reflexivity | split; [ exact Hlt | ] ].
      split; [ lia | split; [ | exact (tset _ BO._contents _ (tset _ BO._t'2 _ T eq_refl) eq_refl) ] ].
      rewrite PTree.gss. f_equal. apply RA.ev_binop in Ew as (u1 & u2 & U1 & U2 & U3).
      apply RA.ev_temp in U1. rewrite PTree.gso in U1 by RA.neq. rewrite Hc in U1. assert (Eu : u1 = Vptr tb (Ptrofs.repr (8 * Z.of_nat n))) by congruence. subst u1. apply RA.ev_const in U2. subst u2.
      cbn [sem_binary_operation typeof] in U3. unfold sem_add, classify_add in U3. cbn [typeconv remove_attributes change_attributes tptr tint] in U3.
      unfold sem_add_ptr_int in U3. apply (f_equal (fun o => match o with Some x => x | None => Vundef end)) in U3. cbv beta iota in U3. rewrite <- U3. f_equal.
      rewrite (sizeof_stable CEB G ceb_ext cty) by (vm_compute; reflexivity).
      change (sizeof CEB cty) with 8. change (ptrofs_of_int Signed (Int.repr 1)) with (Ptrofs.repr 1).
      rewrite ptrofs_mul_repr, ptrofs_add_repr. f_equal. lia.
    - (* the match, or an abort *)
      assert (Q0 : INV m' /\ RELS m m' /\ out = Out_break).
      { apply RA.seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne2)];
          [ | apply RA.set_inv in X5 as (_ & _ & _ & _ & E); contradiction ].
        apply RA.set_inv in X5 as (v & _ & -> & -> & _). destruct A1 as (Hn & Hc & T).
        apply RA.if_inv in X6 as (vc & b & _ & _ & X6). destruct b; [ | inv X6; contradiction ].
        pose proof (brk_out G BR _ _ _ _ _ _ _ X6 brk_br) as E.
        assert (Hc' : (PTree.set BO._t'2 v le1) ! BO._contents = Some (Vptr tb (Ptrofs.repr (8 * Z.of_nat n)))) by (rewrite PTree.gso by RA.neq; exact Hc).
        destruct (br_ok _ m n _ _ _ _ HI (conj Hn (conj Hc' (tset _ BO._t'2 v T eq_refl))) Hlt X6) as (I' & R').
        auto. }
      destruct Q0 as (Q1 & Q2 & Q3). auto.
  Qed.

  Lemma loop_ok : forall f n, (15 - n <= f)%nat -> forall le m t le' m' out, INV m -> at_n n le ->
    exec_stmt function_entry2 G empty_env le m (Sloop BODY Sskip) t le' m' out -> INV m' /\ RELS m m'.
  Proof.
    induction f as [| f IH]; intros n Hle le m t le' m' out HI A Hx; inv Hx;
      match goal with Hb1 : exec_stmt _ _ _ _ _ BODY _ _ _ _ |- _ => destruct (body_ok _ _ _ _ _ _ _ HI A Hb1) as (I1 & R1 & Q0) end;
      try (exact (conj I1 R1));
      match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end;
      try (match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end);
      (destruct Q0 as [-> | (_ & Hlt & A2)]; [ match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end | ]).
    - lia.
    - match goal with Hl1 : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
        destruct (IH (S n) ltac:(lia) _ _ _ _ _ _ I1 A2 Hl1) as (I2 & R2) end.
      exact (conj I2 (rels_trans _ _ _ R1 R2)).
  Qed.

  Theorem contents_w : forall b fd, Genv.find_symbol G BO._exclamation_box_spawn_contents = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
    Forall2 (akw lp pool gB k0 nb0 Q W0s) [AG BO._sExclamationBoxContents; any] vargs -> INV m -> INV m' /\ RELS m m'.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva HI.
    assert (Efd : fd = Internal BO.f_exclamation_box_spawn_contents)
      by (refine (is_fn lp H12 9 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    rewrite Efd in Hev. inversion Hva as [| ? vd ? l1 P1 F1]; subst. inversion F1 as [| ? va ? l2 _ F2]; subst. inv F2.
    destruct P1 as (tb' & Stb & ->). rewrite Htb in Stb. injection Stb as <-.
    inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
    match goal with Hb1 : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [fn_params BO.f_exclamation_box_spawn_contents bind_parameter_temps] in Hb1; injection Hb1 as <- end.
    match goal with Hf1 : Mem.free_list _ _ = Some _ |- _ => cbn in Hf1; injection Hf1 as <- end.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rewrite fb_eq in Hx; rename Hx into HX end.
    apply RA.seq_inv in HX as [(ta & lea & ma & tb1 & X1 & X2) | (X1 & Hne)];
      [ | apply RA.set_inv in X1 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X1 as (v & Ev & -> & -> & _).
    apply RA.ev_cast in Ev as (v1 & Ev & Cv). apply RA.ev_const in Ev. subst v1. cbn in Cv. injection Cv as <-.
    match type of X2 with exec_stmt _ _ _ (PTree.set _ _ ?L) _ _ _ _ _ _ => set (le0 := L) in * end.
    assert (T0 : TM sself [] sfr [] [] le0).
    { assert (U : forall x v, le0 ! x = Some v -> mem_i x (sself ++ fst sfr) = true -> v = Vundef).
      { intros x v Hg Hm. unfold le0 in Hg.
        rewrite PTree.gso in Hg by (intros ->; discriminate Hm). rewrite PTree.gso in Hg by (intros ->; discriminate Hm).
        exact (MtxfBody.create_undef_temps_get (fn_temps BO.f_exclamation_box_spawn_contents) _ _ Hg). }
      constructor.
      - intros x v Hg. split; [ | intros E; discriminate E ]. intros Hm b0 o0 E.
        rewrite (U x v Hg) in E; [ discriminate E | rewrite mem_i_app, Hm; reflexivity ].
      - intros x v Hg Hm b0 o0 E. rewrite (U x v Hg) in E; [ discriminate E | rewrite mem_i_app, Hm, orb_true_r; reflexivity ].
      - intros x v _ E. discriminate E.
      - intros x v _ E. discriminate E.
      - intros x v n _ E. discriminate E. }
    assert (A : at_n 0 (PTree.set BO._contentsObj (Vint (Int.repr 0)) le0)).
    { split; [ lia | split ].
      - rewrite PTree.gso by RA.neq. unfold le0. rewrite PTree.gso by RA.neq. rewrite PTree.gss. reflexivity.
      - apply (SpawnWalk.tm_set lp pool gB k0 nb0 Q W0s _ _ _ _ _ le0 T0 BO._contentsObj (Vint (Int.repr 0)) eq_refl); intros Hm; try discriminate Hm.
        intros b0 o0 E. discriminate E. }
    destruct (loop_ok 15 0 ltac:(lia) _ _ _ _ _ _ HI A X2) as (I' & R').
    exact (conj I' R').
  Qed.

End BOX.

(* ---- 3. clause H ---- *)
Section KEEP.
  Context {LM : RLim} {PK : PKeep}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol PB : block.
  Variables no so : ptrofs.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Notation oo := (k0 * OW.OSZ).
  (* the lists at the update's entry *)
  Variable rs : list (list Z).
  Definition trk (j : Z) : Prop := j <> k0 /\ (In j (nth 0 rs []) \/ In j (nth 4 rs []) \/ In j (nth 9 rs []) \/ In j (nth 6 rs [])).
  Lemma trk0 : ~ trk k0. Proof. intros (N & _). exact (N eq_refl). Qed.
  Notation WI nb := (WInv lp pool gB la fl gol k0 nb trk (nth 9 rs []) (nth 4 rs [])).
  Notation WR nb W := (WRel lp pool k0 nb trk W).
  (* what a spawn asks of the memory it starts in *)
  Definition SpW (m : mem) : Prop := Ple (Genv.genv_next G) (Mem.nextblock m) /\ WI (Mem.nextblock m) m.
  Lemma wi_nb : forall nb nb' m, WI nb m -> Ple nb' (Mem.nextblock m) -> WI nb' m.
  Proof. intros nb nb' m [[A1 A2 A3 A4 A5 A6 A7 A8 A9] B C D E F I J] P. constructor; [ constructor; assumption | exact B | exact C | exact D | exact E | exact F | exact I | exact J ]. Qed.
  Lemma spw_back : forall m nb, WI nb m -> Ple (Genv.genv_next G) nb -> SpW m.
  Proof.
    intros m nb H P. split; [ exact (Ple_trans _ _ _ P (w_nb _ _ _ _ _ _ _ _ _ _ _ _ H)) | exact (wi_nb nb _ m H (Ple_refl _)) ].
  Qed.

  (* from obj_w's clauses and lvl_w's *)
  Theorem spw_of : forall m fs, Ple (Genv.genv_next G) (Mem.nextblock m) ->
    Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr oo)) -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
    (exists i, (i < LM)%nat /\ In k0 (nth i rs [])) -> OW.resp_ok G pool m k0 -> OW.gfx_ok G pool m -> FfWorld.aud_w G m -> OW.scr_ok G m -> TABS G m -> OPT lp pool k0 m -> PIN lp m ->
    (forall j, In j (nth 6 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) -> SpW m.
  Proof.
    intros m fs N C O L1 L2 L3 L4 RS GF A Sc T OP PI V6. split; [ exact N | ]. constructor.
    - exact (linv_of lp pool gB la fl gol k0 _ m rs fs (Ple_refl _) C O L1 L2 L3 L4 RS GF A Sc T).
    - intros rs' L1'. rewrite L1 in L1'. injection L1' as <-. split; [ reflexivity | split; [ reflexivity | ] ].
      intros j (_ & I). assert (J : exists i, (i < 12)%nat /\ In j (nth i rs [])) by (destruct I as [I | [I | [I | I]]]; eexists; (split; [ | exact I ]; lia)).
      split; [ | exact J ]. destruct J as (i & Hi & Ij).
      destruct (ObjLoop.ring_i_spec _ _ _ _ _ (ObjLoop.rings_nth _ _ _ _ L1 i ltac:(change OW.NLIST with 13%nat; lia))) as (_ & R9). exact (proj1 (R9 j Ij)).
    - intros s b w Hs Sb L. pose proof (proj1 (forallb_forall _ _) bset9 s Hs) as E. cbv beta in E.
      pose proof (proj1 (forallb_forall _ _) bset_ok s Hs) as E1. cbv beta in E1. apply andb_prop in E1 as [_ E1].
      apply existsb_exists in E1 as (x & Hx & E1). apply Pos.eqb_eq in E1. subst x.
      destruct (BhvVM.words s) as [| d l] eqn:X; [ discriminate E | ]. destruct d; try discriminate E.
      destruct (Sc s b 0%nat (Init_int32 i) Sb Hx ltac:(rewrite X; reflexivity)) as (v & Lv & V). cbn [OW.init_val] in V. subst v.
      change (4 * Z.of_nat 0) with 0 in Lv. rewrite L in Lv. injection Lv as ->. apply negb_true_iff in E. exact (proj1 (Z.eqb_neq _ _) E).
    - exact OP.
    - exact PI.
    - intros s b Is Sb. pose proof (proj1 (forallb_forall _ _) nset_ok s Is) as E. cbv beta in E. apply andb_prop in E as (E & E2). apply andb_prop in E as (E & _). apply andb_prop in E as (E1 & _).
      apply orb_true_iff in E1 as [E1 | E1]; [ apply Pos.eqb_eq in E1; subst s; exact (proj1 (proj2 PI) b Sb) | ].
      apply existsb_exists in E1 as (x & Hx & E1). apply Pos.eqb_eq in E1. subst x.
      destruct (BhvVM.words s) as [| d l] eqn:X; [ discriminate E2 | ]. destruct d; try discriminate E2. apply Int.same_if_eq in E2. subst i.
      destruct (Sc s b 0%nat (Init_int32 (Int.repr 393216)) Sb Hx ltac:(rewrite X; reflexivity)) as (v & Lv & V). cbn [OW.init_val] in V. subst v. exact Lv.
    - exists pool, la, rs. do 3 (split; [ assumption | ]). intros j I Nj. destruct (V6 j I) as (b & o & L). exists b, o. split; [ exact L | ]. intros _. split; [ exact Nj | auto ].
    - intros L E. discriminate E.
  Qed.

  (* OPT from obj_w: ObjWorld.par_ok's FIRST half, true of a listed slot whatever its script, and ow_mario.
     A NULL parentObj is allowed: the real clear_particle_flags then writes through NULL, which no walked
     run does (TRUST 3.2); it is a case of the keep lemma, not a premise *)
  Theorem opt_of : forall m fr0 gol0 gmo sdp gdi bm fs, OW.ow_core G pool la fr0 gol0 gmo sdp gdi bm m rs fs ->
    Genv.find_symbol G OLP._gMarioObject = Some gmo -> In k0 (concat rs) -> OPT lp pool k0 m.
  Proof.
    intros m fr0 gol0 gmo sdp gdi bm fs C Sg Ic. split; [ | split; [ | exact (proj1 (OW.ow_bhv _ _ _ _ _ _ _ _ _ _ _ _ C) k0 Ic) ] ].
    - intros b o L. destruct (proj1 (OW.ow_par _ _ _ _ _ _ _ _ _ _ _ _ C) k0 Ic) as [N | (j & Hj & E)]; change OW.O_PARENT with 104 in *; rewrite L in *;
        [ discriminate N | injection E as -> ->; exists j; split; [ exact Hj | reflexivity ] ].
    - intros g b o Sg' L. rewrite Sg in Sg'. injection Sg' as <-. destruct (OW.ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (km & I1 & Lm & _). rewrite Lm in L. exists km.
      split; [ exact (ObjLoop.ring_k _ _ _ _ 0%nat _ (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) ltac:(unfold OW.NLIST; lia) I1) | injection L as <- <-; reflexivity ].
  Qed.
  (* the running slot's own steps before a spawn: off the links, the respawn cells *)
  Definition Own (bcc : block) : SurfXf.reg := fun b z => b = bcc \/ (b = pool /\ exists d, z = oo + d /\ (2 <= d < 4 \/ 20 <= d < 608) /\ ~ 96 <= d < 108 /\ ~ 502 <= d < 504 /\ ~ 524 <= d < 528 /\ ~ 604 <= d < 608).
  (* and raw word 22 of any slot (the script command 51 clears bits of the parent's) *)
  Definition Ow22 (bcc : block) : SurfXf.reg := fun b z => Own bcc b z \/ (b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * 608 + 224 <= z < j * 608 + 228).
  Theorem spw_own22 : forall bcc m m', Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> SurfXf.fr (Ow22 bcc) m m' -> SpW m -> SpW m'.
  Proof.
    intros bcc m m' Hcc F (N & [[A1 A2 A3 A4 A5 A6 A7 A8 A9] B C Opt0 Pin0 Nw0 Co0]). pose proof F as (Nb & U).
    assert (Nl : pool <> la) by exact (ne_g lp _ _ _ _ Hp Hl eq_refl). assert (Npb : pool <> bpg) by exact (ne_g lp _ _ _ _ Hp Hb eq_refl).
    assert (Ncp : bcc <> pool) by exact (ne_g lp _ _ _ _ Hcc Hp eq_refl).
    set (P := fun b z => Mem.valid_block m b /\ ~ Ow22 bcc b z).
    assert (V : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) by (intros g b Sg; exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sg) N)).
    assert (PG : forall g b z, Genv.find_symbol G g = Some b -> Pos.eqb g POOL = false -> Pos.eqb g behavior_script._gCurBhvCommand = false -> P b z).
    { intros g b z Sg E1 E2. split; [ exact (V g b Sg) | ]. intros [[E | (E & _)] | (E & _)]; [ exact (ne_g lp _ _ _ _ Sg Hcc E2 E) | exact (ne_g lp _ _ _ _ Sg Hp E1 E) | exact (ne_g lp _ _ _ _ Sg Hp E1 E) ]. }
    assert (LG : forall ch g b z, Genv.find_symbol G g = Some b -> Pos.eqb g POOL = false -> Pos.eqb g behavior_script._gCurBhvCommand = false ->
      Mem.load ch m' b z = Mem.load ch m b z).
    { intros ch g b z Sg E1 E2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V g b Sg)). intros i _. exact (PG g b i Sg E1 E2). }
    assert (PS : forall j d, 0 <= j < OW.NSLOT -> 0 <= d < 608 -> (4 <= d < 20 \/ 96 <= d < 108 \/ 502 <= d < 504 \/ 524 <= d < 528 \/ 604 <= d) -> P pool (j * OW.OSZ + d)).
    { intros j d Hj Hd D. split; [ exact (V _ _ Hp) | ]. intros [[E | (_ & d' & E & D')] | (_ & j' & Hj' & E)]; [ exact (Ncp (eq_sym E)) | | ]; change OW.OSZ with 608 in E; lia. }
    assert (LS : forall ch d, 0 <= d -> d + size_chunk ch <= 608 -> (forall i, d <= i < d + size_chunk ch -> 502 <= i < 504 \/ 604 <= i) ->
      Mem.load ch m' pool (oo + d) = Mem.load ch m pool (oo + d)).
    { intros ch d D0 D1 D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Hp)). intros i Hi. replace i with (oo + (i - oo)) by lia.
      apply PS; [ exact Hk0 | lia | specialize (D (i - oo) ltac:(lia)); lia ]. }
    assert (NE : forall g, In g tab_l \/ In g bset \/ In g FfWorld.aud_ls_ids -> Pos.eqb g POOL = false /\ Pos.eqb g behavior_script._gCurBhvCommand = false).
    { intros g I. assert (E : forallb (fun g => negb (Pos.eqb g POOL) && negb (Pos.eqb g behavior_script._gCurBhvCommand)) (tab_l ++ bset ++ FfWorld.aud_ls_ids) = true) by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) E g ltac:(rewrite !in_app_iff; exact I)) as E1. cbv beta in E1. apply andb_prop in E1 as [E1 E2]. apply negb_true_iff in E1, E2. auto. }
    assert (QR : forall j i, 0 <= j < OW.NSLOT -> j * OW.OSZ + OW.O_NEXT <= i < j * OW.OSZ + OW.O_PREV + 4 -> P pool i).
    { intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. replace i with (j * OW.OSZ + (i - j * OW.OSZ)) by lia. apply PS; [ exact Hj | lia | lia ]. }
    assert (QL : forall i, P la i) by (intros i; exact (PG _ _ i Hl eq_refl eq_refl)). assert (QF : forall i, P fl i) by (intros i; exact (PG _ _ i Hf eq_refl eq_refl)).
    assert (QG : forall b z, ObjAlloc.GCELL pool bpg b z -> P b z).
    { intros b z [(-> & j & Hj & Hz) | (-> & Hz)]; [ | exact (PG _ _ z Hb eq_refl eq_refl) ]. unfold OW.G_PREV, OW.G_CHILD in Hz.
      replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia. apply PS; [ exact Hj | lia | lia ]. }
    destruct A4 as (rs1 & fs & L1 & L2 & L3 & L4). pose proof (ObjAlloc.rings_keep pool la P QR QL m m' _ Nl U L1) as L1'.
    split; [ exact (Ple_trans _ _ _ N Nb) | ]. constructor.
    - constructor.
      + apply Ple_refl.
      + rewrite (LG _ _ _ _ HgB eq_refl eq_refl). exact A2.
      + rewrite (LG _ _ _ _ Hgl eq_refl eq_refl). exact A3.
      + exists rs1, fs. split; [ exact L1' | split; [ exact (ObjAlloc.free_keep pool fl P QR QF m m' _ U L2) | auto ] ].
      + destruct A5 as (t & L & T1 & T2).
        pose proof (LS Mint16signed OW.O_RTYPE ltac:(unfold OW.O_RTYPE; lia) ltac:(vm_compute; discriminate) ltac:(unfold OW.O_RTYPE; cbn [size_chunk]; intros; lia)) as E1.
        pose proof (LS Mint32 OW.O_RINFO ltac:(unfold OW.O_RINFO; lia) ltac:(vm_compute; discriminate) ltac:(unfold OW.O_RINFO; cbn [size_chunk]; intros; lia)) as E2.
        exists t. split; [ rewrite E1; exact L | rewrite E2; split; [ | exact T2 ] ].
        intros E. destruct (T1 E) as (b & o & Li & D). exists b, o. split; [ exact Li | ].
        destruct D as [D | (nq & (bn & Sn & Ln) & D)]; [ left; exact D | right ]. exists nq. split; [ | exact D ].
        exists bn. split; [ exact Sn | ]. rewrite (LG _ _ _ _ Sn eq_refl eq_refl). exact Ln.
      + apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Npb G m' Hb)). exact (ObjAlloc.gfx_keep pool bpg P m m' U QG (proj1 (ObjAlloc.gfx_at_iff pool bpg Npb G m Hb) A6)).
      + refine (FfWorld.aud_w_unch G m m' _ A7). intros b ch z (g & Hg & Sg). destruct (NE g (or_intror (or_intror Hg))). apply (LG ch g b z Sg); assumption.
      + intros s b Hs Sb. destruct (A8 s b Hs Sb) as (w & L & X). exists w. split; [ | exact X ]. destruct (NE s (or_intror (or_introl Hs))). rewrite (LG _ s b _ Sb); assumption.
      + refine (tabs_keep G m m' _ A9). intros b ch z (x & Hx & Sx). apply tab_l_eq in Hx. destruct (NE x (or_introl Hx)). apply (LG ch x b z Sx); assumption.
    - intros rs2 E. rewrite L1' in E. injection E as <-. exact (B rs1 L1).
    - intros s b w Hs Sb L. destruct (NE s (or_intror (or_introl Hs))) as (E1 & E2). rewrite (LG _ s b _ Sb E1 E2) in L. exact (C s b w Hs Sb L).
    - destruct Opt0 as (D1 & D2 & D3). split; [ | split ].
      + intros b o L. apply D1. rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Hp)). intros i Hi. cbn [size_chunk] in Hi.
        replace i with (oo + (i - oo)) by lia. apply PS; [ exact Hk0 | lia | lia ].
      + intros g b o Sg L. apply (D2 g b o Sg). rewrite <- L. symmetry. apply (LG _ _ _ _ Sg); reflexivity.
      + apply (OW.bhv_at_eq G pool m m' k0); [ | exact D3 ]. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Hp)). intros i Hi. unfold OW.O_BHV in Hi. cbn [size_chunk] in Hi.
        replace i with (oo + (i - oo)) by lia. apply PS; [ exact Hk0 | lia | lia ].
    - destruct Pin0 as (Pi1 & Pi2 & Pi3). split; [ intros bp bs Sb Ss; rewrite <- (Pi1 bp bs Sb Ss) | split; [ intros b Sb; rewrite <- (Pi2 b Sb) | intros bp bs Sb Ss; destruct (Pi3 bp bs Sb Ss) as (o & Lo); exists o; rewrite <- Lo ] ]; apply (LG _ _ _ _ Sb); reflexivity.
    - intros s b Is Sb. rewrite <- (Nw0 s b Is Sb). cbn [nset In] in Is. destruct Is as [<- | [<- | [<- | [<- | []]]]]; apply (LG _ _ _ _ Sb); reflexivity.
    - refine (ListRel.r6_step G k0 pool la Hp Hl m m' rs1 rs1 (fun _ => False) _ _ L1 L1' _ _ (fun _ _ _ _ _ X => X) Co0); [ intros j I; left; split; [ exact I | tauto ] | ].
      intros j v Hj Nj _ L. rewrite <- L. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V _ _ Hp)). intros i Hi. unfold OW.O_CMD in Hi. cbn [size_chunk] in Hi.
      split; [ exact (V _ _ Hp) | ]. intros [[E | (_ & d' & E & D')] | (_ & j' & Hj' & E)]; [ exact (Ncp (eq_sym E)) | | ]; change OW.OSZ with 608 in *; lia.
    - intros L E. discriminate E.
  Qed.
  Theorem spw_own : forall bcc m m', Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc -> SurfXf.fr (Own bcc) m m' -> SpW m -> SpW m'.
  Proof. intros bcc m m' S F. exact (spw_own22 bcc m m' S (SurfXf.fr_impl _ _ _ _ (fun b z _ Q => or_introl Q) F)). Qed.

  (* ---- WRel, as frames ---- *)
  Definition Fsk : SurfXf.reg := fun b z => (exists g, mem_i g skipl = true /\ Genv.find_symbol G g = Some b) \/ xcb G b z.
  Lemma fsk_g : forall b z, Fsk b z -> exists g, In g (level_update._gMarioStates :: xgl ++ skipl) /\ Genv.find_symbol G g = Some b.
  Proof. intros b z [(g & Hg & Sg) | [(g & lo0 & hi & [E | []] & Sg & _) | (g & Ig & Sg)]]; exists g; (split; [ | exact Sg ]);
    [ right; apply in_or_app; right; exact (mem_i_true _ _ Hg) | left; injection E as <- _ _; reflexivity | right; apply in_or_app; left; exact Ig ]. Qed.
  Lemma wrel_fr : forall W m m', WR (Mem.nextblock m) W m m' -> SurfXf.fr Fsk m m'.
  Proof.
    intros W m m' (R & _). split; [ exact (Mem.unchanged_on_nextblock _ _ _ R) | ]. refine (Mem.unchanged_on_implies _ _ _ _ R (fun b z Hz _ => _)).
    destruct Hz as (V & N). split; [ | split; [ exact (fun X => N (or_intror X)) | intros (E & _); subst b; exact (N (or_introl (ex_intro _ POOL (conj eq_refl Hp)))) ] ]. left. split; [ exact V | ]. intros g Hg Sg. exfalso. exact (N (or_introl (ex_intro _ g (conj Hg Sg)))).
  Qed.
  Lemma skip_nbl : forallb (fun g => existsb (Pos.eqb g) LidView.NBL) skipl = true.
  Proof. vm_compute. reflexivity. Qed.
  Variable m : mem.
  Hypothesis Vr : OW.rings m pool la = Some rs.
  Theorem keep_hk : forall W m1 m2, SpW m1 -> WI (Mem.nextblock m1) m2 -> WR (Mem.nextblock m1) W m1 m2 -> OtherKeep.Hk lp pool la PB no so rs k0 m1 m2.
  Proof.
    intros W m1 m2 (N & I1) I2 R. pose proof (wrel_fr W m1 m2 R) as F. constructor.
    - intros i j Hi Ij Nj ch d x D L. pose proof (OtherKeep.trk_rng pool la rs m Vr i j Hi Ij) as Rj.
      refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 (proj2 R)) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N) _) L).
      intros z Hz. split; [ reflexivity | left ]. exists j, (z - j * OW.OSZ).
      split; [ split; [ exact Nj | destruct Hi as [-> | [-> | ->]]; auto ] | split; [ exact Rj | split; [ pose proof (D (z - j * OW.OSZ) ltac:(lia)) as Q; unfold LidUpd.Dk in Q; red; lia | lia ] ] ].
    - intros ch b z v N1 N2 _ _ L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ F L). intros i Hi [(g & Hg & Sg) | X]; [ | exact (proj2 (N2 i Hi) X) ]. apply N1. exists g. split; [ | exact Sg ].
      pose proof (proj1 (forallb_forall _ _) skip_nbl g (mem_i_true _ _ Hg)) as E. apply existsb_exists in E as (y & Iy & Ey). apply Pos.eqb_eq in Ey. subst y. exact Iy.
    - destruct (i_ls _ _ _ _ _ _ _ _ _ (j_l _ _ _ _ _ _ _ _ _ _ _ _ I2)) as (rs' & fs' & L1 & _). exists rs'. split; [ exact L1 | ].
      destruct (j_r _ _ _ _ _ _ _ _ _ _ _ _ I2 rs' L1) as (E9 & E4 & _). auto.
  Qed.
  Lemma ldr_skip : forallb (fun g => negb (mem_i g (level_update._gMarioStates :: xgl ++ skipl))) SurfObj.ldr = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma fsk_apart : SurfObj.apart G PB Fsk.
  Proof.
    intros b z FF. destruct (fsk_g b z FF) as (g & Hg & Sg). apply mem_i_in in Hg. split; [ exact (Gl g b Sg) | ]. intros g' I' Sg'. pose proof (Genv.genv_vars_inj G _ _ Sg Sg') as E. subst g'.
    pose proof (proj1 (forallb_forall _ _) ldr_skip g I') as E. cbv beta in E. rewrite Hg in E. discriminate E.
  Qed.
  Lemma keep_ld : forall W m1 m2 ch d v, SpW m1 -> WR (Mem.nextblock m1) W m1 m2 -> (exists r, In r W /\ fst r <= d /\ d + size_chunk ch <= snd r) ->
    Mem.load ch m1 pool (oo + d) = Some v -> Mem.load ch m2 pool (oo + d) = Some v.
  Proof.
    intros W m1 m2 ch d v (N & _) R (r & Ir & D1 & D2) L.
    refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 (proj2 R)) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N) _) L).
    intros z Hz. split; [ reflexivity | right ]. exists r. split; [ exact Ir | lia ].
  Qed.
  Lemma keep_gl : forall W m1 m2 ch g b z v, WR (Mem.nextblock m1) W m1 m2 -> Genv.find_symbol G g = Some b -> mem_i g (level_update._gMarioStates :: xgl ++ skipl) = false ->
    Mem.load ch m1 b z = Some v -> Mem.load ch m2 b z = Some v.
  Proof.
    intros W m1 m2 ch g b z v R Sg E L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ (wrel_fr W m1 m2 R) L). intros i _ FF. destruct (fsk_g _ _ FF) as (g' & Hg & Sg'). apply mem_i_in in Hg.
    pose proof (Genv.genv_vars_inj G _ _ Sg Sg') as X. subst g'. congruence.
  Qed.
  Lemma keep_scr : forall W m1 m2 v, SpW m1 -> WR (Mem.nextblock m1) W m1 m2 ->
    Mem.load Mint32 m1 pool (oo + OW.O_CMD) = Some v -> Mem.load Mint32 m2 pool (oo + OW.O_CMD) = Some v.
  Proof.
    intros W m1 m2 v (N & _) R L. refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 R) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N) _) L).
    intros z Hz. split; [ right | split; [ exact (x_pool lp pool Hp z) | intros (_ & X); unfold OW.O_CMD in Hz; cbn [size_chunk] in Hz; lia ] ]. split; [ reflexivity | ]. exists (460, 500). split; [ cbn; tauto | ]. unfold OW.O_CMD in Hz. cbn [fst snd size_chunk] in *. lia.
  Qed.

  (* the surface half: a walked body stores nowhere the surface lists live *)
  Variables (bnp bsp bna bsa bdp : block) (lo : Z).
  Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
  Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
  Hypothesis Sna : Genv.find_symbol G surface_load._gSurfaceNodesAllocated = Some bna.
  Hypothesis Ssa : Genv.find_symbol G surface_load._gSurfacesAllocated = Some bsa.
  Hypothesis Sdp : Genv.find_symbol G surface_load._gDynamicSurfacePartition = Some bdp.
  Hypothesis LY : OW.pool_lay no so.
  Theorem keep_sd : forall W m1 m2 n a, 2908 <= lo -> WR (Mem.nextblock m1) W m1 m2 -> lo <= n <= 7000 -> 0 <= a <= 2300 ->
    SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m1 n a -> SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m2 n a /\ OtherKeep.SDk lp pool k0 m1 m2 /\ forall obj, SurfMore.SM G obj m1 m2.
  Proof.
    intros W m1 m2 n a B0 R B1 B2 L.
    destruct (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp Sna Ssa Sdp Gl lo Snp Ssp _ m1 m2 n a B1 B2 fsk_apart L (wrel_fr W m1 m2 R)) as (L' & Q1 & Q2).
    pose proof (SurfMore.quiet_sm G PB no so LY bnp bsp bna bsa bdp Snp Ssp Sna Ssa Sdp Gl lo B0 _ m1 m2 n a B1 B2 fsk_apart L (wrel_fr W m1 m2 R)) as Sm.
    split; [ exact L' | split; [ | exact Sm ] ]. split; [ exact Q1 | split; [ intros k _ _; exact (Q2 pool k) | exact (Sm _) ] ].
  Qed.

  (* ANY NATIVE OF A TABLE (spawning or not) KEEPS H, and the running slot's
     type, respawn cells and script cells (LinkWalk.RSL but parentObj) *)
  Variable gmo : block.
  Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
  Section TAB.
  Hypothesis HL12 : LM = 12%nat.
  Variable T : list (ident * nat * list ak).
  Hypothesis Tok : forallb (w_ent_ok [] (tof T)) T = true.
  Definition rsl_kept (m m' : mem) : Prop := forall ch d v, (exists r, In r RSL /\ fst r <= d /\ d + size_chunk ch <= snd r /\ (d + size_chunk ch <= 104 \/ 108 <= d)) ->
    Mem.load ch m pool (oo + d) = Some v -> Mem.load ch m' pool (oo + d) = Some v.
  Theorem tab_hold : forall f b fd t m' vr n a, a_find f (tof T) = Some [] -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 G m fd [] t m' vr -> SpW m ->
    2908 <= lo -> lo <= n <= 7000 -> 0 <= a <= 2300 -> SurfObj.lst G PB no so bnp bsp bna bsa bdp lo m n a ->
    (forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OW.OSZ + OW.O_CMD) = Some (Vptr b o)) ->
    (exists b o, Mem.load Mint32 m pool (oo + OW.O_CMD) = Some (Vptr b o)) ->
    (exists km, In km (nth 0 rs []) /\ km <> k0 /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km)) ->
    LidView.cam_ok lp PB no so m ->
    OW.runs G pool m k0 OW.LIDS = false -> OW.runs G pool m k0 LidHold.BUDS = false -> OW.runs G pool m k0 OW.BOXS = false ->
    SpW m' /\ OtherKeep.Hk lp pool la PB no so rs k0 m m' /\ OtherKeep.SDk lp pool k0 m m' /\ (LidPlace.holdp G m -> LidPlace.holdp G m') /\ rsl_kept m m'.
  Proof.
    intros f b fd t m' vr n a Hf0 Sf Ff Ev P B0 B1 B2 L Vc (bs & o & Lc) Vm Vk N1 N2 N3.
    destruct (tof_sem lp H12 Hsq pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 (Mem.nextblock m) (proj1 P) trk _ _ trk0 [] eq_refl T Tok f [] Hf0 b fd Sf Ff m [] t m' vr Ev (Forall2_nil _) (winv_lm HL12 (proj2 P)))
      as (I' & R & _). apply (winv_lm (eq_sym HL12)) in I'.
    split; [ exact (spw_back m' _ I' (proj1 P)) | split; [ exact (keep_hk [] m m' P I' R) | split; [ exact (proj1 (proj2 (keep_sd [] m m' n a B0 R B1 B2 L))) | split ] ] ].
    2:{ intros ch d v (r & Ir & D1 & D2 & D3) Ld. refine (eq_trans (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj1 R) (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (proj1 P)) _) Ld).
        intros z Hz. split; [ right | split; [ exact (x_pool lp pool Hp z) | intros (_ & X); lia ] ]. split; [ reflexivity | ]. exists r. split; [ exact Ir | lia ]. }
    refine (OtherKeep.hold_same lp pool la gmo PB no so Hp Hl Hmo Gl rs k0 m Vr Vc Vm Vk N1 N2 m' (keep_hk [] m m' P I' R) _ (proj1 (proj2 (keep_sd [] m m' n a B0 R B1 B2 L))) _).
    - exists bs, o, o. split; [ exact Lc | exact (keep_scr [] m m' _ P R Lc) ].
    - intros _ E. congruence.
  Qed.
  End TAB.
  Definition spawn_hold := fun E => tab_hold E ltab all_ok.
End KEEP.
