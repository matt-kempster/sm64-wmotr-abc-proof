(* ===================================================================== *)
(* Tabs (GOAL 2, design, 2026-12-25; no row changed): the writable global   *)
(* tables that open rows read and the game never writes.                    *)
(*                                                                       *)
(* The C declares them without const, so nothing in the invariant fixes   *)
(* their contents, and a row about code that reads one ranges over states  *)
(* with any contents.  TABS ge m says: every initializer cell of a tab_ids  *)
(* table loads as the generated initializer says, and no load reaches past *)
(* the table.                                                              *)
(*   tabs_boot   it holds in Genv.init_mem of every linked12 program;        *)
(*   tabs_keep   a step that leaves the tables' blocks' loads alone keeps it; *)
(*   tab_census  no function body of the link stores through one of the      *)
(*               names, nor through a pointer derived from one; the address  *)
(*               goes to no memory cell, no indirect call, no external and   *)
(*               no builtin (vm, over the generated code).                   *)
(* The start state and the first real frame are in TabsStart.v.             *)
(*                                                                       *)
(* WHO NEEDS WHICH TABLE (tab_rows).  All by reading the generated code;    *)
(* the row is false as stated without its table wherever a phantom entry    *)
(* reaches the row's conclusion:                                           *)
(*   sFreefallLandAction   MvRow.mov_rest_rows (act_freefall_land)          *)
(*   sExclamationBoxActions   Hobj_ter_ctr and native_res_on (bhvExclama-   *)
(*     tionBox@8).  A phantom state for Hobj_ter_ctr: entry a (the box's    *)
(*     oAction, 0..3) of the box's table is                                 *)
(*     bhv_lll_rotating_block_fire_bars_loop and entry a of                 *)
(*     sRotatingCwFireBarsActions is load_object_collision_model; with      *)
(*     oBhvParams2ndByte 0 the update loads the mesh twice (24 surfaces;    *)
(*     the row allows 12).  bhv_exclamation_box_loop itself as the entry is *)
(*     no example: it calls the same entry again and never returns.         *)
(*   sOpenedCannonActions   native_res_on (bhvCannon@12)                    *)
(*   sExclamationBoxContents   box@8 (the spawned object's script)          *)
(*   sExclamationBoxHitbox, sRedCoinHitbox, sYellowCoinHitbox, sCapHitbox   *)
(*     native_res_on at box@8, bhvRedCoin@7, bhvYellowCoin@3 and            *)
(*     bhvCoinFormationSpawn@4, bhvNormalCap@6 and bhvWingCap@5:            *)
(*     obj_set_hitbox copies interactType into the object, and obj_w's      *)
(*     kind_ok allows seven values                                          *)
(*   sParticleTypes   bhvMario@9 (the particle objects' scripts)            *)
(*   sWaterSplashDropletParams   bhvWaterSplash@6 / @9 (the droplet's script)*)
(*   gSineTable   the surface loader's full contract (SurfXf.sine_ok), for  *)
(*     bhvCannonClosed@10 and box@8                                         *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String Reals Lra.
From Flocq Require Import Core Binary Bits.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Memdata
  Globalenvs Ctypes Cop Clightdefs Clight Linking.
From SM64.Generated Require behavior_actions obj_behaviors object_list_processor
  mario_actions_moving math_util level_update interaction.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve MWFReal BootMWF.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable RoCensus ObjKit ObjKit.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld Unwired.SurfFloat Unwired.SurfXf.
Import ListNotations.
Local Open Scope Z_scope.

Module BA := behavior_actions.
Module OB := obj_behaviors.

Local Open Scope string_scope.
Definition tab_rows : list (ident * string) :=
  [ (mario_actions_moving._sFreefallLandAction, "MvRow.mov_rest_rows: act_freefall_land");
    (BA._sExclamationBoxActions, "Hobj_ter_ctr; native_res_on bhvExclamationBox@8");
    (BA._sOpenedCannonActions, "native_res_on bhvCannon@12");
    (BA._sExclamationBoxContents, "native_res_on bhvExclamationBox@8");
    (BA._sExclamationBoxHitbox, "native_res_on bhvExclamationBox@8");
    (OB._sRedCoinHitbox, "native_res_on bhvRedCoin@7");
    (BA._sYellowCoinHitbox, "native_res_on bhvYellowCoin@3, bhvCoinFormationSpawn@4");
    (OB._sCapHitbox, "native_res_on bhvNormalCap@6, bhvWingCap@5");
    (object_list_processor._sParticleTypes, "native_res_on bhvMario@9");
    (BA._sWaterSplashDropletParams, "native_res_on bhvWaterSplash@6, @9");
    (math_util._gSineTable, "the surface loader: native_res_on bhvCannonClosed@10, bhvExclamationBox@8") ].
Local Close Scope string_scope.
Definition tab_ids : list ident := map fst tab_rows.

(* ---------------------------------------------------------------------- *)
(* 1. The initializers: the one TU that gives the table data (the others    *)
(*    declare it extern).                                                   *)
(* ---------------------------------------------------------------------- *)
Definition no_data (l : list init_data) : bool :=
  match l with [] => true | [Init_space _] => true | _ => false end.
Definition has_tab (t : ident) (p : Clight.program) : bool :=
  match (prog_defmap p) ! t with
  | Some (Gvar v) => negb (no_data (gvar_init v)) && negb (gvar_volatile v) | _ => false end.
Definition tini (t : ident) : list init_data :=
  match find (has_tab t) lprogs with
  | Some p => match (prog_defmap p) ! t with Some (Gvar v) => gvar_init v | _ => [] end
  | None => []
  end.

(* tini, computed once *)
Definition tini_tab : list (ident * list init_data) :=
  [ (mario_actions_moving._sFreefallLandAction, gvar_init mario_actions_moving.v_sFreefallLandAction);
    (BA._sExclamationBoxActions, gvar_init BA.v_sExclamationBoxActions);
    (BA._sOpenedCannonActions, gvar_init BA.v_sOpenedCannonActions);
    (BA._sExclamationBoxContents, gvar_init BA.v_sExclamationBoxContents);
    (BA._sExclamationBoxHitbox, gvar_init BA.v_sExclamationBoxHitbox);
    (OB._sRedCoinHitbox, gvar_init OB.v_sRedCoinHitbox);
    (BA._sYellowCoinHitbox, gvar_init BA.v_sYellowCoinHitbox);
    (OB._sCapHitbox, gvar_init OB.v_sCapHitbox);
    (object_list_processor._sParticleTypes, gvar_init object_list_processor.v_sParticleTypes);
    (BA._sWaterSplashDropletParams, gvar_init BA.v_sWaterSplashDropletParams);
    (math_util._gSineTable, gvar_init math_util.v_gSineTable) ].

Lemma tini_value : map (fun t => (t, tini t)) tab_ids = tini_tab.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_defd : forallb (fun t => existsb (has_tab t) lprogs) tab_ids = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tini_def : forall t, In t tab_ids -> exists i p v, nth_error lprogs i = Some p
    /\ (prog_defmap p) ! t = Some (Gvar v) /\ gvar_init v = tini t
    /\ no_data (tini t) = false /\ gvar_volatile v = false.
Proof.
  intros t Ht. pose proof (proj1 (forallb_forall _ _) tab_defd t Ht) as Hx. cbv beta in Hx.
  unfold tini. destruct (find (has_tab t) lprogs) as [p|] eqn:Ef.
  - pose proof (find_some _ _ Ef) as (Hin & HP). unfold has_tab in HP.
    destruct ((prog_defmap p) ! t) as [[f|v]|] eqn:Ed; try discriminate HP.
    apply andb_prop in HP as [H1 H2]. apply negb_true_iff in H1, H2.
    destruct (In_nth_error _ _ Hin) as (i & Hi).
    exists i, p, v. repeat split; assumption.
  - exfalso. apply existsb_exists in Hx as (p & Hin & Hp).
    rewrite (find_none _ _ Ef p Hin) in Hp. discriminate Hp.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. TABS.                                                                 *)
(* ---------------------------------------------------------------------- *)
(* (no tactic may compute an initializer or walk the TU list) *)
Global Opaque tini tab_ids.
Definition tab_at (ge : genv) (m : mem) (b : block) (l : list init_data) : Prop :=
  Genv.load_store_init_data ge m b 0 l
  /\ forall ch z v, Mem.load ch m b z = Some v -> 0 <= z /\ z + size_chunk ch <= init_data_list_size l.

Definition TABS (ge : genv) (m : mem) : Prop :=
  forall t b, In t tab_ids -> Genv.find_symbol ge t = Some b -> tab_at ge m b (tini t).

Definition tab_blk (ge : genv) (b : block) : Prop := exists t, In t tab_ids /\ Genv.find_symbol ge t = Some b.

(* THE KEEPER *)
Lemma tabs_keep : forall (ge : genv) m m',
  (forall b ch z, tab_blk ge b -> Mem.load ch m' b z = Mem.load ch m b z) -> TABS ge m -> TABS ge m'.
Proof.
  intros ge m m' U T t b Ht Hs. destruct (T t b Ht Hs) as (P & R).
  assert (K : forall ch z, Mem.load ch m' b z = Mem.load ch m b z) by (intros ch z; exact (U b ch z (ex_intro _ t (conj Ht Hs)))).
  split; [ exact (Genv.load_store_init_data_invariant _ _ _ _ K _ _ P) | ].
  intros ch z v L. rewrite K in L. exact (R ch z v L).
Qed.

(* the same from a footprint, given the blocks are valid (every invariant
   here has "globals lie below nextblock") *)
Lemma tabs_unch : forall (ge : genv) (F : block -> Z -> Prop) m m', Mem.unchanged_on F m m' ->
  (forall b, tab_blk ge b -> Mem.valid_block m b) ->
  (forall b o, tab_blk ge b -> F b o) -> TABS ge m -> TABS ge m'.
Proof.
  intros ge F m m' U V H. apply tabs_keep. intros b ch z Hb.
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (V b Hb)). intros i _. exact (H b i Hb).
Qed.

(* ... and from one store / a free elsewhere *)
Lemma tabs_store : forall (ge : genv) ch m b z v m', Mem.store ch m b z v = Some m' -> ~ tab_blk ge b ->
  TABS ge m -> TABS ge m'.
Proof.
  intros ge ch m b z v m' S N. apply tabs_keep. intros b' ch' z' Hb.
  apply (Mem.load_store_other _ _ _ _ _ _ S). left. intros ->. exact (N Hb).
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. Reading a cell.                                                       *)
(* ---------------------------------------------------------------------- *)
Definition cell_val (ge : genv) (m : mem) (b : block) (z : Z) (d : init_data) : Prop :=
  match d with
  | Init_int8 n => Mem.load Mint8unsigned m b z = Some (Vint (Int.zero_ext 8 n))
  | Init_int16 n => Mem.load Mint16unsigned m b z = Some (Vint (Int.zero_ext 16 n))
  | Init_float32 n => Mem.load Mfloat32 m b z = Some (Vsingle n)
  | Init_int32 _ | Init_addrof _ _ => exists v, Mem.load Mint32 m b z = Some v /\ idata_val ge d v
  | _ => True
  end.

(* the cells with their byte offsets *)
Fixpoint cells (z : Z) (l : list init_data) : list (Z * init_data) :=
  match l with [] => [] | d :: l' => (z, d) :: cells (z + init_data_size d) l' end.

Lemma lsi_cell : forall (ge : genv) m b l z k d, Genv.load_store_init_data ge m b z l ->
  In (k, d) (cells z l) -> cell_val ge m b k d.
Proof.
  intros ge m b l. induction l as [| a l IH]; intros z k d H Hin; [ destruct Hin | ].
  destruct Hin as [E | Hin].
  - injection E as -> ->.
    destruct d; cbn in H |- *; try exact I; destruct H as [H _]; try exact H.
    + eexists; split; [ exact H | reflexivity ].
    + destruct H as (b' & Hb & Hl). eexists; split; [ exact Hl | exists b'; exact (conj Hb eq_refl) ].
  - apply (IH (z + init_data_size a) k d); [ | exact Hin ].
    destruct a; cbn in H |- *; destruct H as [_ H]; exact H.
Qed.

Lemma tabs_cell : forall (ge : genv) m t b k d, TABS ge m -> In t tab_ids -> Genv.find_symbol ge t = Some b ->
  In (k, d) (cells 0 (tini t)) -> cell_val ge m b k d.
Proof. intros ge m t b k d T Ht Hs Hin. exact (lsi_cell ge m b _ 0 k d (proj1 (T t b Ht Hs)) Hin). Qed.

(* tables of 4-byte cells: any aligned load is a cell's (R9's form) *)
Lemma cells4 : forall l z n, forallb (fun d => Z.eqb (init_data_size d) 4) l = true ->
  (n < length l)%nat -> exists d, nth_error l n = Some d /\ In (z + 4 * Z.of_nat n, d) (cells z l).
Proof.
  induction l as [| a l IH]; intros z n H Hn; cbn in Hn; [ lia | ].
  cbn [forallb] in H. apply andb_prop in H as [Ha H]. apply Z.eqb_eq in Ha.
  destruct n as [| n].
  - exists a. split; [ reflexivity | left; f_equal; lia ].
  - destruct (IH (z + 4) n H ltac:(lia)) as (d & E & Hin). exists d. split; [ exact E | right ].
    rewrite Ha. replace (z + 4 * Z.of_nat (S n)) with (z + 4 + 4 * Z.of_nat n) by lia. exact Hin.
Qed.

Lemma size4 : forall l, forallb (fun d => Z.eqb (init_data_size d) 4) l = true ->
  init_data_list_size l = 4 * Z.of_nat (length l).
Proof.
  induction l as [| a l IH]; intros H; [ reflexivity | ].
  cbn [forallb] in H. apply andb_prop in H as [Ha H]. apply Z.eqb_eq in Ha.
  cbn [init_data_list_size length]. rewrite (IH H). lia.
Qed.

Lemma tabs_load4 : forall (ge : genv) m t b ch z v, TABS ge m -> In t tab_ids -> Genv.find_symbol ge t = Some b ->
  forallb (fun d => Z.eqb (init_data_size d) 4) (tini t) = true -> align_chunk ch = 4 ->
  Mem.load ch m b z = Some v ->
  exists n d, z = 4 * Z.of_nat n /\ nth_error (tini t) n = Some d /\ cell_val ge m b z d.
Proof.
  intros ge m t b ch z v T Ht Hs H4 Ha L.
  destruct (proj2 (T t b Ht Hs) ch z v L) as (Z0 & Z1). rewrite (size4 _ H4) in Z1.
  pose proof (size_chunk_pos ch) as Sp.
  destruct (Mem.load_valid_access _ _ _ _ _ L) as (_ & (q & Eq)). rewrite Ha in Eq.
  destruct (cells4 (tini t) 0 (Z.to_nat q) H4 ltac:(lia)) as (d & E & Hin).
  exists (Z.to_nat q), d. assert (Ez : z = 4 * Z.of_nat (Z.to_nat q)) by lia.
  split; [ exact Ez | split; [ exact E | ] ].
  rewrite Ez. exact (tabs_cell ge m t b _ d T Ht Hs Hin).
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. The boot.                                                             *)
(* ---------------------------------------------------------------------- *)
Section LINK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Let ge := lp_ge lp.

  Lemma tini_lp : forall t, In t tab_ids -> exists v, (prog_defmap lp) ! t = Some (Gvar v)
      /\ gvar_init v = tini t /\ gvar_volatile v = false.
  Proof.
    intros t Ht. destruct (tini_def t Ht) as (i & p & v & Hi & Hd & Hv & Hn & Hvol).
    pose proof (oLO lp H12 i p Hi) as LO.
    Local Transparent Linker_program.
    unfold linkorder, Linker_program, linkorder_program in LO. destruct LO as [LOast _].
    destruct (prog_defmap_linkorder _ _ _ _ LOast Hd) as (gd' & Hgd' & Hlo).
    inv Hlo. match goal with H : linkorder v _ |- _ => inv H end.
    exists (mkglobvar info2 i2 ro vo). split; [ exact Hgd' | ]. cbn in Hvol |- *. split; [ | exact Hvol ].
    match goal with H : linkorder _ i2 |- _ => inv H end; cbn in Hv; [ exact Hv | | ];
      rewrite <- Hv in Hn; discriminate Hn.
  Qed.

  Theorem tabs_boot : forall m0, Genv.init_mem lp = Some m0 -> TABS ge m0.
  Proof.
    intros m0 Hinit t b Ht Hs. destruct (tini_lp t Ht) as (v & Hd & Hv & Hvol).
    pose proof Hd as Hd'. apply Genv.find_def_symbol in Hd' as (b' & Hfs & Hfd).
    change (Genv.find_symbol (Genv.globalenv lp) t = Some b) in Hs.
    rewrite Hs in Hfs. injection Hfs as <-.
    assert (GI : Genv.globals_initialized (Genv.globalenv lp) (Genv.globalenv lp) m0)
      by (apply Genv.init_mem_characterization_gen; exact Hinit).
    specialize (GI b (Gvar v) Hfd). destruct GI as (_ & Hperm & Hli & _).
    rewrite <- Hv. split; [ exact (Hli Hvol) | ].
    intros ch z w L. destruct (Mem.load_valid_access _ _ _ _ _ L) as (Hr & _).
    pose proof (size_chunk_pos ch) as Sp.
    destruct (Hperm z Cur Readable (Hr z ltac:(lia))) as (R0 & _).
    destruct (Hperm (z + size_chunk ch - 1) Cur Readable (Hr (z + size_chunk ch - 1) ltac:(lia))) as (R1 & _).
    lia.
  Qed.
End LINK.

(* ---------------------------------------------------------------------- *)
(* 5. The census (RoCensus's flow analysis, from the names tab_ids).        *)
(*    LIMITS.  By name: a value is tracked through temps, casts, pointer    *)
(*    arithmetic, arguments, returns and holders, not through integers      *)
(*    narrower than 32 bits.  It covers the code of the link's TUs only     *)
(*    (unlinked code, DMA and the OS are the capstones' labeled rows).  A    *)
(*    store through a pointer read from memory (out of bounds, or a phantom  *)
(*    pointer that names a table) is not seen: that no memory cell holds a   *)
(*    table's address in a real run is what "no holder" says, but the        *)
(*    invariant does not state it.  A census is evidence, not a keep proof.  *)
(* ---------------------------------------------------------------------- *)
Definition t_round (src : list ident) (rc : list (ident * nat)) (rg : list ident) (pairs : list (ident * nat)) : list srec :=
  flat_map (fun '(i, id, f) =>
    map (fun k => (i, id, None, k)) (fn_sites 40 src nil false false rc rg nil f)) all_fns
  ++ flat_map (fun '(g, j) => flat_map (fun '(i, id, f) =>
       if Pos.eqb g id then
         match param_name f j with
         | Some t => map (fun k => (i, g, Some j, k)) (fn_sites 40 nil nil false false rc rg [t] f)
         | None => nil
         end else nil) all_fns) pairs.

Fixpoint t_run (src : list ident) (fuel : nat) (rc : list (ident * nat)) (rg : list ident) (pairs : list (ident * nat))
    : list (ident * nat) * list ident * list (ident * nat) * list srec :=
  let rs := t_round src rc rg pairs in
  let rc' := pnodup (rc ++ new_rc rs) in
  let rg' := inodup (rg ++ new_rg rs) in
  let pairs' := pnodup (pairs ++ new_pairs rs) in
  match fuel with
  | O => (rc', rg', pairs', rs)
  | S n => if Nat.eqb (List.length rc') (List.length rc) && Nat.eqb (List.length rg') (List.length rg)
              && Nat.eqb (List.length pairs') (List.length pairs)
           then (rc', rg', pairs', rs) else t_run src n rc' rg' pairs'
  end.

(* any store into a table, or its address stored, handed to an indirect
   call or a builtin, or returned *)
Definition t_bad (k : kind) : bool :=
  match k with KStore | KVal _ | KArgInd | KBuiltin | KRet => true | _ => false end.

(* the initializers that hold a table's address *)
Definition tab_refs (src : list ident) : list ident :=
  flat_map (fun p => flat_map (fun '(id, g) => match g with
    | Gvar v => if existsb (fun d => match d with Init_addrof x _ => memi x src | _ => false end)
                     (gvar_init v) then [id] else nil
    | _ => nil end) (prog_defs p)) lprogs.

(* the walk is closed (one more round adds nothing), has no bad site, no
   initializer holds a table's address, and every function a table's address
   is passed to has its body in the link *)
Definition census_ok (src : list ident) : bool :=
  let '(rc, rg, pairs, _) := t_run src 8 nil nil nil in
  let '(rc', rg', pairs', rs') := t_run src 0 rc rg pairs in
  Nat.eqb (List.length rc') (List.length rc) && Nat.eqb (List.length rg') (List.length rg)
  && Nat.eqb (List.length pairs') (List.length pairs)
  && negb (existsb (fun '(_, _, _, k) => t_bad k) rs')
  && match tab_refs src with nil => true | _ => false end
  && forallb (fun '(g, _) => match fn_tab ! g with Some _ => true | None => false end) pairs'.

Theorem tab_census : census_ok tab_ids = true.
Proof. vm_compute. reflexivity. Qed.

(* the parameters that receive a table's address *)
Lemma tab_pairs_value : map (fun '(g, j) => (string_of_ident g, j)) (snd (fst (t_run tab_ids 8 nil nil nil)))
  = [("common_landing_cancels", 1%nat); ("exclamation_box_spawn_contents", 0%nat);
     ("cur_obj_call_action_function", 0%nat); ("spawn_water_droplet", 1%nat); ("obj_set_hitbox", 1%nat)]%string.
Proof. vm_compute. reflexivity. Qed.

(* control: the check rejects written globals: one stored by name, one
   (gMarioStates) also through pointers *)
Lemma census_control : map (fun t => census_ok [t])
  [level_update._sWarpDest; level_update._gMarioStates; interaction._sInteractionHandlers] = [false; false; true].
Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 6. What the rows read (the facts a row would take from TABS).            *)
(* ---------------------------------------------------------------------- *)
Lemma tini_in : forall t l, In (t, l) tini_tab -> In t tab_ids /\ tini t = l.
Proof.
  intros t l H. rewrite <- tini_value in H. apply in_map_iff in H as (t' & E & Hin).
  assert (E1 : t' = t) by exact (f_equal fst E). assert (E2 : tini t' = l) by exact (f_equal snd E).
  subst t'. exact (conj Hin E2).
Qed.

Section READ.
  Variables (ge : genv) (m : mem).
  Hypothesis T : TABS ge m.

  (* a cell of a listed table, by computation on the initializer *)
  Lemma read_cell : forall t l b k d, In (t, l) tini_tab -> Genv.find_symbol ge t = Some b ->
    In (k, d) (cells 0 l) -> cell_val ge m b k d.
  Proof.
    intros t l b k d H Hs Hin. destruct (tini_in t l H) as (Ht & E). rewrite <- E in Hin.
    exact (tabs_cell ge m t b k d T Ht Hs Hin).
  Qed.

  (* act_freefall_land: every field common_landing_cancels loads *)
  Lemma read_freefall : forall b, Genv.find_symbol ge mario_actions_moving._sFreefallLandAction = Some b ->
    Mem.load Mint16unsigned m b 0 = Some (Vint (Int.repr 4))
    /\ Mem.load Mint16unsigned m b 2 = Some (Vint (Int.repr 5))
    /\ Mem.load Mint32 m b 4 = Some (Vint (Int.repr 16779404))
    /\ Mem.load Mint32 m b 8 = Some (Vint (Int.repr 201327154))
    /\ Mem.load Mint32 m b 12 = Some (Vint (Int.repr 50333825))
    /\ Mem.load Mint32 m b 16 = Some (Vint (Int.repr 16779404))
    /\ Mem.load Mint32 m b 20 = Some (Vint (Int.repr 80)).
  Proof.
    intros b Hs.
    assert (R : forall k d, In (k, d) (cells 0 (gvar_init mario_actions_moving.v_sFreefallLandAction)) -> cell_val ge m b k d)
      by (intros k d Hin; exact (read_cell _ _ b k d ltac:(left; reflexivity) Hs Hin)).
    repeat split;
      [ refine (R 0 (Init_int16 (Int.repr 4)) _) | refine (R 2 (Init_int16 (Int.repr 5)) _)
      | destruct (R 4 (Init_int32 (Int.repr 16779404))) as (v & L & E); [ | rewrite L, E; reflexivity ]
      | destruct (R 8 (Init_int32 (Int.repr 201327154))) as (v & L & E); [ | rewrite L, E; reflexivity ]
      | destruct (R 12 (Init_int32 (Int.repr 50333825))) as (v & L & E); [ | rewrite L, E; reflexivity ]
      | destruct (R 16 (Init_int32 (Int.repr 16779404))) as (v & L & E); [ | rewrite L, E; reflexivity ]
      | destruct (R 20 (Init_int32 (Int.repr 80))) as (v & L & E); [ | rewrite L, E; reflexivity ] ];
      cbn; tauto.
  Qed.

  (* the box's action functions: any pointer-sized load is one of the six *)
  Definition box_acts : list ident :=
    [BA._exclamation_box_act_0; BA._exclamation_box_act_1; BA._exclamation_box_act_2;
     BA._exclamation_box_act_3; BA._exclamation_box_act_4; BA._exclamation_box_act_5].
  Lemma read_box : forall b z v, Genv.find_symbol ge BA._sExclamationBoxActions = Some b ->
    Mem.load Mint32 m b z = Some v ->
    exists n f bf, z = 4 * Z.of_nat n /\ nth_error box_acts n = Some f
      /\ Genv.find_symbol ge f = Some bf /\ v = Vptr bf Ptrofs.zero.
  Proof.
    intros b z v Hs L.
    destruct (tini_in BA._sExclamationBoxActions _ ltac:(right; left; reflexivity)) as (Ht & E).
    destruct (tabs_load4 ge m _ b Mint32 z v T Ht Hs ltac:(rewrite E; reflexivity) eq_refl L) as (n & d & Ez & En & Hc).
    rewrite E in En. exists n.
    do 6 (destruct n as [| n];
      [ cbn in En; injection En as <-; destruct Hc as (w & Lw & bf & Hf & ->); rewrite L in Lw; injection Lw as ->;
        eexists; exists bf; split; [ exact Ez | split; [ reflexivity | split; [ exact Hf | reflexivity ] ] ] | ]).
    destruct n; discriminate En.
  Qed.

  (* the interaction types obj_set_hitbox copies: coin, cap or breakable *)
  Lemma read_hitbox : forall t b, In t [BA._sExclamationBoxHitbox; OB._sRedCoinHitbox; BA._sYellowCoinHitbox; OB._sCapHitbox] ->
    Genv.find_symbol ge t = Some b ->
    exists i, Mem.load Mint32 m b 0 = Some (Vint i) /\ In (Int.unsigned i) WMotRWorld.wmotr_interact_types.
  Proof.
    intros t b Ht Hs.
    assert (X : exists i l, In (t, Init_int32 i :: l) tini_tab /\ In (Int.unsigned i) WMotRWorld.wmotr_interact_types).
    { destruct Ht as [<- | [<- | [<- | [<- | []]]]]; do 2 eexists;
        (split; [ unfold tini_tab; cbn [In gvar_init BA.v_sExclamationBoxHitbox OB.v_sRedCoinHitbox BA.v_sYellowCoinHitbox OB.v_sCapHitbox]; tauto
                | vm_compute; tauto ]). }
    destruct X as (i & l & Hin & Hi). exists i. split; [ | exact Hi ].
    destruct (read_cell t _ b 0 (Init_int32 i) Hin Hs ltac:(left; reflexivity)) as (v & L & ->). exact L.
  Qed.

  (* the loader's sine fact *)
  Definition sb1 (f : float32) : bool :=
    match f with
    | Binary.B754_zero _ _ _ => true
    | Binary.B754_finite _ _ _ x e _ => (e <=? 0) && (Zpos x <=? 2 ^ (- e))
    | _ => false
    end.
  Lemma sb1_fb : forall f, sb1 f = true -> SurfFloat.fb 1 f.
  Proof.
    intros f H. destruct f as [s | s | s pl H0 | s x e H0]; try discriminate H.
    - split; [ reflexivity | ]. cbn. rewrite Rabs_R0. lra.
    - apply andb_prop in H as [He Hx]. apply Z.leb_le in He, Hx.
      split; [ reflexivity | ]. cbn [Binary.B2R]. rewrite <- Float_prop.F2R_Zabs.
      unfold Defs.F2R. cbn [Defs.Fnum Defs.Fexp]. rewrite Zaux.abs_cond_Zopp. cbn [Z.abs].
      replace e with (- (- e)) at 1 by lia. rewrite Raux.bpow_opp.
      rewrite <- (Raux.IZR_Zpower Zaux.radix2 (- e)) by lia.
      assert (P : (0 < IZR (2 ^ (- e)))%R) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
      change (Zaux.radix_val Zaux.radix2) with 2.
      apply (Rmult_le_reg_r (IZR (2 ^ (- e)))); [ exact P | ].
      rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r, Rmult_1_l. apply IZR_le. exact Hx.
  Qed.
  Lemma sine_cells : forallb (fun d => match d with Init_float32 f => sb1 f | _ => false end)
    (gvar_init math_util.v_gSineTable) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma read_sine : SurfXf.sine_ok ge m.
  Proof.
    intros b Hs. destruct (tini_in math_util._gSineTable _ ltac:(unfold tini_tab; do 10 right; left; reflexivity)) as (Ht & E).
    pose proof sine_cells as SC. rewrite <- E in SC.
    assert (S4 : forallb (fun d => Z.eqb (init_data_size d) 4) (tini math_util._gSineTable) = true)
      by (rewrite E; vm_compute; reflexivity).
    split.
    - destruct (cells4 _ 0 0%nat S4 ltac:(rewrite E; vm_compute; lia)) as (d & En & Hin).
      pose proof (tabs_cell ge m _ b _ d T Ht Hs Hin) as C.
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d; try discriminate D. cbn in C.
      apply Mem.load_valid_access in C.
      exact (Mem.valid_access_valid_block _ _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ C (perm_any_N _))).
    - intros z v L. destruct (tabs_load4 ge m _ b Mfloat32 z v T Ht Hs S4 eq_refl L) as (n & d & _ & En & C).
      pose proof (proj1 (forallb_forall _ _) SC d (nth_error_In _ _ En)) as D. cbv beta in D.
      destruct d as [ | | | | f | | | ]; try discriminate D. cbn in C. rewrite L in C. injection C as ->.
      exists f. split; [ reflexivity | exact (sb1_fb f D) ].
  Qed.
End READ.
