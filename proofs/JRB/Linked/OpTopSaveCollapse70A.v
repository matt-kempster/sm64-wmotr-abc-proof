(* ======================================================================= *)
(* OpTopSaveCollapse70A.v -- Part 1/3 of Stub #3 (`Remaining_3`):          *)
(*   1. `JRBTopSpec` <-> `OpSaveChainAndFraming` & EEPROM Trace Bridges.   *)
(*   2. 70-TU Internal & External Origin (`jrb_linked_full_70 lp`),        *)
(*      lifting `OpFull70TuSaveOrigin`, `OpFull69ReadOnlyTables`, and      *)
(*      `JRBLinkFull.jrb_full_69_has_no_unlisted_external` to 70 TUs.      *)
(* ZERO `Admitted`, ZERO custom `Axiom`, ZERO `Parameter`, ZERO `Abort`.   *)
(* ======================================================================= *)

From Coq Require Import Bool List String ZArith PArith.BinPos Lia.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight
  ClightBigstep.

From SM64.Generated Require
  mario save_file interaction level_update level_main_scripts math_util level_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec
  OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpSaveFileComplete40 OpLevelScriptAndInitEval OpStar3CallGraphClosure
  OpFull70TuSaveOrigin OpFull69ReadOnlyTables
  OpMainLevelScripts OpGSineTableReadOnly.

Local Open Scope Z_scope.

(* ======================================================================= *)
(* 1. 70-TU Internal & External Origin (`jrb_linked_full_70 lp`)           *)
(* ======================================================================= *)

Local Lemma s70_link_norepet : forall p q pq : Clight.program,
  link p q = Some pq -> list_norepet (prog_defs_names pq).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  intros p q pq H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
    repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
    inv H; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
    lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
      clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
      inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end.
Qed.

Local Lemma s70_link_chain_norepet : forall l p lp,
  l <> nil -> link_chain p l = Some lp -> list_norepet (prog_defs_names lp).
Proof.
  induction l as [| q r IH]; intros p lp Hne Hlc; [contradiction |].
  cbn [link_chain] in Hlc; destruct (link p q) as [pq|] eqn:El; [| discriminate Hlc].
  destruct r as [| q2 r2]; [cbn [link_chain] in Hlc; inv Hlc; exact (s70_link_norepet _ _ _ El) |].
  exact (IH pq lp (fun E => ltac:(discriminate E)) Hlc).
Qed.

Local Lemma s70_link_external_origin :
  forall (p1 p2 p : Clight.program) id ef ta tr cc,
    link p1 p2 = Some p ->
    (prog_defmap p) ! id = Some (Gfun (External ef ta tr cc)) ->
    (prog_defmap p1) ! id = Some (Gfun (External ef ta tr cc)) \/
    (prog_defmap p2) ! id = Some (Gfun (External ef ta tr cc)).
Proof.
  Local Transparent Linker_def Linker_prog Ctypes.Linker_program.
  intros p1 p2 p id ef ta tr cc Hlk Hdm.
  unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk.
  destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|]; [| discriminate].
  destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [env [P _]]; inv Hlk.
  unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
  apply in_prog_defmap in Hdm; cbn [AST.prog_defs program_of_program] in Hdm.
  apply PTree.elements_complete in Hdm; rewrite PTree.gcombine in Hdm by reflexivity.
  destruct ((prog_defmap p1) ! id) as [g1|] eqn:Eg1, ((prog_defmap p2) ! id) as [g2|] eqn:Eg2;
    cbn [link_prog_merge] in Hdm; try discriminate.
  - destruct (Hinv id g1 g2 Eg1 Eg2) as (_ & _ & gd' & Hgd'); rewrite Hgd' in Hdm; inv Hdm.
    apply link_linkorder in Hgd' as [Hlo1 _]; inv Hlo1;
      lazymatch goal with H : linkorder _ (External _ _ _ _) |- _ => inv H; left; reflexivity end.
  - inv Hdm; left; reflexivity.
  - inv Hdm; right; reflexivity.
Qed.
Local Opaque Linker_def Linker_prog Ctypes.Linker_program.

Local Lemma s70_link_chain_external_origin :
  forall l p lp id ef ta tr cc,
    link_chain p l = Some lp ->
    (prog_defmap lp) ! id = Some (Gfun (External ef ta tr cc)) ->
    (prog_defmap p) ! id = Some (Gfun (External ef ta tr cc)) \/
    exists q, In q l /\ (prog_defmap q) ! id = Some (Gfun (External ef ta tr cc)).
Proof.
  induction l as [| q r IH]; intros p lp id ef ta tr cc Hlc Hdm; cbn in Hlc; [inv Hlc; left; exact Hdm |].
  destruct (link p q) as [pq|] eqn:El; [| discriminate].
  destruct (IH pq lp id ef ta tr cc Hlc Hdm) as [Hpq | (q0 & Hq0 & Hdm0)].
  - destruct (s70_link_external_origin p q pq id ef ta tr cc El Hpq) as [Hp | Hq];
      [left; exact Hp | right; exists q; split; [left; reflexivity | exact Hq]].
  - right; exists q0; split; [right; exact Hq0 | exact Hdm0].
Qed.

Local Lemma s70_find_def_has_symbol :
  forall (F V : Type) (p : AST.program F V) b gd,
    list_norepet (AST.prog_defs_names p) ->
    Genv.find_def (Genv.globalenv p) b = Some gd ->
    exists id, Genv.find_symbol (Genv.globalenv p) id = Some b /\ (prog_defmap p) ! id = Some gd.
Proof.
  intros F V p b gd Hnr Hdef.
  assert (Hinv : forall l (ge : Genv.t F V),
    list_norepet (map fst l) ->
    (forall id, In id (map fst l) -> Genv.find_symbol ge id = None) ->
    (forall b0 g0, Genv.find_def ge b0 = Some g0 -> exists id, Genv.find_symbol ge id = Some b0 /\ ~ In id (map fst l)) ->
    forall b0 g0, Genv.find_def (Genv.add_globals ge l) b0 = Some g0 ->
      exists id, Genv.find_symbol (Genv.add_globals ge l) id = Some b0).
  { induction l as [| [id1 g1] r IH]; intros ge HnrL Hfresh Hpre b0 g0 Hd; cbn in *; [destruct (Hpre _ _ Hd) as [id [Hs _]]; exists id; exact Hs |].
    inv HnrL; eapply IH; [exact H2 | | | exact Hd].
    - intros id Hin; unfold Genv.find_symbol, Genv.add_global; cbn.
      rewrite PTree.gso by (intro E; subst; exact (H1 Hin)); exact (Hfresh id (or_intror Hin)).
    - intros b1 g1' Hd1; unfold Genv.find_def, Genv.add_global in Hd1; cbn in Hd1.
      destruct (peq b1 (Genv.genv_next ge)) as [-> | Hne].
      + exists id1; split; [unfold Genv.find_symbol, Genv.add_global; cbn; rewrite PTree.gss; reflexivity | exact H1].
      + rewrite PTree.gso in Hd1 by exact Hne; destruct (Hpre _ _ Hd1) as [id2 [Hs2 Hni2]].
        exists id2; split; [unfold Genv.find_symbol, Genv.add_global; cbn; rewrite PTree.gso by (intro E; subst; exact (Hni2 (or_introl eq_refl))); exact Hs2 | intro Hin; exact (Hni2 (or_intror Hin))]. }
  assert (Hsym : exists id, Genv.find_symbol (Genv.globalenv p) id = Some b).
  { eapply Hinv; [exact Hnr | intros id _; unfold Genv.find_symbol, Genv.empty_genv; cbn; rewrite PTree.gempty; reflexivity
                 | intros b0 g0 Hd0; unfold Genv.find_def, Genv.empty_genv in Hd0; cbn in Hd0; rewrite PTree.gempty in Hd0; discriminate
                 | exact Hdef]. }
  destruct Hsym as [id Hsym]; exists id; split; [exact Hsym |].
  apply (proj2 (Genv.find_def_symbol p id gd)); exists b; split; [exact Hsym | exact Hdef].
Qed.

Lemma jrb_full70_LO_full69_member :
  forall lp q, jrb_linked_full_70 lp -> In q jrb_full_tus -> linkorder q lp.
Proof.
  intros lp q H70 Hin.
  destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
  unfold jrb_full_tus in Hin; apply in_app_or in Hin as [Hc | Hng].
  - exact (linkorder_trans _ _ _ (jrb_full_LO_core_member lp69 q H69 Hc) Hlo69).
  - unfold jrb_full_ng37 in Hng; apply in_map_iff in Hng as ([nm q0] & Eq & Hnm); cbn in Eq; subst q0.
    exact (linkorder_trans _ _ _ (jrb_full_LO_ng37_member lp69 nm q H69 Hnm) Hlo69).
Qed.

Theorem jrb_full70_fn_origin :
  forall lp b fn,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    exists lp69 b69,
      jrb_linked_full lp69 /\ linkorder lp69 lp /\
      Genv.find_funct_ptr (globalenv lp69) b69 = Some (Internal fn) /\
      exists q id, In q jrb_full_tus /\ In (id, Gfun (Internal fn)) (prog_defs q) /\
        (prog_defmap lp) ! id = Some (Gfun (Internal fn)).
Proof.
  intros lp b fn H70 Hff.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin_def].
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (eapply (s70_link_chain_norepet (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp);
        [intro E; unfold jrb_core_rest in E; cbn [app] in E; discriminate | exact H70]).
  pose proof (prog_defmap_norepet (program_of_program lp) id (Gfun (Internal fn)) Hnr Hin_def) as Hdm.
  destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
  assert (Hq : exists q, In q jrb_full_tus /\ (prog_defmap q) ! id = Some (Gfun (Internal fn))).
  { destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm0 | (q & Hq & Hqdm)].
    - exists mario.prog; split; [left; reflexivity | exact Hm0].
    - apply in_app_or in Hq as [Hc | Hrest].
      + exists q; split; [right; apply in_or_app; left; exact Hc | exact Hqdm].
      + apply in_app_or in Hrest as [Hng | [<- | []]].
        * exists q; split; [right; apply in_or_app; right; exact Hng | exact Hqdm].
        * exfalso; apply in_prog_defmap in Hqdm.
          assert (Hin_ls : In fn (OpROMLevelScripts.prog_internal_fns_ls level_main_scripts.prog))
            by (unfold OpROMLevelScripts.prog_internal_fns_ls; apply in_flat_map;
                exists (id, Gfun (Internal fn)); split; [exact Hqdm | left; reflexivity]).
          rewrite main_scripts_pure_data_tu in Hin_ls; exact Hin_ls. }
  destruct Hq as (q & Hqin & Hqdm).
  assert (Hlo_q69 : linkorder q lp69).
  { unfold jrb_full_tus in Hqin; apply in_app_or in Hqin as [Hc | Hng].
    - exact (jrb_full_LO_core_member lp69 q H69 Hc).
    - unfold jrb_full_ng37 in Hng; apply in_map_iff in Hng as ([nm q0] & Eq & Hnm); cbn in Eq; subst q0.
      exact (jrb_full_LO_ng37_member lp69 nm q H69 Hnm). }
  destruct Hlo_q69 as [Hlo_q69 _].
  destruct (prog_defmap_linkorder _ _ _ _ Hlo_q69 Hqdm) as (gd69 & Hgd69 & Hlg).
  inv Hlg; lazymatch goal with Hlf : linkorder (Internal _) _ |- _ => inv Hlf end.
  destruct (proj1 (Genv.find_def_symbol (program_of_program lp69) id (Gfun (Internal fn))) Hgd69) as (b69 & _ & Hf69).
  exists lp69, b69; split; [exact H69 | split; [exact Hlo69 | split; [apply Genv.find_funct_ptr_iff; exact Hf69 |]]].
  exists q, id; split; [exact Hqin | split; [exact (in_prog_defmap (program_of_program q) id Hqdm) | exact Hdm]].
Qed.

Theorem jrb_full70_gsave_fn_in_save_file_40 :
  forall lp b fn,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_var save_file._gSaveBuffer (fn_body fn) = false ->
    exists fid, In (fid, fn) save_file_all40_fns.
Proof.
  intros lp b fn H70 Hff Href.
  destruct (jrb_full70_fn_origin lp b fn H70 Hff) as (lp69 & b69 & H69 & _ & Hff69 & _).
  exact (jrb_full69_gsave_fn_in_save_file_40 lp69 b69 fn H69 Hff69 Href).
Qed.

Theorem jrb_full70_star3_fn_origin_and_no_escape :
  forall lp b fn,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_fn_escape save_file._save_file_set_star_flags (fn_body fn) = true /\
    stmt_no_fn_escape save_file._save_file_collect_star_or_key (fn_body fn) = true /\
    (stmt_calls_id save_file._save_file_set_star_flags (fn_body fn) = true ->
       fn = save_file.f_save_file_collect_star_or_key) /\
    (stmt_calls_id save_file._save_file_collect_star_or_key (fn_body fn) = true ->
       fn = interaction.f_interact_star_or_key).
Proof.
  intros lp b fn H70 Hff.
  destruct (jrb_full70_fn_origin lp b fn H70 Hff) as (lp69 & b69 & H69 & _ & Hff69 & _).
  exact (jrb_full69_star3_fn_origin_and_no_escape lp69 b69 fn H69 Hff69).
Qed.

Theorem jrb_full70_read_only_tables_ast :
  forall lp b fn,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_gsine_ro math_util._gSineTable (fn_body fn) = true /\
    stmt_no_write_or_addr level_update._gMarioState (fn_body fn) = true /\
    stmt_table_ro save_file._gLevelToCourseNumTable (fn_body fn) = true /\
    stmt_table_ro interaction._sInteractionHandlers (fn_body fn) = true /\
    stmt_table_ro level_script._LevelScriptJumpTable (fn_body fn) = true.
Proof.
  intros lp b fn H70 Hff.
  destruct (jrb_full70_fn_origin lp b fn H70 Hff) as (_ & _ & _ & _ & _ & q & id & Hqin & Hfn_in & _).
  assert (Hin_ro : In fn (prog_internal_fns_ro q))
    by (unfold prog_internal_fns_ro; apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hfn_in | left; reflexivity]).
  pose proof full69_gSineTable_ro as Hsin; rewrite forallb_forall in Hsin; specialize (Hsin q Hqin); rewrite forallb_forall in Hsin.
  pose proof full69_gMarioState_no_write_or_addr as Hgm; rewrite forallb_forall in Hgm; specialize (Hgm q Hqin); rewrite forallb_forall in Hgm.
  pose proof full69_3_tables_no_write_or_escape as H3; rewrite forallb_forall in H3; specialize (H3 q Hqin); rewrite forallb_forall in H3.
  repeat split; [exact (Hsin fn Hin_ro) | exact (Hgm fn Hin_ro) | | |];
    [ specialize (H3 save_file._gLevelToCourseNumTable (or_introl eq_refl))
    | specialize (H3 interaction._sInteractionHandlers (or_intror (or_introl eq_refl)))
    | specialize (H3 level_script._LevelScriptJumpTable (or_intror (or_intror (or_introl eq_refl)))) ];
    rewrite forallb_forall in H3; exact (H3 fn Hin_ro).
Qed.

(* ----------------------------------------------------------------------- *)
(* 2b. 70-TU `Sbuiltin`, `osEepromLongWrite`, & Full External Completeness *)
(* ----------------------------------------------------------------------- *)

Fixpoint stmt_no_ext_builtin (s : statement) : bool :=
  match s with
  | Sbuiltin _ (EF_external _ _) _ _ => false
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => stmt_no_ext_builtin a && stmt_no_ext_builtin b
  | Slabel _ a => stmt_no_ext_builtin a
  | Sswitch _ ls => ls_no_ext_builtin ls
  | _ => true
  end
with ls_no_ext_builtin (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_ext_builtin a && ls_no_ext_builtin r end.

Definition s70_allowed_ext_names : list string :=
  ["bzero"; "bcopy"; "sqrtf"; "sinf"; "cosf"; "osEepromLongRead"; "osEepromLongWrite"]%string
  ++ JRBTopSpec.spec_n64_os_hw_extcalls.

Local Fixpoint s70_nr_tree (t : PTree.t unit) (l : list ident) : bool :=
  match l with
  | nil => true
  | x :: r => match t ! x with Some _ => false | None => s70_nr_tree (PTree.set x tt t) r end
  end.

Local Lemma s70_nr_tree_ok :
  forall l t, s70_nr_tree t l = true -> list_norepet l /\ (forall x, In x l -> t ! x = None).
Proof.
  induction l as [| x r IH]; intros t H; cbn in H; [split; [constructor | intros ? []] |].
  destruct (t ! x) eqn:Ex; [discriminate |].
  destruct (IH _ H) as [Hnr Hnone]; split.
  - constructor; [intro Hin; pose proof (Hnone x Hin) as Hx; rewrite PTree.gss in Hx; discriminate | exact Hnr].
  - intros y [<- | Hy]; [exact Ex | pose proof (Hnone y Hy) as Hy'; destruct (peq y x) as [-> | Hne];
      [rewrite PTree.gss in Hy'; discriminate | rewrite PTree.gso in Hy' by exact Hne; exact Hy']].
Qed.

Local Lemma s70_cprog_defs_eq :
  forall p : Clight.program, AST.prog_defs (program_of_program p) = Ctypes.prog_defs p.
Proof. destruct p; reflexivity. Qed.

Local Fixpoint s70_add_int_ids_defs (ds : list (ident * globdef fundef type)) (t : PTree.t unit) : PTree.t unit :=
  match ds with
  | nil => t
  | (id, Gfun (Internal _)) :: r => s70_add_int_ids_defs r (PTree.set id tt t)
  | _ :: r => s70_add_int_ids_defs r t
  end.

Local Fixpoint s70_add_int_ids_tus (ps : list Clight.program) (t : PTree.t unit) : PTree.t unit :=
  match ps with
  | nil => t
  | q :: r => s70_add_int_ids_tus r (s70_add_int_ids_defs (Ctypes.prog_defs q) t)
  end.

Local Lemma s70_add_int_ids_defs_sound :
  forall ds t id, (s70_add_int_ids_defs ds t) ! id = Some tt ->
    t ! id = Some tt \/ exists f, In (id, Gfun (Internal f)) ds.
Proof.
  induction ds as [| [i [[f|ef]|gv]] r IH]; intros tr0 id H; cbn in H;
    try (destruct (IH _ _ H) as [Ht | [f0 Hf0]]; [left; exact Ht | right; exists f0; right; exact Hf0]).
  - left; exact H.
  - destruct (IH _ _ H) as [Ht | [f0 Hf0]]; [| right; exists f0; right; exact Hf0].
    destruct (peq id i) as [-> | Hne]; [right; exists f; left; reflexivity | rewrite PTree.gso in Ht by exact Hne; left; exact Ht].
Qed.

Local Lemma s70_add_int_ids_tus_sound :
  forall ps t id, (s70_add_int_ids_tus ps t) ! id = Some tt ->
    t ! id = Some tt \/ exists q f, In q ps /\ In (id, Gfun (Internal f)) (Ctypes.prog_defs q).
Proof.
  induction ps as [| q r IH]; intros t id H; cbn in H; [left; exact H |].
  destruct (IH _ _ H) as [Ht | (q0 & f0 & Hq0 & Hf0)]; [| right; exists q0, f0; split; [right; exact Hq0 | exact Hf0]].
  destruct (s70_add_int_ids_defs_sound _ _ _ Ht) as [Ht0 | [f0 Hf0]]; [left; exact Ht0 | right; exists q, f0; split; [left; reflexivity | exact Hf0]].
Qed.

Local Definition s70_int_tree_69 : PTree.t unit := s70_add_int_ids_tus jrb_full_tus (PTree.empty unit).

Local Lemma s70_vm_checks :
  forallb (fun q => forallb (fun f => stmt_no_ext_builtin (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true /\
  forallb (fun q => s70_nr_tree (PTree.empty unit) (map fst (Ctypes.prog_defs q))) jrb_full_tus = true /\
  forallb (fun q => forallb (fun pd =>
    match pd with
    | (id, Gfun (External (EF_external nm _) _ _ _)) =>
        existsb (String.eqb nm) s70_allowed_ext_names ||
        match s70_int_tree_69 ! id with Some _ => true | None => false end
    | _ => true
    end) (Ctypes.prog_defs q)) jrb_full_70_tus = true /\
  forallb (fun q => forallb (fun pd =>
    match pd with
    | (id, Gfun (External (EF_external nm _) _ _ _)) =>
        if String.eqb nm "osEepromLongWrite"%string then Pos.eqb id save_file._osEepromLongWrite else true
    | _ => true
    end) (Ctypes.prog_defs q)) jrb_full_70_tus = true /\
  forallb (fun q => forallb (fun f =>
    stmt_no_fn_escape save_file._osEepromLongWrite (fn_body f) &&
    (if stmt_no_var save_file._gSaveBuffer (fn_body f) then stmt_no_var save_file._osEepromLongWrite (fn_body f) else true))
    (prog_internal_fns_ro q)) jrb_full_tus = true /\
  forallb (tu_no_init_addrof save_file._osEepromLongWrite) jrb_full_70_tus = true.
Proof. repeat split; vm_cast_no_check (eq_refl true). Qed.

Lemma jrb_full70_fn_ast_guards :
  forall lp b fn,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
    stmt_no_ext_builtin (fn_body fn) = true /\
    stmt_no_fn_escape save_file._osEepromLongWrite (fn_body fn) = true /\
    (stmt_no_var save_file._gSaveBuffer (fn_body fn) = true ->
       stmt_no_var save_file._osEepromLongWrite (fn_body fn) = true).
Proof.
  intros lp b fn H70 Hff.
  destruct (jrb_full70_fn_origin lp b fn H70 Hff) as (_ & _ & _ & _ & _ & q & id & Hqin & Hfn_in & _).
  assert (Hin_ro : In fn (prog_internal_fns_ro q))
    by (unfold prog_internal_fns_ro; apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact Hfn_in | left; reflexivity]).
  destruct s70_vm_checks as (Hbi & _ & _ & _ & Hew & _).
  rewrite forallb_forall in Hbi, Hew; specialize (Hbi q Hqin); specialize (Hew q Hqin);
    rewrite forallb_forall in Hbi, Hew; specialize (Hbi fn Hin_ro); specialize (Hew fn Hin_ro).
  apply andb_prop in Hew as [Hne Hgs]; split; [exact Hbi | split; [exact Hne | intro H; rewrite H in Hgs; exact Hgs]].
Qed.

Theorem jrb_full70_ext_fn_in_allowed :
  forall lp b nm sg ta tr cc,
    jrb_linked_full_70 lp ->
    Genv.find_funct_ptr (globalenv lp) b = Some (External (EF_external nm sg) ta tr cc) ->
    In nm s70_allowed_ext_names /\
    (nm = "osEepromLongWrite"%string ->
       Genv.find_symbol (globalenv lp) save_file._osEepromLongWrite = Some b).
Proof.
  intros lp b nm sg ta tr cc H70 Hff.
  assert (Hnr : list_norepet (prog_defs_names lp))
    by (eapply (s70_link_chain_norepet (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp);
        [intro E; unfold jrb_core_rest in E; cbn [app] in E; discriminate | exact H70]).
  destruct (s70_find_def_has_symbol _ _ (program_of_program lp) b _ Hnr (proj1 (Genv.find_funct_ptr_iff _ _ _) Hff))
    as (id & Hsym_id & Hdm).
  assert (Hq : exists q, In q jrb_full_70_tus /\ (prog_defmap q) ! id = Some (Gfun (External (EF_external nm sg) ta tr cc))).
  { destruct (s70_link_chain_external_origin _ _ _ _ _ _ _ _ H70 Hdm) as [Hm0 | (q & Hq & Hqdm)].
    - exists mario.prog; split; [left; reflexivity | exact Hm0].
    - exists q; split; [unfold jrb_full_70_tus, jrb_full_tus; right; rewrite <- app_assoc; exact Hq | exact Hqdm]. }
  destruct Hq as (q & Hq70 & Hqdm); pose proof (in_prog_defmap (program_of_program q) id Hqdm) as Hpd_c;
    rewrite s70_cprog_defs_eq in Hpd_c.
  destruct s70_vm_checks as (_ & Hnr_all & Halw & Hew_id & _ & _).
  split.
  - rewrite forallb_forall in Halw; specialize (Halw q Hq70); rewrite forallb_forall in Halw; specialize (Halw _ Hpd_c).
    apply orb_prop in Halw as [Hin_s | Hres].
    + apply existsb_exists in Hin_s as (s & Hs & Es); apply String.eqb_eq in Es; subst s; exact Hs.
    + destruct (s70_int_tree_69 ! id) as [[]|] eqn:Etr; [| discriminate Hres].
      exfalso; destruct (s70_add_int_ids_tus_sound _ _ _ Etr) as [Hemp | (q1 & f1 & Hq1 & Hf1)];
        [rewrite PTree.gempty in Hemp; discriminate |].
      rewrite forallb_forall in Hnr_all; pose proof (proj1 (s70_nr_tree_ok _ _ (Hnr_all q1 Hq1))) as Hnr1.
      assert (Hnr1' : list_norepet (prog_defs_names q1)) by (unfold prog_defs_names; rewrite s70_cprog_defs_eq; exact Hnr1).
      rewrite <- s70_cprog_defs_eq in Hf1; pose proof (prog_defmap_norepet (program_of_program q1) id (Gfun (Internal f1)) Hnr1' Hf1) as Eq1.
      destruct (jrb_full70_LO_full69_member lp q1 H70 Hq1) as [Hlo1 _].
      destruct (prog_defmap_linkorder _ _ _ _ Hlo1 Eq1) as (gd' & Hgd' & Hlg).
      rewrite Hdm in Hgd'; inv Hgd'; inv Hlg; lazymatch goal with H : linkorder (Internal _) (External _ _ _ _) |- _ => inv H end.
  - intros ->; rewrite forallb_forall in Hew_id; specialize (Hew_id q Hq70); rewrite forallb_forall in Hew_id;
      specialize (Hew_id _ Hpd_c); cbn beta iota in Hew_id; rewrite String.eqb_refl in Hew_id; apply Pos.eqb_eq in Hew_id; subst id; exact Hsym_id.
Qed.

Theorem jrb_full70_no_init_addrof_ew :
  forallb (tu_no_init_addrof save_file._osEepromLongWrite) jrb_full_70_tus = true.
Proof. destruct s70_vm_checks as (_ & _ & _ & _ & _ & H); exact H. Qed.
