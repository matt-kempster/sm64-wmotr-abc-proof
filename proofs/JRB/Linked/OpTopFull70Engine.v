(* ======================================================================= *)
(* OpTopFull70Engine.v -- 70-TU Function/External Origin, ABI Whitelist,   *)
(* and Generic `eval_funcall` No-Block / `Mem.unchanged_on` Engine.        *)
(* Reusable by `OpTopUpdateObjectsStep.v` (Stub #8) and #9/#10.            *)
(* ZERO `Admitted`, ZERO custom axioms, <= 400 lines.                      *)
(* ======================================================================= *)
From Coq Require Import Bool List String ZArith PArith.BinPos Lia Classical_Prop.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require mario level_main_scripts.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpSaveBufferExclusivity OpSaveChainAndFraming OpSaveFileRestA
  OpFull70TuSaveOrigin OpFull70TuCallCollapse OpFull69ReadOnlyTables OpROMLevelScripts OpMainLevelScripts.
Local Open Scope Z_scope.

Definition modeled_abi_extcalls : list string :=
  ["bzero"%string; "bcopy"%string; "sqrtf"%string; "sinf"%string;
   "cosf"%string; "osEepromLongRead"%string; "osEepromLongWrite"%string].

Fixpoint norepet_pos_aux (seen : PTree.t unit) (xs : list ident) : bool :=
  match xs with
  | [] => true
  | x :: r => match seen ! x with Some _ => false | None => norepet_pos_aux (PTree.set x tt seen) r end
  end.

Definition norepet_pos_b (xs : list ident) : bool := norepet_pos_aux (PTree.empty unit) xs.

Lemma norepet_pos_b_sound : forall xs, norepet_pos_b xs = true -> list_norepet xs.
Proof.
  assert (Haux : forall xs seen, norepet_pos_aux seen xs = true -> list_norepet xs /\ forall x, In x xs -> seen ! x = None).
  { induction xs as [| x r IH]; intros seen H; cbn in H; [split; [constructor | intros ? []] |].
    destruct (seen ! x) eqn:Ex; [discriminate |].
    destruct (IH _ H) as [Hnr Hnone]; split.
    - constructor; [intro Hin; pose proof (Hnone x Hin) as Hn; rewrite PTree.gss in Hn; discriminate | exact Hnr].
    - intros y [<- | Hr]; [exact Ex |].
      pose proof (Hnone y Hr) as Hn; destruct (peq y x) as [-> | Hne]; [exact Ex | rewrite PTree.gso in Hn by exact Hne; exact Hn]. }
  intros xs H; exact (proj1 (Haux xs (PTree.empty unit) H)).
Qed.

Fixpoint stmt_no_bi_ext (s : statement) : bool :=
  match s with
  | Sbuiltin _ (EF_external _ _) _ _ => false
  | Ssequence a b | Sloop a b => stmt_no_bi_ext a && stmt_no_bi_ext b
  | Sifthenelse _ a b => stmt_no_bi_ext a && stmt_no_bi_ext b
  | Slabel _ a => stmt_no_bi_ext a
  | Sswitch _ ls => ls_no_bi_ext ls
  | _ => true
  end
with ls_no_bi_ext (ls : labeled_statements) : bool :=
  match ls with LSnil => true | LScons _ a r => stmt_no_bi_ext a && ls_no_bi_ext r end.

Theorem full70_static_checks_ok :
  forallb (fun p => existsb (Pos.eqb (fst p)) (flat_map prog_internal_ids jrb_full_tus) ||
                    existsb (String.eqb (snd p)) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    (prog_external_names level_main_scripts.prog) = true /\
  forallb (fun q : Clight.program => norepet_pos_b (prog_defs_names (program_of_program q))) jrb_full_tus = true /\
  forallb (fun nm => existsb (String.eqb nm) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    unresolved_ext_names_69 = true /\
  forallb (fun q => forallb (fun f => stmt_no_bi_ext (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true.
Proof.
  assert (H1 : forallb (fun p => existsb (Pos.eqb (fst p)) (flat_map prog_internal_ids jrb_full_tus) ||
                    existsb (String.eqb (snd p)) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    (prog_external_names level_main_scripts.prog) = true) by (vm_compute; reflexivity).
  assert (H2 : forallb (fun q : Clight.program => norepet_pos_b (prog_defs_names (program_of_program q))) jrb_full_tus = true) by (vm_compute; reflexivity).
  assert (H3 : forallb (fun nm => existsb (String.eqb nm) (modeled_abi_extcalls ++ spec_n64_os_hw_extcalls))
    unresolved_ext_names_69 = true) by (vm_compute; reflexivity).
  assert (H4 : forallb (fun q => forallb (fun f => stmt_no_bi_ext (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true) by (vm_compute; reflexivity).
  exact (conj H1 (conj H2 (conj H3 H4))).
Qed.

Local Lemma f70_link_chain_norepet_70 : forall lp, jrb_linked_full_70 lp -> list_norepet (prog_defs_names (program_of_program lp)).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  assert (Hlr : forall p q pq : Clight.program, link p q = Some pq -> list_norepet (prog_defs_names (program_of_program pq))).
  { intros p q pq H; unfold link in H; cbn in H; unfold Ctypes.link_program in H;
      repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate end;
      injection H as <-; unfold prog_defs_names; cbn [prog_defs AST.prog_defs program_of_program];
      lazymatch goal with Ho : link _ _ = Some ?p0 |- context [AST.prog_defs ?p0] =>
        clear -Ho; unfold link in Ho; cbn in Ho; unfold Linking.link_prog in Ho;
        repeat match goal with H0 : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
        inv Ho; cbn [AST.prog_defs]; exact (PTree.elements_keys_norepet _) end. }
  assert (Hln : forall (l : list Clight.program) p q, l <> [] -> link_chain p l = Some q -> list_norepet (prog_defs_names (program_of_program q))).
  { induction l as [| a r IH]; intros p q Hne Hlc; [contradiction |].
    cbn [link_chain] in Hlc; destruct (link p a) as [pa|] eqn:El; [| discriminate].
    destruct r as [| a2 r2]; [cbn in Hlc; inv Hlc; exact (Hlr _ _ _ El) | exact (IH pa q (fun E => ltac:(discriminate E)) Hlc)]. }
  assert (Hne_app : forall (A : Type) (l : list A) (x : A), l ++ [x] <> [])
    by (intros A l x E; destruct l; discriminate E).
  assert (Hne_app2 : forall (A : Type) (l1 l2 : list A) (x : A), l1 ++ l2 ++ [x] <> [])
    by (intros A l1 l2 x E; destruct l1; [exact (Hne_app A l2 x E) | discriminate E]).
  intros lp H70; unfold jrb_linked_full_70 in H70; exact (Hln _ mario.prog lp (Hne_app2 _ _ _ _) H70). Qed.

Lemma jrb_full70_fn_origin_in_69 : forall lp b fn,
  jrb_linked_full_70 lp -> Genv.find_funct_ptr (globalenv lp) b = Some (Internal fn) ->
  exists nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) /\ In (id, Gfun (Internal fn)) (prog_defs q).
Proof.
  intros lp b fn H70 Hff; pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin].
  pose proof (prog_defmap_norepet (program_of_program lp) id _ (f70_link_chain_norepet_70 lp H70) Hin) as Hdm.
  assert (Horig : exists q, In q jrb_full_tus /\ (prog_defmap q) ! id = Some (Gfun (Internal fn))).
  { destruct (link_chain_internal_origin _ _ _ _ _ H70 Hdm) as [Hm | (q & Hq & Hqdm)].
    - exists mario.prog; split; [left; reflexivity | exact Hm].
    - apply in_app_or in Hq as [Hc | Htail]; [exists q; split; [right; apply in_or_app; left; exact Hc | exact Hqdm] |].
      apply in_app_or in Htail as [Hng | [<- | []]]; [exists q; split; [right; apply in_or_app; right; exact Hng | exact Hqdm] |].
      assert (Hmem : In fn (prog_internal_fns_ls level_main_scripts.prog))
        by (apply in_flat_map; exists (id, Gfun (Internal fn)); split; [exact (in_prog_defmap _ _ Hqdm) | left; reflexivity]).
      rewrite main_scripts_pure_data_tu in Hmem; contradiction. }
  destruct Horig as (q & Hq_in & Hq_dm).
  assert (Hmap : map snd (jrb_core_named_tus ++ jrb_full_ng37_named) = jrb_full_tus) by (rewrite map_app; reflexivity).
  rewrite <- Hmap in Hq_in; apply in_map_iff in Hq_in as ([nm q0] & E0 & Hnm); cbn [snd] in E0; subst q0.
  exists nm, q, id; split; [exact Hnm | exact (in_prog_defmap _ _ Hq_dm)].
Qed.

Lemma jrb_full70_ext_ef_in_whitelist : forall lp b ef ta tr cc,
  jrb_linked_full_70 lp -> Genv.find_funct_ptr (globalenv lp) b = Some (External ef ta tr cc) ->
  match ef with EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls | _ => True end.
Proof.
  Local Transparent Linker_def Linker_fundef Linker_prog Ctypes.Linker_program.
  assert (Hdm_el : forall (t : PTree.t (globdef fundef type)) k,
    (PTree_Properties.of_list (PTree.elements t)) ! k = t ! k).
  { intros t k; destruct (t ! k) as [v|] eqn:Ek;
      [ exact (PTree_Properties.of_list_norepet _ k v (PTree.elements_keys_norepet t) (PTree.elements_correct t k Ek))
      | destruct ((PTree_Properties.of_list (PTree.elements t)) ! k) as [v|] eqn:E2; [| reflexivity];
        pose proof (PTree.elements_complete t k v (PTree_Properties.in_of_list _ E2)); congruence ]. }
  assert (Hpres : forall (p1 p2 p : Clight.program) id0 fn, link p1 p2 = Some p -> (prog_defmap p1) ! id0 = Some (Gfun (Internal fn)) \/ (prog_defmap p2) ! id0 = Some (Gfun (Internal fn)) -> exists fn', (prog_defmap p) ! id0 = Some (Gfun (Internal fn'))).
  { intros p1 p2 p id0 fn Hl Hor; unfold link, Ctypes.Linker_program, Ctypes.link_program in Hl.
    destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
    destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate].
    destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv Hl.
    unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
    unfold prog_defmap at 1; cbn [prog_defs AST.prog_defs program_of_program]; rewrite Hdm_el, PTree.gcombine by reflexivity; destruct Hor as [H1 | H2].
    - rewrite H1; destruct ((prog_defmap p2) ! id0) as [g2|] eqn:E2; cbn [link_prog_merge]; [| eexists; reflexivity].
      destruct (Hinv id0 _ _ H1 E2) as (_ & _ & g' & Hg'); rewrite Hg'; destruct g2 as [f2|]; unfold link, Linker_def, link_def in Hg'; try discriminate.
      destruct (link (Internal fn) f2) as [f'|] eqn:Ef; inv Hg'; destruct f2; cbn [link Linker_fundef Ctypes.Linker_fundef Ctypes.link_fundef] in Ef; try discriminate;
        repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate end; inv Ef; eexists; reflexivity.
    - rewrite H2; destruct ((prog_defmap p1) ! id0) as [g1|] eqn:E1; cbn [link_prog_merge]; [| eexists; reflexivity].
      destruct (Hinv id0 _ _ E1 H2) as (_ & _ & g' & Hg'); rewrite Hg'; destruct g1 as [f1|]; unfold link, Linker_def, link_def in Hg'; try discriminate.
      destruct (link f1 (Internal fn)) as [f'|] eqn:Ef; inv Hg'; destruct f1; cbn [link Linker_fundef Ctypes.Linker_fundef Ctypes.link_fundef] in Ef; try discriminate;
        repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate end; inv Ef; eexists; reflexivity. }
  assert (Hstep : forall (p1 p2 p : Clight.program) id ef ta tr cc, link p1 p2 = Some p ->
    (prog_defmap p) ! id = Some (Gfun (External ef ta tr cc)) ->
    (prog_defmap p1) ! id = Some (Gfun (External ef ta tr cc)) \/ (prog_defmap p2) ! id = Some (Gfun (External ef ta tr cc))).
  { intros p1 p2 p id ef ta tr cc Hlk Hdm; unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk.
    destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate].
    destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate].
    destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv Hlk.
    unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & Hinv & ->).
    unfold prog_defmap at 1 in Hdm; cbn [prog_defs AST.prog_defs program_of_program] in Hdm; rewrite Hdm_el, PTree.gcombine in Hdm by reflexivity.
    destruct ((prog_defmap p1) ! id) as [g1|] eqn:E1, ((prog_defmap p2) ! id) as [g2|] eqn:E2;
      cbn [link_prog_merge] in Hdm; try discriminate; [| inv Hdm; auto | inv Hdm; auto].
    destruct (Hinv id g1 g2 E1 E2) as (_ & _ & g' & Hg'); rewrite Hg' in Hdm; inv Hdm.
    destruct g1 as [f1|v1], g2 as [f2|v2]; unfold link, Linker_def, link_def in Hg';
      try (destruct (link v1 v2); discriminate); try discriminate.
    destruct (link f1 f2) as [f'|] eqn:Ef; inv Hg'; destruct f1, f2; cbn [link Linker_fundef Ctypes.Linker_fundef Ctypes.link_fundef] in Ef; try discriminate;
      repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate | H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate end; inv Ef; auto. }
  assert (Hpc : forall l x y id0 fn, link_chain x l = Some y -> (prog_defmap x) ! id0 = Some (Gfun (Internal fn)) ->
                  exists fn', (prog_defmap y) ! id0 = Some (Gfun (Internal fn'))).
  { induction l as [| b0 r0 IH]; intros x y id0 fn Hc Hx; [cbn in Hc; inv Hc; eexists; exact Hx |].
    cbn [link_chain] in Hc; destruct (link x b0) as [xb|] eqn:Exb; [| discriminate].
    destruct (Hpres _ _ _ _ _ Exb (or_introl Hx)) as [fn1 Hfn1]; exact (IH _ _ _ _ Hc Hfn1). }
  assert (Hchain : forall (l : list Clight.program) p0 lp id ef ta tr cc, link_chain p0 l = Some lp ->
    (prog_defmap lp) ! id = Some (Gfun (External ef ta tr cc)) ->
    (exists q, In q (p0 :: l) /\ (prog_defmap q) ! id = Some (Gfun (External ef ta tr cc))) /\
    (forall q fn, In q (p0 :: l) -> (prog_defmap q) ! id <> Some (Gfun (Internal fn)))).
  { induction l as [| a r IH]; intros p0 lp id ef ta tr cc Hlc Hdm.
    { cbn in Hlc; inv Hlc; split; [exists lp; split; [left; reflexivity | exact Hdm] | intros q fn [<-|[]] H; rewrite Hdm in H; discriminate]. }
    cbn [link_chain] in Hlc; destruct (link p0 a) as [pa|] eqn:El; [| discriminate].
    destruct (IH pa lp id ef ta tr cc Hlc Hdm) as [(q0 & Hq0 & Hqd) Hno]; split.
    - destruct Hq0 as [<- | Hr]; [destruct (Hstep _ _ _ _ _ _ _ _ El Hqd); [exists p0 | exists a]; cbn; auto | exists q0; cbn; auto].
    - intros q1 fn [<- | [<- | Hr]] Hfn;
        [ destruct (Hpres p0 a pa id fn El (or_introl Hfn)) as [f1 Hf1]; destruct (Hpc r pa lp id f1 Hlc Hf1) as [f2 Hf2]; rewrite Hdm in Hf2; discriminate
        | destruct (Hpres p0 a pa id fn El (or_intror Hfn)) as [f1 Hf1]; destruct (Hpc r pa lp id f1 Hlc Hf1) as [f2 Hf2]; rewrite Hdm in Hf2; discriminate
        | exact (Hno q1 fn (or_intror Hr) Hfn) ]. }
  intros lp b ef ta tr cc H70 Hff; destruct ef; try exact I.
  pose proof (Genv.find_funct_ptr_inversion (program_of_program lp) b Hff) as [id Hin].
  pose proof (prog_defmap_norepet (program_of_program lp) id _ (f70_link_chain_norepet_70 lp H70) Hin) as Hdm.
  destruct (Hchain _ mario.prog lp id (EF_external name sg) ta tr cc H70 Hdm) as [(q & Hq_in & Hq_dm) Hno].
  destruct full70_static_checks_ok as (Hlms & Hnr69 & Hwl69 & _).
  assert (Hni : ~ In id (flat_map prog_internal_ids jrb_full_tus)).
  { intros Hin_i; destruct (proj1 (in_flat_map _ _ _) Hin_i) as (q1 & Hq1 & Hqi).
    destruct (proj1 (in_flat_map _ _ _) Hqi) as ([id1 gd1] & Hg1 & Hid1).
    destruct gd1 as [[fn1|]|]; [| exact (False_rect _ ltac:(cbn in Hid1; exact Hid1)) | exact (False_rect _ ltac:(cbn in Hid1; exact Hid1))].
    destruct Hid1 as [<- | []].
    pose proof (proj1 (forallb_forall _ _) Hnr69 q1 Hq1) as Hqnr.
    assert (Hq70 : In q1 (mario.prog :: jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog])).
    { unfold jrb_full_tus in Hq1; apply in_app_or in Hq1 as [Hc | Hng].
      - unfold jrb_core_tus in Hc; destruct Hc as [<- | Hr]; [left; reflexivity | right; apply in_or_app; left; exact Hr].
      - right; apply in_or_app; right; apply in_or_app; left; exact Hng. }
    exact (Hno q1 fn1 Hq70 (prog_defmap_norepet (program_of_program q1) _ _ (norepet_pos_b_sound _ Hqnr) Hg1)). }
  assert (Hq_split : In q jrb_full_tus \/ q = level_main_scripts.prog).
  { destruct Hq_in as [<- | Hr]; [left; unfold jrb_full_tus; apply in_or_app; left; left; reflexivity |].
    apply in_app_or in Hr as [Hc | Ht]; [left; unfold jrb_full_tus; apply in_or_app; left; right; exact Hc |].
    apply in_app_or in Ht as [Hng | [-> | []]]; [left; unfold jrb_full_tus; apply in_or_app; right; exact Hng | right; reflexivity]. }
  destruct Hq_split as [Hq69 | ->].
  - pose proof (jrb_full_69_has_no_unlisted_external name
      (ex_intro _ q (ex_intro _ (id, Gfun (External (EF_external name sg) ta tr cc))
        (ex_intro _ sg (ex_intro _ ta (ex_intro _ tr (ex_intro _ cc (conj Hq69 (conj (in_prog_defmap _ _ Hq_dm) (conj eq_refl Hni)))))))))) as Hwl.
    destruct (proj1 (existsb_exists _ _) (proj1 (forallb_forall _ _) Hwl69 name Hwl)) as [nm' [Hin' Heq']]; apply String.eqb_eq in Heq'; subst nm'.
    exact (in_app_or _ _ _ Hin').
  - assert (Hmem : In (id, name) (prog_external_names level_main_scripts.prog))
      by (apply in_flat_map; exists (id, Gfun (External (EF_external name sg) ta tr cc)); split; [exact (in_prog_defmap _ _ Hq_dm) | left; reflexivity]).
    destruct (proj1 (orb_true_iff _ _) (proj1 (forallb_forall _ _) Hlms (id, name) Hmem)) as [Hi | Hw].
    + cbn [fst] in Hi; destruct (proj1 (existsb_exists _ _) Hi) as [id' [Hin' Heq']]; apply Pos.eqb_eq in Heq'; subst id'; exact (False_ind _ (Hni Hin')).
    + cbn [snd] in Hw; destruct (proj1 (existsb_exists _ _) Hw) as [nm' [Hin' Heq']]; apply String.eqb_eq in Heq'; subst nm'; exact (in_app_or _ _ _ Hin').
Qed.

Local Lemma no_blk_from_1byte : forall b0 m',
  (forall b o mv, Mem.loadbytes m' b o 1 = Some [mv] -> memval_no_blk b0 mv) -> mem_no_blk_ptr b0 m'.
Proof.
  intros b0 m' H1 b ofs n bytes mv Hlb Hin; destruct (In_nth bytes mv Undef Hin) as (k & Hk & <-); pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hlen.
  assert (Hlb1 : Mem.loadbytes m' b ofs (Z.of_nat k + (n - Z.of_nat k)) = Some bytes) by (replace (Z.of_nat k + (n - Z.of_nat k)) with n by lia; exact Hlb).
  destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (n - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia)) as (b1 & b2 & Hb1 & Hb2 & E1).
  assert (Hb2' : Mem.loadbytes m' b (ofs + Z.of_nat k) (1 + (n - Z.of_nat k - 1)) = Some b2) by (replace (1 + (n - Z.of_nat k - 1)) with (n - Z.of_nat k) by lia; exact Hb2).
  destruct (Mem.loadbytes_split _ _ _ 1 (n - Z.of_nat k - 1) _ Hb2' ltac:(lia) ltac:(lia)) as (bm & b3 & Hbm & _ & E2).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hb1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hbm) as Lm; destruct bm as [| m0 [|]]; cbn in Lm; try lia.
  assert (Em0 : nth k bytes Undef = m0) by (rewrite E1, E2, app_nth2 by lia; replace (k - List.length b1)%nat with 0%nat by lia; reflexivity); rewrite Em0; eapply H1; exact Hbm. Qed.

Local Lemma lb1_unch_rev : forall P m m' b o mv, Mem.unchanged_on P m m' -> Mem.nextblock m' = Mem.nextblock m -> P b o ->
  Mem.loadbytes m' b o 1 = Some [mv] -> Mem.loadbytes m b o 1 = Some [mv].
Proof.
  intros P m m' b o mv Hu Enb HP Hlb'; assert (Hrp' : Mem.range_perm m' b o (o + 1) Cur Readable) by (eapply Mem.loadbytes_range_perm; exact Hlb').
  assert (Hvb : Mem.valid_block m b) by (unfold Mem.valid_block; rewrite <- Enb; eapply Mem.perm_valid_block; exact (Hrp' o ltac:(lia))).
  assert (Hrp : Mem.range_perm m b o (o + 1) Cur Readable) by (intros x Hx; replace x with o by lia; exact (proj2 (Mem.unchanged_on_perm _ _ _ Hu b o Cur Readable HP Hvb) (Hrp' o ltac:(lia)))).
  destruct (Mem.range_perm_loadbytes _ _ _ _ Hrp) as [bs Hlb]; assert (Hlb2 : Mem.loadbytes m' b o 1 = Some bs) by (eapply Mem.loadbytes_unchanged_on; [exact Hu | intros x Hx; replace x with o by lia; exact HP | exact Hlb]); rewrite Hlb' in Hlb2; inv Hlb2; exact Hlb. Qed.

Lemma spec_abi_extcall_preserves_noblk :
  forall ge b_save bm b_pool b0 ef vargs m t vres m',
    spec_extcall_abi_ok ge b_save bm b_pool ->
    match ef with EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls | _ => True end ->
    external_call ef ge vargs m t vres m' -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\
    ((b0 = b_save \/ b0 = bm \/ b0 = b_pool \/
      (exists bsin, Genv.find_symbol ge math_util._gSineTable = Some bsin /\ b0 = bsin)) ->
     Mem.unchanged_on (fun b _ => b = b0) m m').
Proof.
  intros ge b_save bm b_pool b0 ef vargs m t vres m' (Hb0 & Hbc & Hsq & Hsc & Her & Hew & Hn64 & Hbi) Hwl Hec Hvb Hm Hfa.
  assert (Hvb' : Mem.valid_block m' b0) by (eapply external_call_valid_block; eassumption).
  assert (Hub : forall (bd : block) (lo hi : Z) m1 m2, bd <> b0 ->
    Mem.unchanged_on (fun b o => b <> bd \/ o < lo \/ hi <= o) m1 m2 -> Mem.unchanged_on (fun b _ => b = b0) m1 m2)
    by (intros bd lo hi m1 m2 Hne Hu; exact (Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Hu)
          (fun bx o k p Ex Hv0 => Mem.unchanged_on_perm _ _ _ Hu bx o k p (or_introl (eq_ind_r (fun y => y <> bd) (not_eq_sym Hne) Ex)) Hv0)
          (fun bx o Ex Hpm => Mem.unchanged_on_contents _ _ _ Hu bx o (or_introl (eq_ind_r (fun y => y <> bd) (not_eq_sym Hne) Ex)) Hpm))).
  destruct ef as [nm sg | | | | | | | | | | |].
  2-12: eapply Hbi in Hec; [| exact I]; destruct Hec as (_ & Hbi0); destruct (Hbi0 b0 Hvb Hm Hfa) as (Hu & Hm' & Hv');
        exact (conj Hvb' (conj Hm' (conj Hv' (fun _ => Hu)))).
  destruct Hwl as [Hmod | Hhw].
  - cbn [modeled_abi_extcalls In] in Hmod; destruct Hmod as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]].
    + destruct (Hb0 _ _ _ _ _ _ Hec) as (bd & od & len & -> & _ & -> & Enb & Hu & Hwr); inversion Hfa as [| ? ? Hne _]; subst; cbn in Hne.
      split; [exact Hvb' | split; [| exact (conj I (fun _ => Hub bd _ _ m m' Hne Hu))]].
      apply no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= o)) as [Ho | Hi];
        [eapply Hm; [exact (lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity] |
         assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b; rewrite (Hwr o ltac:(lia)) in Hlb'; inv Hlb'; exact I].
    + destruct (Hbc _ _ _ _ _ _ Hec) as (bs & os & bd & od & len & -> & _ & -> & Enb & Hu & Hcp); inversion Hfa as [| ? ? _ Hfa1]; inversion Hfa1 as [| ? ? Hne _]; subst; cbn in Hne.
      split; [exact Hvb' | split; [| exact (conj I (fun _ => Hub bd _ _ m m' Hne Hu))]].
      apply no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.unsigned len <= o)) as [Ho | Hi];
        [eapply Hm; [exact (lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity] |
         assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b;
         pose proof (Hcp (o - Ptrofs.unsigned od) ltac:(lia)) as Ecp; replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ecp by lia;
         rewrite Ecp in Hlb'; eapply Hm; [exact Hlb' | left; reflexivity]].
    + destruct (Hsq _ _ _ _ _ _ Hec) as (-> & _ & [r ->] & _); exact (conj Hvb' (conj Hm (conj I (fun _ => Mem.unchanged_on_refl _ _)))).
    + destruct (Hsc _ _ _ _ _ _ _ (or_introl eq_refl) Hec) as (-> & _ & [r ->]); exact (conj Hvb' (conj Hm (conj I (fun _ => Mem.unchanged_on_refl _ _)))).
    + destruct (Hsc _ _ _ _ _ _ _ (or_intror eq_refl) Hec) as (-> & _ & [r ->]); exact (conj Hvb' (conj Hm (conj I (fun _ => Mem.unchanged_on_refl _ _)))).
    + destruct (Her _ _ _ _ _ _ Hec) as (mq & addr & bd & od & nby & st & -> & -> & Enb & Hcase).
      inversion Hfa as [| ? ? _ Hfa1]; inversion Hfa1 as [| ? ? _ Hfa2]; inversion Hfa2 as [| ? ? Hne _]; subst; cbn in Hne.
      destruct Hcase as [[-> _] | (bs & Hlen & Hnn & _ & _ & Hu & Hwr)]; [exact (conj Hvb' (conj Hm (conj I (fun _ => Mem.unchanged_on_refl _ _)))) |].
      split; [exact Hvb' | split; [| exact (conj I (fun _ => Hub bd _ _ m m' Hne Hu))]].
      apply no_blk_from_1byte; intros b o mv Hlb'; destruct (classic (b <> bd \/ o < Ptrofs.unsigned od \/ Ptrofs.unsigned od + Int.signed nby <= o)) as [Ho | Hi];
        [eapply Hm; [exact (lb1_unch_rev _ _ _ _ _ _ Hu Enb Ho Hlb') | left; reflexivity] |
         assert (Hb' : b = bd) by (destruct (peq b bd); [exact e | exfalso; exact (Hi (or_introl n))]); subst b;
         assert (Hrng : Ptrofs.unsigned od <= o < Ptrofs.unsigned od + Int.signed nby) by (split; [destruct (Z_le_gt_dec (Ptrofs.unsigned od) o); [lia | exfalso; exact (Hi (or_intror (or_introl ltac:(lia))))] | destruct (Z_lt_ge_dec o (Ptrofs.unsigned od + Int.signed nby)); [lia | exfalso; exact (Hi (or_intror (or_intror ltac:(lia))))]]);
         destruct (nth_error bs (Z.to_nat (o - Ptrofs.unsigned od))) as [by0|] eqn:En;
           [| exfalso; exact (proj2 (nth_error_Some bs (Z.to_nat (o - Ptrofs.unsigned od))) ltac:(lia) En)];
         pose proof (Hwr _ _ En) as Ewr; rewrite Z2Nat.id in Ewr by lia;
         replace (Ptrofs.unsigned od + (o - Ptrofs.unsigned od)) with o in Ewr by lia; rewrite Ewr in Hlb'; inv Hlb'; exact I].
    + destruct (Hew _ _ _ _ _ _ Hec) as (_ & _ & _ & _ & _ & st & _ & -> & -> & _); exact (conj Hvb' (conj Hm (conj I (fun _ => Mem.unchanged_on_refl _ _)))).
  - destruct (Hn64 _ _ _ _ _ _ _ Hhw Hec) as (_ & Hu & Hnb); destruct (Hnb b0 Hvb Hm Hfa) as (_ & Hm' & Hv').
    exact (conj Hvb' (conj Hm' (conj Hv' (fun Hp =>
      let Hq : forall bx o, bx = b0 -> _ := fun bx o Ex =>
        match eq_sym Ex in _ = y return y = b_save \/ y = bm \/ y = b_pool \/ exists bsin, Genv.find_symbol ge math_util._gSineTable = Some bsin /\ y = bsin with eq_refl => Hp end in
      Mem.mk_unchanged_on _ _ _ (Mem.unchanged_on_nextblock _ _ _ Hu)
        (fun bx o k p Ex Hv0 => Mem.unchanged_on_perm _ _ _ Hu bx o k p (Hq bx o Ex) Hv0)
        (fun bx o Ex Hpm => Mem.unchanged_on_contents _ _ _ Hu bx o (Hq bx o Ex) Hpm))))).
Qed.

Local Lemma f70_assign_unch : forall (ge : genv) b0 ty m loc ofs bf v m', loc <> b0 -> assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  intros ge b0 ty m loc ofs bf v m' Hne Ha; inv Ha;
    [ eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | eapply Mem.storebytes_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)]
    | lazymatch goal with Hsb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hsb end;
      eapply Mem.store_unchanged_on; [eassumption | intros i _ ->; exact (Hne eq_refl)] ].
Qed.
Local Lemma f70_alloc_unch : forall (ge : genv) b0 e m vars e' m', Mem.valid_block m b0 -> alloc_variables ge e m vars e' m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof. induction 2; [apply Mem.unchanged_on_refl | eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact H0 | apply IHalloc_variables; eapply Mem.valid_block_alloc; eassumption]]. Qed.
Local Lemma f70_free_unch : forall b0 l m m', (forall b lo hi, In (b, lo, hi) l -> b <> b0) -> Mem.free_list m l = Some m' -> Mem.unchanged_on (fun b _ => b = b0) m m'.
Proof.
  induction l as [| [[b lo] hi] r IH]; intros m m' Hne Hfr; cbn in Hfr; [inv Hfr; apply Mem.unchanged_on_refl |].
  destruct (Mem.free m b lo hi) as [m1|] eqn:Ef; [| discriminate].
  eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Ef | intros i _ ->; exact (Hne _ _ _ (or_introl eq_refl) eq_refl)] | eapply IH; [intros; eapply Hne; right; eassumption | exact Hfr]]. Qed.
Lemma op_full70_eval_funcall_no_blk_generic :
  forall (lp : Clight.program) (id0 : ident) (b0 : block) (track_unch : bool) (eok lok : expr -> bool) (sok : statement -> bool),
    jrb_linked_full_70 lp -> Genv.find_symbol (globalenv lp) id0 = Some b0 ->
    (forall fn nm q id, In (nm, q) (jrb_core_named_tus ++ jrb_full_ng37_named) -> In (id, Gfun (Internal fn)) (prog_defs q) -> sok (fn_body fn) = true) ->
    (forall e le m, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
       (forall a v, eval_expr (globalenv lp) e le m a v -> eok a = true -> val_no_blk b0 v) /\ (forall a loc ofs bf, eval_lvalue (globalenv lp) e le m a loc ofs bf -> lok a = true -> loc <> b0)) ->
    (forall s1 s2, sok (Ssequence s1 s2) = true -> sok s1 = true /\ sok s2 = true) -> (forall a s1 s2, sok (Sifthenelse a s1 s2) = true -> sok s1 = true /\ sok s2 = true) ->
    (forall s1 s2, sok (Sloop s1 s2) = true -> sok s1 = true /\ sok s2 = true) -> (forall a1 a2, sok (Sassign a1 a2) = true -> lok a1 = true /\ eok a2 = true) ->
    (forall id a, sok (Sset id a) = true -> eok a = true) -> (forall a, sok (Sreturn (Some a)) = true -> eok a = true) ->
    (forall oid a al, sok (Scall oid a al) = true -> Forall (fun e => eok e = true) al) -> (forall oid ef ty al, sok (Sbuiltin oid ef ty al) = true -> Forall (fun e => eok e = true) al) ->
    (forall a ls, sok (Sswitch a ls) = true -> forall n, sok (seq_of_labeled_statement (select_switch n ls)) = true) -> (forall lbl s, sok (Slabel lbl s) = true -> sok s = true) ->
    (forall ef vargs m t vres m', (match ef with EF_external nm _ => In nm modeled_abi_extcalls \/ In nm spec_n64_os_hw_extcalls | _ => True end) ->
       external_call ef (globalenv lp) vargs m t vres m' -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
       Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ (track_unch = true -> Mem.unchanged_on (fun b _ => b = b0) m m')) ->
    forall b fd m vargs t m' vres, Genv.find_funct_ptr (globalenv lp) b = Some fd -> eval_funcall function_entry2 (globalenv lp) m fd vargs t m' vres ->
      Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
      Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\ (track_unch = true -> Mem.unchanged_on (fun b _ => b = b0) m m').
Proof.
  intros lp id0 b0 track_unch eok lok sok H70 Hsym Hfn_ok Heval_ok Hseq Hite Hloop Hass Hset Hret Hcall Hbi Hsw Hlbl Hext.
  set (ge := globalenv lp) in *; pose proof (proj2 (proj2 (proj2 full70_static_checks_ok))) as Hnobe.
  assert (Hel : forall e le m al tys vargs, env_no_blk b0 e -> tenv_no_blk b0 le -> mem_no_blk_ptr b0 m ->
                  eval_exprlist ge e le m al tys vargs -> Forall (fun x => eok x = true) al -> Forall (val_no_blk b0) vargs).
  { intros e le m al tys vargs He Hle Hm Hex; induction Hex; intro Hfa; [constructor | inversion Hfa as [| ? ? Hhd Htl]; subst; constructor; [eapply osr_sem_cast_no_blk; [exact (proj1 (Heval_ok _ _ _ He Hle Hm) _ _ H Hhd) | exact H0] | exact (IHHex Htl)]]. }
  set (P_st := fun (e : env) (le : temp_env) (m : mem) (s : statement) (_ : trace) (le' : temp_env) (m' : mem) (out : outcome) =>
    stmt_no_bi_ext s = true -> sok s = true -> Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> env_no_blk b0 e -> tenv_no_blk b0 le ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ tenv_no_blk b0 le' /\
    match out with Out_return (Some (v, _)) => val_no_blk b0 v | _ => True end /\
    (track_unch = true -> Mem.unchanged_on (fun b _ => b = b0) m m')).
  set (P_fc := fun (m : mem) (fd : fundef) (vargs : list val) (_ : trace) (m' : mem) (vres : val) =>
    (exists bf, Genv.find_funct_ptr ge bf = Some fd) ->
    Mem.valid_block m b0 -> mem_no_blk_ptr b0 m -> Forall (val_no_blk b0) vargs ->
    Mem.valid_block m' b0 /\ mem_no_blk_ptr b0 m' /\ val_no_blk b0 vres /\
    (track_unch = true -> Mem.unchanged_on (fun b _ => b = b0) m m')).
  assert (Hmut : forall m fd vargs t m' vres, eval_funcall function_entry2 ge m fd vargs t m' vres -> P_fc m fd vargs t m' vres).
  { apply (eval_funcall_ind2 function_entry2 ge P_st P_fc); subst P_st P_fc; cbn beta.
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | intros _; apply Mem.unchanged_on_refl]]]].
    - intros e le m a1 a2 loc ofs bf v2 v m' Hl Hex Hca Ha _ Hok Hvb Hm He Hle; destruct (Hass _ _ Hok) as [H1 H2].
      pose proof (proj2 (Heval_ok e le m He Hle Hm) _ _ _ _ Hl H1) as Hne; pose proof (osr_sem_cast_no_blk _ _ _ _ _ _ (proj1 (Heval_ok e le m He Hle Hm) _ _ Hex H2) Hca) as Hv.
      destruct (f70_assign_loc_no_blk _ _ _ _ _ _ _ _ _ Hvb Hm Hv Ha) as [Hv' Hm'].
      exact (conj Hv' (conj Hm' (conj Hle (conj I (fun _ => f70_assign_unch _ _ _ _ _ _ _ _ _ Hne Ha))))).
    - intros e le m id a v Hex _ Hok Hvb Hm He Hle; pose proof (proj1 (Heval_ok e le m He Hle Hm) _ _ Hex (Hset _ _ Hok)) as Hv.
      split; [exact Hvb | split; [exact Hm | split; [| exact (conj I (fun _ => Mem.unchanged_on_refl _ _))]]].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hv | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid a al ta tr cc vf vargs f t m' vres _ _ Hal Hff _ _ IH _ Hok Hvb Hm He Hle.
      assert (Hfp : exists bf, Genv.find_funct_ptr ge bf = Some f) by (unfold Genv.find_funct in Hff; destruct vf; try discriminate Hff; destruct (Ptrofs.eq_dec _ Ptrofs.zero); [eexists; exact Hff | discriminate Hff]).
      destruct (IH Hfp Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hcall _ _ _ Hok))) as (Hv' & Hm' & Hvr & Hu).
      split; [exact Hv' | split; [exact Hm' | split; [| exact (conj I Hu)]]].
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m oid ef al ta vargs t m' vres Hal Hec Hnb_ef Hok Hvb Hm He Hle.
      destruct (Hext ef vargs m t vres m' ltac:(destruct ef; cbn in Hnb_ef; try exact I; discriminate) Hec Hvb Hm (Hel _ _ _ _ _ _ He Hle Hm Hal (Hbi _ _ _ _ Hok))) as (Hv' & Hm' & Hvr & Hu).
      split; [exact Hv' | split; [exact Hm' | split; [| exact (conj I Hu)]]].
      destruct oid as [id|]; cbn [set_opttemp]; [| exact Hle].
      intros k v0 Eg; destruct (peq k id) as [-> | Hn]; [rewrite PTree.gss in Eg; inv Eg; exact Hvr | rewrite PTree.gso in Eg by exact Hn; exact (Hle _ _ Eg)].
    - intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 Hnb Hok Hvb Hm He Hle; cbn in Hnb; apply andb_prop in Hnb as [Nb1 Nb2]; destruct (Hseq _ _ Hok) as [H1 H2].
      destruct (IH1 Nb1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 Nb2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2).
      exact (conj Hv2 (conj Hm2 (conj Hle2 (conj Ho2 (fun Ht => Mem.unchanged_on_trans _ _ _ _ (Hu1 Ht) (Hu2 Ht)))))).
    - intros e le m s1 s2 t1 le1 m1 out _ IH _ Hnb Hok Hvb Hm He Hle; cbn in Hnb; apply andb_prop in Hnb as [Nb1 _]; exact (IH Nb1 (proj1 (Hseq _ _ Hok)) Hvb Hm He Hle).
    - intros e le m a s1 s2 v1 b t le' m' out _ _ _ IH Hnb Hok Hvb Hm He Hle; cbn in Hnb; apply andb_prop in Hnb as [Nb1 Nb2]; destruct (Hite _ _ _ Hok) as [H1 H2]; destruct b; [exact (IH Nb1 H1 Hvb Hm He Hle) | exact (IH Nb2 H2 Hvb Hm He Hle)].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | intros _; apply Mem.unchanged_on_refl]]]].
    - intros e le m a v Hex _ Hok Hvb Hm He Hle; exact (conj Hvb (conj Hm (conj Hle (conj (proj1 (Heval_ok e le m He Hle Hm) _ _ Hex (Hret _ Hok)) (fun _ => Mem.unchanged_on_refl _ _))))).
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | intros _; apply Mem.unchanged_on_refl]]]].
    - intros; split; [assumption | split; [assumption | split; [assumption | split; [exact I | intros _; apply Mem.unchanged_on_refl]]]].
    - intros e le m s1 s2 t le' m' out1 out _ IH Hstop Hnb Hok Hvb Hm He Hle; cbn in Hnb; apply andb_prop in Hnb as [Nb1 _]; destruct (IH Nb1 (proj1 (Hloop _ _ Hok)) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [inv Hstop; exact Ho1 | exact Hu1]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Hstop Hnb Hok Hvb Hm He Hle; cbn in Hnb; apply andb_prop in Hnb as [Nb1 Nb2]; destruct (Hloop _ _ Hok) as [H1 H2].
      destruct (IH1 Nb1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 Nb2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & Ho2 & Hu2).
      split; [exact Hv2 | split; [exact Hm2 | split; [exact Hle2 | split; [inv Hstop; exact Ho2 | intro Ht; exact (Mem.unchanged_on_trans _ _ _ _ (Hu1 Ht) (Hu2 Ht))]]]].
    - intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 Hnb Hok Hvb Hm He Hle; pose proof (andb_prop _ _ Hnb) as [Nb1 Nb2]; destruct (Hloop _ _ Hok) as [H1 H2].
      destruct (IH1 Nb1 H1 Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & _ & Hu1); destruct (IH2 Nb2 H2 Hv1 Hm1 He Hle1) as (Hv2 & Hm2 & Hle2 & _ & Hu2); destruct (IH3 Hnb Hok Hv2 Hm2 He Hle2) as (Hv3 & Hm3 & Hle3 & Ho3 & Hu3).
      exact (conj Hv3 (conj Hm3 (conj Hle3 (conj Ho3 (fun Ht => Mem.unchanged_on_trans _ _ _ _ (Hu1 Ht) (Mem.unchanged_on_trans _ _ _ _ (Hu2 Ht) (Hu3 Ht))))))).
    - intros e le m a t v n sl le' m' out _ _ _ IH Hnb Hok Hvb Hm He Hle; cbn in Hnb.
      assert (Hsel : stmt_no_bi_ext (seq_of_labeled_statement (select_switch n sl)) = true).
      { assert (Hsq : forall l, ls_no_bi_ext l = true -> stmt_no_bi_ext (seq_of_labeled_statement l) = true) by (induction l; cbn; auto; intro H; apply andb_prop in H as [A B]; rewrite A, (IHl B); reflexivity).
        apply Hsq; unfold select_switch.
        assert (Hc : forall l, ls_no_bi_ext l = true -> ls_no_bi_ext (select_switch_default l) = true /\ match select_switch_case n l with Some l1 => ls_no_bi_ext l1 = true | None => True end)
          by (induction l as [| oz s r IHr]; cbn; auto; intro H0; apply andb_prop in H0 as [A B]; destruct (IHr B) as [Hd Hc]; destruct oz as [z|]; split; auto; try (cbn; rewrite A, B; reflexivity); destruct (zeq z n); [cbn; rewrite A, B; reflexivity | exact Hc]).
        destruct (Hc sl Hnb); destruct (select_switch_case n sl); assumption. }
      destruct (IH Hsel (Hsw _ _ Hok n) Hvb Hm He Hle) as (Hv1 & Hm1 & Hle1 & Ho1 & Hu1); split; [exact Hv1 | split; [exact Hm1 | split; [exact Hle1 | split; [destruct out; cbn; exact Ho1 | exact Hu1]]]].
    - intros m f vargs t e le1 le2 m1 m2 out vres m3 Hfe _ IH Horv Hfr [bf Hff] Hvb Hm Hfa.
      destruct (jrb_full70_fn_origin_in_69 lp bf f H70 Hff) as (nm & q & id & Hin_q & Hin_f).
      assert (Hq69 : In q jrb_full_tus) by (replace jrb_full_tus with (map snd (jrb_core_named_tus ++ jrb_full_ng37_named)) by (rewrite map_app; reflexivity); exact (in_map snd _ _ Hin_q)).
      assert (Hnb_f : stmt_no_bi_ext (fn_body f) = true) by (rewrite forallb_forall in Hnobe; pose proof (Hnobe q Hq69) as Hq; rewrite forallb_forall in Hq; exact (Hq f ltac:(apply in_flat_map; exists (id, Gfun (Internal f)); split; [exact Hin_f | left; reflexivity]))).
      pose proof (Hfn_ok f nm q id Hin_q Hin_f) as Hok; inv Hfe.
      lazymatch goal with Hal : alloc_variables _ empty_env m (fn_vars f) e m1, Hbp : bind_parameter_temps _ _ _ = Some le1 |- _ =>
        destruct (f70_alloc_vars_no_blk ge b0 empty_env m (fn_vars f) e m1 Hvb Hm (fun _ _ _ Eg => ltac:(unfold empty_env in Eg; rewrite PTree.gempty in Eg; discriminate)) Hal) as (Hv1 & Hm1 & He1);
        pose proof (f70_bind_params_no_blk b0 _ _ _ _ (f70_create_undef_no_blk b0 (fn_temps f)) Hfa Hbp) as Hle1;
        destruct (IH Hnb_f Hok Hv1 Hm1 He1 Hle1) as (Hv2 & Hm2 & _ & Ho2 & Hu2);
        assert (Hbl : forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> b <> b0) by (intros b lo hi Hinb; apply in_map_iff in Hinb as ([id1 [b1 ty1]] & E0 & HinE); inv E0; exact (He1 _ _ _ (PTree.elements_complete _ _ _ HinE)));
        destruct (f70_free_list_no_blk b0 _ m2 m3 Hv2 Hm2 Hbl Hfr) as [Hv3 Hm3];
        refine (conj Hv3 (conj Hm3 (conj _ (fun Ht => Mem.unchanged_on_trans _ _ _ _ (f70_alloc_unch _ _ _ _ _ _ _ Hvb Hal) (Mem.unchanged_on_trans _ _ _ _ (Hu2 Ht) (f70_free_unch _ _ _ _ Hbl Hfr))))));
        destruct out as [| | | [[v0 ty0]|]]; cbn in Horv; try contradiction;
        [ destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I
        | destruct Horv as [_ Hcast]; eapply osr_sem_cast_no_blk; [exact Ho2 | exact Hcast]
        | destruct (fn_return f); cbn in Horv; try contradiction; subst vres; exact I ] end.
    - intros m ef ta tr cc vargs t vres m' Hec [bf Hff] Hvb Hm Hfa; exact (Hext ef vargs m t vres m' (jrb_full70_ext_ef_in_whitelist lp bf ef ta tr cc H70 Hff) Hec Hvb Hm Hfa). }
  intros b fd m vargs t m' vres Hff Hfc Hvb Hm Hfa; exact (Hmut _ _ _ _ _ _ Hfc (ex_intro _ b Hff) Hvb Hm Hfa).
Qed.
