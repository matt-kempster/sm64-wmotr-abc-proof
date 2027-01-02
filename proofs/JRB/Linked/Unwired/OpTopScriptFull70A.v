(* ======================================================================= *)
(* OpTopScriptFull70A.v -- Part 1/3 of full `level_script_execute` closure.*)
(* Concrete `LS70RomStateInv` over all 10 `level_script.c` statics + all   *)
(* linked ROM level scripts (`level_main_scripts` + `jrb_script`), exact   *)
(* `Genv.init_mem` proof at `addrs 0 = Vptr b_main 0`, and 70-TU audits.   *)
(* ZERO `JRBTopAssembly` dependency, ZERO `Admitted`, ZERO custom axioms.  *)
(* ======================================================================= *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  level_script level_update area surface_collision save_file level_main_scripts jrb_script.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull JRBTopSpec OpLevelScriptAndInitEval OpROMLevelScripts
  OpMainLevelScripts OpLevelScriptExecLoop OpFull69ReadOnlyTables OpTopFull70Engine OpTopInit70 OpTopROTables70.
Local Open Scope Z_scope.
Local Opaque jrb_linked_full_70.

(* 1. 10 `level_script.c` Static Blocks & Linked ROM Script Inventory *)

Record LS70ScriptBlocks : Type := {
  lsb_curcmd : block; lsb_status : block; lsb_reg : block; lsb_stack : block; lsb_stack_top : block;
  lsb_stack_base : block; lsb_delay1 : block; lsb_delay2 : block; lsb_scur_area : block; lsb_lvl_pool : block; lsb_tbl_ls : block }.
Definition LS70ScriptBlocksMatch (ge : genv) (sb : LS70ScriptBlocks) : Prop :=
  Genv.find_symbol ge level_script._sCurrentCmd = Some (lsb_curcmd sb) /\ Genv.find_symbol ge level_script._sScriptStatus = Some (lsb_status sb) /\
  Genv.find_symbol ge level_script._sRegister = Some (lsb_reg sb) /\ Genv.find_symbol ge level_script._sStack = Some (lsb_stack sb) /\
  Genv.find_symbol ge level_script._sStackTop = Some (lsb_stack_top sb) /\ Genv.find_symbol ge level_script._sStackBase = Some (lsb_stack_base sb) /\
  Genv.find_symbol ge level_script._sDelayFrames = Some (lsb_delay1 sb) /\ Genv.find_symbol ge level_script._sDelayFrames2 = Some (lsb_delay2 sb) /\
  Genv.find_symbol ge level_script._sCurrAreaIndex = Some (lsb_scur_area sb) /\ Genv.find_symbol ge level_script._sLevelPool = Some (lsb_lvl_pool sb) /\
  Genv.find_symbol ge level_script._LevelScriptJumpTable = Some (lsb_tbl_ls sb).

Definition ls70_priv9_ids : list ident :=
  [ level_script._sCurrentCmd; level_script._sScriptStatus; level_script._sRegister;
    level_script._sStackTop; level_script._sStackBase; level_script._sDelayFrames;
    level_script._sDelayFrames2; level_script._sCurrAreaIndex; level_script._sLevelPool ].

Definition ls70_priv9_blocks (sb : LS70ScriptBlocks) : list block :=
  [ lsb_curcmd sb; lsb_status sb; lsb_reg sb; lsb_stack_top sb; lsb_stack_base sb;
    lsb_delay1 sb; lsb_delay2 sb; lsb_scur_area sb; lsb_lvl_pool sb ].

Definition ls70_bounds5_ids : list ident :=
  [ area._gCurrSaveFileNum; area._gCurrCourseNum; area._gCurrLevelNum;
    area._gCurrAreaIndex; surface_collision._gCheckingSurfaceCollisionsForCamera ].

Definition ls70_14_ids : list ident := ls70_priv9_ids ++ ls70_bounds5_ids.
Definition ls70_linked_rom_scripts : list (ident * globvar type) := main_defined_scripts ++ jrb_6_scripts.
Definition ls70_linked_rom_script_ids : list ident := map fst ls70_linked_rom_scripts.

Definition ls70_unlinked_extern_level_ids : list ident :=
  flat_map (fun '(id, gd) =>
    match gd with Gvar gv => match gvar_init gv with [] => if existsb (Pos.eqb id) ls70_linked_rom_script_ids then [] else [id] | _ => [] end | _ => [] end)
    (prog_defs level_main_scripts.prog).

(* 2. Decoded Command Offsets & Exhaustive 70-TU Static Audits *)

Fixpoint decoded_cmd_offsets (cmds : list DecodedCmd) (ofs : Z) : list (Z * DecodedCmd) :=
  match cmds with [] => [] | c :: r => (ofs, c) :: decoded_cmd_offsets r (ofs + 4 * Z.of_nat (dc_words c)) end.

Definition ls70_word_addrof_in (ids : list ident) (c : DecodedCmd) (w : nat) : bool :=
  match nth_error (dc_args c) w with Some (Init_addrof sym ofs) => Ptrofs.eq ofs Ptrofs.zero && existsb (Pos.eqb sym) ids | _ => false end.

Definition ls70_cmd_ok (l_ids e_ids : list ident) (c : DecodedCmd) : bool :=
  let op := dc_opcode c in let sz := 4 * Z.of_nat (dc_words c) in
  (0 <=? op) && (op <? 61) && (4 <=? sz) && (sz <? 256) &&
  (if Z.eqb op 0x11 || Z.eqb op 0x12 then ls70_word_addrof_in [level_update._lvl_init_from_save_file; level_update._lvl_init_or_update] c 1
   else if Z.eqb op 0x00 || Z.eqb op 0x01 then ls70_word_addrof_in (l_ids ++ e_ids) c 3
   else if Z.eqb op 0x05 || Z.eqb op 0x06 then ls70_word_addrof_in l_ids c 1
   else if Z.eqb op 0x0C || Z.eqb op 0x0D then ls70_word_addrof_in l_ids c 2
   else if Z.eqb op 0x3C then match dc_args c with Init_int32 hdr :: _ => Z.eqb (Z.land (Z.shiftr (Int.unsigned hdr) 8) 255) 1 | _ => false end
   else true).
Definition ls70_script_ok (l_ids e_ids : list ident) (ig : ident * globvar type) : bool :=
  match decode_gvar_script (snd ig) with None => false
  | Some cmds => negb (gvar_volatile (snd ig)) && forallb (fun d => Z.eqb (init_data_size d) 4) (gvar_init (snd ig)) &&
                 forallb (ls70_cmd_ok l_ids e_ids) cmds && match cmds with [] => false | _ => true end end.

Definition ids_to_ptree (ids : list ident) : PTree.t unit := fold_left (fun t id => PTree.set id tt t) ids (PTree.empty unit).
Lemma ids_to_ptree_in : forall ids id, (ids_to_ptree ids) ! id = None -> ~ In id ids.
Proof.
  assert (H : forall l t id, (fold_left (fun acc x => PTree.set x tt acc) l t) ! id = None -> t ! id = None /\ ~ In id l)
    by (induction l as [| a r IH]; intros t id H; cbn in H |- *; [split; [exact H | intros []] | destruct (IH _ _ H) as [Ha Hr]; destruct (peq id a) as [-> | Hn]; [rewrite PTree.gss in Ha; discriminate | rewrite PTree.gso in Ha by exact Hn; split; [exact Ha | intros [<- | Hi]; [exact (Hn eq_refl) | exact (Hr Hi)]]]]).
  intros ids id H0; exact (proj2 (H ids (PTree.empty unit) id H0)).
Qed.
Fixpoint expr_no_addrof_pt (pt : PTree.t unit) (e : expr) : bool :=
  match e with Eaddrof a _ => lval_no_addrof_pt pt a | Ederef x _ | Eunop _ x _ | Ecast x _ | Efield x _ _ => expr_no_addrof_pt pt x | Ebinop _ x y _ => expr_no_addrof_pt pt x && expr_no_addrof_pt pt y | _ => true end
with lval_no_addrof_pt (pt : PTree.t unit) (a : expr) : bool :=
  match a with Evar id _ => match pt ! id with Some _ => false | None => true end | Ederef x _ | Efield x _ _ => expr_no_addrof_pt pt x | _ => false end.
Fixpoint stmt_no_addrof_pt (pt : PTree.t unit) (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => expr_no_addrof_pt pt e | Sassign l r => expr_no_addrof_pt pt l && expr_no_addrof_pt pt r | Scall _ f al => expr_no_addrof_pt pt f && forallb (expr_no_addrof_pt pt) al | Sbuiltin _ _ _ al => forallb (expr_no_addrof_pt pt) al
  | Ssequence a b | Sloop a b => stmt_no_addrof_pt pt a && stmt_no_addrof_pt pt b | Sifthenelse c a b => expr_no_addrof_pt pt c && stmt_no_addrof_pt pt a && stmt_no_addrof_pt pt b
  | Slabel _ a => stmt_no_addrof_pt pt a | Sswitch e ls => expr_no_addrof_pt pt e && ls_no_addrof_pt pt ls | _ => true end
with ls_no_addrof_pt (pt : PTree.t unit) (ls : labeled_statements) : bool := match ls with LSnil => true | LScons _ a r => stmt_no_addrof_pt pt a && ls_no_addrof_pt pt r end.
Fixpoint expr_no_var_pt (pt : PTree.t unit) (e : expr) : bool :=
  match e with Evar id _ => match pt ! id with Some _ => false | None => true end | Ederef x _ | Eunop _ x _ | Ecast x _ | Efield x _ _ | Eaddrof x _ => expr_no_var_pt pt x | Ebinop _ x y _ => expr_no_var_pt pt x && expr_no_var_pt pt y | _ => true end.
Fixpoint stmt_no_var_pt (pt : PTree.t unit) (s : statement) : bool :=
  match s with Sreturn (Some e) | Sset _ e => expr_no_var_pt pt e | Sassign l r => expr_no_var_pt pt l && expr_no_var_pt pt r | Scall _ f al => expr_no_var_pt pt f && forallb (expr_no_var_pt pt) al | Sbuiltin _ _ _ al => forallb (expr_no_var_pt pt) al
  | Ssequence a b | Sloop a b => stmt_no_var_pt pt a && stmt_no_var_pt pt b | Sifthenelse c a b => expr_no_var_pt pt c && stmt_no_var_pt pt a && stmt_no_var_pt pt b
  | Slabel _ a => stmt_no_var_pt pt a | Sswitch e ls => expr_no_var_pt pt e && ls_no_var_pt pt ls | _ => true end
with ls_no_var_pt (pt : PTree.t unit) (ls : labeled_statements) : bool := match ls with LSnil => true | LScons _ a r => stmt_no_var_pt pt a && ls_no_var_pt pt r end.
Definition is_ls_tu (p : Clight.program) : bool := existsb (fun '(id, _) => Pos.eqb id level_script._level_script_execute) (prog_defs p).
Definition pt_ls70_14 : PTree.t unit := ids_to_ptree ls70_14_ids.
Definition pt_ls70_priv10 : PTree.t unit := ids_to_ptree (level_script._sStack :: ls70_priv9_ids).
Definition pt_ls70_rom : PTree.t unit := ids_to_ptree ls70_linked_rom_script_ids.

Theorem ls70_rom_and_70tu_static_audits :
  forallb (ls70_script_ok ls70_linked_rom_script_ids ls70_unlinked_extern_level_ids) ls70_linked_rom_scripts = true /\
  forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) ls70_14_ids = true /\
  forallb (fun q => forallb (fun f => stmt_no_addrof_pt pt_ls70_14 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true /\
  forallb (fun q => if is_ls_tu q then true else forallb (fun f => stmt_no_var_pt pt_ls70_priv10 (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true /\
  forallb (fun q => forallb (fun f => stmt_no_var_pt pt_ls70_rom (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true /\
  forallb (tu_gvar_space_or_ext level_script._sStack 128) jrb_full_70_tus = true /\
  forallb (tu_gvar_space_or_ext level_script._sScriptStatus 2) jrb_full_70_tus = true /\
  forallb (tu_gvar_space_or_ext level_script._sRegister 4) jrb_full_70_tus = true /\
  forallb (tu_gvar_space_or_ext level_script._sCurrentCmd 4) jrb_full_70_tus = true.
Proof.
  assert (H1 : let l := ls70_linked_rom_scripts in let li := ls70_linked_rom_script_ids in let ei := ls70_unlinked_extern_level_ids in forallb (ls70_script_ok li ei) l = true) by vm_cast_no_check (eq_refl true).
  assert (H2 : forallb (fun id0 => forallb (tu_no_init_addrof id0) jrb_full_70_tus) ls70_14_ids = true) by vm_cast_no_check (eq_refl true).
  assert (H3 : let pt := pt_ls70_14 in forallb (fun q => forallb (fun f => stmt_no_addrof_pt pt (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true) by vm_cast_no_check (eq_refl true).
  assert (H4 : let pt := pt_ls70_priv10 in forallb (fun q => if is_ls_tu q then true else forallb (fun f => stmt_no_var_pt pt (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true) by vm_cast_no_check (eq_refl true).
  assert (H5 : let pt := pt_ls70_rom in forallb (fun q => forallb (fun f => stmt_no_var_pt pt (fn_body f)) (prog_internal_fns_ro q)) jrb_full_tus = true) by vm_cast_no_check (eq_refl true).
  assert (H6 : forallb (tu_gvar_space_or_ext level_script._sStack 128) jrb_full_70_tus = true /\ forallb (tu_gvar_space_or_ext level_script._sScriptStatus 2) jrb_full_70_tus = true /\
               forallb (tu_gvar_space_or_ext level_script._sRegister 4) jrb_full_70_tus = true /\ forallb (tu_gvar_space_or_ext level_script._sCurrentCmd 4) jrb_full_70_tus = true) by (repeat split; vm_cast_no_check (eq_refl true)).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))).
Qed.

(* 3. Big-Endian `Init_int32` / `Init_addrof` `Genv.init_mem` Decoding *)

Lemma ls70_load_int32_be_bytes :
  forall m b ofs i b0 b1 b2 b3,
    Mem.loadbytes m b ofs 4 = Some [Byte b0; Byte b1; Byte b2; Byte b3] ->
    Mem.load Mint32 m b ofs = Some (Vint i) ->
    Mem.load Mint8unsigned m b ofs = Some (Vint (Int.repr (Z.shiftr (Int.unsigned i) 24))) /\
    Mem.load Mint8unsigned m b (ofs + 1) = Some (Vint (Int.repr (Z.land (Z.shiftr (Int.unsigned i) 16) 255))) /\
    Mem.load Mint8unsigned m b (ofs + 2) = Some (Vint (Int.repr (Z.land (Z.shiftr (Int.unsigned i) 8) 255))) /\
    Mem.load Mint8unsigned m b (ofs + 3) = Some (Vint (Int.repr (Z.land (Int.unsigned i) 255))).
Proof.
  intros m b ofs i b0 b1 b2 b3 Hlb Hld; destruct (Mem.load_loadbytes _ _ _ _ _ Hld) as (bs & Hlb' & Hdec).
  change (size_chunk Mint32) with 4 in Hlb'; rewrite Hlb in Hlb'; inv Hlb'; cbn in Hdec; inv Hdec; assert (Hbe : Archi.big_endian = true) by reflexivity.
  pose proof (Byte.unsigned_range b0) as R0; pose proof (Byte.unsigned_range b1) as R1;
  pose proof (Byte.unsigned_range b2) as R2; pose proof (Byte.unsigned_range b3) as R3; change Byte.modulus with 256 in R0, R1, R2, R3.
  assert (Hui : Int.unsigned (Int.repr (decode_int [b0; b1; b2; b3])) = ((Byte.unsigned b0 * 256 + Byte.unsigned b1) * 256 + Byte.unsigned b2) * 256 + Byte.unsigned b3)
    by (unfold decode_int, rev_if_be; rewrite Hbe; cbn [rev app int_of_bytes]; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia).
  assert (Hsp : forall k by_k, nth_error [Byte b0; Byte b1; Byte b2; Byte b3] k = Some (Byte by_k) -> (k < 4)%nat ->
            Mem.load Mint8unsigned m b (ofs + Z.of_nat k) = Some (Vint (Int.repr (Byte.unsigned by_k)))).
  { intros k by_k Hnth Hk; assert (Hlb1 : Mem.loadbytes m b ofs (Z.of_nat k + (4 - Z.of_nat k)) = Some [Byte b0; Byte b1; Byte b2; Byte b3]) by (replace (Z.of_nat k + (4 - Z.of_nat k)) with 4 by lia; exact Hlb).
    destruct (Mem.loadbytes_split _ _ _ (Z.of_nat k) (4 - Z.of_nat k) _ Hlb1 ltac:(lia) ltac:(lia)) as (p1 & p2 & Hp1 & Hp2 & E1).
    assert (Hp2' : Mem.loadbytes m b (ofs + Z.of_nat k) (1 + (4 - Z.of_nat k - 1)) = Some p2) by (replace (1 + (4 - Z.of_nat k - 1)) with (4 - Z.of_nat k) by lia; exact Hp2).
    destruct (Mem.loadbytes_split _ _ _ 1 (4 - Z.of_nat k - 1) _ Hp2' ltac:(lia) ltac:(lia)) as (pm & p3 & Hpm & _ & E2).
    pose proof (Mem.loadbytes_length _ _ _ _ _ Hp1) as L1; pose proof (Mem.loadbytes_length _ _ _ _ _ Hpm) as Lm.
    destruct pm as [| mx [|]]; cbn in Lm; try lia.
    assert (Emx : mx = Byte by_k) by (rewrite E1, E2 in Hnth; rewrite nth_error_app2 in Hnth by lia; replace (k - List.length p1)%nat with 0%nat in Hnth by lia; cbn in Hnth; inv Hnth; reflexivity).
    subst mx; pose proof (Mem.loadbytes_load Mint8unsigned m b (ofs + Z.of_nat k) [Byte by_k] Hpm (ex_intro _ (ofs + Z.of_nat k) (eq_sym (Z.mul_1_r _)))) as Hl1.
    unfold decode_val, proj_bytes, decode_int, rev_if_be in Hl1; rewrite Hbe in Hl1; cbn in Hl1; rewrite ?Z.mul_0_r, ?Z.add_0_r in Hl1.
    pose proof (Byte.unsigned_range by_k); change Byte.modulus with 256 in *.
    replace (Int.zero_ext 8 (Int.repr (Byte.unsigned by_k))) with (Int.repr (Byte.unsigned by_k)) in Hl1; [exact Hl1 |].
    rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)), Int.zero_ext_mod by (change Int.zwordsize with 32; lia); change (two_p 8) with 256;
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); rewrite Z.mod_small by lia; reflexivity. }
  assert (E0 : Z.shiftr (Int.unsigned (Int.repr (decode_int [b0; b1; b2; b3]))) 24 = Byte.unsigned b0) by (rewrite Hui, Z.shiftr_div_pow2 by lia; change (2 ^ 24) with 16777216; Z.to_euclidean_division_equations; lia).
  assert (E1 : Z.land (Z.shiftr (Int.unsigned (Int.repr (decode_int [b0; b1; b2; b3]))) 16) 255 = Byte.unsigned b1) by (rewrite Hui, Z.shiftr_div_pow2 by lia; change (2 ^ 16) with 65536; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; change (2 ^ 8) with 256; Z.to_euclidean_division_equations; lia).
  assert (E2 : Z.land (Z.shiftr (Int.unsigned (Int.repr (decode_int [b0; b1; b2; b3]))) 8) 255 = Byte.unsigned b2) by (rewrite Hui, Z.shiftr_div_pow2 by lia; change (2 ^ 8) with 256; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; change (2 ^ 8) with 256; Z.to_euclidean_division_equations; lia).
  assert (E3 : Z.land (Int.unsigned (Int.repr (decode_int [b0; b1; b2; b3]))) 255 = Byte.unsigned b3) by (rewrite Hui; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; change (2 ^ 8) with 256; Z.to_euclidean_division_equations; lia).
  rewrite E0, E1, E2, E3; repeat split; [replace ofs with (ofs + Z.of_nat 0) by lia; exact (Hsp 0%nat b0 eq_refl ltac:(lia)) | exact (Hsp 1%nat b1 eq_refl ltac:(lia)) | exact (Hsp 2%nat b2 eq_refl ltac:(lia)) | exact (Hsp 3%nat b3 eq_refl ltac:(lia))].
Qed.

Local Lemma ls70_take_init_app : forall n l hd tl, take_init n l = Some (hd, tl) -> l = hd ++ tl /\ List.length hd = n.
Proof. induction n as [| n IH]; intros l hd tl H; cbn in H; [inv H; auto | destruct l as [| x xs]; [discriminate | destruct (take_init n xs) as [[h t]|] eqn:Et; [inv H; destruct (IH _ _ _ Et) as [-> <-]; auto | discriminate]]]. Qed.
Local Lemma ls70_all_words_sz4 : forall ds, (forall d, In d ds -> init_data_size d = 4) -> init_data_list_size ds = 4 * Z.of_nat (List.length ds).
Proof. induction ds as [| d r IH]; intros H; cbn; [lia | rewrite (H d (or_introl eq_refl)), (IH (fun x Hx => H x (or_intror Hx))); lia]. Qed.
Local Lemma ls70_lsid_app_split : forall (F V : Type) (ge : Genv.t F V) m b ds1 ds2 ofs,
  Genv.load_store_init_data ge m b ofs (ds1 ++ ds2) -> Genv.load_store_init_data ge m b ofs ds1 /\ Genv.load_store_init_data ge m b (ofs + init_data_list_size ds1) ds2.
Proof.
  intros F V ge m b ds1; induction ds1 as [| d r IH]; intros ds2 ofs H; [cbn in *; rewrite Z.add_0_r; auto |].
  destruct d; cbn [app Genv.load_store_init_data init_data_list_size init_data_size] in *; unfold Mptr in *; change Archi.ptr64 with false in *; cbn [size_chunk] in *; cbn iota in *;
    destruct H as [Hd Hr]; destruct (IH ds2 _ Hr) as [H1 H2];
    (split; [exact (conj Hd H1) | lazymatch goal with |- Genv.load_store_init_data _ _ _ ?x _ => lazymatch type of H2 with Genv.load_store_init_data _ _ _ ?y _ => replace x with y by lia; exact H2 end end]).
Qed.
Local Lemma ls70_lsid_nth_word4 : forall (F V : Type) (ge : Genv.t F V) m b ds ofs w d,
  (forall x, In x ds -> init_data_size x = 4) -> Genv.load_store_init_data ge m b ofs ds -> nth_error ds w = Some d ->
  match d with Init_int32 i => Mem.load Mint32 m b (ofs + 4 * Z.of_nat w) = Some (Vint i)
  | Init_addrof sym o => exists bs, Genv.find_symbol ge sym = Some bs /\ Mem.load Mptr m b (ofs + 4 * Z.of_nat w) = Some (Vptr bs o) | _ => True end.
Proof.
  intros F V ge m b ds; induction ds as [| x r IH]; intros ofs w d Hsz Hls Hnth; [destruct w; discriminate |].
  assert (Hx4 : init_data_size x = 4) by (exact (Hsz x (or_introl eq_refl))).
  destruct x; cbn [Genv.load_store_init_data init_data_size] in Hls, Hx4; unfold Mptr in *; change Archi.ptr64 with false in *; cbn [size_chunk] in *; cbn iota in Hls, Hx4; try lia.
  - destruct Hls as [Hx Hr]; destruct w as [| w']; cbn [nth_error] in Hnth; [inv Hnth; rewrite Z.mul_0_r, Z.add_0_r; exact Hx | pose proof (IH (ofs + 4) w' d (fun y Hy => Hsz y (or_intror Hy)) Hr Hnth) as Hrec; replace (ofs + 4 * Z.of_nat (S w')) with (ofs + 4 + 4 * Z.of_nat w') by lia; exact Hrec].
  - destruct Hls as [Hx Hr]; destruct w as [| w']; cbn [nth_error] in Hnth; [inv Hnth; exact I | pose proof (IH (ofs + 4) w' d (fun y Hy => Hsz y (or_intror Hy)) Hr Hnth) as Hrec; replace (ofs + 4 * Z.of_nat (S w')) with (ofs + 4 + 4 * Z.of_nat w') by lia; exact Hrec].
  - destruct Hls as [_ Hr]; destruct w as [| w']; cbn [nth_error] in Hnth; [inv Hnth; exact I | replace (Z.max z 0) with 4 in Hr by lia; pose proof (IH (ofs + 4) w' d (fun y Hy => Hsz y (or_intror Hy)) Hr Hnth) as Hrec; replace (ofs + 4 * Z.of_nat (S w')) with (ofs + 4 + 4 * Z.of_nat w') by lia; exact Hrec].
  - destruct Hls as [Hx Hr]; destruct w as [| w']; cbn [nth_error] in Hnth; [inv Hnth; rewrite Z.mul_0_r, Z.add_0_r; exact Hx | pose proof (IH (ofs + 4) w' d (fun y Hy => Hsz y (or_intror Hy)) Hr Hnth) as Hrec; replace (ofs + 4 * Z.of_nat (S w')) with (ofs + 4 + 4 * Z.of_nat w') by lia; exact Hrec].
Qed.

Theorem ls70_decode_cmds_at :
  forall fuel ds cmds ofs m (ge : genv) b,
    (forall x, In x ds -> init_data_size x = 4) -> decode_cmds fuel ds = Some cmds ->
    Genv.load_store_init_data ge m b ofs ds ->
    forall c_ofs c, In (c_ofs, c) (decoded_cmd_offsets cmds ofs) ->
      (exists hdr, nth_error (dc_args c) 0 = Some (Init_int32 hdr) /\ dc_opcode c = Z.shiftr (Int.unsigned hdr) 24 /\
                   4 * Z.of_nat (dc_words c) = Z.land (Z.shiftr (Int.unsigned hdr) 16) 255 /\ Mem.load Mint32 m b c_ofs = Some (Vint hdr)) /\
      (forall w sym o, nth_error (dc_args c) w = Some (Init_addrof sym o) ->
         exists bs, Genv.find_symbol ge sym = Some bs /\ Mem.load Mptr m b (c_ofs + 4 * Z.of_nat w) = Some (Vptr bs o)).
Proof.
  induction fuel as [| fuel IH]; intros ds cmds ofs m ge b Hsz Hdec Hls c_ofs c Hin;
    [destruct ds as [| [] ds']; cbn [decode_cmds] in Hdec; [inv Hdec; contradiction | discriminate..] |].
  destruct ds as [| [| | i | | | | |] ds']; cbn [decode_cmds] in Hdec; [inv Hdec; contradiction | discriminate | discriminate | | discriminate | discriminate | discriminate | discriminate | discriminate].
  set (u := Int.unsigned i) in *; set (sz_b := Z.land (Z.shiftr u 16) 255) in *.
  destruct ((sz_b <? 4) || negb (Z.eqb (sz_b mod 4) 0)) eqn:Ebad; [discriminate |]; apply orb_false_iff in Ebad as [Hge4 Hmod0]; apply Z.ltb_ge in Hge4; apply negb_false_iff, Z.eqb_eq in Hmod0.
  destruct (take_init (Z.to_nat (sz_b / 4)) (Init_int32 i :: ds')) as [[args rest]|] eqn:Etk; [| discriminate].
  destruct (decode_cmds fuel rest) as [rcmds|] eqn:Erc; [| discriminate]; inv Hdec; destruct (ls70_take_init_app _ _ _ _ Etk) as [Eapp Elen].
  assert (Hsz_a : forall x, In x args -> init_data_size x = 4) by (intros x Hx; apply Hsz; rewrite Eapp; apply in_or_app; left; exact Hx).
  assert (Hsz_r : forall x, In x rest -> init_data_size x = 4) by (intros x Hx; apply Hsz; rewrite Eapp; apply in_or_app; right; exact Hx).
  rewrite Eapp in Hls; destruct (ls70_lsid_app_split _ _ _ _ _ _ _ _ Hls) as [Hlsa Hlsr]; rewrite (ls70_all_words_sz4 args Hsz_a), Elen in Hlsr.
  cbn [decoded_cmd_offsets In] in Hin; destruct Hin as [Heq | Hrest].
  - inv Heq; cbn [dc_opcode dc_words dc_args]; pose proof (Z.div_mod sz_b 4 ltac:(lia)) as Hdm;
    destruct args as [| a0 ar]; [cbn in Elen; lia | cbn in Eapp; inv Eapp; split].
    + exists i; repeat split; try reflexivity; [change (Z.land (Z.shiftr (Int.unsigned i) 16) 255) with sz_b; rewrite Z2Nat.id by lia; lia | pose proof (ls70_lsid_nth_word4 _ _ _ _ _ _ c_ofs 0 (Init_int32 i) Hsz_a Hlsa eq_refl) as Hl0; rewrite Z.mul_0_r, Z.add_0_r in Hl0; exact Hl0].
    + intros w sym o Hnth; exact (ls70_lsid_nth_word4 _ _ _ _ _ _ c_ofs w (Init_addrof sym o) Hsz_a Hlsa Hnth).
  - exact (IH rest rcmds (ofs + 4 * Z.of_nat (Z.to_nat (sz_b / 4))) m ge b Hsz_r Erc Hlsr c_ofs c Hrest).
Qed.

(* 4. Concrete `LS70RomStateInv` & `Genv.init_mem` Proof *)

Definition ls70_valid_script_ptr (ge : genv) (m_init m : mem) (v : val) : Prop :=
  (exists id gv b o cmds c,
     In (id, gv) ls70_linked_rom_scripts /\ Genv.find_symbol ge id = Some b /\ Genv.find_funct_ptr ge b = None /\
     v = Vptr b o /\ Mem.unchanged_on (fun bx _ => bx = b) m_init m /\ decode_gvar_script gv = Some cmds /\
     In (Ptrofs.unsigned o, c) (decoded_cmd_offsets cmds 0)) \/
  (exists b o, v = Vptr b o /\ Genv.find_funct_ptr ge b = None /\ forall k p, ~ Mem.perm m b (Ptrofs.unsigned o) k p).

Inductive LS70Frame : Type :=
| LSF_Exec (ret_addr : val) (prev_base : option Z)
| LSF_Link (ret_addr : val)
| LSF_Loop (ret_addr : val) (cnt : int).

Definition ls70_base_val (b_stack : block) (ob : option Z) : val :=
  match ob with None => Vint Int.zero | Some k => Vptr b_stack (Ptrofs.repr (4 * k)) end.

Fixpoint ls70_frames_match (ge : genv) (m_init m : mem) (b_stack : block) (fs : list LS70Frame) (sp : Z) (sb : option Z) : Prop :=
  match fs with
  | [] => sp = 0 /\ sb = None
  | LSF_Exec ret pb :: r => 2 <= sp /\ sb = Some sp /\ ls70_valid_script_ptr ge m_init m ret /\
      Mem.load Mptr m b_stack (4 * (sp - 2)) = Some ret /\ Mem.load Mptr m b_stack (4 * (sp - 1)) = Some (ls70_base_val b_stack pb) /\
      ls70_frames_match ge m_init m b_stack r (sp - 2) pb
  | LSF_Link ret :: r => 1 <= sp /\ ls70_valid_script_ptr ge m_init m ret /\
      Mem.load Mptr m b_stack (4 * (sp - 1)) = Some ret /\ ls70_frames_match ge m_init m b_stack r (sp - 1) sb
  | LSF_Loop ret cnt :: r => 2 <= sp /\ ls70_valid_script_ptr ge m_init m ret /\
      Mem.load Mptr m b_stack (4 * (sp - 2)) = Some ret /\ Mem.load Mint32 m b_stack (4 * (sp - 1)) = Some (Vint cnt) /\
      ls70_frames_match ge m_init m b_stack r (sp - 2) sb
  end.

Definition LS70RomStateInv (ge : genv) (sb : LS70ScriptBlocks) (m_init m : mem) (addr : val) : Prop :=
  ls70_valid_script_ptr ge m_init m addr /\
  (exists st, Mem.load Mint16signed m (lsb_status sb) 0 = Some (Vint st)) /\
  (exists reg, Mem.load Mint32 m (lsb_reg sb) 0 = Some reg) /\
  (exists d1 d2, Mem.load Mint16unsigned m (lsb_delay1 sb) 0 = Some (Vint d1) /\ Mem.load Mint16unsigned m (lsb_delay2 sb) 0 = Some (Vint d2)) /\
  (exists sai, Mem.load Mint16signed m (lsb_scur_area sb) 0 = Some (Vint sai) /\ -1 <= Int.signed sai < 8) /\
  (exists lpv, Mem.load Mptr m (lsb_lvl_pool sb) 0 = Some lpv) /\
  (exists fs sp ob, 0 <= sp <= 32 /\ Mem.load Mptr m (lsb_stack_top sb) 0 = Some (Vptr (lsb_stack sb) (Ptrofs.repr (4 * sp))) /\
     Mem.load Mptr m (lsb_stack_base sb) 0 = Some (ls70_base_val (lsb_stack sb) ob) /\ ls70_frames_match ge m_init m (lsb_stack sb) fs sp ob) /\
  (forall b0, In b0 (ls70_priv9_blocks sb) -> Mem.valid_block m b0 /\ spec_mem_no_blk b0 m /\ spec_val_no_blk b0 addr) /\
  Mem.valid_block m (lsb_stack sb) /\ spec_val_no_blk (lsb_stack sb) addr /\
  (forall id gv b_scr, In (id, gv) ls70_linked_rom_scripts -> Genv.find_symbol ge id = Some b_scr -> Mem.unchanged_on (fun b _ => b = b_scr) m_init m).

Local Lemma ls70_a_LO_ls : forall lp, jrb_linked_full_70 lp -> linkorder level_script.prog lp.
Proof. intros lp H; destruct (jrb_linked_full_70_core_prefix lp H) as (lc & Hc & Hlo); eapply linkorder_trans; [exact (jrb_core_LO_level_script lc Hc) | exact Hlo]. Qed.

Local Lemma ls70_link_space_step :
  forall id sz (p1 p2 p : Clight.program),
    tu_gvar_space_or_ext id sz p1 = true -> tu_gvar_space_or_ext id sz p2 = true -> link p1 p2 = Some p -> tu_gvar_space_or_ext id sz p = true.
Proof.
  Local Transparent Linker_vardef Linker_varinit Ctypes.Linker_program Linking.Linker_prog Linker_def.
  intros id sz p1 p2 p Hp1 Hp2 Hlk; unfold tu_gvar_space_or_ext; apply forallb_forall; intros [k gd] Hin; destruct (Pos.eqb_spec k id) as [-> | _]; [| reflexivity].
  unfold link, Ctypes.Linker_program, Ctypes.link_program in Hlk; destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate]; destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate]; destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv Hlk.
  unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & _ & ->).
  cbn [prog_defs AST.prog_defs program_of_program] in Hin; apply PTree.elements_complete in Hin; rewrite PTree.gcombine in Hin by reflexivity.
  assert (G : forall q gd0, tu_gvar_space_or_ext id sz q = true -> (prog_defmap q) ! id = Some gd0 -> match gd0 with Gvar v => match gvar_init v with [] => true | [Init_space s] => Z.eqb s sz | _ => false end | _ => false end = true)
    by (intros q gd0 Hq Hg; pose proof (proj1 (forallb_forall _ _) Hq _ (in_prog_defmap _ _ Hg)) as Hr; cbn in Hr; rewrite Pos.eqb_refl in Hr; exact Hr).
  unfold link_prog_merge in Hin; destruct ((prog_defmap p1) ! id) as [g1|] eqn:E1, ((prog_defmap p2) ! id) as [g2|] eqn:E2; cbn in Hin; try discriminate; [| inv Hin; exact (G _ _ Hp1 E1) | inv Hin; exact (G _ _ Hp2 E2)].
  pose proof (G _ _ Hp1 E1) as Q1; pose proof (G _ _ Hp2 E2) as Q2; destruct g1 as [|v1], g2 as [|v2]; try discriminate.
  unfold link_def, link, Linker_vardef, link_vardef in Hin; destruct (link (gvar_info v1) (gvar_info v2)); [| discriminate]; destruct (link (gvar_init v1) (gvar_init v2)) as [iv|] eqn:Ei; [| discriminate]; destruct (_ && _); [inv Hin | discriminate].
  cbn in Q1, Q2 |- *; unfold link, Linker_varinit, link_varinit in Ei.
  destruct (gvar_init v1) as [| [| | | | | | |] [|]]; try discriminate Q1; destruct (gvar_init v2) as [| [| | | | | | |] [|]]; try discriminate Q2; cbn in Ei, Q1, Q2; try (inv Ei; assumption); destruct (zeq _ _); inv Ei; assumption.
Qed.
Local Opaque Ctypes.Linker_program Linking.Linker_prog Linker_def Linker_vardef Linker_varinit.

Local Lemma ls70_resolve_space_gvar :
  forall lp id gv sz,
    jrb_linked_full_70 lp -> forallb (tu_gvar_space_or_ext id sz) jrb_full_70_tus = true ->
    (prog_defmap level_script.prog) ! id = Some (Gvar gv) -> gvar_init gv = [Init_space sz] ->
    exists b gv', Genv.find_symbol (globalenv lp) id = Some b /\ Genv.find_var_info (globalenv lp) b = Some gv' /\
      gvar_init gv' = [Init_space sz] /\ gvar_volatile gv' = gvar_volatile gv.
Proof.
  Local Transparent Linker_vardef Linker_varinit.
  intros lp id gv sz H70 Hall Hdm Hgi.
  assert (Hch : forall l p q, tu_gvar_space_or_ext id sz p = true -> forallb (tu_gvar_space_or_ext id sz) l = true -> link_chain p l = Some q -> tu_gvar_space_or_ext id sz q = true)
    by (induction l as [| r rs IH]; intros p q Hp Hl Hc; cbn [forallb link_chain] in Hl, Hc; [inv Hc; exact Hp | apply andb_true_iff in Hl as [Hr Hrs]; destruct (link p r) eqn:El; [exact (IH _ _ (ls70_link_space_step id sz _ _ _ Hp Hr El) Hrs Hc) | discriminate]]).
  rewrite forallb_forall in Hall.
  assert (Hlp_ok : tu_gvar_space_or_ext id sz lp = true).
  { apply (Hch (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp);
      [ apply Hall; unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus; cbn [app]; left; reflexivity
      | apply forallb_forall; intros q Hq; apply Hall; unfold jrb_full_70_tus, jrb_full_tus, jrb_core_tus; cbn [app]; rewrite <- app_assoc; right; exact Hq
      | exact H70 ]. }
  destruct (ls70_a_LO_ls lp H70) as [LO _]; destruct (prog_defmap_linkorder _ _ _ _ LO Hdm) as (gd' & Hlp & Hlg).
  inversion Hlg as [| ? gv' Hgv]; subst; destruct (Genv.find_def_symbol (program_of_program lp) id (Gvar gv')) as [Hfd _].
  destruct (Hfd Hlp) as (b & Hs & Hd); exists b, gv'; split; [exact Hs | split; [exact (proj2 (Genv.find_var_info_iff _ _ _) Hd) |]].
  pose proof (proj1 (forallb_forall _ _) Hlp_ok _ (in_prog_defmap _ _ Hlp)) as Hk; cbn in Hk; rewrite Pos.eqb_refl in Hk.
  destruct Hgv as [? ? i1 i2 ? ? _ Hi]; cbn in Hgi, Hk |- *; split; [| reflexivity]; rewrite Hgi in Hi; inversion Hi; subst; [reflexivity |].
  destruct i2 as [| [| | | | | | |] [|]]; try contradiction; try discriminate Hk; apply Z.eqb_eq in Hk; rewrite <- Hk; reflexivity.
Qed.

Local Lemma ls70_init_defmap_checks :
  (prog_defmap level_script.prog) ! level_script._sCurrentCmd = Some (Gvar level_script.v_sCurrentCmd) /\ gvar_init level_script.v_sCurrentCmd = [Init_space 4] /\
  (prog_defmap level_script.prog) ! level_script._sScriptStatus = Some (Gvar level_script.v_sScriptStatus) /\ gvar_init level_script.v_sScriptStatus = [Init_space 2] /\
  (prog_defmap level_script.prog) ! level_script._sRegister = Some (Gvar level_script.v_sRegister) /\ gvar_init level_script.v_sRegister = [Init_space 4] /\
  (prog_defmap level_script.prog) ! level_script._sStack = Some (Gvar level_script.v_sStack) /\ gvar_init level_script.v_sStack = [Init_space 128] /\
  (prog_defmap level_script.prog) ! level_script._sStackTop = Some (Gvar level_script.v_sStackTop) /\ (prog_defmap level_script.prog) ! level_script._sStackBase = Some (Gvar level_script.v_sStackBase) /\
  (prog_defmap level_script.prog) ! level_script._sDelayFrames = Some (Gvar level_script.v_sDelayFrames) /\ (prog_defmap level_script.prog) ! level_script._sDelayFrames2 = Some (Gvar level_script.v_sDelayFrames2) /\
  (prog_defmap level_script.prog) ! level_script._sCurrAreaIndex = Some (Gvar level_script.v_sCurrAreaIndex) /\ (prog_defmap level_script.prog) ! level_script._sLevelPool = Some (Gvar level_script.v_sLevelPool) /\
  (prog_defmap level_script.prog) ! level_script._LevelScriptJumpTable = Some (Gvar level_script.v_LevelScriptJumpTable) /\
  (prog_defmap level_main_scripts.prog) ! level_main_scripts._level_main_scripts_entry = Some (Gvar level_main_scripts.v_level_main_scripts_entry) /\
  forallb (fun id0 => negb (Pos.eqb id0 level_main_scripts._level_main_scripts_entry)) (level_script._sStack :: ls70_priv9_ids) = true /\
  match decode_gvar_script level_main_scripts.v_level_main_scripts_entry with Some (_ :: _) => true | _ => false end = true.
Proof. repeat split; vm_cast_no_check (eq_refl _). Qed.

Local Lemma ls70_norepet_70 : forall lp, jrb_linked_full_70 lp -> list_norepet (prog_defs_names lp).
Proof.
  Local Transparent Ctypes.Linker_program Linking.Linker_prog.
  assert (Hlk : forall p1 p2 p : Clight.program, link p1 p2 = Some p -> list_norepet (prog_defs_names p))
    by (intros p1 p2 p H; unfold link, Ctypes.Linker_program, Ctypes.link_program in H; destruct (link (program_of_program p1) (program_of_program p2)) as [ap|] eqn:Eap; [| discriminate]; destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[? ?]|]; [| discriminate]; destruct (link_build_composite_env _ _ _ _ _ _ _ _) as [? [? _]]; inv H; unfold link, Linker_prog in Eap; destruct (link_prog_inv _ _ _ Eap) as (_ & _ & ->); exact (PTree.elements_keys_norepet _)).
  assert (Hc : forall l p q, l <> [] -> link_chain p l = Some q -> list_norepet (prog_defs_names q))
    by (induction l as [| a r IH]; intros p q Hne Hch; [contradiction | cbn [link_chain] in Hch; destruct (link p a) eqn:E; [destruct r; [inv Hch; exact (Hlk _ _ _ E) | exact (IH _ _ ltac:(discriminate) Hch)] | discriminate]]).
  intros lp H70; apply (Hc (jrb_core_rest ++ jrb_full_ng37 ++ [level_main_scripts.prog]) mario.prog lp); [intro E; apply (f_equal (@List.length _)) in E; rewrite !app_length in E; cbn [List.length] in E; lia | exact H70].
Qed.
Local Opaque Ctypes.Linker_program Linking.Linker_prog.

Theorem ls70_rom_state_inv_init_mem :
  forall lp m_init b_main,
    jrb_linked_full_70 lp -> Genv.init_mem (program_of_program lp) = Some m_init ->
    Genv.find_symbol (globalenv lp) level_main_scripts._level_main_scripts_entry = Some b_main ->
    exists sb : LS70ScriptBlocks,
      LS70ScriptBlocksMatch (globalenv lp) sb /\
      LS70RomStateInv (globalenv lp) sb m_init m_init (Vptr b_main Ptrofs.zero).
Proof.
  intros lp m_init b_main H70 Hinit Hmain; pose proof (ls70_a_LO_ls lp H70) as LO_ls; pose proof (jrb_full_70_LO_lms lp H70) as LO_lms;
    pose proof (ls70_norepet_70 lp H70) as Hnr.
  destruct ls70_rom_and_70tu_static_audits as (_ & Hni14 & _ & _ & _ & Hsp_st & Hsp_ss & Hsp_rg & Hsp_cc).
  destruct ls70_init_defmap_checks as (Dcc & Icc & Dss & Iss & Drg & Irg & Dsk & Isk & Dst & Dsb & Dd1 & Dd2 & Dsa & Dlp & Djt & Dmn & Hneq_mn & Hmn_ne).
  destruct (ls70_resolve_space_gvar lp _ _ 4 H70 Hsp_cc Dcc Icc) as (b_cc & gv_cc & Scc & Vcc & Gcc & Ncc).
  destruct (ls70_resolve_space_gvar lp _ _ 2 H70 Hsp_ss Dss Iss) as (b_ss & gv_ss & Sss & Vss & Gss & Nss).
  destruct (ls70_resolve_space_gvar lp _ _ 4 H70 Hsp_rg Drg Irg) as (b_rg & gv_rg & Srg & Vrg & Grg & Nrg).
  destruct (ls70_resolve_space_gvar lp _ _ 128 H70 Hsp_st Dsk Isk) as (b_sk & gv_sk & Ssk & Vsk & Gsk & Nsk).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dst ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_st & gv_st & Sst & Vst & Gst & Nst).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dsb ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_sb & gv_sb & Ssb & Vsb & Gsb & Nsb).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dd1 ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_d1 & gv_d1 & Sd1 & Vd1 & Gd1 & Nd1).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dd2 ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_d2 & gv_d2 & Sd2 & Vd2 & Gd2 & Nd2).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dsa ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_sa & gv_sa & Ssa & Vsa & Gsa & Nsa).
  destruct (lo_resolves_gvar_init_def level_script.prog lp _ _ Hnr LO_ls Dlp ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b_lp & gv_lp & Slp & Vlp & Glp & Nlp).
  destruct (lo_resolves_symbol level_script.prog lp _ _ LO_ls Djt) as [b_jt Sjt].
  set (sb := {| lsb_curcmd := b_cc; lsb_status := b_ss; lsb_reg := b_rg; lsb_stack := b_sk; lsb_stack_top := b_st;
                lsb_stack_base := b_sb; lsb_delay1 := b_d1; lsb_delay2 := b_d2; lsb_scur_area := b_sa; lsb_lvl_pool := b_lp; lsb_tbl_ls := b_jt |}).
  exists sb; split; [repeat split; assumption |].
  assert (Hff_main : Genv.find_funct_ptr (globalenv lp) b_main = None)
    by (destruct (lo_resolves_gvar_init_def level_main_scripts.prog lp _ _ Hnr LO_lms Dmn ltac:(discriminate) ltac:(intros ? E; discriminate E)) as (b' & gv' & Sb' & Hv' & _ & _);
        rewrite Hmain in Sb'; inv Sb'; apply Genv.find_var_info_iff in Hv'; unfold Genv.find_funct_ptr, Genv.find_def in *; rewrite Hv'; reflexivity).
  assert (Hld0_4 : forall b gv, Genv.find_var_info (globalenv lp) b = Some gv -> gvar_init gv = [Init_space 4] -> gvar_volatile gv = false -> Mem.load Mint32 m_init b 0 = Some (Vint Int.zero))
    by (intros b gv Hv Hg Hnv; pose proof (proj2 (proj2 (proj2 (Genv.init_mem_characterization _ _ Hv Hinit))) Hnv) as Hlb; rewrite Hg in Hlb; cbn [init_data_list_size init_data_size] in Hlb; assert (Hlb4 : Mem.loadbytes m_init b 0 4 = Some [Byte Byte.zero; Byte Byte.zero; Byte Byte.zero; Byte Byte.zero]) by exact Hlb; pose proof (Mem.loadbytes_load Mint32 m_init b 0 _ Hlb4 (ex_intro _ 0 eq_refl)) as Hl; assert (Hd : decode_val Mint32 [Byte Byte.zero; Byte Byte.zero; Byte Byte.zero; Byte Byte.zero] = Vint Int.zero) by (vm_compute; reflexivity); rewrite Hd in Hl; exact Hl).
  assert (Hld_i32_0 : forall b gv, Genv.find_var_info (globalenv lp) b = Some gv -> gvar_init gv = [Init_int32 (Int.repr 0)] -> gvar_volatile gv = false -> Mem.load Mptr m_init b 0 = Some (Vint Int.zero))
    by (intros b gv Hv Hg Hnv; pose proof (proj1 (proj2 (proj2 (Genv.init_mem_characterization _ _ Hv Hinit))) Hnv) as Hl; rewrite Hg in Hl; exact (proj1 Hl)).
  assert (Hld_u16_0 : forall b gv, Genv.find_var_info (globalenv lp) b = Some gv -> gvar_init gv = [Init_int16 (Int.repr 0)] -> gvar_volatile gv = false -> Mem.load Mint16unsigned m_init b 0 = Some (Vint Int.zero))
    by (intros b gv Hv Hg Hnv; pose proof (proj1 (proj2 (proj2 (Genv.init_mem_characterization _ _ Hv Hinit))) Hnv) as Hl; rewrite Hg in Hl; destruct Hl as [Hl _]; cbn in Hl; exact Hl).
  assert (Hst_ld : Mem.load Mptr m_init b_st 0 = Some (Vptr b_sk Ptrofs.zero))
    by (pose proof (proj1 (proj2 (proj2 (Genv.init_mem_characterization _ _ Vst Hinit))) Nst) as Hl; rewrite Gst in Hl; destruct Hl as [(bx & Hbx & Hlm) _]; change (Genv.find_symbol (Genv.globalenv lp) level_script._sStack) with (Genv.find_symbol (globalenv lp) level_script._sStack) in Hbx; rewrite Ssk in Hbx; inv Hbx; exact Hlm).
  assert (Hmain_in : In (level_main_scripts._level_main_scripts_entry, level_main_scripts.v_level_main_scripts_entry) ls70_linked_rom_scripts)
    by (unfold ls70_linked_rom_scripts; apply in_or_app; left; apply in_flat_map; exists (level_main_scripts._level_main_scripts_entry, Gvar level_main_scripts.v_level_main_scripts_entry); split; [exact (in_prog_defmap _ _ Dmn) | left; reflexivity]).
  assert (Hmain_dec : exists c0 rcmds, decode_gvar_script level_main_scripts.v_level_main_scripts_entry = Some (c0 :: rcmds))
    by (revert Hmn_ne; generalize (decode_gvar_script level_main_scripts.v_level_main_scripts_entry); intros [[| c0 rcmds]|] H; [discriminate H | exists c0, rcmds; reflexivity | discriminate H]).
  assert (Hne_all : forall id0, In id0 (level_script._sStack :: ls70_priv9_ids) -> id0 <> level_main_scripts._level_main_scripts_entry)
    by (intros id0 Hin; pose proof (proj1 (forallb_forall _ _) Hneq_mn _ Hin) as Hq; apply negb_true_iff, Pos.eqb_neq in Hq; exact Hq).
  unfold LS70RomStateInv; repeat match goal with |- _ /\ _ => split end.
  - left; destruct Hmain_dec as (c0 & rcmds & Edec); exists level_main_scripts._level_main_scripts_entry, level_main_scripts.v_level_main_scripts_entry, b_main, Ptrofs.zero, (c0 :: rcmds), c0; refine (conj Hmain_in (conj Hmain (conj Hff_main (conj eq_refl (conj (Mem.unchanged_on_refl _ _) (conj Edec _)))))); rewrite Ptrofs.unsigned_zero; left; reflexivity.
  - exists Int.zero; exact (proj1 (load_init_mem_space2_int16s_and_int8s lp m_init b_ss gv_ss Hinit Vss Gss Nss)).
  - exists (Vint Int.zero); exact (Hld0_4 b_rg gv_rg Vrg Grg Nrg).
  - exists Int.zero, Int.zero; split; [exact (Hld_u16_0 b_d1 gv_d1 Vd1 Gd1 Nd1) | exact (Hld_u16_0 b_d2 gv_d2 Vd2 Gd2 Nd2)].
  - exists (Int.repr (-1)); split; [pose proof (load_init_mem_int16s lp m_init b_sa gv_sa (-1) Hinit Vsa Gsa Nsa) as Hs; replace (Int.sign_ext 16 (Int.repr (-1))) with (Int.repr (-1)) in Hs by (vm_compute; reflexivity); exact Hs | replace (Int.signed (Int.repr (-1))) with (-1) by (vm_compute; reflexivity); lia].
  - exists (Vint Int.zero); exact (Hld_i32_0 b_lp gv_lp Vlp Glp Nlp).
  - exists [], 0, None; split; [lia | split; [exact Hst_ld | split; [exact (Hld_i32_0 b_sb gv_sb Vsb Gsb Nsb) | split; reflexivity]]].
  - intros bx Hbx; rewrite forallb_forall in Hni14.
    assert (Hone : forall id0, In id0 ls70_priv9_ids -> Genv.find_symbol (globalenv lp) id0 = Some bx -> Mem.valid_block m_init bx /\ spec_mem_no_blk bx m_init /\ spec_val_no_blk bx (Vptr b_main Ptrofs.zero))
      by (intros id0 Hid Hs0; destruct (full70_init_mem_no_blk_of_no_init_addrof lp m_init id0 bx H70 (Hni14 id0 (in_or_app _ _ _ (or_introl Hid))) Hs0 Hinit) as [Hv Hm]; split; [exact Hv | split; [exact Hm | cbn; eapply Genv.global_addresses_distinct; [exact (not_eq_sym (Hne_all _ (or_intror Hid))) | exact Hmain | exact Hs0]]]).
    cbn [ls70_priv9_blocks In] in Hbx; destruct Hbx as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]];
      first [ exact (Hone _ ltac:(left; reflexivity) Scc) | exact (Hone _ ltac:(right; left; reflexivity) Sss)
            | exact (Hone _ ltac:(do 2 right; left; reflexivity) Srg) | exact (Hone _ ltac:(do 3 right; left; reflexivity) Sst)
            | exact (Hone _ ltac:(do 4 right; left; reflexivity) Ssb) | exact (Hone _ ltac:(do 5 right; left; reflexivity) Sd1)
            | exact (Hone _ ltac:(do 6 right; left; reflexivity) Sd2) | exact (Hone _ ltac:(do 7 right; left; reflexivity) Ssa)
            | exact (Hone _ ltac:(do 8 right; left; reflexivity) Slp) ].
  - unfold Mem.valid_block; rewrite <- (Genv.init_mem_genv_next _ Hinit); exact (Genv.genv_symb_range _ _ Ssk).
  - cbn; eapply Genv.global_addresses_distinct; [exact (not_eq_sym (Hne_all _ (or_introl eq_refl))) | exact Hmain | exact Ssk].
  - intros; apply Mem.unchanged_on_refl.
Qed.
