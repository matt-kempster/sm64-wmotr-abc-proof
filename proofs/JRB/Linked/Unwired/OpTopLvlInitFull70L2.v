(* OpTopLvlInitFull70L2.v -- `initiate_painting_warp` (4 idle + intangible) *)
(* & `initiate_delayed_warp` full trigger dispatch (<= 300L).               *)
From Coq Require Import Bool ZArith List Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Integers Floats Maps AST Values Memdata Memory
  Globalenvs Events Linking Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require
  mario object_list_processor save_file surface_collision area
  level_update game_init debug audio_external sound_init ingame_menu camera.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopInit70 OpTopROTables70 OpTopMarioGeoInputsA OpTopMarioGeoInputsB OpTopSave40NoBlk70 OpTopLvlInitFull70A OpTopLvlInitFull70B OpTopLvlInitFull70C OpTopLvlInitFull70D OpTopLvlInitFull70E OpTopLvlInitFull70F OpTopLvlInitFull70G OpTopLvlInitFull70H OpTopLvlInitFull70I OpTopLvlInitFull70J OpTopLvlInitFull70K OpTopLvlInitFull70L OpUnified0xAInvariant OpTopActionClosureRawA OpSaveFileRestA.
Local Open Scope Z_scope.
Local Opaque level_update.prog area.prog audio_external.prog sound_init.prog
  ingame_menu.prog save_file.prog camera.prog prog_comp_env.
Module LU := level_update. Module AR := area. Module AE := audio_external.
Module SI := sound_init. Module IM := ingame_menu. Module SF := save_file.

(* 1. Local Helpers *)
Ltac l2_bv H :=
  cbn [Cop.bool_val Cop.classify_bool typeof tint tuchar tshort tschar tuint Archi.ptr64 Int.eq Int.one Int.zero Val.of_bool] in H;
  inv H.
Ltac l2_if H :=
  repeat (first [ change (Int.eq Int.one Int.zero) with false in H
                | change (Int.eq Int.zero Int.zero) with true in H
                | change (Int.eq (Int.repr 1) Int.zero) with false in H
                | change (Int.eq (Int.repr 0) Int.zero) with true in H ]; cbn [negb] in H; cbn iota in H);
  cbn [negb] in H; cbn iota in H.
Ltac l2_inv_fn Hfc :=
  inv Hfc; match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body fn_return bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end;
  match goal with Hfr : Mem.free_list _ (blocks_of_env _ _) = Some _ |- _ =>
    unfold blocks_of_env, empty_env in Hfr; cbn in Hfr; inv Hfr end.
Ltac l2_call_res Hc Sfn Hfp :=
  inv Hc;
  match goal with He : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ =>
    eapply lu_ev_fn in He; [| exact Sfn | do 3 eexists; reflexivity]; subst end;
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hf;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|?]; [| congruence];
    rewrite Hfp in Hf; inv Hf end;
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
Lemma l2_pure_exec : forall (ge : genv) e le m s t le' m' o,
  k_pure_ok s = true -> exec_stmt function_entry2 ge e le m s t le' m' o -> o = Out_normal.
Proof.
  intros ge e le m s t le' m' o Hk Hex.
  induction Hex; cbn [k_pure_ok] in Hk; try discriminate Hk; try reflexivity;
    apply andb_true_iff in Hk as [H1 H2];
    [exact (IHHex2 H2) | exact (IHHex H1) | destruct b; [exact (IHHex H1) | exact (IHHex H2)]].
Qed.
Local Lemma l2_noassign_mem : forall (ge : genv) e le m s t le' m' o,
  (fix na (st : statement) : bool :=
     match st with
     | Sskip | Sset _ _ | Sreturn _ => true
     | Ssequence s1 s2 | Sifthenelse _ s1 s2 => na s1 && na s2
     | _ => false end) s = true ->
  exec_stmt function_entry2 ge e le m s t le' m' o -> t = E0 /\ m' = m.
Proof.
  intros ge e le m s t le' m' o Hk Hex.
  induction Hex; try discriminate Hk; try (split; reflexivity);
    cbn in Hk; apply andb_true_iff in Hk as [H1 H2];
    [destruct (IHHex1 H1) as [-> ->]; destruct (IHHex2 H2) as [-> ->]; split; reflexivity
    | exact (IHHex H1)
    | destruct b; [exact (IHHex H1) | exact (IHHex H2)]].
Qed.
Lemma l2_ev_cmp_int_e : forall (ge : genv) e le m op p t1 n t2 b,
  eval_expr ge e le m (Ebinop op (Etempvar p t1) (Econst_int n t2) tint) b ->
  exists v, le ! p = Some v /\ Cop.sem_binary_operation (genv_cenv ge) op v t1 (Vint n) t2 m = Some b.
Proof.
  intros ge e le m op p t1 n t2 b H; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (v1&v2&H1&H2&Ho).
  apply cl_eval_temp_inv in H1; apply cl_eval_const_int_inv in H2; subst; eauto.
Qed.
Lemma l2_ev_t_ne_null_e : forall (ge : genv) e le m p ty v,
  eval_expr ge e le m (Ebinop One (Etempvar p (tptr ty)) (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint) v ->
  exists vp, le ! p = Some vp /\ (vp = Vint Int.zero -> v = Vint Int.zero) /\ ((exists b o, vp = Vptr b o) -> v = Vint Int.one).
Proof.
  intros ge e le m p ty v H; destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ H) as (v1&v2&H1&H2&Ho).
  apply cl_eval_temp_inv in H1; inv H2; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end.
  match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tint tptr tvoid Archi.ptr64] in Hc; inv Hc end.
  exists v1; split; [exact H1 | split];
  [intros ->; unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr in Ho;
   cbn [Cop.classify_cmp typeof tint tptr tvoid Archi.ptr64 Val.cmpu_bool Val.cmplu_bool Int.eq Val.of_bool] in Ho; inv Ho; reflexivity |].
  intros (b & o & ->); unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.cmp_ptr in Ho;
  cbn [Cop.classify_cmp typeof tint tptr tvoid Archi.ptr64 Val.cmpu_bool Val.cmplu_bool Int.eq Val.of_bool] in Ho;
  match type of Ho with context [if ?c then _ else _] => destruct c; inv Ho; reflexivity end.
Qed.
Lemma l2_ev_gld_e : forall (ge : genv) e le m id ty ch b v,
  e ! id = None -> Genv.find_symbol ge id = Some b -> access_mode ty = By_value ch ->
  eval_expr ge e le m (Evar id ty) v -> Mem.load ch m b 0 = Some v.
Proof.
  intros ge e le m id ty ch b v Heid Hs Ham He; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite Heid in *; discriminate | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try rewrite Ham in *; try discriminate; match goal with Hm : Mem.load _ _ _ _ = Some _ |- _ => rewrite Ptrofs.unsigned_zero in Hm; match goal with E : By_value _ = By_value _ |- _ => inv E end; exact Hm end end.
Qed.
Lemma l2_ev_fn_e : forall (ge : genv) e le m id ty b vf,
  e ! id = None -> Genv.find_symbol ge id = Some b -> (exists ps r cc, ty = Tfunction ps r cc) ->
  eval_expr ge e le m (Evar id ty) vf -> vf = Vptr b Ptrofs.zero.
Proof.
  intros ge e le m id ty b vf Heid Hs (ps&r&cc&->) He; inv He;
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl; [rewrite Heid in *; discriminate | match goal with H2 : Genv.find_symbol _ _ = _ |- _ => rewrite Hs in H2; inv H2 end] end;
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd; cbn in *; try discriminate; reflexivity end.
Qed.
Lemma l2_ld_pf_e : forall (ge : genv) e le m p sid pty fty fld ch co fofs b o0 v,
  (genv_cenv ge) ! sid = Some co -> co_su co = Struct ->
  field_offset (genv_cenv ge) fld (co_members co) = OK (fofs, Full) -> access_mode fty = By_value ch ->
  le ! p = Some (Vptr b o0) ->
  eval_expr ge e le m (Efield (Ederef (Etempvar p pty) (Tstruct sid noattr)) fld fty) v ->
  Mem.load ch m b (Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr fofs))) = Some v.
Proof.
  intros ge e le m p sid pty fty fld ch co fofs b o0 v Hco Hsu Hfo Ham Hp He.
  inv He; eapply cl_eval_field_struct_lval_inv in H; [| reflexivity | exact Hco | exact Hsu | exact Hfo].
  destruct H as (oa & Ha & -> & ->); inv Ha; inv H; inv H1; cbn [typeof access_mode] in *; try discriminate.
  inv H7; [| inv H]; rewrite Hp in *; match goal with E : Some _ = Some _ |- _ => inv E end.
  inv H0; cbn [typeof] in *; try rewrite Ham in *; try discriminate; inv H; exact H1.
Qed.
Ltac l2_call_res_e Hc Sfn Hfp :=
  inv Hc;
  match goal with He : eval_expr _ _ _ _ (Evar _ (Tfunction _ _ _)) _ |- _ =>
    eapply l2_ev_fn_e in He; [| rewrite PTree.gso by (vm_compute; discriminate); apply PTree.gempty | exact Sfn | do 3 eexists; reflexivity]; subst end;
  match goal with Hf : Genv.find_funct _ _ = Some _ |- _ =>
    cbn [Genv.find_funct] in Hf;
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero) as [_|?]; [| congruence];
    rewrite Hfp in Hf; inv Hf end;
  repeat match goal with Hcf : Cop.classify_fun _ = _ |- _ => cbn [Cop.classify_fun typeof] in Hcf; inv Hcf end;
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl | Hl : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hl end.
Local Lemma l2_gpwn_pure : forall lp (f : LvlUpdFullBlocks) b_gms b_ar o_ar b_pw o_pw b_fl o_fl ft m t m' vp,
  jrb_linked_full_70 lp -> LvlUpdFullBlocksMatch (globalenv lp) f ->
  Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
  Mem.load Mptr m (lb_curarea (fb_lg f)) 0 = Some (Vptr b_ar o_ar) ->
  Mem.load Mptr m b_ar (Ptrofs.unsigned (Ptrofs.add o_ar (Ptrofs.repr 24))) = Some (Vptr b_pw o_pw) ->
  Mem.load Mptr m b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero) ->
  Mem.load Mptr m (fb_bm f) 104 = Some (Vptr b_fl o_fl) ->
  Mem.load Mint16signed m b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) ->
  eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_get_painting_warp_node) nil t m' vp ->
  t = E0 /\ m' = m /\
  (vp = Vint Int.zero \/
   vp = Vptr b_pw (Ptrofs.add o_pw (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.sub ft (Int.repr 211)))))).
Proof.
  intros lp f b_gms b_ar o_ar b_pw o_pw b_fl o_fl ft m t m' vp H70 Hm Sgms Har Hpw Hgms Hfl Hft Hfc.
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70.
  pose proof Hm as ((_&Sdm&Sca&_&_&_&_&_&_&_&_&_&_)&_).
  destruct (l_fo_ok LU.prog lp LU._MarioState LU._floor 104 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (mco&Hmco&Hmsu&Hfflr).
  destruct (l_fo_ok LU.prog lp LU._Surface LU._type 0 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (sco&Hsco&Hssu&Hftyp).
  destruct (l_fo_ok LU.prog lp LU._Area LU._paintingWarpNodes 24 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (aco&Haco&Hasu&Hfpw).
  destruct (l_sz_ok LU.prog lp LU._WarpNode 4 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (wco&Hwco&Hwsz).
  unfold LU.f_get_painting_warp_node in Hfc; l2_inv_fn Hfc.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    let Hna := fresh "Hna" in pose proof Hx as Hna; eapply l2_noassign_mem in Hna; [destruct Hna as [-> ->] | vm_compute; reflexivity] end.
  split; [reflexivity | split; [reflexivity |]].
  set (wres := Vptr b_pw (Ptrofs.add o_pw (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.sub ft (Int.repr 211)))))).
  (* Generic invariant: _warpNode is always NULL or wres, and _paintingIndex stays ft - 211 *)
  set (Inv := fun (le : temp_env) =>
    (le ! LU._warpNode = Some (Vint Int.zero) \/ le ! LU._warpNode = Some wres) /\
    le ! LU._paintingIndex = Some (Vint (Int.sub ft (Int.repr 211)))).
  assert (Hwn_pres : forall le0 m0 t0 le1 m_o o0 s,
    Inv le0 ->
    (s = Sset LU._t'2 (Ecast (Ebinop Olt (Etempvar LU._paintingIndex tint) (Econst_int (Int.repr 45) tint) tint) tbool) \/
     s = Sset LU._t'2 (Econst_int (Int.repr 0) tint) \/
     s = Sset LU._t'1 (Econst_int (Int.repr 1) tint) \/
     s = Ssequence (Sset LU._t'5 (Evar LU._gMarioState (tptr (Tstruct LU._MarioState noattr))))
           (Ssequence (Sset LU._t'6 (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar LU._t'5 (tptr (Tstruct LU._MarioState noattr))) (Tstruct LU._MarioState noattr)) LU._pos (tarray tfloat 3)) (Econst_int (Int.repr 1) tint) (tptr tfloat)) tfloat))
             (Ssequence (Sset LU._t'7 (Evar LU._gMarioState (tptr (Tstruct LU._MarioState noattr))))
               (Ssequence (Sset LU._t'8 (Efield (Ederef (Etempvar LU._t'7 (tptr (Tstruct LU._MarioState noattr))) (Tstruct LU._MarioState noattr)) LU._floorHeight tfloat))
                 (Sset LU._t'1 (Ecast (Ebinop Olt (Ebinop Osub (Etempvar LU._t'6 tfloat) (Etempvar LU._t'8 tfloat) tfloat) (Econst_single (Float32.of_bits (Int.repr 1117782016)) tfloat) tint) tbool)))))) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 s t0 le1 m_o o0 ->
    o0 = Out_normal /\ m_o = m0 /\ Inv le1).
  { intros le0 m0 t0 le1 m_o o0 s [Hw0 Hpi0] Hs Hx;
    destruct Hs as [-> | [-> | [-> | ->]]];
      try (inv Hx; split; [reflexivity | split; [reflexivity | split;
        [rewrite PTree.gso by (vm_compute; discriminate); exact Hw0
        | rewrite PTree.gso by (vm_compute; discriminate); exact Hpi0]]]).
    repeat (match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ =>
      inv Hq; [| match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht; contradiction end] end);
    repeat match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht end;
    split; [reflexivity | split; [reflexivity | split;
      [do 5 (rewrite PTree.gso; [| vm_compute; discriminate]); exact Hw0
      | do 5 (rewrite PTree.gso; [| vm_compute; discriminate]); exact Hpi0]]]. }
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._warpNode _) _) _ _ _ _ |- _ =>
    inv Hx; [| match goal with Ha : exec_stmt _ _ _ _ _ (Sset LU._warpNode _) _ _ _ _ |- _ => inv Ha; contradiction end] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset LU._warpNode _) _ _ _ _ |- _ =>
    inv Hs; match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hi : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply cl_eval_const_int_inv in Hi; subst end;
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof Archi.ptr64] in Hc; inv Hc end end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'9 _) _) _) _ _ _ _ |- _ =>
    inv Hx; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'9 _) _) _ _ _ _ |- _ => eapply l2_pure_exec in Hc; [contradiction | reflexivity] end] end.
  match goal with H9 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'9 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H9) as (?&?&Heg&H10&_) end.
  eapply lu_ev_gld in Heg; [| exact Sgms | reflexivity]; rewrite Hgms in Heg; inv Heg.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H10) as (?&?&Hef&H11&_);
  eapply l_ld_pf in Hef; [| exact Hmco | exact Hmsu | exact Hfflr | reflexivity | rewrite PTree.gss; reflexivity];
  rewrite Ptrofs.add_zero_l in Hef; change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hef; rewrite Hfl in Hef; inv Hef.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H11) as (?&?&Het&Hpi&_);
  eapply l_ld_pf in Het; [| exact Hsco | exact Hssu | exact Hftyp | reflexivity | rewrite PTree.gss; reflexivity];
  rewrite Ptrofs.add_zero, Hft in Het; inv Het; inv Hpi.
  match goal with Ho : eval_expr _ _ _ _ (Ebinop Osub _ _ _) _ |- _ =>
    destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Ho) as (?&?&Ht&Hc&Hso);
    apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht;
    apply cl_eval_const_int_inv in Hc; subst;
    unfold Cop.sem_binary_operation, Cop.sem_sub, Cop.sem_binarith, Cop.sem_cast in Hso;
    cbn [Cop.classify_sub Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tshort tint Archi.ptr64] in Hso; inv Hso end.
  match goal with Hx : exec_stmt _ _ _ ?le_cur _ (Ssequence (Ssequence _ _) (Sreturn _)) _ _ _ _ |- _ =>
    assert (Hinv0 : Inv le_cur) by
      (split; [left; do 4 (rewrite PTree.gso; [| vm_compute; discriminate]); rewrite PTree.gss; reflexivity | rewrite PTree.gss; reflexivity]) end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) (Sreturn _)) _ _ _ _ |- _ =>
    inv Hx; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => eapply l2_pure_exec in Hc; [contradiction | reflexivity] end] end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hx; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => eapply l2_pure_exec in Hc; [contradiction | reflexivity] end] end.
  match goal with Hi : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Oge _ _ _) _ _) _ ?le1 _ _ |- _ =>
    inv Hi; match goal with Hs : exec_stmt _ _ _ _ _ (if ?bb then _ else _) _ _ _ _ |- _ =>
      destruct bb; cbn iota in Hs;
      [destruct (Hwn_pres _ _ _ _ _ _ _ Hinv0 (or_introl eq_refl) Hs) as [_ [-> Hinv_m]]
      | destruct (Hwn_pres _ _ _ _ _ _ _ Hinv0 (or_intror (or_introl eq_refl)) Hs) as [_ [-> Hinv_m]]] end end.
  all: match goal with Hi2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'2 _) _ _) _ _ _ _ |- _ =>
    inv Hi2; match goal with Hs2 : exec_stmt _ _ _ _ _ (if ?bb2 then _ else _) _ _ _ _ |- _ =>
      destruct bb2; cbn iota in Hs2 end end.
  all: try (match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end;
    match goal with Ho : outcome_result_value (Out_return _) _ _ _ |- _ => inv Ho end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ =>
      apply cl_eval_temp_inv in Ht; destruct Hinv_m as [[Ew|Ew] _]; rewrite Ew in Ht; inv Ht;
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tptr Archi.ptr64] in Hc; inv Hc end; [left | right]; reflexivity end).
  all: match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Sifthenelse _ _ _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inv Hc; match goal with Hs' : exec_stmt _ _ _ _ _ (if ?b' then _ else _) _ _ _ _ |- _ =>
        destruct b'; cbn iota in Hs';
        [destruct (Hwn_pres _ _ _ _ _ _ _ Hinv_m (or_intror (or_intror (or_introl eq_refl))) Hs') as [Ho' _]
        | destruct (Hwn_pres _ _ _ _ _ _ _ Hinv_m (or_intror (or_intror (or_intror eq_refl))) Hs') as [Ho' _]];
        congruence end end] end.
  all: match goal with Hi3 : exec_stmt _ _ _ _ _ (Sifthenelse (Ebinop Olt _ _ _) _ _) _ _ _ _ |- _ =>
    inv Hi3; match goal with Hs3 : exec_stmt _ _ _ _ _ (if ?bb3 then _ else _) _ _ _ _ |- _ =>
      destruct bb3; cbn iota in Hs3;
      [destruct (Hwn_pres _ _ _ _ _ _ _ Hinv_m (or_intror (or_intror (or_introl eq_refl))) Hs3) as [_ [-> Hinv_m2]]
      | destruct (Hwn_pres _ _ _ _ _ _ _ Hinv_m (or_intror (or_intror (or_intror eq_refl))) Hs3) as [_ [-> Hinv_m2]]] end end.
  all: match goal with Hi4 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'1 _) _ _) _ _ _ _ |- _ =>
    inv Hi4; match goal with Hs4 : exec_stmt _ _ _ _ _ (if ?bb4 then _ else _) _ _ _ _ |- _ =>
      destruct bb4; cbn iota in Hs4 end end.
  all: try (match goal with Hsk : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hsk end;
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end;
    match goal with Ho : outcome_result_value (Out_return _) _ _ _ |- _ => inv Ho end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ =>
      apply cl_eval_temp_inv in Ht; destruct Hinv_m2 as [[Ew|Ew] _]; rewrite Ew in Ht; inv Ht;
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tptr Archi.ptr64] in Hc; inv Hc end; [left | right]; reflexivity end).
  all: match goal with Hw : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'3 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hw) as (?&?&Hea&H4&_) end;
    eapply lu_ev_gld in Hea; [| exact Sca | reflexivity]; rewrite Har in Hea; inv Hea;
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H4) as (?&?&Hepw&Hsw&_);
    eapply l_ld_pf in Hepw; [| exact Haco | exact Hasu | exact Hfpw | reflexivity | rewrite PTree.gss; reflexivity];
    rewrite Hpw in Hepw; inv Hepw; inv Hsw;
    match goal with Ha : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Ha) as (?&?&Hvp&Hvi&Hao);
      apply cl_eval_temp_inv in Hvp; rewrite PTree.gss in Hvp; inv Hvp;
      apply cl_eval_temp_inv in Hvi; do 2 (rewrite PTree.gso in Hvi; [| vm_compute; discriminate]);
      rewrite (proj2 Hinv_m2) in Hvi; inv Hvi end;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_int, Cop.classify_add, typeconv, remove_attributes, change_attributes in Hao;
    cbn [typeof tptr tint noattr Archi.ptr64 ptrofs_of_int] in Hao; cbn iota in Hao;
    cbn [sizeof] in Hao; rewrite Hwco, Hwsz in Hao; inv Hao;
    match goal with Hr : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hr end;
    match goal with Ho : outcome_result_value (Out_return _) _ _ _ |- _ => inv Ho end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._warpNode _) _ |- _ =>
      apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tptr Archi.ptr64] in Hc; inv Hc end;
    right; reflexivity.
Qed.

(* 2. `initiate_painting_warp` — 4 Idle Branches + Intangible Sound *)
Definition ipw_idle_or_intangible_cond (lp : Clight.program) (f : LvlUpdFullBlocks) (b_gms : block) (m : mem) : Prop :=
  exists b_ar o_ar,
    Mem.load Mptr m (lb_curarea (fb_lg f)) 0 = Some (Vptr b_ar o_ar) /\
    (Mem.load Mptr m b_ar (Ptrofs.unsigned (Ptrofs.add o_ar (Ptrofs.repr 24))) = Some (Vint Int.zero) \/
     (exists b_pw o_pw,
        Mem.load Mptr m b_ar (Ptrofs.unsigned (Ptrofs.add o_ar (Ptrofs.repr 24))) = Some (Vptr b_pw o_pw) /\
        Mem.load Mptr m b_gms 0 = Some (Vptr (fb_bm f) Ptrofs.zero) /\
        (Mem.load Mptr m (fb_bm f) 104 = Some (Vint Int.zero) \/
         (exists b_fl o_fl ft act,
            Mem.load Mptr m (fb_bm f) 104 = Some (Vptr b_fl o_fl) /\
            Mem.load Mint16signed m b_fl (Ptrofs.unsigned o_fl) = Some (Vint ft) /\
            Mem.load Mint32 m (fb_bm f) 12 = Some (Vint act) /\
            (Int.eq (Int.and act (Int.shl Int.one (Int.repr 12))) Int.zero = false \/
             Mem.load Mint8unsigned m b_pw
               (Ptrofs.unsigned (Ptrofs.add o_pw (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.sub ft (Int.repr 211))))))
               = Some (Vint Int.zero)))))).

Theorem op_full70_initiate_painting_warp_preserves :
  forall lp (f : LvlUpdFullBlocks) b_gms m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) (fb_save f) (fb_bm f) (fb_pool f) ->
    LvlUpdFullBlocksMatch (globalenv lp) f -> Genv.find_symbol (globalenv lp) LU._gMarioState = Some b_gms ->
    (forall b o, lu_fb_W f b o -> Mem.valid_block m b) -> LvlUpdFullInv f m ->
    ipw_idle_or_intangible_cond lp f b_gms m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal LU.f_initiate_painting_warp) nil t m' vr ->
    LvlUpdFullInv f m' /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m' b).
Proof.
  intros lp f b_gms m t m' vr H70 Habi Hm Sgms Hv Hfi Hcond Hfc.
  assert (LO_lu : linkorder LU.prog lp) by h_lo H70; assert (LO_si : linkorder SI.prog lp) by h_lo H70.
  pose proof Hm as ((_&Sdm&Sca&_&_&_&_&_&_&_&_&_&_)&_).
  pose proof (lu_fb_W_disj (globalenv lp) f lu_ext_av Hm lu_ext_av_notin_protected) as Hgd.
  destruct (l_fo_ok LU.prog lp LU._Area LU._paintingWarpNodes 24 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (aco&Haco&Hasu&Hfpw).
  destruct (l_fo_ok LU.prog lp LU._MarioState LU._floor 104 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (mco&Hmco&Hmsu&Hfflr).
  destruct (l_fo_ok LU.prog lp LU._MarioState LU._action 12 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (mco2&Hmco2&Hmsu2&Hfact).
  destruct (l_fo_ok LU.prog lp LU._WarpNode LU._id 0 LO_lu ltac:(vm_cast_no_check (eq_refl true))) as (wco&Hwco&Hwsu&Hwid).
  destruct (linkorder_resolves_internal lp LU.prog LU._get_painting_warp_node LU.f_get_painting_warp_node LO_lu ltac:(vm_compute; reflexivity)) as [bgp [Sgp Hfgp]].
  destruct (lo_resolves_symbol SI.prog lp SI._play_painting_eject_sound (Gfun (Internal SI.f_play_painting_eject_sound)) LO_si ltac:(vm_compute; reflexivity)) as [bppe Sppe].
  assert (Hfppe : Genv.find_funct_ptr (globalenv lp) bppe = Some (Internal SI.f_play_painting_eject_sound))
    by exact (tmi_linkorder_fun SI.prog lp SI._play_painting_eject_sound SI.f_play_painting_eject_sound LO_si ltac:(vm_compute; reflexivity) bppe Sppe).
  unfold LU.f_initiate_painting_warp in Hfc; inv Hfc;
  match goal with Hfe : function_entry2 _ _ _ _ _ _ _ |- _ => inv Hfe end;
  cbn [fn_vars fn_params fn_temps fn_body bind_parameter_temps create_undef_temps] in *;
  match goal with Hav : alloc_variables _ _ _ ((LU._warpNode, _) :: nil) _ _ |- _ => inv Hav end;
  match goal with Hav : alloc_variables _ _ _ nil _ _ |- _ => inv Hav end;
  match goal with Hbp : Some _ = Some _ |- _ => inv Hbp end.
  match goal with Hal : Mem.alloc _ _ _ = (m1, b1) |- _ => rename Hal into Halloc end;
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => rename Hfr into Hfree end.
  assert (Hb1_nw : ~ lu_fb_W f b1 0) by (intro Hw; exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc (Hv b1 0 Hw))).
  assert (Hfl_in : forall b lo hi, In (b, lo, hi) (blocks_of_env (globalenv lp) (PTree.set LU._warpNode (b1, Tstruct LU._WarpNode noattr) empty_env)) -> b = b1).
  { intros b lo hi Hin; unfold blocks_of_env in Hin; apply list_in_map_inv in Hin as [[id [b' ty]] [Heq Hin]].
    apply PTree.elements_complete in Hin; rewrite PTree.gsspec in Hin; destruct (peq id LU._warpNode);
      [inv Hin; inv Heq; reflexivity | unfold empty_env in Hin; rewrite PTree.gempty in Hin; discriminate]. }
  assert (Hu_al : Mem.unchanged_on (lu_fb_W f) m m1) by (eapply Mem.alloc_unchanged_on; exact Halloc).
  assert (Hfree_ok : forall m0, (forall b o, lu_fb_W f b o -> Mem.valid_block m0 b) -> LvlUpdFullInv f m0 ->
    forall m_end, Mem.free_list m0 (blocks_of_env (globalenv lp) (PTree.set LU._warpNode (b1, Tstruct LU._WarpNode noattr) empty_env)) = Some m_end ->
    LvlUpdFullInv f m_end /\ (forall b o, lu_fb_W f b o -> Mem.valid_block m_end b)).
  { intros m0 Hv0 Hfi0 m_end Hfr.
    assert (Hfl_u : forall l ma mb, (forall b lo hi, In (b, lo, hi) l -> b = b1) ->
      Mem.free_list ma l = Some mb -> Mem.unchanged_on (lu_fb_W f) ma mb /\ (forall b0, spec_mem_no_blk b0 ma -> spec_mem_no_blk b0 mb)).
    { induction l as [|[[b lo] hi] l IH]; intros ma mb Hin Hf; cbn in Hf;
        [inv Hf; split; [exact (cl_unch_refl _ _) | intros ? Hx; exact Hx] |].
      destruct (Mem.free ma b lo hi) as [mc|] eqn:Efr; [| discriminate Hf].
      specialize (IH mc mb (fun b' l' h' H' => Hin b' l' h' (or_intror H')) Hf) as [Hu2 Hnb2].
      pose proof (Hin b lo hi (or_introl eq_refl)) as ->.
      split; [eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Efr | intros i _ Hw; exact (Hb1_nw Hw)] | exact Hu2]
             | intros b0 Hb0; exact (Hnb2 b0 (osr_mem_free_no_blk _ _ _ _ _ _ Hb0 Efr))]. }
    destruct (Hfl_u _ m0 m_end Hfl_in Hfr) as [Hu Hnb_f].
    destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi0)) as (N1&N2&N3&N4).
    destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi0)) as (V1&V2&V3&V4).
    assert (Hnb' : spec_mem_no_blk (lb_dbgtxt (fb_lg f)) m_end /\ spec_mem_no_blk (lb_dbgsel (fb_lg f)) m_end /\
                   spec_mem_no_blk (lb_cred (fb_lg f)) m_end /\ spec_mem_no_blk (lb_demo (fb_lg f)) m_end)
      by (exact (conj (Hnb_f _ N1) (conj (Hnb_f _ N2) (conj (Hnb_f _ N3) (Hnb_f _ N4))))).
    assert (Hvb' : Mem.valid_block m_end (lb_dbgtxt (fb_lg f)) /\ Mem.valid_block m_end (lb_dbgsel (fb_lg f)) /\
                   Mem.valid_block m_end (lb_cred (fb_lg f)) /\ Mem.valid_block m_end (lb_demo (fb_lg f)))
      by (exact (conj (Plt_Ple_trans _ _ _ V1 (Mem.unchanged_on_nextblock _ _ _ Hu))
                (conj (Plt_Ple_trans _ _ _ V2 (Mem.unchanged_on_nextblock _ _ _ Hu))
                (conj (Plt_Ple_trans _ _ _ V3 (Mem.unchanged_on_nextblock _ _ _ Hu))
                      (Plt_Ple_trans _ _ _ V4 (Mem.unchanged_on_nextblock _ _ _ Hu)))))).
    exact (conj (lu_unch_preserves_full f m0 m_end (lu_ext_of_unch f m0 m_end (lu_fb_W f) (fun _ _ H => or_introl H) Hu Hvb' Hnb' (lfi_ext _ _ Hfi0)) Hu (Hv0 (fb_crs f) 0 ltac:(h_in_prot)) (Hv0 (fb_area f) 0 ltac:(h_in_prot)) Hfi0) (f_val_unch f _ _ _ Hv0 Hu)). }
  assert (Hfi1 : LvlUpdFullInv f m1).
  { destruct (lui_z4_nb _ _ _ _ (lfi_ext _ _ Hfi)) as (N1&N2&N3&N4).
    destruct (lui_z4_vb _ _ _ _ (lfi_ext _ _ Hfi)) as (V1&V2&V3&V4).
    exact (lu_unch_preserves_full f m m1
      (lu_ext_of_unch f m m1 (lu_fb_W f) (fun _ _ H => or_introl H) Hu_al
        (conj (Plt_Ple_trans _ _ _ V1 (Mem.unchanged_on_nextblock _ _ _ Hu_al))
          (conj (Plt_Ple_trans _ _ _ V2 (Mem.unchanged_on_nextblock _ _ _ Hu_al))
            (conj (Plt_Ple_trans _ _ _ V3 (Mem.unchanged_on_nextblock _ _ _ Hu_al))
                  (Plt_Ple_trans _ _ _ V4 (Mem.unchanged_on_nextblock _ _ _ Hu_al)))))
        (conj (osr_mem_alloc_no_blk _ _ _ _ _ _ N1 Halloc)
          (conj (osr_mem_alloc_no_blk _ _ _ _ _ _ N2 Halloc)
            (conj (osr_mem_alloc_no_blk _ _ _ _ _ _ N3 Halloc)
                  (osr_mem_alloc_no_blk _ _ _ _ _ _ N4 Halloc))))
        (lfi_ext _ _ Hfi)) Hu_al (Hv (fb_crs f) 0 ltac:(h_in_prot)) (Hv (fb_area f) 0 ltac:(h_in_prot)) Hfi). }
  pose proof (f_val_unch f _ _ _ Hv Hu_al) as Hv1.
  assert (Hld_al : forall ch b o v, Mem.load ch m b o = Some v -> Mem.load ch m1 b o = Some v)
    by (intros; eapply Mem.load_alloc_other; [exact Halloc | assumption]).
  destruct Hcond as (b_ar & o_ar & Har & Hrest).
  match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset LU._t'17 _) _) _) _ _ _ _ |- _ =>
    inv Hsq; [| exfalso; match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'17 _) _) _ _ _ _ |- _ =>
      eapply l2_pure_exec in Hc; [contradiction | reflexivity] end] end.
  match goal with H17 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'17 _) _) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H17) as (va0&?&Hea&H18&_) end.
  eapply l2_ev_gld_e in Hea; [| rewrite PTree.gso by (vm_compute; discriminate); apply PTree.gempty | exact Sca | reflexivity]; rewrite (Hld_al _ _ _ _ Har) in Hea; inv Hea.
  destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H18) as (vpw&?&Hepw&Hif1&_).
  eapply l2_ld_pf_e in Hepw; [| exact Haco | exact Hasu | exact Hfpw | reflexivity | rewrite PTree.gss; reflexivity].
  destruct Hrest as [Hpw0 | (b_pw&o_pw&Hpwp&Hgms&Hrest2)].
  - (* Branch 1: paintingWarpNodes = NULL *)
    rewrite (Hld_al _ _ _ _ Hpw0) in Hepw; inv Hepw; inv Hif1.
    match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ He) as (vp&Hp&Hz&_) end.
    rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in *.
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
    match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
    match goal with Hi : eval_expr _ _ _ _ (match _ with _ => _ end) _ |- _ => l2_if Hi; apply cl_eval_const_int_inv in Hi; subst end.
    match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
    match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
    exact (Hfree_ok _ Hv1 Hfi1 m' Hfree).
  - (* paintingWarpNodes <> NULL *)
    rewrite (Hld_al _ _ _ _ Hpwp) in Hepw; inv Hepw; inv Hif1.
    match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ He) as (vp&Hp&_&Hnz) end.
    rewrite PTree.gss in Hp; inv Hp; specialize (Hnz (ex_intro _ b_pw (ex_intro _ o_pw eq_refl))); rewrite Hnz in *.
    match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
    match goal with H19 : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if H19 end.
    match goal with H19 : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'19 _) _) _ _ _ _ |- _ =>
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H19) as (vg&?&Heg&H20&_) end.
    eapply l2_ev_gld_e in Heg; [| rewrite PTree.gso by (vm_compute; discriminate); apply PTree.gempty | exact Sgms | reflexivity]; rewrite (Hld_al _ _ _ _ Hgms) in Heg; inv Heg.
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H20) as (vfl&?&Hefl&Ht3&_).
    eapply l2_ld_pf_e in Hefl; [| exact Hmco | exact Hmsu | exact Hfflr | reflexivity | rewrite PTree.gss; reflexivity].
    rewrite Ptrofs.add_zero_l in Hefl; change (Ptrofs.unsigned (Ptrofs.repr 104)) with 104 in Hefl.
    destruct Hrest2 as [Hfl0 | (b_fl&o_fl&ft&act&Hflp&Hft&Hact&Hact_or_id)].
    + (* Branch 2: floor = NULL *)
      rewrite (Hld_al _ _ _ _ Hfl0) in Hefl; inv Hefl; inv Ht3.
      match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ Hn) as (vp&Hp&Hz&_) end.
      rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in *.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64 Int.eq Int.zero] in Hc; inv Hc end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
      match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
      exact (Hfree_ok _ Hv1 Hfi1 m' Hfree).
    + (* Branches 3, 4, 5: floor <> NULL *)
      rewrite (Hld_al _ _ _ _ Hflp) in Hefl; inv Hefl; inv Ht3.
      match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv He; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end.
      match goal with Hn : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ Hn) as (vp&Hp&_&Hnz2) end.
      rewrite PTree.gss in Hp; inv Hp; specialize (Hnz2 (ex_intro _ b_fl (ex_intro _ o_fl eq_refl))); rewrite Hnz2 in *.
      match goal with Hc : Cop.sem_cast _ _ _ _ = Some _ |- _ => cbn [Cop.sem_cast Cop.classify_cast typeof tbool tint Archi.ptr64 Int.eq Int.one Int.zero] in Hc; inv Hc end.
      match goal with Hif2 : exec_stmt _ _ _ _ _ (Sifthenelse (Etempvar LU._t'3 _) _ _) _ _ _ _ |- _ => inv Hif2 end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'3 _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end.
      match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
      match goal with Hbd : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hbd end.
      match goal with Hsq : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Scall (Some LU._t'1) _ _) _) _) _ _ _ _ |- _ =>
        eapply lu_seq_n in Hsq; [| intros ? ? ? ? Hs; inv Hs; [| match goal with Hc : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv Hc; contradiction end]; match goal with Ht : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Ht; reflexivity end];
        destruct Hsq as (?&?&?&mgp&Hgps&Hifp&_) end.
      eapply lu_seq_n in Hgps; [| intros ? ? ? ? Hs; inv Hs; reflexivity]; destruct Hgps as (?&?&?&mgp0&Hcall&Hsetp&_).
      l2_call_res_e Hcall Sgp Hfgp.
      match goal with Hf0 : eval_funcall _ _ _ (Internal LU.f_get_painting_warp_node) nil _ mgp0 ?vp |- _ =>
        destruct (l2_gpwn_pure lp f b_gms b_ar o_ar b_pw o_pw b_fl o_fl ft _ _ mgp0 vp H70 Hm Sgms
                    (Hld_al _ _ _ _ Har) (Hld_al _ _ _ _ Hpwp) (Hld_al _ _ _ _ Hgms) (Hld_al _ _ _ _ Hflp) (Hld_al _ _ _ _ Hft) Hf0)
          as [-> [-> Hvp_res]] end.
      match goal with Hsp : exec_stmt _ _ _ _ _ (Sset LU._pWarpNode _) _ _ _ _ |- _ => inv Hsp end.
      match goal with Ht : eval_expr _ _ _ _ (Etempvar LU._t'1 _) _ |- _ => apply cl_eval_temp_inv in Ht; cbn [set_opttemp] in Ht; rewrite PTree.gss in Ht; inv Ht end.
      inv Hifp.
      destruct Hvp_res as [-> | ->].
      * (* Branch 3: get_painting_warp_node = NULL *)
        match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ He) as (vp&Hp&Hz&_) end.
        rewrite PTree.gss in Hp; inv Hp; rewrite (Hz eq_refl) in *.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
        match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
        exact (Hfree_ok _ Hv1 Hfi1 m' Hfree).
      * (* Branches 4 & 5: pWarpNode <> NULL *)
        set (o_wn := Ptrofs.add o_pw (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.sub ft (Int.repr 211))))).
        match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_t_ne_null_e _ _ _ _ _ _ _ He) as (vp&Hp&_&Hnz3) end.
        rewrite PTree.gss in Hp; inv Hp; specialize (Hnz3 (ex_intro _ b_pw (ex_intro _ o_wn eq_refl))); rewrite Hnz3 in *.
        match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
        match goal with H4s : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
          l2_if H4s; destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H4s) as (vg2&?&Heg2&H5s&_) end.
        eapply l2_ev_gld_e in Heg2; [| rewrite PTree.gso by (vm_compute; discriminate); apply PTree.gempty | exact Sgms | reflexivity]; rewrite (Hld_al _ _ _ _ Hgms) in Heg2; inv Heg2.
        destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H5s) as (vac&?&Heac&Hif_a&_).
        eapply l2_ld_pf_e in Heac; [| exact Hmco2 | exact Hmsu2 | exact Hfact | reflexivity | rewrite PTree.gss; reflexivity].
        rewrite Ptrofs.add_zero_l in Heac; change (Ptrofs.unsigned (Ptrofs.repr 12)) with 12 in Heac.
        rewrite (Hld_al _ _ _ _ Hact) in Heac; inv Heac; inv Hif_a.
        match goal with He : eval_expr _ _ _ _ (Ebinop Oand _ _ _) _ |- _ =>
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ He) as (?&?&Ht&Hs&Ho);
          apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht;
          destruct (cl_eval_binop_inv _ _ _ _ _ _ _ _ _ Hs) as (?&?&H1a&H2a&Hsh);
          apply cl_eval_const_int_inv in H1a; apply cl_eval_const_int_inv in H2a; subst;
          unfold Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shift in Hsh;
          cbn [Cop.classify_shift typeof tint] in Hsh;
          change (Int.ltu (Int.repr 12) Int.iwordsize) with true in Hsh; cbn iota in Hsh; inv Hsh;
          unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, Cop.sem_cast in Ho;
          cbn [Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tuint tint Archi.ptr64] in Ho; inv Ho end.
        destruct Hact_or_id as [Hint | Hid0].
        -- (* Branch 4: intangible -> play_painting_eject_sound *)
           match goal with Hbv : Cop.bool_val _ _ _ = Some _ |- _ => rename Hbv into Hb_i end.
           simpl in Hb_i. unfold Cop.bool_val, Cop.classify_bool in Hb_i; cbn in Hb_i.
           change (Int.repr 1) with Int.one in Hb_i. rewrite Hint in Hb_i. inv Hb_i.
           match goal with Hcs : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => l2_call_res_e Hcs Sppe Hfppe end.
           match goal with Hf0 : eval_funcall _ _ ?ma (Internal SI.f_play_painting_eject_sound) nil _ ?m_pe _ |- _ =>
             pose proof (op_full70_leaf_ext_frames lp (lu_fb_W f) H70 Hgd _ _ _ _ _ Hv1 (or_intror (or_intror (or_introl Hf0)))) as Hu;
             destruct (l_inv_unch_full lp f ma m_pe bppe _ nil _ _ H70 Habi Hm Hfppe (Forall_nil _) Hv1 Hfi1 Hu Hf0) as [Hfi2 Hv2] end.
           exact (Hfree_ok _ Hv2 Hfi2 m' Hfree).
        -- (* Branch 5: pWarpNode->id = 0 (intangible still calls play_painting_eject_sound!) *)
           match goal with Hbv : Cop.bool_val _ _ _ = Some ?bb |- _ => destruct bb end.
           { match goal with Hcs : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => l2_call_res_e Hcs Sppe Hfppe end.
             match goal with Hf0 : eval_funcall _ _ ?ma (Internal SI.f_play_painting_eject_sound) nil _ ?m_pe _ |- _ =>
               pose proof (op_full70_leaf_ext_frames lp (lu_fb_W f) H70 Hgd _ _ _ _ _ Hv1 (or_intror (or_intror (or_introl Hf0)))) as Hu;
               destruct (l_inv_unch_full lp f ma m_pe bppe _ nil _ _ H70 Habi Hm Hfppe (Forall_nil _) Hv1 Hfi1 Hu Hf0) as [Hfi2 Hv2] end.
             exact (Hfree_ok _ Hv2 Hfi2 m' Hfree). }
           { match goal with H6s : exec_stmt _ _ _ _ _ (Ssequence (Sset LU._t'6 _) _) _ _ _ _ |- _ =>
               destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ H6s) as (vid&?&Heid&Hif_i&_) end.
             eapply l2_ld_pf_e in Heid; [| exact Hwco | exact Hwsu | exact Hwid | reflexivity |
               do 2 (rewrite PTree.gso; [| vm_compute; discriminate]); rewrite PTree.gss; reflexivity].
             rewrite Ptrofs.add_zero, (Hld_al _ _ _ _ Hid0) in Heid; inv Heid; inv Hif_i.
             match goal with He : eval_expr _ _ _ _ (Ebinop One _ _ _) _ |- _ => destruct (l2_ev_cmp_int_e _ _ _ _ _ _ _ _ _ _ He) as (?&Hx&Ho); rewrite PTree.gss in Hx; inv Hx end.
             unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.sem_cast in Ho;
             cbn [Cop.classify_cmp Cop.classify_binarith Cop.binarith_type Cop.classify_cast typeof tuchar tint Val.cmp_bool Val.of_bool Archi.ptr64] in Ho;
             change (Int.repr 0) with Int.zero in Ho; inv Ho.
             match goal with Hb : Cop.bool_val _ _ _ = Some _ |- _ => l2_bv Hb end.
             match goal with Hs : exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ => l2_if Hs; inv Hs end.
             exact (Hfree_ok _ Hv1 Hfi1 m' Hfree). }
Qed.

