(* OpTopUpdObjFull70L2.v -- Complete 70-TU `ClightBigstep` proofs closing Target 2b: *)
(* `check_{pushable,player,destructive}_object_collision` + `detect_object_collisions`. *)
(* ZERO `Admitted`, ZERO custom axioms. *)
From Coq Require Import Bool ZArith List String Lia PArith.BinPos.
Import ListNotations.
From compcert Require Import Coqlib Errors Maps AST Linking Integers Floats
  Values Events Memory Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor object_collision.
From SM64.Proofs.Generic Require Import SymbolicLinking.
From SM64.Proofs.Generic Require Import OpClightStepTactics.
From SM64.Proofs.Linked Require Import JRBLinkCore JRBLinkFull JRBTopSpec OpTopPartitionAndObjsA OpTopUpdObjFull70A OpTopUpdObjFull70B OpTopUpdObjFull70G OpTopUpdObjFull70J OpTopUpdObjFull70J2 OpTopUpdObjFull70K OpTopUpdObjFull70K2 OpTopUpdObjFull70L.
Local Open Scope Z_scope.

Local Lemma doc_chain_k_to_chain : forall b_pool omobj m sent k b o,
  doc_chain_k b_pool omobj m sent k b o -> doc_chain b_pool omobj m sent b o.
Proof. intros b_pool omobj m sent k b o H; induction H; [apply doc_chain_nil | eapply doc_chain_cons; eassumption]. Qed.

Local Lemma dl2_deref_fun : forall ty m b o v,
  access_mode ty = By_reference -> deref_loc ty m b o Full v -> v = Vptr b o.
Proof. intros ty m b o v Ha Hd; inv Hd; congruence. Qed.

Local Ltac dl2_lk H := repeat first [exact H | rewrite PTree.gso by cl_ident_neq].

Local Ltac dl2_sent_init Hsz Sol Lol Dcf Hwf k :=
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
    dl_seq_no_br Hs end;
  match goal with Hinit : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Evar _ _)) (Sset _ _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hinit) as (? & ? & Heg & Hsc & ->); clear Hinit;
    eapply uo_eval_gvar_load in Heg; [rewrite Lol in Heg; inv Heg | exact Sol | reflexivity]; inv Hsc;
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ =>
      pose proof (doc_node_add_k _ _ _ _ _ k _ Hsz (PTree.gss _ _ _) ltac:(lia) Hb) as E_a; inv E_a end;
    match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end end;
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ _) (Sset _ _)) _) _ _ _ _ |- _ =>
    dl_seq_no_br Hs end;
  match goal with Hhd : exec_stmt _ _ _ _ _ (Ssequence (Sset _ (Efield _ _ _)) (Sset _ _)) _ _ _ _ |- _ =>
    destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hhd) as (? & ? & Hen0 & Hsp0 & ->); clear Hhd;
    eapply dj_obj_next_load in Hen0; [| exact (PTree.gss _ _ _) | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)];
    destruct (proj1 (proj2 (proj2 Hwf)) k ltac:(lia)) as (bf & of_ & Lbf & Hch0);
    match goal with Hn : Mem.load Mptr _ _ (Ptrofs.unsigned _) = _ |- _ =>
      replace (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (104 * k)) (Ptrofs.repr 96))) with (104 * k + 96) in Hn by (vm_compute; reflexivity);
      rewrite Lbf in Hn; inv Hn end; inv Hsp0;
    match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
      inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end] end;
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
    match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ =>
      cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end end;
  match goal with Hch : doc_chain _ _ _ _ _ _ |- _ =>
    destruct (doc_chain_to_k _ _ _ _ _ _ Hch) as [k_len Hk_len] end.

Local Ltac dl2_chain_post :=
  repeat match goal with Hp1 : doc_pool_safe_post ?bp ?bo ?om ?m1 ?m2, Hp2 : doc_pool_safe_post ?bp ?bo ?om ?m2 ?m3 |- _ =>
    let Hp := fresh "Hp" in pose proof (doc_post_trans _ _ _ _ _ _ Hp1 Hp2) as Hp; clear Hp1 Hp2 end.

(* 1. `check_pushable_object_collision` *)
Lemma doc_check_pushable_object_collision_safe :
  forall lp b_save bm b_pool b_ola omobj b_ol m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    b_pool <> b_ol -> Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_check_pushable_object_collision) nil t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol m t m' vr H70 Habi Sol Hne Lol Hwf Hfc.
  destruct (doc_cenv_fields_ex lp H70) as [Dcf _]; destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_collision_in_list object_collision.f_check_collision_in_list (po70_LO_oc lp H70) ltac:(vm_compute; reflexivity)) as (bcil & Scil & Fcil).
  inv_fn_no_vars Hfc object_collision.f_check_pushable_object_collision.
  dl2_sent_init Hsz Sol Lol Dcf Hwf 5.
  assert (Hloop : forall k0 b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (b_ola, Ptrofs.repr 520) k0 b_c o_c -> doc_mem_wf b_pool b_ola omobj m_c ->
    Mem.load Mptr m_c b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    le_c ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 520)) -> le_c ! object_collision._sp18 = Some (Vptr b_c o_c) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c
      (match object_collision.f_check_pushable_object_collision.(fn_body) with Ssequence _ (Ssequence _ w) => w | _ => Sskip end) t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m_c m_f).
  { induction k0 as [| k0 IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hchk Hwf_c Lol_c Hc_lk Hb_lk Hw;
      cbn [object_collision.f_check_pushable_object_collision fn_body] in Hw; apply doc_swhile_inv in Hw;
      [inv Hchk | inversion Hchk as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - cbn [fst snd] in *; destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hb_lk Hc_lk Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & ttail & leb & mb & ob & _ & _ & Hbd & Hdisp)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)]; [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      eapply doc_call_cil_head with (k := 5) in Hbd; [destruct Hbd as (le1 & m1_ & Hp_b & Lol1 & Hkp1 & Hs_adv) | exact H70 | exact Habi | exact Dcf | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | exact Hal | exact Hwf_c | exact Lol_c | exact Lnext | exact (doc_chain_k_to_chain _ _ _ _ _ _ _ Hch_r) | exact Hb_lk | exact Hc_lk].
      assert (Hsp18 : le1 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp1 by cl_ident_neq; exact Hb_lk).
      assert (Hsp1C : le1 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 520))) by (rewrite Hkp1 by cl_ident_neq; exact Hc_lk).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_adv) as (? & ? & Hen & Hsb & ->).
      eapply dj_obj_next_load in Hen; [| exact Hsp18 | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)].
      apply dj_ptr_add_96_ok in Hen; [| exact (proj2 (proj2 Hal))].
      assert (Lnext' : Mem.load Mptr m1_ b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n))
        by (destruct Hal as (Hb_eq & Hmod & _); rewrite Hb_eq in *; eapply cl_load_unch; [exact (proj1 (proj2 Hp_b)) | | exact Lnext];
            intros i Hi; replace i with (Ptrofs.unsigned o_c + 96 + (i - (Ptrofs.unsigned o_c + 96))) by lia; apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia]).
      rewrite Lnext' in Hen; inv Hen; inv Hsb.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end end.
      eapply IH in Hcont; [destruct Hcont as (-> & -> & Hp_r); rewrite !E0_left; exact (conj eq_refl (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp_b Hp_r)))
        | exact (doc_chain_k_unch _ _ _ _ _ _ _ _ (proj1 (proj2 Hp_b)) Hch_r) | exact (proj1 (proj2 (proj2 Hp_b))) | exact Lol1 | repeat rewrite PTree.gso by cl_ident_neq; exact Hsp1C | exact (PTree.gss _ _ _)]. }
  match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    eapply Hloop in Hw; [destruct Hw as (-> & _ & Hp); rewrite !E0_left; exact (conj eq_refl Hp) | exact Hk_len | exact Hwf | exact Lol | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity] end.
Qed.

(* 2. `check_player_object_collision` *)
Lemma doc_check_player_object_collision_safe :
  forall lp b_save bm b_pool b_ola omobj b_ol m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    b_pool <> b_ol -> Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_check_player_object_collision) nil t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol m t m' vr H70 Habi Sol Hne Lol Hwf Hfc.
  destruct (doc_cenv_fields_ex lp H70) as [Dcf _]; destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_collision_in_list object_collision.f_check_collision_in_list (po70_LO_oc lp H70) ltac:(vm_compute; reflexivity)) as (bcil & Scil & Fcil).
  inv_fn_no_vars Hfc object_collision.f_check_player_object_collision.
  dl2_sent_init Hsz Sol Lol Dcf Hwf 0.
  assert (Hloop : forall k0 b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (b_ola, Ptrofs.repr 0) k0 b_c o_c -> doc_mem_wf b_pool b_ola omobj m_c ->
    Mem.load Mptr m_c b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    le_c ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0)) -> le_c ! object_collision._sp18 = Some (Vptr b_c o_c) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c
      (match object_collision.f_check_player_object_collision.(fn_body) with Ssequence _ (Ssequence _ w) => w | _ => Sskip end) t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m_c m_f).
  { induction k0 as [| k0 IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hchk Hwf_c Lol_c Hc_lk Hb_lk Hw;
      cbn [object_collision.f_check_player_object_collision fn_body] in Hw; apply doc_swhile_inv in Hw;
      [inv Hchk | inversion Hchk as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - cbn [fst snd] in *; destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hb_lk Hc_lk Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & ttail & leb & mb & ob & _ & _ & Hbd & Hdisp)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)]; [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      eapply doc_call_cil_head with (k := 0) in Hbd; [destruct Hbd as (le1 & m1_ & Hp1 & Lol1 & Hkp1 & Hr1) | exact H70 | exact Habi | exact Dcf | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | exact Hal | exact Hwf_c | exact Lol_c | exact Lnext | exact (doc_chain_k_to_chain _ _ _ _ _ _ _ Hch_r) | exact Hb_lk | exact Hc_lk].
      assert (H1a : le1 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp1 by cl_ident_neq; exact Hb_lk).
      assert (H1c : le1 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp1 by cl_ident_neq; exact Hc_lk).
      eapply doc_call_cil_k_step in Hr1; [destruct Hr1 as (le2_ & m2_ & Hp2 & Lol2 & Hkp2 & Hr2) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp1))) | exact Lol1 | exact H1a].
      assert (H2a : le2_ ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp2 by cl_ident_neq; exact H1a).
      assert (H2c : le2_ ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp2 by cl_ident_neq; exact H1c).
      eapply doc_call_cil_k_step in Hr2; [destruct Hr2 as (le3 & m3 & Hp3 & Lol3 & Hkp3 & Hr3) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp2))) | exact Lol2 | exact H2a].
      assert (H3a : le3 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp3 by cl_ident_neq; exact H2a).
      assert (H3c : le3 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp3 by cl_ident_neq; exact H2c).
      eapply doc_call_cil_k_step in Hr3; [destruct Hr3 as (le4 & m4 & Hp4 & Lol4 & Hkp4 & Hr4) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp3))) | exact Lol3 | exact H3a].
      assert (H4a : le4 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp4 by cl_ident_neq; exact H3a).
      assert (H4c : le4 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp4 by cl_ident_neq; exact H3c).
      eapply doc_call_cil_k_step in Hr4; [destruct Hr4 as (le5 & m5 & Hp5 & Lol5 & Hkp5 & Hr5) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp4))) | exact Lol4 | exact H4a].
      assert (H5a : le5 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp5 by cl_ident_neq; exact H4a).
      assert (H5c : le5 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp5 by cl_ident_neq; exact H4c).
      eapply doc_call_cil_k_step in Hr5; [destruct Hr5 as (le6 & m6 & Hp6 & Lol6 & Hkp6 & Hr6) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp5))) | exact Lol5 | exact H5a].
      assert (H6a : le6 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp6 by cl_ident_neq; exact H5a).
      assert (H6c : le6 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp6 by cl_ident_neq; exact H5c).
      eapply doc_call_cil_k_step in Hr6; [destruct Hr6 as (le7 & m7 & Hp7 & Lol7 & Hkp7 & Hs_adv) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp6))) | exact Lol6 | exact H6a].
      assert (H7a : le7 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp7 by cl_ident_neq; exact H6a).
      assert (H7c : le7 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 0))) by (rewrite Hkp7 by cl_ident_neq; exact H6c).
      pose proof (doc_post_trans _ _ _ _ _ _ Hp1 (doc_post_trans _ _ _ _ _ _ Hp2 (doc_post_trans _ _ _ _ _ _ Hp3 (doc_post_trans _ _ _ _ _ _ Hp4 (doc_post_trans _ _ _ _ _ _ Hp5 (doc_post_trans _ _ _ _ _ _ Hp6 Hp7)))))) as Hp_b.
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hs_adv) as (? & ? & Hen & Hsb & ->).
      eapply dj_obj_next_load in Hen; [| exact H7a | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)].
      apply dj_ptr_add_96_ok in Hen; [| exact (proj2 (proj2 Hal))].
      assert (Lnext' : Mem.load Mptr m7 b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n))
        by (destruct Hal as (Hb_eq & Hmod & _); rewrite Hb_eq in *; eapply cl_load_unch; [exact (proj1 (proj2 Hp_b)) | | exact Lnext];
            intros i Hi; replace i with (Ptrofs.unsigned o_c + 96 + (i - (Ptrofs.unsigned o_c + 96))) by lia; apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia]).
      rewrite Lnext' in Hen; inv Hen; inv Hsb.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end end.
      eapply IH in Hcont; [destruct Hcont as (-> & -> & Hp_r); rewrite !E0_left; exact (conj eq_refl (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp_b Hp_r)))
        | exact (doc_chain_k_unch _ _ _ _ _ _ _ _ (proj1 (proj2 Hp_b)) Hch_r) | exact (proj1 (proj2 (proj2 Hp_b))) | exact Lol7 | repeat rewrite PTree.gso by cl_ident_neq; exact H7c | exact (PTree.gss _ _ _)]. }
  match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    eapply Hloop in Hw; [destruct Hw as (-> & _ & Hp); rewrite !E0_left; exact (conj eq_refl Hp) | exact Hk_len | exact Hwf | exact Lol | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity] end.
Qed.

(* 3. `check_destructive_object_collision` *)
Lemma doc_check_destructive_object_collision_safe :
  forall lp b_save bm b_pool b_ola omobj b_ol m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    b_pool <> b_ol -> Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_check_destructive_object_collision) nil t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol m t m' vr H70 Habi Sol Hne Lol Hwf Hfc.
  destruct (doc_cenv_fields_ex lp H70) as [Dcf _]; destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_collision_in_list object_collision.f_check_collision_in_list (po70_LO_oc lp H70) ltac:(vm_compute; reflexivity)) as (bcil & Scil & Fcil).
  inv_fn_no_vars Hfc object_collision.f_check_destructive_object_collision.
  dl2_sent_init Hsz Sol Lol Dcf Hwf 2.
  assert (Hloop : forall k0 b_c o_c m_c le_c t_c le_f m_f out_f,
    doc_chain_k b_pool omobj m_c (b_ola, Ptrofs.repr 208) k0 b_c o_c -> doc_mem_wf b_pool b_ola omobj m_c ->
    Mem.load Mptr m_c b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    le_c ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208)) -> le_c ! object_collision._sp18 = Some (Vptr b_c o_c) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le_c m_c
      (match object_collision.f_check_destructive_object_collision.(fn_body) with Ssequence _ (Ssequence _ w) => w | _ => Sskip end) t_c le_f m_f out_f ->
    t_c = E0 /\ out_f = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m_c m_f).
  { induction k0 as [| k0 IH]; intros b_c o_c m_c le_c t_c le_f m_f out_f Hchk Hwf_c Lol_c Hc_lk Hb_lk Hw;
      cbn [object_collision.f_check_destructive_object_collision fn_body] in Hw; apply doc_swhile_inv in Hw;
      [inv Hchk | inversion Hchk as [| ? ? ? b_n o_n Hal Lnext Hch_r]; subst].
    - cbn [fst snd] in *; destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & ? & ? & ? & ? & ? & Hec & Hbt & _)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) | exfalso; exact (doc_ptr_one_same_false _ _ _ _ _ _ _ _ _ _ _ Hb_lk Hc_lk Hec Hbt)].
    - destruct Hw as [(? & _ & _ & -> & _ & -> & ->) | (? & tb & ttail & leb & mb & ob & _ & _ & Hbd & Hdisp)]; [exact (conj eq_refl (conj eq_refl (doc_post_refl _ _ _ _ Hwf_c))) |].
      destruct Hdisp as [(Hbr & _) | (_ & Hcont & ->)]; [exfalso; apply doc_no_break_ret_sound in Hbd; [destruct Hbd as [-> | ->]; inv Hbr | reflexivity] |].
      eapply dl_seq_norm in Hbd; [destruct Hbd as (t_b1 & t_b2 & le_m & m_m & Hbd_chk & Hbd_adv & Ht_bd) | vm_compute; reflexivity].
      eapply dl_seq_norm in Hbd_chk; [destruct Hbd_chk as (t_c1 & t_c2 & le_t & m_t & Hcond & Hif2 & Ht_chk) | vm_compute; reflexivity].
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hcond) as (? & t_c1' & _ & Hif0 & ->).
      assert (Hcond_ok : t_c1' = E0 /\ m_t = m_c /\ le_t ! object_collision._sp18 = Some (Vptr b_c o_c) /\ le_t ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208))).
      { inv Hif0; destruct b; [match goal with Hq : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sset _ _)) _ _ _ _ |- _ => destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hq) as (? & ? & _ & Hs2 & ->); inv Hs2 end
                             | match goal with Hs2 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs2 end];
        repeat split; try reflexivity; dl2_lk Hb_lk; try dl2_lk Hc_lk. }
      destruct Hcond_ok as (-> & -> & Hta & Htc).
      assert (Hbd_ok : t_c2 = E0 /\ doc_pool_safe_post b_pool b_ola omobj m_c m_m /\ Mem.load Mptr m_m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) /\
        le_m ! object_collision._sp18 = Some (Vptr b_c o_c) /\ le_m ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208))).
      { inv Hif2; destruct b;
          [| match goal with Hk0 : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv_sskip Hk0; exact (conj eq_refl (conj (doc_post_refl _ _ _ _ Hwf_c) (conj Lol_c (conj Hta Htc)))) end].
        match goal with Hrun : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ =>
          eapply doc_call_cil_head with (k := 2) in Hrun; [destruct Hrun as (le1 & m1_ & Hp1 & Lol1 & Hkp1 & Hr1) | exact H70 | exact Habi | exact Dcf | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | exact Hal | exact Hwf_c | exact Lol_c | exact Lnext | exact (doc_chain_k_to_chain _ _ _ _ _ _ _ Hch_r) | exact Hta | exact Htc] end.
        assert (H1a : le1 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp1 by cl_ident_neq; exact Hta).
        assert (H1c : le1 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208))) by (rewrite Hkp1 by cl_ident_neq; exact Htc).
        eapply doc_call_cil_k_step in Hr1; [destruct Hr1 as (le2_ & m2_ & Hp2 & Lol2 & Hkp2 & Hr2) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp1))) | exact Lol1 | exact H1a].
        assert (H2a : le2_ ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp2 by cl_ident_neq; exact H1a).
        assert (H2c : le2_ ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208))) by (rewrite Hkp2 by cl_ident_neq; exact H1c).
        eapply doc_call_cil_k_step in Hr2; [destruct Hr2 as (le3 & m3 & Hp3 & Lol3 & Hkp3 & Hr3) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Hne | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact Hal | exact (proj1 (proj2 (proj2 Hp2))) | exact Lol2 | exact H2a].
        assert (H3a : le3 ! object_collision._sp18 = Some (Vptr b_c o_c)) by (rewrite Hkp3 by cl_ident_neq; exact H2a).
        assert (H3c : le3 ! object_collision._sp1C = Some (Vptr b_ola (Ptrofs.repr 208))) by (rewrite Hkp3 by cl_ident_neq; exact H2c).
        eapply doc_call_cil_k in Hr3; [destruct Hr3 as (Et3 & _ & Hp4 & Hkp4) | exact H70 | exact Habi | exact Dcf | exact Hsz | exact Sol | exact Scil | exact Fcil | exact Lol3 | exact Hal | exact (proj1 (proj2 (proj2 Hp3))) | lia | cl_ident_neq | cl_ident_neq | cl_ident_neq | cl_ident_neq | exact H3a].
        refine (conj Et3 (conj (doc_post_trans _ _ _ _ _ _ Hp1 (doc_post_trans _ _ _ _ _ _ Hp2 (doc_post_trans _ _ _ _ _ _ Hp3 Hp4))) (conj (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp4)) (fun _ _ => or_introl (not_eq_sym Hne)) Lol3) (conj _ _))));
          [rewrite Hkp4 by cl_ident_neq; exact H3a | rewrite Hkp4 by cl_ident_neq; exact H3c]. }
      destruct Hbd_ok as (Et_c2 & Hp_b & Lol_m & Ha_b & Hc_b).
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hbd_adv) as (? & ? & Hen & Hsb & ->).
      eapply dj_obj_next_load in Hen; [| exact Ha_b | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf)].
      apply dj_ptr_add_96_ok in Hen; [| exact (proj2 (proj2 Hal))].
      assert (Lnext' : Mem.load Mptr m_m b_c (Ptrofs.unsigned o_c + 96) = Some (Vptr b_n o_n))
        by (destruct Hal as (Hb_eq & Hmod & _); rewrite Hb_eq in *; eapply cl_load_unch; [exact (proj1 (proj2 Hp_b)) | | exact Lnext];
            intros i Hi; replace i with (Ptrofs.unsigned o_c + 96 + (i - (Ptrofs.unsigned o_c + 96))) by lia; apply doc_safe_next; [exact Hmod | change (size_chunk Mptr) with 4 in Hi; lia]).
      rewrite Lnext' in Hen; inv Hen; inv Hsb.
      match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply cl_eval_temp_inv in Ht; rewrite PTree.gss in Ht; inv Ht end;
        match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end end.
      eapply IH in Hcont; [destruct Hcont as (-> & -> & Hp_r); rewrite !E0_left; exact (conj eq_refl (conj eq_refl (doc_post_trans _ _ _ _ _ _ Hp_b Hp_r)))
        | exact (doc_chain_k_unch _ _ _ _ _ _ _ _ (proj1 (proj2 Hp_b)) Hch_r) | exact (proj1 (proj2 (proj2 Hp_b))) | exact Lol_m | repeat rewrite PTree.gso by cl_ident_neq; exact Hc_b | exact (PTree.gss _ _ _)]. }
  match goal with Hw : exec_stmt _ _ _ _ _ (Swhile _ _) _ _ _ _ |- _ =>
    eapply Hloop in Hw; [destruct Hw as (-> & _ & Hp); rewrite !E0_left; exact (conj eq_refl Hp) | exact Hk_len | exact Hwf | exact Lol | cl_ptree_lookup; reflexivity | cl_ptree_lookup; reflexivity] end.
Qed.

(* 4. Target 2b Capstone: `detect_object_collisions` *)
Theorem op_full70_doc_preserves_pool_and_istat :
  forall lp b_save bm b_pool b_ola omobj b_ol m t m' vr,
    jrb_linked_full_70 lp -> spec_extcall_abi_ok (globalenv lp) b_save bm b_pool ->
    Genv.find_symbol (globalenv lp) object_list_processor._gObjectLists = Some b_ol ->
    b_pool <> b_ol -> Mem.load Mptr m b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    doc_mem_wf b_pool b_ola omobj m ->
    eval_funcall function_entry2 (globalenv lp) m (Internal object_collision.f_detect_object_collisions) nil t m' vr ->
    t = E0 /\ doc_pool_safe_post b_pool b_ola omobj m m'.
Proof.
  intros lp b_save bm b_pool b_ola omobj b_ol m t m' vr H70 Habi Sol Hne Lol Hwf Hfc.
  destruct (doc_cenv_fields_ex lp H70) as [Dcf _]; destruct (uo70_cenv_object_layout lp H70) as [(_ & _ & _ & _ & Hsz) _].
  pose proof (po70_LO_oc lp H70) as Loc.
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._clear_object_collision object_collision.f_clear_object_collision Loc ltac:(vm_compute; reflexivity)) as (bcl & Scl & Fcl).
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_player_object_collision object_collision.f_check_player_object_collision Loc ltac:(vm_compute; reflexivity)) as (bpl & Spl & Fpl).
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_destructive_object_collision object_collision.f_check_destructive_object_collision Loc ltac:(vm_compute; reflexivity)) as (bde & Sde & Fde).
  destruct (linkorder_resolves_funct lp object_collision.prog object_collision._check_pushable_object_collision object_collision.f_check_pushable_object_collision Loc ltac:(vm_compute; reflexivity)) as (bpu & Spu & Fpu).
  assert (Hstep_cl : forall k tid m0 le0 s_rest t0 le1 m1 out1, 0 <= k < 16 ->
    doc_mem_wf b_pool b_ola omobj m0 -> Mem.load Mptr m0 b_ol 0 = Some (Vptr b_ola Ptrofs.zero) ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0
      (Ssequence (Ssequence (Sset tid (Evar object_list_processor._gObjectLists (tptr (Tstruct object_list_processor._ObjectNode noattr))))
        (Scall None (Evar object_collision._clear_object_collision (Tfunction [tptr (Tstruct object_list_processor._Object noattr)] tvoid cc_default))
          [Ecast (Ebinop Oadd (Etempvar tid (tptr (Tstruct object_list_processor._ObjectNode noattr))) (Econst_int (Int.repr k) tint) (tptr (Tstruct object_list_processor._ObjectNode noattr))) (tptr (Tstruct object_list_processor._Object noattr))])) s_rest) t0 le1 m1 out1 ->
    exists le_n m_n, doc_pool_safe_post b_pool b_ola omobj m0 m_n /\ Mem.load Mptr m_n b_ol 0 = Some (Vptr b_ola Ptrofs.zero) /\
      exec_stmt function_entry2 (globalenv lp) empty_env le_n m_n s_rest t0 le1 m1 out1).
  { intros k tid m0 le0 s_rest t0 le1 m1 out1 Hk Hw0 Lo0 Hs0; dl_seq_no_br Hs0.
    match goal with Hc : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ =>
      destruct (cl_seq_set_inv _ _ _ _ _ _ _ _ _ _ _ Hc) as (? & ? & He & Hcall & ->) end.
    eapply uo_eval_gvar_load in He; [rewrite Lo0 in He; inv He | exact Sol | reflexivity].
    inv Hcall; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Scl in Hgs; inv Hgs end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply dl2_deref_fun in Hd; [subst | reflexivity] end.
    rewrite Fcl in *; match goal with E : Some _ = Some _ |- _ => inv E end.
    match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
    match goal with Hal : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hal end; match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
    match goal with E1 : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv E1; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      match goal with Hb : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => pose proof (doc_node_add_k _ _ _ _ _ _ _ Hsz (PTree.gss _ _ _) Hk Hb) as E_a; inv E_a end end.
    repeat match goal with Esc : sem_cast _ _ _ _ = Some _ |- _ => cbn [typeof] in Esc; apply doc_cast_ptr_id in Esc; subst end.
    destruct (proj1 (proj2 (proj2 Hw0)) k Hk) as (bf & of_ & Lbf & Hch).
    match goal with Hfc0 : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
      eapply doc_clear_object_collision_safe in Hfc0; [destruct Hfc0 as (-> & Hp) | exact H70 | exact (dc_Cobj _ Dcf) | exact (dc_Cnode _ Dcf) | exact (dc_Cu _ Dcf) | exact (dc_Fhdr _ Dcf) | exact (dc_Fnxt _ Dcf) | exact (dc_F112 _ Dcf) | exact (dc_F118 _ Dcf) | exact (dc_F136 _ Dcf) | exact (dc_Hs32 _ Dcf) | exact Hw0 | | exact Hch] end.
    - eexists _, _; split; [exact Hp | split; [exact (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp)) (fun _ _ => or_introl (not_eq_sym Hne)) Lo0) | rewrite !E0_left; eassumption]].
    - assert (Ptrofs.max_unsigned = 4294967295) by reflexivity; rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr (104 * k)), (Ptrofs.unsigned_repr 96), Ptrofs.unsigned_repr by lia; exact Lbf. }
  assert (Hstep_0 : forall fid fn bf m0 le0 t0 le1 m1 out1,
    Genv.find_symbol (globalenv lp) fid = Some bf -> Genv.find_funct (globalenv lp) (Vptr bf Ptrofs.zero) = Some (Internal fn) ->
    (forall t' m' v', eval_funcall function_entry2 (globalenv lp) m0 (Internal fn) nil t' m' v' -> t' = E0 /\ doc_pool_safe_post b_pool b_ola omobj m0 m') ->
    exec_stmt function_entry2 (globalenv lp) empty_env le0 m0 (Scall None (Evar fid (Tfunction nil tvoid cc_default)) nil) t0 le1 m1 out1 ->
    t0 = E0 /\ out1 = Out_normal /\ doc_pool_safe_post b_pool b_ola omobj m0 m1).
  { intros fid fn bf m0 le0 t0 le1 m1 out1 Sf Ff Hsf Hc; inv Hc; match goal with Hvf : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hvf end.
    match goal with Hlv : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => destruct (cl_eval_var_global_inv _ _ _ _ _ _ _ _ _ (PTree.gempty _ _) Hlv) as (Hgs & -> & ->); rewrite Sf in Hgs; inv Hgs end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply dl2_deref_fun in Hd; [subst | reflexivity] end.
    rewrite Ff in *; match goal with E : Some _ = Some _ |- _ => inv E end.
    match goal with Hcf : classify_fun _ = _ |- _ => cbn [classify_fun] in Hcf; inv Hcf end.
    match goal with Hal : eval_exprlist _ _ _ _ nil _ _ |- _ => inv Hal end.
    match goal with Hfc0 : eval_funcall _ _ _ _ _ _ _ _ |- _ => destruct (Hsf _ _ _ Hfc0) as (-> & Hp); exact (conj eq_refl (conj eq_refl Hp)) end. }
  inv_fn_no_vars Hfc object_collision.f_detect_object_collisions.
  do 7 (match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Ssequence (Sset _ (Evar _ _)) (Scall None (Evar _ _) _)) _) _ _ _ _ |- _ =>
    eapply Hstep_cl in Hs; [destruct Hs as (? & ? & ? & ? & ?); dl2_chain_post | lia | first [match goal with Hp : doc_pool_safe_post _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj2 Hp))) end | exact Hwf] | assumption] end).
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar _ _) nil) _) _ _ _ _ |- _ => dl_seq_no_br Hs end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar _ _) nil) _ _ _ _ |- _ =>
    eapply Hstep_0 in Hc; [destruct Hc as (-> & _ & ?); dl2_chain_post | exact Spl | exact Fpl | intros t' m'' v'; eapply doc_check_player_object_collision_safe; [exact H70 | exact Habi | exact Sol | exact Hne | assumption | match goal with Hp : doc_pool_safe_post _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj2 Hp))) end]] end.
  match goal with Hs : exec_stmt _ _ _ _ _ (Ssequence (Scall None (Evar _ _) nil) _) _ _ _ _ |- _ => dl_seq_no_br Hs end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar _ _) nil) _ _ _ _ |- _ =>
    eapply Hstep_0 in Hc; [destruct Hc as (-> & _ & ?); dl2_chain_post | exact Sde | exact Fde | intros t' m'' v'; eapply doc_check_destructive_object_collision_safe; [exact H70 | exact Habi | exact Sol | exact Hne | match goal with Hp : doc_pool_safe_post _ _ _ ?ma ?mb, Lo : Mem.load Mptr ?ma b_ol 0 = _ |- _ => exact (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp)) (fun _ _ => or_introl (not_eq_sym Hne)) Lo) end | match goal with Hp : doc_pool_safe_post _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj2 Hp))) end]] end.
  match goal with Hc : exec_stmt _ _ _ _ _ (Scall None (Evar _ _) nil) _ _ _ _ |- _ =>
    eapply Hstep_0 in Hc; [destruct Hc as (-> & _ & ?); dl2_chain_post | exact Spu | exact Fpu | intros t' m'' v'; eapply doc_check_pushable_object_collision_safe; [exact H70 | exact Habi | exact Sol | exact Hne | match goal with Hp : doc_pool_safe_post _ _ _ ?ma ?mb, Lo : Mem.load Mptr ?ma b_ol 0 = _ |- _ => exact (cl_load_unch _ _ _ _ _ _ _ (proj1 (proj2 Hp)) (fun _ _ => or_introl (not_eq_sym Hne)) Lo) end | match goal with Hp : doc_pool_safe_post _ _ _ _ _ |- _ => exact (proj1 (proj2 (proj2 Hp))) end]] end.
  dl2_chain_post; rewrite !E0_left; split; [reflexivity | assumption].
Qed.
