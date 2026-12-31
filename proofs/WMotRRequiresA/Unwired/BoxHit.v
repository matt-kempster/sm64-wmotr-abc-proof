(* BoxHit.v -- BoxAct2.act2_pre once more, with what the type (304) and oFlags (140) hold where the mesh load starts: kept, or  *)
(* the hitbox table's own word and oFlags with bit 30.  After the hit nothing before the load writes either (Pn).                *)
From Coq Require Import ZArith Lia List Bool Reals.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require BhvStep NvTab SpawnNv.
From Coq Require Import Lra.
Import ListNotations.
Local Open Scope Z_scope.
Definition Pq (d : Z) : Prop := Ptg d \/ Pin d \/ 164 <= d < 168 \/ 176 <= d < 180 \/ 220 <= d < 236 \/ 252 <= d < 256 \/ 332 <= d < 336.
Definition Pn (d : Z) : Prop := Pvs d \/ Pq d.
Ltac stk2 := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S;
  match type of S with Mem.store ?ch ?mc ?b ?z ?v = Some ?m1' =>
    let K := fresh "K" in pose proof (Mem.load_store_same _ _ _ _ _ _ S) as K; cbn [Val.load_result] in K;
    match goal with F : fr ?R ?m0 mc |- _ =>
    let F' := fresh "F" in assert (F' : fr R m0 m1') by (eapply fr_trans; [ exact F | eapply fr_store; [ exact S | cbn [size_chunk]; unfold Rg, Pn, Pq, P2, Ph, Ptg, Pvs, Pin, Psc; intros; split; [ reflexivity | num ] ] ]); clear F end end; clear S; evs.
Ltac glu := lazymatch goal with |- forall b, Genv.find_symbol _ _ = Some b -> _ => intros ? _ end.
Ltac unk := match goal with |- dK ?v _ => is_var v; destruct v; cbn [dK]; try exact I | |- True => exact I | |- forall (_ : ptrofs) (_ : bitfield), _ => intros ? ?; apply drf_any; intros ? | |- bop _ _ _ _ _ _ _ _ => apply bop_any; intros end; evs.
Ltac orr := match goal with
  | |- forall v, sem_cast (Vint _) _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply cuu_k in E; subst v
  | |- forall v, sem_binary_operation _ Oor _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply or_k in E; subst v
  | |- forall v, sem_binary_operation _ Oshl _ _ _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; apply shl_k in E; [ subst v | reflexivity ] end.
Ltac g2 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* the same, keeping conditions *)
Ltac g3 := repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | fop | (split; [ reflexivity | ]) | stk2 ]; rewrite ?add_repr; cbn [Z.add]; evs).
(* act_2 up to its last call, the load *)
Definition f_pre : function := Eval cbn [BA.f_exclamation_box_act_2 fn_return fn_callconv fn_params fn_vars fn_temps fn_body] in
  let f := BA.f_exclamation_box_act_2 in
  {| fn_return := fn_return f; fn_callconv := fn_callconv f; fn_params := fn_params f; fn_vars := fn_vars f; fn_temps := fn_temps f;
     fn_body := match fn_body f with Ssequence a (Ssequence b (Ssequence c _)) => Ssequence a (Ssequence b (Ssequence c Sskip)) | s => s end |}.
Definition ptl2 : statement := match fn_body f_pre with Ssequence _ (Ssequence _ c) => c | s => s end.
Fixpoint nbk (s : statement) : bool :=
  match s with Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true | Ssequence a b => nbk a && nbk b | Sifthenelse _ a b => nbk a && nbk b | _ => false end.
Lemma nbk_ok : forall g e le m s t le' m' o, exec_stmt function_entry2 g e le m s t le' m' o -> nbk s = true -> o = Out_normal.
Proof.
  intros g e. induction 1; cbn [nbk]; intros N; try reflexivity; try discriminate N.
  - apply andb_prop in N as (_ & N). exact (IHexec_stmt2 N).
  - apply andb_prop in N as (N & _). exact (IHexec_stmt N).
  - apply andb_prop in N as (N1 & N2). apply IHexec_stmt. destruct b; assumption.
Qed.
Lemma pre_split : forall g m t m' vr, eval_funcall function_entry2 g m (Internal BA.f_exclamation_box_act_2) [] t m' vr ->
  exists mm t1 vr1, eval_funcall function_entry2 g m (Internal f_pre) [] t1 mm vr1 /\ BoxAct2.ldrun g mm m'.
Proof.
  intros g m t m' vr H. inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => pose proof He as En; inv He end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx into X end.
  match goal with Hx : alloc_variables _ _ _ _ _ _ |- _ => inv Hx end.
  match goal with Hx : Mem.free_list _ _ = _ |- _ => cbn in Hx; injection Hx as -> end.
  assert (Xb : exists a b c, fn_body BA.f_exclamation_box_act_2 = Ssequence a (Ssequence b (Ssequence c (Scall None (Evar BA._load_object_collision_model (Tfunction nil tvoid cc_default)) [])))
    /\ fn_body f_pre = Ssequence a (Ssequence b (Ssequence c Sskip)) /\ nbk a = true /\ nbk b = true /\ nbk c = true).
  { eexists. eexists. eexists. split; [ reflexivity | split; [ reflexivity | repeat split; vm_compute; reflexivity ] ]. }
  destruct Xb as (a & b & c & Ea & Ep & Na & Nb & Nc). rewrite Ea in X.
  inv X; [ | match goal with X1 : exec_stmt _ _ _ _ _ a _ _ _ _, N : _ <> Out_normal |- _ => destruct (N (nbk_ok _ _ _ _ _ _ _ _ _ X1 Na)) end ].
  match goal with X1 : exec_stmt _ _ _ _ _ (Ssequence b _) _ _ _ _ |- _ => inv X1 end; [ | match goal with X1 : exec_stmt _ _ _ _ _ b _ _ _ _, N : _ <> Out_normal |- _ => destruct (N (nbk_ok _ _ _ _ _ _ _ _ _ X1 Nb)) end ].
  match goal with X1 : exec_stmt _ _ _ _ _ (Ssequence c _) _ _ _ _ |- _ => inv X1 end; [ | match goal with X1 : exec_stmt _ _ _ _ _ c _ _ _ _, N : _ <> Out_normal |- _ => destruct (N (nbk_ok _ _ _ _ _ _ _ _ _ X1 Nc)) end ].
  match goal with X1 : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv X1 end.
  match goal with Q : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Q end.
  match goal with Q : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Q end; [ match goal with Q : empty_env ! _ = Some _ |- _ => unfold empty_env in Q; rewrite PTree.gempty in Q; discriminate Q end | ].
  match goal with Q : deref_loc _ _ _ _ _ _ |- _ => inv Q end; try match goal with Q : access_mode _ = _ |- _ => discriminate Q end.
  match goal with Q : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Q end.
  do 3 eexists. split; [ | eexists; eexists; eexists; eexists; split; [ eassumption | split; [ eassumption | eassumption ] ] ].
  eapply eval_funcall_internal with (e := empty_env) (le1 := le1) (m1 := m1) (out := Out_normal).
  - constructor; [ exact H | exact H0 | exact H4 | constructor | exact H7 ].
  - rewrite Ep. eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_1; [ eassumption | eapply exec_Sseq_1; [ eassumption | constructor ] ] ].
  - reflexivity.
  - reflexivity.
Qed.

Section B.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).

(* the two cells at m', against m *)
Definition tkb (i0 : int) (m m' : mem) : Prop :=
  (Mem.load Mint32 m' Ob (oo + 304) = Mem.load Mint32 m Ob (oo + 304) \/ Mem.load Mint32 m' Ob (oo + 304) = Some (Vint i0))
  /\ exists f, Mem.load Mint32 m' Ob (oo + 140) = Some (Vint f) /\ Int.and f (Int.repr 2582) = Int.zero.
(* the bytes of the graph node's flags (2): kept, or no part of a pointer *)
Definition nof (v : memval) : Prop := match v with Fragment _ _ _ => False | _ => True end.
Definition NF (m m' : mem) : Prop := forall i, oo + 2 <= i < oo + 4 -> Mem.perm m Ob i Cur Readable -> Mem.perm m' Ob i Cur Readable
  /\ (ZMap.get i (Mem.mem_contents m') !! Ob = ZMap.get i (Mem.mem_contents m) !! Ob \/ nof (ZMap.get i (Mem.mem_contents m') !! Ob)).
Lemma ld_vb : forall ch m b z v, Mem.load ch m b z = Some v -> Mem.valid_block m b.
Proof. intros ch m b z v L. apply Mem.load_valid_access in L. apply (Mem.valid_access_valid_block m ch b z), (Mem.valid_access_implies _ _ _ _ Readable); [ exact L | constructor ]. Qed.
Lemma nf_t : forall a b c, NF a b -> NF b c -> NF a c.
Proof. intros a b c A B i Hi P. destruct (A i Hi P) as (P1 & Q1). destruct (B i Hi P1) as (P2 & [Q2 | Q2]); (split; [ exact P2 | ]); [ rewrite Q2; exact Q1 | right; exact Q2 ]. Qed.
Lemma nf_fr : forall P a b, Mem.valid_block a Ob -> fr (RG P) a b -> (forall d, P d -> ~ 2 <= d < 4) -> NF a b.
Proof.
  intros P a b V (_ & U) N i Hi Pi. assert (K : ~ RG P Ob i) by (intros (_ & Q); apply N in Q; lia).
  split; [ exact (proj1 (Mem.unchanged_on_perm _ _ _ U Ob i Cur Readable (conj V K) V) Pi) | left; exact (Mem.unchanged_on_contents _ _ _ U Ob i (conj V K) Pi) ].
Qed.
Lemma enc16 : forall v x, In x (encode_val Mint16signed v) -> nof x.
Proof.
  intros v x I. destruct v; cbn [encode_val] in I; try (apply repeat_spec in I; subst x; exact Logic.I).
  unfold inj_bytes in I. apply in_map_iff in I as (y & <- & _). exact Logic.I.
Qed.
Lemma nf_st : forall a b v, Mem.store Mint16signed a Ob (oo + 2) v = Some b -> NF a b.
Proof.
  intros a b v S i Hi P. split; [ exact (Mem.perm_store_1 _ _ _ _ _ _ S _ _ _ _ P) | right ].
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ S), PMap.gss. apply (enc16 v). apply Mem.setN_in. rewrite encode_val_length. change (Z.of_nat (size_chunk_nat Mint16signed)) with 2. lia.
Qed.
Theorem tan_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros; eapply BoxAct2.tan_run; eassumption. Qed.
Theorem itn_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_intangible) [] t m' vr -> fr (RG Ptg) m m'.
Proof. intros; eapply BoxAct2.itn_run; eassumption. Qed.
Theorem unh_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_unhide) [] t m' vr -> fr (RG Pvs) m m'.
Proof. intros; eapply BoxAct2.unh_run; eassumption. Qed.
Theorem unh_nf : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_unhide) [] t m' vr -> NF m m'.
Proof.
  intros m t m' vr Lc H. fstart OH.f_cur_obj_unhide.
  repeat (first [ stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
  all: intros m1 S; ofs S; unfold Post; evs; replace (oo + 0 + 0 + 0 + 2) with (oo + 2) in S by lia; exact (nf_st _ _ _ S).
Qed.
Hypothesis Fgpp : is_fn ge OH._cur_obj_is_mario_ground_pounding_platform OH.f_cur_obj_is_mario_ground_pounding_platform.
Hypothesis Fhit : is_fn ge OH._obj_set_hitbox OH.f_obj_set_hitbox.
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Hypothesis Fitn : is_fn ge OH._cur_obj_become_intangible OH.f_cur_obj_become_intangible.
Hypothesis Funh : is_fn ge OH._cur_obj_unhide OH.f_cur_obj_unhide.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Ltac hit := match goal with |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply (wp_hit ge Hcoh); [ reflexivity | eassumption | evs ] end.
Ltac g2h := repeat (first [ hit | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem atk_run : forall m t m' vr, cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_was_attacked_or_ground_pounded) [] t m' vr -> fr (RG Pin) m m'.
Proof. intros; eapply BoxAct2.atk_run; eassumption. Qed.
Notation bcs := (BoxAct2.bcs Ob bco oo).
Notation cl := LidPlace.cl.
Lemma cl_fr : forall P m m' a lo hi, fr (RG P) m m' -> (forall d, a <= d < a + 4 -> ~ P d) -> cl m Ob (oo + a) lo hi -> cl m' Ob (oo + a) lo hi.
Proof. intros; eapply BoxAct2.cl_fr; eassumption. Qed.
Lemma bcs_fr : forall P m m' a t H lo hi, fr (RG P) m m' -> (forall d, P d -> d < 140 \/ 144 <= d < 164 \/ 220 <= d < 304 \/ 308 <= d < 332) -> bcs m a t H lo hi -> bcs m' a t H lo hi.
Proof. intros; eapply BoxAct2.bcs_fr; eassumption. Qed.
Theorem hit_run : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) -> Int.and i0 (Int.repr 2052) = Int.zero -> LidPlace.nodoor m Ob oo -> eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr -> fr (RG Ph) m m' /\ bstill m' Ob oo /\ LidPlace.nodoor m' Ob oo.
Proof. intros; eapply BoxAct2.hit_run; eassumption. Qed.
Theorem hit_ty : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Int.and i0 (Int.repr 2052) = Int.zero -> LidPlace.nodoor m Ob oo ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  tkb i0 m m'.
Proof.
  intros m bh t m' vr i0 Lc (f & Lf & Ef) Nbh Li Ei (j0 & Lj & Ej) H. pose proof (fr_refl (RG Ph) m) as F. pose proof (or30 f Ef) as Ef'. fstart OH.f_obj_set_hitbox. g2h.
  1: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => set (mz' := mz) in *;
    assert (Lm : cur mz') by assumption; assert (Fz : fr (RG Ph) m mz') by assumption;
    assert (Lfz : Mem.load Mint32 mz' Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))))) by kept; assert (Lz : Mem.load Mint32 mz' Ob (oo + 304) = Some (Vint i0)) by kept end.
  1: pose proof (tan_run _ _ _ _ Lm EV1) as Fg; pose proof (cur_fr _ _ _ Nco _ _ _ Fg Lm) as Lcg.
  1: assert (Fm : fr (RG Ph) m m1) by (eapply fr_trans; [ exact Fz | refine (fr_impl _ _ _ _ _ Fg); intros b' i' _ (E & K'); split; [ exact E | unfold Ph, Ptg in *; lia ] ]).
  1: assert (Lfg : Mem.load Mint32 m1 Ob (oo + 140) = Some (Vint (Int.or f (Int.shl (Int.repr 1) (Int.repr 30)))))
      by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lfz ]).
  1: assert (Lzg : Mem.load Mint32 m1 Ob (oo + 304) = Some (Vint i0)) by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lz ]).
  1: clear Fz F0 Fg EV1; evs.
  1: repeat match goal with K : Mem.load _ ?mz _ _ = _ |- _ => lazymatch mz with m1 => fail | _ => clear K end end.
  all: g2.
  all: unfold Post; evs; (split; [ | first [ exists f; split; [ kept | exact Ef ] | exists (Int.or f (Int.shl (Int.repr 1) (Int.repr 30))); split; [ kept | exact Ef' ] ] ]).
  all: first [ right; kept | left; rewrite Lj; kept ].
Qed.
(* the hit stores numbers only *)
Definition NVf (a b : mem) : Prop := BhvStep.nvB (fun _ => False) a b /\ Ple (Mem.nextblock a) (Mem.nextblock b).
Lemma nvf_store : forall a b ch b0 z v c, NVf a b -> Mem.store ch b b0 z v = Some c -> BhvStep.cvok (fun _ => False) ch v -> NVf a c.
Proof.
  intros a b ch b0 z v c (N & L) S C. split; [ exact (BhvStep.nvB_trans _ _ _ _ N (BhvStep.nvB_store_c _ _ _ _ _ _ _ S C) L) | rewrite (Mem.nextblock_store _ _ _ _ _ _ S); exact L ].
Qed.
Lemma wp_sm : forall x a f (Q : post) L m, (forall n, Q Out_normal (up x (Vint n) L) m) -> Q Out_normal (up x Vundef L) m -> wp ge empty_env (Sset x (Efield a f tschar)) Q L m.
Proof.
  intros x a f Q L m H1 H2 le t le' m' out A X. inv X. exists (up x v L). split; [ apply agree_up; exact A | ].
  assert (E : v = Vundef \/ exists n, v = Vint n); [ | destruct E as [-> | (n & ->)]; auto ].
  match goal with K : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ => inv K end. cbn [typeof] in *.
  match goal with K : deref_loc _ _ _ _ _ _ |- _ => inv K end; try match goal with K : access_mode _ = _ |- _ => try discriminate K; injection K as <- end.
  - match goal with K : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in K; apply Mem.load_result in K; subst v end.
    unfold decode_val. destruct (proj_bytes _); [ right; eexists; reflexivity | left; reflexivity ].
  - match goal with K : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv K end. right; eexists; reflexivity.
Qed.
Ltac sm := match goal with |- wp _ _ (Sset _ (Efield _ _ tschar)) _ _ _ => apply wp_sm; [ intros ? | ]; evs
  | |- forall v, sem_cast (Vint _) tschar _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; cbn in E; injection E as <-; evs
  | |- forall v, sem_cast Vundef _ _ _ = Some v -> _ => let v := fresh in let E := fresh in intros v E; cbn in E; discriminate E end.
Ltac nvs S := match type of S with Mem.store _ ?mc _ _ ?v = Some _ => match goal with N : NVf ?a mc |- _ =>
  let N' := fresh "Nv" in pose proof (nvf_store _ _ _ _ _ _ _ N S ltac:(first [ exact I | destruct v; exact I | cbn; exact I ])) as N' end end.
Ltac stkn := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S; nvs S; clear S; evs.
Ltac g2n := repeat (first [ hit | sm | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stkn | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem tan_nv : forall m a t m' vr, NVf a m -> cur m -> eval_funcall function_entry2 ge m (Internal OH.f_cur_obj_become_tangible) [] t m' vr -> NVf a m'.
Proof. intros m a t m' vr N Lc H. fstart OH.f_cur_obj_become_tangible. g2n. all: unfold Post; evs; assumption. Qed.
Theorem hit_nv : forall m bh t m' vr i0, cur m -> bstill m Ob oo -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr -> NVf m m'.
Proof.
  intros m bh t m' vr i0 Lc (f & Lf & _) Nbh Li H. assert (N0 : NVf m m) by (split; [ apply BhvStep.nvB_refl | apply Ple_refl ]). fstart OH.f_obj_set_hitbox. g2n.
  all: try solve [ unfold Post; evs; assumption ].
  all: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => assert (Lm : cur mz) by assumption; assert (Nz : NVf m mz) by assumption; pose proof (tan_nv _ _ _ _ _ Nz Lm EV1) as Nt; pose proof (cur_fr _ _ _ Nco _ _ _ (tan_run _ _ _ _ Lm EV1) Lm) as Lcg end.
  1: clear EV1; evs.
  1: repeat match goal with K : Mem.load _ ?mz _ _ = _ |- _ => lazymatch mz with m1 => fail | _ => clear K end | K : NVf m ?mz |- _ => lazymatch mz with m1 => fail | _ => clear K end end.
  all: g2n. all: unfold Post; evs; assumption.
Qed.
(* the hit call, and the rest *)
Definition pa : statement := match fn_body f_pre with Ssequence a _ => a | s => s end.
Definition pr : statement := match fn_body f_pre with Ssequence _ r => r | s => s end.
Definition hb5 (m : mem) : Prop := exists bh, Genv.find_symbol ge BA._sExclamationBoxHitbox = Some bh /\ bh <> Ob /\ Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 512)).
Definition PRE (m mm : mem) : Prop := exists v t2 mh le2 o vr, NVf m mh /\ exec_stmt function_entry2 ge empty_env (PTree.set BA._t'16 v (create_undef_temps (fn_temps f_pre))) mh pr t2 le2 mm o /\ outcome_result_value o tvoid vr mm.
Lemma pa_nv : forall m le t le' mh, cur m -> bstill m Ob oo -> hb5 m -> exec_stmt function_entry2 ge empty_env le m pa t le' mh Out_normal -> NVf m mh.
Proof.
  intros m le t le' mh Lc Bs (bh & Sbh & Nbh & Li) H. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  assert (W : wp ge empty_env pa (fun _ _ m2 => NVf m m2) [] m).
  { unfold pa, f_pre; cbn [fn_body]. g2. callee Fhit m1 EV1. exact (hit_nv _ _ _ _ _ _ Lc Bs Nbh Li EV1). }
  destruct (W le t le' mh Out_normal) as (_ & _ & Q); [ intros x v E; discriminate E | exact H | exact Q ].
Qed.
Lemma pre_inv : forall m t mm vr, cur m -> bstill m Ob oo -> hb5 m -> eval_funcall function_entry2 ge m (Internal f_pre) [] t mm vr -> PRE m mm.
Proof.
  intros m t mm vr Lc Bs Hb H. inv H. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Hx : alloc_variables _ _ _ _ _ _ |- _ => inv Hx end.
  match goal with Hx : Mem.free_list _ _ = _ |- _ => cbn in Hx; injection Hx as -> end.
  match goal with Hx : bind_parameter_temps _ _ _ = Some _ |- _ => injection Hx as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body f_pre) _ _ _ _ |- _ => change (fn_body f_pre) with (Ssequence pa pr) in Hx; inv Hx end.
  2: match goal with X1 : exec_stmt _ _ _ _ _ pa _ _ _ _, N : _ <> Out_normal |- _ => destruct (N (nbk_ok _ _ _ _ _ _ _ _ _ X1 eq_refl)) end.
  match goal with X1 : exec_stmt _ _ _ _ _ pa _ _ _ _ |- _ => pose proof (pa_nv _ _ _ _ _ Lc Bs Hb X1) as N; unfold pa, f_pre in X1; cbn [fn_body] in X1; inv X1 end.
  2: match goal with N : ?o <> ?o |- _ => destruct (N eq_refl) end.
  match goal with X1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X1 end.
  match goal with X1 : exec_stmt _ _ _ _ _ (Scall None _ _) _ _ _ _ |- _ => inv X1 end.
  do 6 eexists. split; [ exact N | split; [ eassumption | eassumption ] ].
Qed.
Lemma fr_pq : forall (P : Z -> Prop) m m1 m2, (forall d, P d -> Pq d) -> fr (RG Pq) m m1 -> fr (RG P) m1 m2 -> fr (RG Pq) m m2.
Proof. intros P m m1 m2 S F1 F2. eapply fr_trans; [ exact F1 | refine (fr_impl _ _ _ _ _ F2) ]. intros b i _ (E & K). exact (conj E (S _ K)). Qed.
Lemma fr_pn : forall (P : Z -> Prop) m m1 m2, (forall d, P d -> Pn d) -> fr (RG Pn) m m1 -> fr (RG P) m1 m2 -> fr (RG Pn) m m2.
Proof. intros P m m1 m2 S F1 F2. eapply fr_trans; [ exact F1 | refine (fr_impl _ _ _ _ _ F2) ]. intros b i _ (E & K). exact (conj E (S _ K)). Qed.
Hypothesis Fatk : is_fn ge OH._cur_obj_was_attacked_or_ground_pounded OH.f_cur_obj_was_attacked_or_ground_pounded.
Notation ldrun := (@eq mem).
Notation tl2 := ptl2.
Notation hbx := (hbx ge Ob).
Definition Rq (m m' : mem) (t H lo hi : Z) : Prop := exists mm a', ldrun mm m' /\ fr (RG Pq) m mm /\ bcs mm a' t H lo hi
  /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Definition Rn (m m' : mem) (t H lo hi : Z) : Prop := exists mm a', ldrun mm m' /\ fr (RG Pn) m mm /\ NF m mm /\ bcs mm a' t H lo hi
  /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Lemma pq2 : forall d, Pq d -> ~ 2 <= d < 4. Proof. unfold Pq, Ptg, Pin. intros. lia. Qed.
Lemma rq_rn : forall m m2 m' t H lo hi, Mem.valid_block m2 Ob -> fr (RG Pn) m m2 -> NF m m2 -> Rq m2 m' t H lo hi -> Rn m m' t H lo hi.
Proof.
  intros m m2 m' t H lo hi V F N (mm & a' & R1 & R2 & R3 & R4). exists mm, a'.
  exact (conj R1 (conj (fr_pn Pq _ _ _ (fun d Q => or_intror Q) F R2) (conj (nf_t _ _ _ N (nf_fr Pq _ _ V R2 pq2)) (conj R3 R4)))).
Qed.
Lemma tl2_ty : forall m mk t H lo hi L, bcs mk 2 t H lo hi -> fr (RG Pq) m mk ->
  wp ge empty_env tl2 (retQ tvoid (fun _ m' => Rq m m' t H lo hi)) L mk.
Proof.
  intros m mk t H lo hi L J F. assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ _ _ _ J) as Lc. unfold ptl2, f_pre; cbn [fn_body].
  forget. set (Post := retQ tvoid _). g3. callee Fatk m1 EV1. pose proof (atk_run _ _ _ _ Lc EV1) as F1.
  pose proof (bcs_fr Pin _ _ _ _ _ _ _ F1 ltac:(unfold Pin; intros; lia) J) as J1.
  pose proof (fr_pq Pin _ _ _ ltac:(unfold Pq, Pin; intros; lia) F F1) as F'. clear EV1 J F F1 Lc. evs. stp. apply cond_any.
  - g3. pose proof (j_cur _ _ _ _ _ _ _ _ _ J1) as Lc. callee Fitn m2 EV2. pose proof (itn_run _ _ _ _ Lc EV2) as F2.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F2 ltac:(unfold Ptg; intros; lia) J1) as J2.
    pose proof (fr_pq Ptg _ _ _ ltac:(unfold Pq, Ptg; intros; lia) F' F2) as F. clear EV2 J1 F' F2 Lc. evs.
    destruct J2 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    unfold Post; evs. eexists; exists 3. split; [ reflexivity | split; [ eassumption | split ] ].
    + constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists y; split; [ kept | exact By ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ].
    + right. split; [ reflexivity | split; eexists; (split; [ kept | first [ exact f30 | exact fm8 ] ]) ].
  - g3. unfold Post; evs. exists m1, 2. split; [ reflexivity | auto ].
Qed.
Theorem pre_ty : forall m t0 m' vr t H lo hi, 0 <= t <= Int.max_signed -> bcs m 2 t H lo hi -> hb5 m ->
  eval_funcall function_entry2 ge m (Internal f_pre) [] t0 m' vr ->
  exists mm a', ldrun mm m' /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) /\ tkb (Int.repr 512) m mm /\ NF m mm
    /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Proof.
  intros m t0 m' vr t H lo hi Ht J (bh & Sbh & Nbh & Li) Ev. set (i0 := Int.repr 512) in *. assert (Ei : Int.and i0 (Int.repr 2052) = Int.zero) by (vm_compute; reflexivity). pose proof (fr_refl (RG Pn) m) as F.
  assert (Sco' : Genv.find_symbol ge BA._gCurrentObject = Some bco) by exact Sco.
  pose proof (j_cur _ _ _ _ _ _ _ _ _ J) as Lc. fstart f_pre.
  match goal with |- wp _ _ (Ssequence ?a (Ssequence ?b ?c)) _ _ _ => change c with tl2 end.
  g2. callee Fhit m1 EV1. destruct (hit_run _ _ _ _ _ i0 Lc (j_fl _ _ _ _ _ _ _ _ _ J) Nbh Li Ei (j_it _ _ _ _ _ _ _ _ _ J) EV1) as (F1 & S1 & I1).
  assert (J1 : bcs m1 2 t H lo hi).
  { destruct J as [J1 J2 J3 J4 J5 J6 J7]. constructor; [ exact (cur_fr _ _ _ Nco _ _ _ F1 J1) | | | exact S1 | | | exact I1 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J2 ].
    - apply (ld_fr Ob oo Ph _ m m1 _ _ F1); [ cbn [size_chunk]; unfold Ph; intros; lia | exact J3 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J5 ].
    - apply (cl_fr Ph m m1 _ _ _ F1); [ unfold Ph; intros; lia | exact J6 ]. }
  pose proof (hit_ty _ _ _ _ _ i0 Lc (j_fl _ _ _ _ _ _ _ _ _ J) Nbh Li Ei (j_it _ _ _ _ _ _ _ _ _ J) EV1) as T1.
  eapply (wp_impl ge empty_env _ (retQ tvoid (fun _ m2 => Rn m1 m2 t H (if t =? 0 then H else lo) (if t =? 0 then H else hi)))).
  2: { subst Post. intros o L2 m2 Q. unfold retQ in *. cbn beta in *.
    assert (Z1 : Rn m1 m2 t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) -> exists mm a', ldrun mm m2 /\ fr (RG P2) m mm /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) /\ tkb i0 m mm /\ NF m mm
      /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0)).
    { intros (mm & a' & R1 & R2 & RN & R3 & R4). exists mm, a'. split; [ exact R1 | split; [ | split; [ exact R3 | split; [ | split; [ | exact R4 ] ] ] ] ].
      - eapply fr_trans; [ refine (fr_impl _ _ _ _ _ F1) | refine (fr_impl _ _ _ _ _ R2) ]; intros b i _ (E & K); (split; [ exact E | unfold P2, Pn, Pq, Ph, Pvs, Ptg, Pin in *; lia ]).
      - destruct T1 as (T1 & f1 & T2 & T3). split; [ | exists f1; split; [ | exact T3 ] ].
        + destruct T1 as [T1 | T1]; [ left | right ]; rewrite <- T1.
          * destruct (j_it _ _ _ _ _ _ _ _ _ J1) as (i1 & L1 & _). rewrite L1. apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pq, Pvs, Ptg, Pin; intros; lia | exact L1 ].
          * rewrite T1. apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pq, Pvs, Ptg, Pin; intros; lia | exact T1 ].
        + apply (ld_fr Ob oo Pn _ m1 mm _ _ R2); [ cbn [size_chunk]; unfold Pn, Pq, Pvs, Ptg, Pin; intros; lia | exact T2 ].
      - refine (nf_t _ _ _ (nf_fr Ph _ _ _ F1 _) RN); [ exact (ld_vb _ _ _ _ _ (j_a _ _ _ _ _ _ _ _ _ J)) | unfold Ph; intros; lia ]. }
    destruct o as [ | | | [[v tv]|] ]; first [ exact I | exact (Z1 Q) | destruct v; cbn [cst tvoid] in Q |- *; intros; apply Z1; eapply Q; eassumption ]. }
  clear Post. set (Post := retQ tvoid _). clear F; pose proof (fr_refl (RG Pn) m1) as F'. clear EV1 S1 I1 J Lc. pose proof J1 as [Lc La Lt _ _ _ _]. evs.
  g3. assert (Eq0 : Int.eq (Int.repr t) (Int.repr 0) = (t =? 0)).
  { destruct (Z.eqb_spec t 0) as [-> | N]; [ reflexivity | ]. apply Int.eq_false. intros E. apply N.
    rewrite <- (Int.signed_repr t), E by (pose proof Int.min_signed_neg; lia). reflexivity. }
  rewrite ?Eq0. clear Eq0.
  destruct (t =? 0) eqn:E0; cbn [negb]; evs; g3.
  - callee Funh m2 EV2. pose proof (unh_run _ _ _ _ Lc EV2) as F2. pose proof (unh_nf _ _ _ _ Lc EV2) as N2.
    pose proof (bcs_fr Pvs _ _ _ _ _ _ _ F2 ltac:(unfold Pvs; intros; lia) J1) as J2.
    pose proof (fr_pn Pvs _ _ _ ltac:(unfold Pn; intros; tauto) F' F2) as F0. clear EV2 J1 F' F2 Lc La Lt. evs. pose proof (j_cur _ _ _ _ _ _ _ _ _ J2) as Lc.
    pose proof (fun m3 => rq_rn m1 m2 m3 t H H H (ld_vb _ _ _ _ _ (j_a _ _ _ _ _ _ _ _ _ J2)) F0 N2) as Z1.
    clear F0 N2. pose proof (fr_refl (RG Pq) m2) as F. g3.
    callee Ftan m3 EV3. pose proof (tan_run _ _ _ _ Lc EV3) as F3.
    pose proof (bcs_fr Ptg _ _ _ _ _ _ _ F3 ltac:(unfold Ptg; intros; lia) J2) as J3.
    pose proof (fr_pq Ptg _ _ _ ltac:(unfold Pq, Ptg; intros; lia) F F3) as F'. clear EV3 J2 F F3 Lc. evs.
    destruct J3 as [Lc La Lt (f & Lf & Ef) (y & Ly & By) (h & Lh & Bh) (j & Lj & Ej)]. g3.
    all: match goal with |- wp _ _ _ _ _ ?mk => assert (JK : bcs mk 2 t H H H);
      [ constructor; [ assumption | kept | kept | exists f; split; [ kept | exact Ef ] | exists h; split; [ kept | exact Bh ] | exists h; split; [ kept | exact Bh ] | exists j; split; [ kept | exact Ej ] ]
      | eapply (wp_impl ge empty_env _ (retQ tvoid (fun _ m3 => Rq m2 m3 t H H H))); [ refine (tl2_ty m2 mk t H H H _ JK _); assumption | ] ] end.
    subst Post. intros o L9 m9 Q. unfold retQ in *. cbn beta in *.
    destruct o as [ | | | [[v tv]|] ]; first [ exact I | exact (Z1 _ Q) | destruct v; cbn [cst tvoid] in Q |- *; intros; apply Z1; eapply Q; eassumption ].
  - eapply (wp_impl ge empty_env _ (retQ tvoid (fun _ m3 => Rq m1 m3 t H lo hi))); [ exact (tl2_ty m1 m1 t H lo hi _ J1 (fr_refl (RG Pq) m1)) | ].
    subst Post. intros o L2 m3 Q. unfold retQ in *. cbn beta in *.
    pose proof (rq_rn m1 m1 m3 t H lo hi (ld_vb _ _ _ _ _ La) F' (nf_fr (fun _ => False) _ _ (ld_vb _ _ _ _ _ La) (fr_refl _ m1) (fun d Q => False_ind _ Q))) as Z1.
    destruct o as [ | | | [[v tv]|] ]; first [ exact I | exact (Z1 Q) | destruct v; cbn [cst tvoid] in Q |- *; intros; apply Z1; eapply Q; eassumption ].
Qed.
Theorem act2_ty : forall m t0 m' vr t H lo hi, 0 <= t <= Int.max_signed -> bcs m 2 t H lo hi -> hb5 m ->
  eval_funcall function_entry2 ge m (Internal BA.f_exclamation_box_act_2) [] t0 m' vr ->
  exists mm a', PRE m mm /\ BoxAct2.ldrun ge mm m' /\ fr (RG P2) m mm
    /\ bcs mm a' t H (if t =? 0 then H else lo) (if t =? 0 then H else hi) /\ tkb (Int.repr 512) m mm /\ NF m mm
    /\ (a' = 2 \/ a' = 3 /\ cl mm Ob (oo + 176) 0 30 /\ cl mm Ob (oo + 228) (-8) 0).
Proof.
  intros m t0 m' vr t H lo hi Ht J Hb Ev. destruct (pre_split _ _ _ _ _ Ev) as (mm & t1 & vr1 & E1 & L).
  destruct (pre_ty m t1 mm vr1 t H lo hi Ht J Hb E1) as (m2 & a' & -> & Q). exists mm, a'. exact (conj (pre_inv _ _ _ _ (j_cur _ _ _ _ _ _ _ _ _ J) (j_fl _ _ _ _ _ _ _ _ _ J) Hb E1) (conj L Q)).
Qed.
End B.
