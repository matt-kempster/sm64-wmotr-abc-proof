(* ====================================================================== *)
(* SmaFoot (unwired, GOAL 2): the write footprint of the REAL              *)
(* set_mario_animation (mario.c), with load_patchable_table and dma_read  *)
(* (memory.c) run from their generated bodies, down to the libultra DMA   *)
(* floor (OsDmaFloor, TRUST 3.5).                                         *)
(*                                                                        *)
(* sma_foot: a call set_mario_animation(m, id), with m->animList the      *)
(* pinned list &gMarioAnimsBuf (offset 0), m->marioObj = (bo, oo) and     *)
(* the list's bufTarget = (bt, ot), changes memory only                   *)
(*   - inside the DMA buffer's BUFSZ bytes (bt, [ot, ot + 16384)): the    *)
(*     entry read is one of the table's 209, whose sizes all fit,          *)
(*   - in the list's currentAddr cell (ab, [4,8)),                        *)
(*   - in the three DMA globals (gDmaIoMesg, gDmaMesgQueue,               *)
(*     gMainReceivedMesg), and                                            *)
(*   - only if the animation changed: in Mario's object's animInfo cells  *)
(*     animID / animYTrans / curAnim / animFrame / animAccel, after which *)
(*     curAnim = (bt, ot) and animAccel = 0;                              *)
(* keeps every block and permission, and returns a non-pointer.  This is  *)
(* what the symbolic walk of act_freefall needs to answer the call         *)
(* (SymExec2 contract c_sma).                                              *)
(* ====================================================================== *)

From Coq Require Import ZArith List Lia Classical_Prop String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Memdata Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking Errors.
From SM64.Generated Require mario memory game_init.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked RealFrameValue CensusV2
  OsDmaFloor ActWriterSurface LinkedTwelve LptBody.
From SM64.Proofs.WMotRRequiresA Require Import AnimData DmaContent.
From SM64.Proofs Require RestSurface OutParamSurface.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Transparent Archi.ptr64.

(* ---------------------------------------------------------------------- *)
(* Footprints                                                             *)
(* ---------------------------------------------------------------------- *)

(* m differs from m0 only on W, with the same blocks and permissions *)
Definition foot (W : block -> Z -> Prop) (m0 m : mem) : Prop :=
  Mem.unchanged_on (fun b z => ~ W b z) m0 m /\ same_perms m0 m.

Lemma foot_refl : forall W m, foot W m m.
Proof. intros W m. split; [ apply Mem.unchanged_on_refl | split; [ reflexivity | tauto ] ]. Qed.

Lemma foot_step : forall W m0 m m', foot W m0 m ->
  Mem.unchanged_on (fun b z => ~ W b z) m m' -> same_perms m m' -> foot W m0 m'.
Proof.
  intros W m0 m m' (U & N & P) U' (N' & P'). split; [ eapply Mem.unchanged_on_trans; eauto | ].
  split; [ congruence | intros b z k p; rewrite P'; apply P ].
Qed.

Lemma foot_mono : forall (W W' : block -> Z -> Prop) m0 m,
  (forall b z, W b z -> W' b z) -> foot W m0 m -> foot W' m0 m.
Proof.
  intros W W' m0 m H (U & SP). split; [ | exact SP ].
  eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z N _ Wz. exact (N (H b z Wz)).
Qed.

Lemma store_perms : forall ch m b z v m', Mem.store ch m b z v = Some m' -> same_perms m m'.
Proof.
  intros ch m b z v m' S. split; [ exact (Mem.nextblock_store _ _ _ _ _ _ S) | ].
  intros b' z' k p. split; [ eapply Mem.perm_store_2; eauto | eapply Mem.perm_store_1; eauto ].
Qed.

Lemma store_foot : forall (W : block -> Z -> Prop) m0 m ch b z v m',
  Mem.store ch m b z v = Some m' -> (forall i, z <= i < z + size_chunk ch -> W b i) ->
  foot W m0 m -> foot W m0 m'.
Proof.
  intros W m0 m ch b z v m' S IN F. eapply foot_step; [ exact F | | exact (store_perms _ _ _ _ _ _ S) ].
  eapply Mem.store_unchanged_on; [ exact S | ]. intros i R N. exact (N (IN i R)).
Qed.

(* a cell outside the footprint reads the same *)
Lemma foot_load : forall W m0 m ch b z v, foot W m0 m ->
  (forall i, z <= i < z + size_chunk ch -> ~ W b i) ->
  Mem.load ch m0 b z = Some v -> Mem.load ch m b z = Some v.
Proof.
  intros W m0 m ch b z v (U & _) N L. eapply Mem.load_unchanged_on; [ exact U | | exact L ].
  intros i R. exact (N i R).
Qed.

(* ---------------------------------------------------------------------- *)
(* Plain statements always finish normally                                *)
(* ---------------------------------------------------------------------- *)

Fixpoint plain (s : statement) : bool :=
  match s with
  | Sskip | Sassign _ _ | Sset _ _ | Scall _ _ _ | Sbuiltin _ _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => plain a && plain b
  | _ => false
  end.

Lemma plain_normal : forall ge e le m s t le' m' out,
  exec_stmt function_entry2 ge e le m s t le' m' out -> plain s = true -> out = Out_normal.
Proof.
  intros ge e le m s t le' m' out H. induction H; intros P; cbn [plain] in P; try reflexivity;
    try discriminate P.
  - apply andb_prop in P as [_ P2]. exact (IHexec_stmt2 P2).
  - apply andb_prop in P as [P1 _]. exfalso. exact (H0 (IHexec_stmt P1)).
  - apply andb_prop in P as [P1 P2]. destruct b; [ exact (IHexec_stmt P1) | exact (IHexec_stmt P2) ].
Qed.

Lemma seq_plain : forall ge e le m s1 s2 t le' m' out,
  exec_stmt function_entry2 ge e le m (Ssequence s1 s2) t le' m' out -> plain s1 = true ->
  exists t1 le1 m1 t2, exec_stmt function_entry2 ge e le m s1 t1 le1 m1 Out_normal
    /\ exec_stmt function_entry2 ge e le1 m1 s2 t2 le' m' out.
Proof.
  intros ge e le m s1 s2 t le' m' out H P. inv H.
  - do 4 eexists. split; eassumption.
  - exfalso. match goal with H1 : exec_stmt _ _ _ _ _ s1 _ _ _ ?o, N : ?o <> Out_normal |- _ =>
      exact (N (plain_normal _ _ _ _ _ _ _ _ _ H1 P)) end.
Qed.

(* ---------------------------------------------------------------------- *)
(* Field paths: p->f1.f2...fk, with its offset in a composite env          *)
(* ---------------------------------------------------------------------- *)

Fixpoint fpath (ce : composite_env) (a : expr) : option (ident * Z) :=
  match a with
  | Ederef (Etempvar p _) (Tstruct _ _) => Some (p, 0)
  | Efield a' f _ =>
      match typeof a' with
      | Tstruct sid _ =>
          match ce ! sid with
          | Some co =>
              if complete_members ce (co_members co) then
                match field_offset ce f (co_members co), fpath ce a' with
                | OK (d, Full), Some (p, d0) => Some (p, d0 + d)
                | _, _ => None
                end
              else None
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

Lemma complete_members_stable : forall (env env' : composite_env),
  (forall id co, env ! id = Some co -> env' ! id = Some co) ->
  forall ms, complete_members env ms = true -> complete_members env' ms = true.
Proof.
  intros env env' Hext ms. induction ms as [| m ms IH]; intros H; [ reflexivity | ].
  cbn in *. apply andb_prop in H as [H1 H2]. rewrite (complete_type_stable env env' Hext _ H1).
  exact (IH H2).
Qed.

Lemma fpath_agree : forall (q lp : Clight.program) a x, linkorder q lp ->
  fpath (prog_comp_env q) a = Some x -> fpath (prog_comp_env lp) a = Some x.
Proof.
  intros q lp a. induction a; intros x LO H; cbn [fpath] in *; try discriminate H.
  - destruct a; try discriminate H. destruct t; try discriminate H. exact H.
  - destruct (typeof a) eqn:Ta; try discriminate H.
    destruct ((prog_comp_env q) ! i0) as [co|] eqn:Hco; try discriminate H.
    rewrite (linkorder_comp_env_extends lp q i0 co LO Hco).
    destruct (complete_members (prog_comp_env q) (co_members co)) eqn:Hc; try discriminate H.
    rewrite (complete_members_stable _ _ (fun id co' => linkorder_comp_env_extends lp q id co' LO) _ Hc).
    rewrite (linkorder_field_offset_agree lp q i (co_members co) LO Hc).
    destruct (field_offset (prog_comp_env q) i (co_members co)) as [[d bf]|]; try discriminate H.
    destruct bf; try discriminate H.
    destruct (fpath (prog_comp_env q) a) as [[p d0]|] eqn:Hp; try discriminate H.
    rewrite (IHa _ LO eq_refl). exact H.
Qed.

Lemma ptrofs_add_repr2 : forall o d1 d2,
  Ptrofs.add (Ptrofs.add o (Ptrofs.repr d1)) (Ptrofs.repr d2) = Ptrofs.add o (Ptrofs.repr (d1 + d2)).
Proof.
  intros o d1 d2. rewrite Ptrofs.add_assoc. f_equal.
  unfold Ptrofs.add at 1. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
Qed.

(* a field path evaluates, as an lvalue, to the root pointer plus its offset *)
Lemma fpath_lvalue : forall (ge : genv) e le m a p d loc ofs bf,
  fpath (genv_cenv ge) a = Some (p, d) ->
  eval_lvalue ge e le m a loc ofs bf ->
  exists o, le ! p = Some (Vptr loc o) /\ ofs = Ptrofs.add o (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros ge e le m a. induction a; intros p d loc ofs bf HP HL; cbn [fpath] in HP; try discriminate HP.
  - destruct a; try discriminate HP. destruct t; try discriminate HP. injection HP as <- <-.
    inv HL. match goal with Hx : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      apply eval_expr_Etempvar_val in Hx; exists ofs; split; [ exact Hx | ] end.
    split; [ rewrite Ptrofs.add_zero; reflexivity | reflexivity ].
  - destruct (typeof a) eqn:Ta; try discriminate HP.
    destruct ((genv_cenv ge) ! i0) as [co|] eqn:Hco; try discriminate HP.
    destruct (complete_members (genv_cenv ge) (co_members co)); try discriminate HP.
    destruct (field_offset (genv_cenv ge) i (co_members co)) as [[d1 bf1]|] eqn:Hfo; try discriminate HP.
    destruct bf1; try discriminate HP.
    destruct (fpath (genv_cenv ge) a) as [[p0 d0]|] eqn:Hp; try discriminate HP.
    injection HP as <- <-.
    apply eval_lvalue_Efield_inv in HL as (o0 & id & att & co' & delta & Hbase & Hco' & Hofs & Hcase).
    destruct Hcase as [(Hty & Hfo') | (Hty & _)]; rewrite Ta in Hty; [ | discriminate Hty ].
    injection Hty as <- <-. rewrite Hco in Hco'. injection Hco' as <-. rewrite Hfo in Hfo'.
    injection Hfo' as <- <-.
    (* the base is a struct-typed path: evaluated by address *)
    assert (BL : exists l1 o1 b1, eval_lvalue ge e le m a l1 o1 b1 /\ loc = l1 /\ o0 = o1).
    { destruct a; cbn [fpath] in Hp; try discriminate Hp.
      - apply eval_expr_Ederef_load in Hbase as (l1 & o1 & b1 & HL1 & HD).
        pose proof Ta as Ta'; cbn [typeof] in Ta'; rewrite Ta' in HD.
        apply deref_loc_aggregate_eq in HD as [-> ->]; [ | right; reflexivity ].
        exists l1, o1, b1. auto.
      - apply eval_expr_Efield_load in Hbase as (l1 & o1 & b1 & HL1 & HD).
        pose proof Ta as Ta'; cbn [typeof] in Ta'; rewrite Ta' in HD.
        apply deref_loc_aggregate_eq in HD as [-> ->]; [ | right; reflexivity ].
        exists l1, o1, b1. auto. }
    destruct BL as (l1 & o1 & b1 & HL1 & -> & ->).
    destruct (IHa _ _ _ _ _ eq_refl HL1) as (o & Hg & -> & _).
    exists o. split; [ exact Hg | split; [ subst ofs; apply ptrofs_add_repr2 | reflexivity ] ].
Qed.

(* a by-value field path, read *)
Lemma fpath_load : forall (ge : genv) e le m a p d ch v b o,
  fpath (genv_cenv ge) a = Some (p, d) -> access_mode (typeof a) = By_value ch ->
  le ! p = Some (Vptr b o) ->
  eval_expr ge e le m a v ->
  Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some v.
Proof.
  intros ge e le m a p d ch v b o HP Hac Hg Hev.
  assert (LV : exists loc ofs bf, eval_lvalue ge e le m a loc ofs bf /\ deref_loc (typeof a) m loc ofs bf v).
  { destruct a; cbn [fpath] in HP; try discriminate HP.
    - destruct a; try discriminate HP. destruct t; try discriminate HP.
      cbn [typeof] in Hac. discriminate Hac.
    - apply eval_expr_Efield_load in Hev. exact Hev. }
  destruct LV as (loc & ofs & bf & HL & HD).
  destruct (fpath_lvalue _ _ _ _ _ _ _ _ _ _ HP HL) as (o' & Hg' & -> & ->).
  rewrite Hg in Hg'. injection Hg' as -> ->.
  inv HD; rewrite Hac in *; try discriminate.
  match goal with H : By_value _ = By_value _ |- _ => injection H as <- end. assumption.
Qed.

(* a by-value field path, written *)
Lemma fpath_store : forall (ge : genv) e le m a1 a2 t le' m' out p d ch b o,
  fpath (genv_cenv ge) a1 = Some (p, d) -> access_mode (typeof a1) = By_value ch ->
  le ! p = Some (Vptr b o) ->
  exec_stmt function_entry2 ge e le m (Sassign a1 a2) t le' m' out ->
  exists v v', eval_expr ge e le m a2 v /\ sem_cast v (typeof a2) (typeof a1) m = Some v'
    /\ Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) v' = Some m'
    /\ le' = le /\ out = Out_normal.
Proof.
  intros ge e le m a1 a2 t le' m' out p d ch b o HP Hac Hg H. inv H.
  match goal with HL : eval_lvalue _ _ _ _ a1 _ _ _ |- _ =>
    destruct (fpath_lvalue _ _ _ _ _ _ _ _ _ _ HP HL) as (o' & Hg' & -> & ->) end.
  rewrite Hg in Hg'. injection Hg' as -> ->.
  match goal with H2 : eval_expr _ _ _ _ a2 ?v2, H3 : sem_cast ?v2 _ _ _ = Some ?v |- _ =>
    exists v2, v; split; [ exact H2 | split; [ exact H3 | ] ] end.
  split; [ | auto ].
  match goal with HA : assign_loc _ _ _ _ _ _ _ _ |- _ => inv HA end; rewrite Hac in *; try discriminate.
  match goal with H : By_value _ = By_value _ |- _ => injection H as <- end. assumption.
Qed.

(* ---------------------------------------------------------------------- *)
(* The libultra calls and dma_read, under the floor                      *)
(* ---------------------------------------------------------------------- *)

Ltac crush_match H :=
  repeat match type of H with
         | context [ match ?x with _ => _ end ] => destruct x; try discriminate H
         end;
  repeat match goal with
         | E : (_ && _)%bool = true |- _ => apply andb_prop in E as [? ?]
         end;
  repeat match goal with
         | E : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in E; subst
         end.

Section SF.
Variable lp : Clight.program.
Hypothesis Hlink : linked12 lp.
Hypothesis Hfloor : os_dma_floor.
Variables ab bt biom bmq brm : block.
Variable ot : ptrofs.
Hypothesis Hab : Genv.find_symbol (lp_ge lp) mario._gMarioAnimsBuf = Some ab.
Hypothesis Hiom : Genv.find_symbol (lp_ge lp) memory._gDmaIoMesg = Some biom.
Hypothesis Hmq : Genv.find_symbol (lp_ge lp) memory._gDmaMesgQueue = Some bmq.
Hypothesis Hrm : Genv.find_symbol (lp_ge lp) memory._gMainReceivedMesg = Some brm.

Let LO_memory : linkorder memory.prog lp := linked12_LO_memory lp Hlink.
Let LO_mario : linkorder mario.prog lp := linked12_LO_mario lp Hlink.

(* the DMA footprint: the BUFSZ bytes at the buffer (bt, ot), the three
   DMA globals *)
Definition Wd (b : block) (z : Z) : Prop :=
  (b = bt /\ Ptrofs.unsigned ot <= z < Ptrofs.unsigned ot + BUFSZ) \/ (b = biom /\ 0 <= z < SZ_IOMESG)
  \/ (b = bmq /\ 0 <= z < SZ_MESGQ) \/ (b = brm /\ 0 <= z < 4).
(* ... and the list's currentAddr cell *)
Definition Wl (b : block) (z : Z) : Prop := Wd b z \/ (b = ab /\ 4 <= z < 8).

Lemma cenv_lp : genv_cenv (lp_ge lp) = prog_comp_env lp.
Proof. reflexivity. Qed.

Lemma uadd : forall o d, 0 <= d -> Ptrofs.unsigned o + d < Ptrofs.modulus ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
Proof.
  intros o d D B. unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d).
  - apply Ptrofs.unsigned_repr. pose proof (Ptrofs.unsigned_range o). unfold Ptrofs.max_unsigned. lia.
  - pose proof (Ptrofs.unsigned_range o). unfold Ptrofs.max_unsigned. lia.
Qed.

Lemma path_load : forall q a p d ch le m v b o, linkorder q lp ->
  fpath (prog_comp_env q) a = Some (p, d) -> access_mode (typeof a) = By_value ch ->
  le ! p = Some (Vptr b o) -> eval_expr (lp_ge lp) empty_env le m a v ->
  Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some v.
Proof.
  intros q a p d ch le m v b o LO HP Hac Hg Hev.
  eapply fpath_load; [ rewrite cenv_lp; eapply fpath_agree; eassumption | exact Hac | exact Hg | exact Hev ].
Qed.

Lemma path_store : forall q a1 a2 le m t le' m' out p d ch b o, linkorder q lp ->
  fpath (prog_comp_env q) a1 = Some (p, d) -> access_mode (typeof a1) = By_value ch ->
  le ! p = Some (Vptr b o) ->
  exec_stmt function_entry2 (lp_ge lp) empty_env le m (Sassign a1 a2) t le' m' out ->
  exists v v', eval_expr (lp_ge lp) empty_env le m a2 v /\ sem_cast v (typeof a2) (typeof a1) m = Some v'
    /\ Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) v' = Some m'
    /\ le' = le /\ out = Out_normal.
Proof.
  intros q a1 a2 le m t le' m' out p d ch b o LO HP Hac Hg H.
  eapply fpath_store; [ rewrite cenv_lp; eapply fpath_agree; eassumption | exact Hac | exact Hg | exact H ].
Qed.

(* ---- load_patchable_table: its real body, for ANY index ---- *)

(* the DMA table's entry array: table->anim[index].f *)
Definition ent_e (f : ident) : expr :=
  Efield (Ederef (Ebinop Oadd
     (Efield (Ederef (Etempvar memory._table (tptr (Tstruct memory._DmaTable noattr)))
                (Tstruct memory._DmaTable noattr)) memory._anim
             (tarray (Tstruct memory._OffsetSizePair noattr) 1))
     (Etempvar memory._index tint) (tptr (Tstruct memory._OffsetSizePair noattr)))
     (Tstruct memory._OffsetSizePair noattr)) f tuint.

Lemma arr_path : fpath (prog_comp_env memory.prog)
   (Efield (Ederef (Etempvar memory._table (tptr (Tstruct memory._DmaTable noattr)))
                (Tstruct memory._DmaTable noattr)) memory._anim
             (tarray (Tstruct memory._OffsetSizePair noattr) 1)) = Some (memory._table, 8).
Proof. vm_compute. reflexivity. Qed.

Lemma osp_co : exists co, (prog_comp_env memory.prog) ! memory._OffsetSizePair = Some co
  /\ co_sizeof co = 8 /\ complete_members (prog_comp_env memory.prog) (co_members co) = true
  /\ field_offset (prog_comp_env memory.prog) memory._offset (co_members co) = OK (0, Full)
  /\ field_offset (prog_comp_env memory.prog) memory._size (co_members co) = OK (4, Full).
Proof.
  assert (X : match (prog_comp_env memory.prog) ! memory._OffsetSizePair with
              | Some c => Z.eqb (co_sizeof c) 8 && complete_members (prog_comp_env memory.prog) (co_members c)
                  && match field_offset (prog_comp_env memory.prog) memory._offset (co_members c),
                           field_offset (prog_comp_env memory.prog) memory._size (co_members c) with
                     | OK (d1, Full), OK (d2, Full) => Z.eqb d1 0 && Z.eqb d2 4
                     | _, _ => false end
              | None => false end = true) by (vm_compute; reflexivity).
  destruct ((prog_comp_env memory.prog) ! memory._OffsetSizePair) as [co|]; [ | discriminate X ].
  exists co. split; [ reflexivity | ].
  apply andb_prop in X as [X X3]. apply andb_prop in X as [X1 X2].
  destruct (field_offset _ memory._offset _) as [[d1 [|]]|]; try discriminate X3.
  destruct (field_offset _ memory._size _) as [[d2 [|]]|]; try discriminate X3.
  apply andb_prop in X3 as [X3 X4]. apply Z.eqb_eq in X1, X3, X4. subst d1 d2. auto.
Qed.

Lemma ent_load : forall f d le m v btab otab i,
  (f = memory._offset /\ d = 0) \/ (f = memory._size /\ d = 4) ->
  le ! memory._table = Some (Vptr btab otab) -> le ! memory._index = Some (Vint i) ->
  0 <= Int.signed i -> Ptrofs.unsigned otab + 8 + 8 * Int.signed i + d < Ptrofs.modulus ->
  eval_expr (lp_ge lp) empty_env le m (ent_e f) v ->
  Mem.load Mint32 m btab (Ptrofs.unsigned otab + 8 + 8 * Int.signed i + d) = Some v.
Proof.
  intros f d le m v btab otab i Hf Ht Hi I0 I1 Hev.
  destruct osp_co as (co & Hco & Sz & Cm & Fo & Fs).
  pose proof (linkorder_comp_env_extends lp memory.prog _ _ LO_memory Hco) as Hco'.
  assert (FO : field_offset (prog_comp_env lp) f (co_members co) = OK (d, Full)).
  { rewrite (linkorder_field_offset_agree lp memory.prog f (co_members co) LO_memory Cm).
    destruct Hf as [[-> ->] | [-> ->]]; assumption. }
  unfold ent_e in Hev.
  apply eval_expr_Efield_load in Hev as (l & ofs & bf & HL & HD).
  apply eval_lvalue_Efield_inv in HL as (o0 & id & att & co' & delta & Hbase & Hco2 & Hofs & Hcase).
  destruct Hcase as [(Hty & Hfo) | (Hty & _)]; cbn [typeof] in Hty; [ | discriminate Hty ].
  injection Hty as <- <-. rewrite cenv_lp in Hco2, Hfo. rewrite Hco' in Hco2. injection Hco2 as <-.
  rewrite FO in Hfo. injection Hfo as <- <-.
  apply eval_expr_Ederef_load in Hbase as (l1 & o1 & b1 & HL1 & HD1).
  apply deref_loc_aggregate_eq in HD1 as [-> ->]; [ | right; reflexivity ].
  apply eval_lvalue_Ederef_base in HL1.
  inv HL1; [ | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ].
  match goal with H : eval_expr _ _ _ _ (Etempvar memory._index _) _ |- _ =>
    apply eval_expr_Etempvar_val in H; rewrite Hi in H; injection H as <- end.
  match goal with H : eval_expr _ _ _ _ (Efield _ _ _) _ |- _ =>
    apply eval_expr_Efield_load in H as (l2 & o2 & b2 & HL2 & HD2) end.
  pose proof (fpath_agree _ _ _ _ LO_memory arr_path) as AP. rewrite <- cenv_lp in AP.
  destruct (fpath_lvalue _ _ _ _ _ _ _ _ _ _ AP HL2) as (o3 & Hg & -> & ->).
  rewrite Ht in Hg. injection Hg as <- <-.
  inv HD2; match goal with Hac : access_mode _ = _ |- _ => cbn in Hac; try discriminate Hac end.
  match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => rename H into Hop end.
  cbn [typeof] in Hop. unfold sem_binary_operation, sem_add, tarray, tint in Hop.
  cbn [classify_add typeconv remove_attributes change_attributes] in Hop.
  unfold sem_add_ptr_int in Hop. rewrite cenv_lp in Hop.
  cbn [sizeof] in Hop. rewrite Hco', Sz in Hop. injection Hop as <- Ho1.
  inv HD; match goal with Hac : access_mode _ = _ |- _ => cbn in Hac; try discriminate Hac end.
  match goal with H : By_value _ = By_value _ |- _ => injection H as <- end.
  match goal with H : Mem.loadv _ _ _ = Some _ |- _ => cbn [Mem.loadv] in H; rename H into HLd end.
  pose proof (Ptrofs.unsigned_range otab) as Ro.
  assert (Rd : 0 <= d <= 4) by (destruct Hf as [[_ ->] | [_ ->]]; lia).
  match type of HLd with Mem.load _ _ _ ?z = _ =>
    replace z with (Ptrofs.unsigned otab + 8 + 8 * Int.signed i + d) in HLd; [ exact HLd | ] end.
  try rewrite Hofs; try rewrite <- Ho1; unfold ptrofs_of_int.
  assert (E8 : Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints i) = Ptrofs.repr (8 * Int.signed i)).
  { unfold Ptrofs.mul, Ptrofs.of_ints. rewrite !Ptrofs.unsigned_repr; [ reflexivity | | ];
      unfold Ptrofs.max_unsigned; pose proof Ptrofs.modulus_pos; lia. }
  rewrite E8, !ptrofs_add_repr2. rewrite uadd; lia.
Qed.

(* the bound check (u32) index < count *)
Lemma olt_ix : forall ce v2 w n m v,
  sem_cast v2 tint tuint m = Some w ->
  sem_binary_operation ce Olt w tuint (Vint n) tuint m = Some v ->
  bool_val v tint m = Some true -> exists i, v2 = Vint i /\ Int.unsigned i < Int.unsigned n.
Proof.
  intros ce v2 w n m v Hc Ho Hb.
  destruct v2; unfold sem_cast, Archi.ptr64 in Hc; cbn in Hc; try discriminate Hc; injection Hc as <-;
    cbn in Ho; unfold sem_binarith, sem_cast, Archi.ptr64 in Ho; cbn in Ho; try discriminate Ho.
  injection Ho as <-. unfold Int.ltu in Hb. destruct (zlt (Int.unsigned i) (Int.unsigned n)) as [L | L].
  - exists i. auto.
  - cbn in Hb. discriminate Hb.
Qed.

Section LPT.
Variable m : mem.
Variables btab bga : block.
Variable otab : ptrofs.
Hypothesis Hbuf0 : Mem.load Mptr m ab 8 = Some (Vptr bt ot).
Hypothesis Htp0 : Mem.load Mptr m ab 0 = Some (Vptr btab otab).
Hypothesis Hga : Genv.find_symbol (lp_ge lp) game_init._gMarioAnims = Some bga.
Hypothesis Htab : tab_all m btab otab bga.
Hypothesis Hotab : Ptrofs.unsigned otab + TABSZ <= Ptrofs.modulus.
Hypothesis Hot : Ptrofs.unsigned ot + BUFSZ < Ptrofs.modulus.

Ltac pl Hv p d ch Hle L :=
  match type of Hv with eval_expr _ _ _ _ ?a _ =>
    pose proof (path_load memory.prog a p d ch _ _ _ _ _ LO_memory eq_refl eq_refl Hle Hv) as L end.
Ltac sset H := inv H;
  match goal with Hx : eval_expr _ _ _ _ _ _ |- _ => rename Hx into Hv end.
Ltac tget := repeat (rewrite PTree.gss || (rewrite PTree.gso by discriminate)); try reflexivity; try assumption.

Lemma lpt_foot : forall v2 t m' vres,
    eval_funcall function_entry2 (lp_ge lp) m
      (Internal memory.f_load_patchable_table) [Vptr ab Ptrofs.zero; v2] t m' vres ->
    foot Wl m m'.
Proof.
  intros v2 t m' vres Hevf.
  destruct Htab as (Tc & Ts & Te).
  inv Hevf.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    change (fn_vars memory.f_load_patchable_table) with (@nil (ident * type)) in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbind end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into Hbody end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => rename Hfr into Hfree end.
  match goal with Hr : outcome_result_value _ _ _ _ |- _ => clear Hr end.
  change (blocks_of_env (lp_ge lp) empty_env) with (@nil (block * Z * Z)) in Hfree. inv Hfree.
  cbn [bind_parameter_temps memory.f_load_patchable_table fn_params] in Hbind. injection Hbind as <-.
  match type of Hbody with exec_stmt _ _ _ ?le _ _ _ _ _ _ => 
    assert (Hl : le ! memory._list = Some (Vptr ab Ptrofs.zero)) by reflexivity;
    assert (Hi : le ! memory._index = Some v2) by reflexivity; generalize dependent le end.
  intros le Hbody Hl Hi.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ Hbody eq_refl) as (?tA & ?leA & ?mA & ?tB & HA & HB). clear Hbody.
  sset HA. clear Hv.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB eq_refl) as (?tA & ?leA & ?mA & ?tB & HA & HC). clear HB.
  sset HA.
  match type of Hv with eval_expr _ _ ?le0 _ _ _ =>
    assert (Hl1 : le0 ! memory._list = Some (Vptr ab Ptrofs.zero)) by tget end.
  pl Hv memory._list 0 Mptr Hl1 L.
  match type of L with Mem.loadv _ ?mm _ = Some ?vv => change (Mem.load Mptr mm ab 0 = Some vv) in L end.
  rewrite Htp0 in L. injection L as <-. clear Hv.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HC eq_refl) as (?tA & ?leA & ?mA & ?tB & HD & HE). clear HC.
  inv HE.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HD eq_refl) as (?tA & ?leA & ?mA & ?tB & HA & HB). clear HD.
  sset HA.
  match type of Hv with eval_expr _ _ ?le0 _ _ _ => set (lx1 := le0) in * end.
  assert (Hl2 : lx1 ! memory._list = Some (Vptr ab Ptrofs.zero)) by (unfold lx1; tget).
  assert (Hi2 : lx1 ! memory._index = Some v2) by (unfold lx1; tget).
  assert (Ht2 : lx1 ! memory._table = Some (Vptr btab otab)) by (unfold lx1; tget).
  clearbody lx1. clear Hl1 Hl Hi.
  pose proof (Ptrofs.unsigned_range otab) as Ro.
  assert (ETS : TABSZ = 1680) by reflexivity.
  pl Hv memory._table 0 Mint32 Ht2 L. cbn [Mem.loadv] in L. rewrite Ptrofs.add_zero, Tc in L.
  injection L as <-. clear Hv.
  inv HB.
  match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename Hx into HK; destruct b end;
    [ | inv HK; apply foot_refl ].
  (* index < 209 *)
  assert (IX : exists i, v2 = Vint i /\ 0 <= Int.signed i < ANIM_COUNT).
  { match goal with Hc : eval_expr _ _ _ _ (Ebinop Olt _ _ _) _ |- _ => inv Hc end;
      [ | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ].
    repeat match goal with
    | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in H
    | H : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv H
    | H : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv H end.
    match goal with H : (PTree.set _ _ _) ! memory._t'1 = _ |- _ => rewrite PTree.gss in H; injection H as <- end.
    match goal with H : (PTree.set _ _ _) ! memory._index = _ |- _ =>
      rewrite PTree.gso in H by discriminate; rewrite Hi2 in H; injection H as <- end.
    cbn [typeof] in *.
    match goal with Hcs : sem_cast v2 _ _ _ = Some _, Hop : sem_binary_operation _ Olt _ _ _ _ _ = Some _,
                    Hb : bool_val _ _ _ = Some true |- _ =>
      destruct (olt_ix _ _ _ _ _ _ Hcs Hop Hb) as (i & -> & Lt) end.
    change (Int.unsigned (Int.repr ANIM_COUNT)) with 209 in Lt.
    exists i. split; [ reflexivity | ]. pose proof (Int.unsigned_range i).
    rewrite Int.signed_eq_unsigned by (change Int.max_signed with 2147483647; lia).
    unfold ANIM_COUNT. lia. }
  destruct IX as (i & -> & Ri).
  destruct (all_ents_ix _ Ri) as (o & s & IE).
  destruct (all_ents_fit _ _ _ IE) as (_ & O0 & S0 & RB & RM & GS).
  destruct (Te _ _ _ IE) as (To & Tz).
  repeat match goal with H : bool_val _ _ _ = _ |- _ => clear H | H : eval_expr _ _ _ _ _ _ |- _ => clear H end.
  match type of HK with exec_stmt _ _ _ ?le0 _ _ _ _ _ _ => set (lx2 := le0) in * end.
  assert (Hl3 : lx2 ! memory._list = Some (Vptr ab Ptrofs.zero)) by (unfold lx2; tget).
  assert (Hi3 : lx2 ! memory._index = Some (Vint i)) by (unfold lx2; tget).
  assert (Ht3 : lx2 ! memory._table = Some (Vptr btab otab)) by (unfold lx2; tget).
  clearbody lx2. clear Hl2 Hi2 Ht2.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK eq_refl) as (?tA & ?leA & ?mA & ?tB & HA1 & HB1). clear HK.
  (* addr = table->srcAddr + table->anim[index].offset *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HA1 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA2 & HB2). clear HA1.
  sset HA2. pl Hv memory._table 4 Mptr Ht3 L. cbn [Mem.loadv] in L.
  rewrite uadd in L by lia. change Mptr with Mint32 in L. rewrite Ts in L. injection L as <-. clear Hv.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB2 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA3 & HB3). clear HB2.
  sset HA3.
  apply (ent_load memory._offset 0 _ _ _ btab otab i (or_introl (conj eq_refl eq_refl))) in Hv;
    [ | tget | tget | lia | unfold ANIM_COUNT in Ri; lia ].
  rewrite Z.add_0_r, To in Hv. injection Hv as <-.
  sset HB3. inv Hv; [ | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ].
  repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in H end.
  match goal with H : _ ! memory._t'4 = Some _ |- _ =>
    rewrite PTree.gso, PTree.gss in H by discriminate; injection H as <- end.
  match goal with H : _ ! memory._t'5 = Some _ |- _ => rewrite PTree.gss in H; injection H as <- end.
  match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => rename H into Hop end.
  assert (Ro' : 0 <= o <= Int.max_unsigned)
    by (pose proof (Int.unsigned_range (rnd16 (Int.repr s))); change Int.max_unsigned with 4294967295; lia).
  match type of Hop with _ = Some ?vv => assert (Ea : exists oa, vv = Vptr bga oa /\ Ptrofs.unsigned oa = o) end.
  { eexists. split; [ cbn in Hop; injection Hop as <-; reflexivity | ].
    rewrite Ptrofs.add_zero_l. unfold ptrofs_of_int, Ptrofs.of_intu, Ptrofs.of_int.
    rewrite Int.unsigned_repr by exact Ro'.
    rewrite Ptrofs.mul_commut, Ptrofs.mul_one. apply Ptrofs.unsigned_repr.
    change Ptrofs.max_unsigned with Int.max_unsigned. exact Ro'. }
  clear Hop. destruct Ea as (oa & -> & Uoa).
  match type of HB1 with exec_stmt _ _ _ ?le0 _ _ _ _ _ _ => set (lx3 := le0) in * end.
  assert (Hl4 : lx3 ! memory._list = Some (Vptr ab Ptrofs.zero)) by (unfold lx3; tget).
  assert (Hi4 : lx3 ! memory._index = Some (Vint i)) by (unfold lx3; tget).
  assert (Ht4 : lx3 ! memory._table = Some (Vptr btab otab)) by (unfold lx3; tget).
  assert (Ha4 : lx3 ! memory._addr = Some (Vptr bga oa)) by (unfold lx3; tget).
  clearbody lx3. clear Hl3 Hi3 Ht3.
  (* size = table->anim[index].size *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB1 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA2 & HB2). clear HB1.
  sset HA2.
  apply (ent_load memory._size 4 _ _ _ btab otab i (or_intror (conj eq_refl eq_refl)) Ht4 Hi4) in Hv;
    [ | lia | unfold ANIM_COUNT in Ri; lia ].
  replace (Ptrofs.unsigned otab + 8 + 8 * Int.signed i + 4)
    with (Ptrofs.unsigned otab + 12 + 8 * Int.signed i) in Hv by lia.
  rewrite Tz in Hv. injection Hv as <-.
  (* if (addr != list->currentAddr) *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB2 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA1 & HB1). clear HB2.
  sset HA1. clear Hv. inv HB1.
  match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename Hx into HK; destruct b end;
    [ | inv HK; apply foot_refl ].
  repeat match goal with H : bool_val _ _ _ = _ |- _ => clear H | H : eval_expr _ _ _ _ _ _ |- _ => clear H end.
  match type of HK with exec_stmt _ _ _ ?le0 _ _ _ _ _ _ => set (lx4 := le0) in * end.
  assert (Hl5 : lx4 ! memory._list = Some (Vptr ab Ptrofs.zero)) by (unfold lx4; tget).
  assert (Ha5 : lx4 ! memory._addr = Some (Vptr bga oa)) by (unfold lx4; tget).
  assert (Hs5 : lx4 ! memory._size = Some (Vint (Int.repr s))) by (unfold lx4; tget).
  clearbody lx4. clear Hl4 Hi4 Ht4 Ha4.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK eq_refl) as (?tA & ?leA & ?mA & ?tB & HA1 & HB1). clear HK.
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HA1 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA2 & HB2). clear HA1.
  sset HA2. pl Hv memory._list 8 Mptr Hl5 L.
  match type of L with Mem.loadv _ ?mm _ = Some ?vv => change (Mem.load Mptr mm ab 8 = Some vv) in L end.
  rewrite Hbuf0 in L. injection L as <-. clear Hv.
  (* dma_read(list->bufTarget, addr, addr + size) *)
  destruct (scall_evar_inv _ _ _ _ _ _ _ _ _ _ _ HB2 (PTree.gempty _ _) eq_refl)
    as (bl & fd & tyargs & tyres & cc & vargs & vres1 & Hs & Hfd & Hcl & Hel & Hevl & -> & _).
  cbn in Hcl. injection Hcl as <- <- <-.
  assert (Efd : fd = Internal memory.f_dma_read).
  { eapply RestSurface.resolves_pin_fd;
      [ exact LO_memory | exact memory_defmap_dma_read | exists bl; split; eassumption ]. }
  subst fd.
  repeat match goal with H : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H end.
  match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H end;
    [ | match goal with H : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv H end ].
  repeat match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply eval_expr_Etempvar_val in H end.
  repeat match goal with H : (PTree.set memory._t'3 _ _) ! _ = Some _ |- _ =>
    first [ rewrite PTree.gss in H | rewrite PTree.gso in H by discriminate ];
    first [ rewrite Ha5 in H | rewrite Hs5 in H | idtac ]; injection H as <- end.
  match goal with H : sem_binary_operation _ Oadd _ _ _ _ _ = Some _ |- _ => rename H into Hop end.
  assert (Rs : 0 <= s <= 1048576) by (unfold GA_SIZE in GS; lia).
  match type of Hop with _ = Some ?vv => assert (Ee : exists oe, vv = Vptr bga oe /\ dma_n oa oe = rnd16 (Int.repr s)) end.
  { eexists. split; [ cbn in Hop; injection Hop as <-; reflexivity | ].
    unfold dma_n, rnd16. do 2 f_equal.
    unfold ptrofs_of_int, Ptrofs.of_ints. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
    rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l.
    rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    unfold Ptrofs.divs. rewrite !Ptrofs.signed_repr
      by (change Ptrofs.min_signed with (-2147483648); change Ptrofs.max_signed with 2147483647; lia).
    rewrite Z.quot_1_r. unfold Ptrofs.to_int.
    rewrite Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 4294967295; lia). reflexivity. }
  destruct Ee as (oe & -> & En). clear Hop.
  repeat match goal with H : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
  destruct (dma_read_gen lp Hlink Hfloor bga biom bmq brm Hga Hiom Hmq Hrm _ _ _ _ _ _ _ _ Hevl)
    as (_ & UO & SP & _).
  { rewrite En. lia. }
  { rewrite En. try rewrite Uoa. change Ptrofs.modulus with 4294967296. lia. }
  rewrite En in UO.
  match type of UO with Mem.unchanged_on _ ?ma ?mb => assert (F1 : foot Wl ma mb) end.
  { split; [ | exact SP ]. eapply Mem.unchanged_on_implies; [ exact UO | ].
    intros b z N _. unfold Wl, Wd, SZ_IOMESG, SZ_MESGQ in N.
    unfold dfoot, outside, SZ_IOMESG, SZ_MESGQ. rewrite Ptrofs.unsigned_zero.
    repeat split.
    - destruct (peq b bt) as [-> | NE]; [ right | left; exact NE ].
      assert (~ (Ptrofs.unsigned ot <= z < Ptrofs.unsigned ot + BUFSZ)) by tauto. lia.
    - destruct (peq b biom) as [-> | NE]; [ right | left; exact NE ].
      assert (~ (0 <= z < 20)) by tauto. lia.
    - destruct (peq b bmq) as [-> | NE]; [ right | left; exact NE ].
      assert (~ (0 <= z < 24)) by tauto. lia.
    - destruct (peq b brm) as [-> | NE]; [ right | left; exact NE ].
      assert (~ (0 <= z < 4)) by tauto. lia. }
  (* list->currentAddr = addr; ret = 1 *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB1 eq_refl) as (?tA & ?leA & ?mA & ?tB & HA1 & HB3). clear HB1.
  inv HB3.
  match type of HA1 with exec_stmt _ _ _ ?le0 _ (Sassign ?a1 _) _ _ _ _ =>
    assert (Hl6 : le0 ! memory._list = Some (Vptr ab Ptrofs.zero)) by tget;
    destruct (path_store memory.prog a1 _ _ _ _ _ _ _ memory._list 4 Mptr ab Ptrofs.zero LO_memory
                eq_refl eq_refl Hl6 HA1) as (w & w' & _ & _ & S & _ & _) end.
  change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4))) with 4 in S.
  eapply store_foot; [ exact S | | exact F1 ].
  intros z R. right. split; [ reflexivity | ]. change (size_chunk Mptr) with 4 in R. lia.
Qed.
End LPT.

(* ---- stores through one tracked pointer temp, at listed cells ---- *)
Section PW.
Variable W : block -> Z -> Prop.
Variable m0 : mem.
Variable p : ident.
Variables (b : block) (o : ptrofs).
Variable cells : list (Z * memory_chunk).
Variable Extra : mem -> Prop.
Variable keep : list (ident * val).
Hypothesis Hcells : forall d ch i, In (d, ch) cells ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) <= i
    < Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) + size_chunk ch -> W b i.
Hypothesis Hextra : forall d ch m v m', In (d, ch) cells ->
  Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) v = Some m' -> Extra m -> Extra m'.

Definition pF (m : mem) : Prop := foot W m0 m /\ Extra m.
Definition pG (le : temp_env) : Prop :=
  le ! p = Some (Vptr b o) /\ (forall x v, In (x, v) keep -> le ! x = Some v).
Definition pset_ok (id : ident) (a : expr) : bool :=
  negb (Pos.eqb id p) && forallb (fun kv => negb (Pos.eqb (fst kv) id)) keep.
Definition pstore_ok (a1 a2 : expr) : bool :=
  match fpath (prog_comp_env mario.prog) a1, access_mode (typeof a1) with
  | Some (p', d), By_value ch =>
      Pos.eqb p' p && existsb (fun c => Z.eqb (fst c) d && proj_sumbool (chunk_eq (snd c) ch)) cells
  | _, _ => false
  end.

Lemma pset_sound : forall id a le m v,
    pset_ok id a = true -> pG le -> pF m ->
    eval_expr (lp_ge lp) empty_env le m a v -> pG (PTree.set id v le).
Proof.
  intros id a le m v Hok (HG & HK) _ _. unfold pset_ok in Hok. apply andb_prop in Hok as [Hok Hk].
  apply negb_true_iff, Pos.eqb_neq in Hok. rewrite forallb_forall in Hk.
  split; [ rewrite PTree.gso by congruence; exact HG | ].
  intros x w I. specialize (Hk _ I). cbn [fst] in Hk. apply negb_true_iff, Pos.eqb_neq in Hk.
  rewrite PTree.gso by congruence. exact (HK x w I).
Qed.

Lemma pstore_sound : forall a1 a2 le m t le' m' out,
    pstore_ok a1 a2 = true -> pG le ->
    exec_stmt function_entry2 (lp_ge lp) empty_env le m (Sassign a1 a2) t le' m' out ->
    pF m -> pF m'.
Proof.
  intros a1 a2 le m t le' m' out Hok (HG & _) H (F & X).
  unfold pstore_ok in Hok.
  destruct (fpath (prog_comp_env mario.prog) a1) as [[p' d]|] eqn:HP; [ | discriminate Hok ].
  destruct (access_mode (typeof a1)) eqn:Hac; try discriminate Hok.
  apply andb_prop in Hok as [Hp Hc]. apply Pos.eqb_eq in Hp. subst p'.
  apply existsb_exists in Hc as ([d' ch'] & Hin & Hc). cbn [fst snd] in Hc.
  apply andb_prop in Hc as [Hd Hch]. apply Z.eqb_eq in Hd. subst d'.
  destruct (chunk_eq ch' m1) as [<- | ]; [ | discriminate Hch ].
  pose proof (fpath_agree _ _ _ _ LO_mario HP) as HP'. rewrite <- cenv_lp in HP'.
  destruct (fpath_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP' Hac HG H) as (v & v' & _ & _ & S & _).
  split; [ eapply store_foot; [ exact S | | exact F ] | exact (Hextra _ _ _ _ _ Hin S X) ].
  intros i R. exact (Hcells _ _ _ Hin R).
Qed.

Lemma pw_walk : forall le m s t le' m' out,
    exec_stmt function_entry2 (lp_ge lp) empty_env le m s t le' m' out ->
    cw_chk pset_ok pstore_ok (fun _ _ _ => false) s = true -> pG le -> pF m -> pF m' /\ pG le'.
Proof.
  intros le m s t le' m' out H C HG HF.
  exact (cw_walk (lp_ge lp) empty_env pF pG pset_ok pstore_ok (fun _ _ _ => false)
                  pset_sound pstore_sound
                  (fun _ _ _ _ _ _ _ _ _ Hno => ltac:(discriminate Hno))
                  _ _ _ _ _ _ _ _ H eq_refl C HG HF).
Qed.
End PW.

(* ---------------------------------------------------------------------- *)
(* set_mario_animation                                                    *)
(* ---------------------------------------------------------------------- *)

(* Mario's object's animInfo cells the body may write *)
Definition AIc (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop :=
  b = bo /\ (Ptrofs.unsigned oo + 56 <= z < Ptrofs.unsigned oo + 66
             \/ Ptrofs.unsigned oo + 72 <= z < Ptrofs.unsigned oo + 76).
Definition Wa (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop := Wl b z \/ AIc bo oo b z.

Lemma cast_ptr_ptr : forall b o t1 a1 t2 a2 m v',
  sem_cast (Vptr b o) (Tpointer t1 a1) (Tpointer t2 a2) m = Some v' -> v' = Vptr b o.
Proof. intros. cbn in H. inv H. reflexivity. Qed.

Lemma short_cast_np : forall v a a' m b o,
  sem_cast v (Tint I16 Signed a) (Tint I16 Signed a') m = Some (Vptr b o) -> False.
Proof. intros. cbn in H. destruct v; discriminate H. Qed.

Lemma load_short_np : forall m b z v, Mem.load Mint16signed m b z = Some v -> forall bb oo, v <> Vptr bb oo.
Proof.
  intros m b z v L bb oo ->. apply Mem.load_cast in L. cbn in L. discriminate L.
Qed.

Lemma keep1 : forall (le : temp_env) x0 v0, le ! x0 = Some v0 ->
  forall x v, In (x, v) [(x0, v0)] -> le ! x = Some v.
Proof. intros le x0 v0 H x v [E | []]. injection E as <- <-. exact H. Qed.

Lemma ret_short : forall (ge : genv) e le mm x a t le' m'' out vres,
  exec_stmt function_entry2 ge e le mm (Ssequence (Sset x a) (Sreturn (Some (Etempvar x tshort))))
    t le' m'' out ->
  outcome_result_value out tshort vres m'' -> m'' = mm /\ (forall b o, vres <> Vptr b o).
Proof.
  intros ge e le mm x a t le' m'' out vres H Hr. inv H.
  - match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H1 end.
    match goal with H2 : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv H2 end.
    cbn [outcome_result_value typeof] in Hr. destruct Hr as [_ Hc].
    split; [ reflexivity | intros b o E; subst; exact (short_cast_np _ _ _ _ _ _ Hc) ].
  - match goal with H1 : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H1 end. congruence.
Qed.

(* the call's argument list: the list pointer first, one index after it *)
Lemma lpt_args : forall le m x tyx a2 tyargs tyres cc vargs,
  le ! x = Some (Vptr ab Ptrofs.zero) ->
  classify_fun (Tfunction (tptr (Tstruct memory._DmaHandlerList noattr) :: tint :: nil) tint cc_default)
    = fun_case_f tyargs tyres cc ->
  eval_exprlist (lp_ge lp) empty_env le m (Etempvar x tyx :: a2 :: nil) tyargs vargs ->
  exists vi, vargs = [Vptr ab Ptrofs.zero; vi].
Proof.
  intros le m x tyx a2 tyargs tyres cc vargs Hx Hcl Hel. cbn in Hcl. injection Hcl as <- <- <-.
  inv Hel. match goal with H : eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv H end.
  match goal with H : eval_exprlist _ _ _ _ nil _ _ |- _ => inv H end.
  match goal with H : eval_expr _ _ _ _ (Etempvar x _) _ |- _ =>
    apply eval_expr_Etempvar_val in H; rewrite Hx in H; injection H as <- end.
  match goal with H : sem_cast (Vptr ab _) _ _ _ = Some _ |- _ =>
    unfold sem_cast in H; destruct tyx as [| [| | |] ? ?| | [|] ?| | | | |]; cbn in H; try discriminate H end.
  all: try (match goal with H : Some _ = Some _ |- _ => injection H as <- end; eauto).
Qed.

Section SMA.
Variables (m : mem) (bM : block) (oM : ptrofs) (bo : block) (oo : ptrofs).
Hypothesis Hal : Mem.loadv Mptr m (Vptr bM (Ptrofs.add oM (Ptrofs.repr 160))) = Some (Vptr ab Ptrofs.zero).
Hypothesis Hmo : Mem.loadv Mptr m (Vptr bM (Ptrofs.add oM (Ptrofs.repr 136))) = Some (Vptr bo oo).
Hypothesis Hbuf : Mem.load Mptr m ab 8 = Some (Vptr bt ot).
Variables btab bga : block.
Variable otab : ptrofs.
Hypothesis Htp : Mem.load Mptr m ab 0 = Some (Vptr btab otab).
Hypothesis Hga : Genv.find_symbol (lp_ge lp) game_init._gMarioAnims = Some bga.
Hypothesis Htab : tab_all m btab otab bga.
Hypothesis Hotab : Ptrofs.unsigned otab + TABSZ <= Ptrofs.modulus.
Hypothesis Hot : Ptrofs.unsigned ot + BUFSZ < Ptrofs.modulus.
Hypothesis Hoo : Ptrofs.unsigned oo + 76 <= Ptrofs.modulus.

Definition sma_extra (m' : mem) : Prop :=
  Mem.load Mptr m' bo (Ptrofs.unsigned oo + 60) = Some (Vptr bt ot)
  /\ Mem.load Mint32 m' bo (Ptrofs.unsigned oo + 72) = Some (Vint Int.zero).

Ltac lk H x v Hn := match type of H with exec_stmt _ _ _ ?le _ _ _ _ _ _ =>
  assert (Hn : le ! x = Some v) by reflexivity end.

Lemma vals_cells : forall d ch i, In (d, ch) [(12, Mptr); (16, Mptr)] ->
  Ptrofs.unsigned (Ptrofs.add ot (Ptrofs.repr d)) <= i
    < Ptrofs.unsigned (Ptrofs.add ot (Ptrofs.repr d)) + size_chunk ch -> Wl bt i.
Proof.
  intros d ch i I R. pose proof (Ptrofs.unsigned_range ot).
  destruct I as [E | [E | []]]; injection E as <- <-; unfold BUFSZ in Hot; rewrite uadd in R by lia;
    change (size_chunk Mptr) with 4 in R; left; left; unfold BUFSZ; split; [ reflexivity | lia | reflexivity | lia ].
Qed.

Lemma rest_cells : forall d ch i, In (d, ch) [(58, Mint16signed); (64, Mint16signed)] ->
  Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d)) <= i
    < Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d)) + size_chunk ch -> Wa bo oo bo i.
Proof.
  intros d ch i I R. pose proof (Ptrofs.unsigned_range oo).
  destruct I as [E | [E | []]]; injection E as <- <-; rewrite uadd in R by lia; cbn [size_chunk] in R;
    right; split; [ reflexivity | left; lia | reflexivity | left; lia ].
Qed.

Lemma rest_extra : forall d ch m1 v m2, In (d, ch) [(58, Mint16signed); (64, Mint16signed)] ->
  Mem.store ch m1 bo (Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d))) v = Some m2 ->
  sma_extra m1 -> sma_extra m2.
Proof.
  intros d ch m1 v m2 I S (X1 & X2). pose proof (Ptrofs.unsigned_range oo).
  destruct I as [E | [E | []]]; injection E as <- <-; rewrite uadd in S by lia;
    (split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; change (size_chunk Mptr) with 4; lia); exact X1
            | rewrite (Mem.load_store_other _ _ _ _ _ _ S) by (right; cbn [size_chunk]; lia); exact X2 ]).
Qed.

Ltac pl Hv q LO p d ch Hle L :=
  match type of Hv with eval_expr _ _ _ _ ?a _ =>
    pose proof (path_load q a p d ch _ _ _ _ _ LO eq_refl eq_refl Hle Hv) as L end.

Ltac sset H := inv H;
  match goal with Hx : eval_expr _ _ _ _ _ _ |- _ => rename Hx into Hv end.

Theorem sma_foot : forall v2 t m' vres,
  eval_funcall function_entry2 (lp_ge lp) m (Internal mario.f_set_mario_animation)
    [Vptr bM oM; v2] t m' vres ->
  (forall b o, vres <> Vptr b o) /\ (foot Wl m m' \/ (foot (Wa bo oo) m m' /\ sma_extra m')).
Proof.
  intros v2 t m' vres Hev.
  inv Hev.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    change (fn_vars mario.f_set_mario_animation) with (@nil (ident * type)) in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbind end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into Hbody end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => rename Hfr into Hfree end.
  match goal with Hr : outcome_result_value _ _ _ _ |- _ => rename Hr into Hres end.
  change (blocks_of_env (lp_ge lp) empty_env) with (@nil (block * Z * Z)) in Hfree.
  inv Hfree.
  cbn [bind_parameter_temps mario.f_set_mario_animation fn_params] in Hbind.
  injection Hbind as <-.
  assert (Hm : (PTree.set mario._targetAnimID v2 (PTree.set mario._m (Vptr bM oM)
                 (create_undef_temps (fn_temps mario.f_set_mario_animation)))) ! mario._m
               = Some (Vptr bM oM)) by (rewrite PTree.gso by discriminate; apply PTree.gss).
  (* o = m->marioObj *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ Hbody eq_refl) as (?tA & ?leA & ?mA & ?tB & HA & HB).
  sset HA.
  pl Hv mario.prog LO_mario mario._m 136 Mptr Hm L.
  rewrite Hmo in L. injection L as <-. clear Hv.
  (* t'13 = m->animList; targetAnim = t'13->bufTarget *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB eq_refl) as (?tA & ?leA & ?mA & ?tB & HC & HD).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HC eq_refl) as (?tA & ?leA & ?mA & ?tB & HC1 & HC2).
  lk HC1 mario._m (Vptr bM oM) Hm1.
  sset HC1. pl Hv mario.prog LO_mario mario._m 160 Mptr Hm1 L. rewrite Hal in L. injection L as <-. clear Hv.
  lk HC2 mario._t'13 (Vptr ab Ptrofs.zero) H13.
  sset HC2. pl Hv mario.prog LO_mario mario._t'13 8 Mptr H13 L.
  match type of L with Mem.loadv Mptr ?mm _ = _ =>
    change (Mem.loadv Mptr mm (Vptr ab (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)))) with (Mem.load Mptr mm ab 8) in L end.
  rewrite Hbuf in L. injection L as <-. clear Hv.
  (* the call load_patchable_table(m->animList, id) *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HD eq_refl) as (?tA & ?leA & ?mA & ?tB & HE & HF).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HE eq_refl) as (?tA & ?leA & ?mA & ?tB & HG & HH).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HG eq_refl) as (?tA & ?leA & ?mA & ?tB & HG1 & HG2).
  lk HG1 mario._m (Vptr bM oM) Hm2.
  sset HG1. pl Hv mario.prog LO_mario mario._m 160 Mptr Hm2 L. rewrite Hal in L. injection L as <-. clear Hv.
  lk HG2 mario._t'12 (Vptr ab Ptrofs.zero) H12.
  destruct (scall_evar_inv_opt _ _ _ _ _ _ _ _ _ _ _ _ HG2 (PTree.gempty _ _) eq_refl)
    as (bl & fd & tyargs & tyres & cc & vargs & vres1 & Hs & Hfd & Hcl & Hel & Hevl & -> & _).
  assert (Efd : fd = Internal memory.f_load_patchable_table).
  { eapply RestSurface.resolves_pin_fd;
      [ exact LO_memory | exact memory_defmap_lpt | exists bl; split; eassumption ]. }
  subst fd.
  destruct (lpt_args _ _ _ _ _ _ _ _ _ H12 Hcl Hel) as (vi & ->).
  assert (FC := lpt_foot _ _ _ _ Hbuf Htp Hga Htab Hotab Hot _ _ _ _ Hevl). clear Hcl Hel.
  (* if (t'1) { targetAnim->values = ..; targetAnim->index = ..; } *)
  lk HH mario._targetAnim (Vptr bt ot) Htg.
  lk HH mario._o (Vptr bo oo) Ho0.
  destruct (pw_walk Wl _ mario._targetAnim bt ot [(12, Mptr); (16, Mptr)] (fun _ => True)
              [(mario._o, Vptr bo oo)] vals_cells (fun _ _ _ _ _ _ _ X => X) _ _ _ _ _ _ _ HH eq_refl
              (conj Htg (keep1 _ _ _ Ho0))
              (conj FC I)) as [[FP1 _] [HtgP HkP]].
  pose proof (HkP mario._o (Vptr bo oo) (or_introl eq_refl)) as HoP.
  clear HkP.
  clear FC.
  (* t'3 = o->animInfo.animID; if (t'3 != id) { the five stores } *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HF eq_refl) as (?tA & ?leA & ?mA & ?tB & HI & HJ).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HI eq_refl) as (?tA & ?leA & ?mA & ?tB & HI1 & HI2).
  sset HI1. clear Hv.
  inv HI2.
  match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename Hx into HK; destruct b end.
  - (* the animation changed: animID, curAnim, animAccel, then animYTrans / animFrame *)
    pose proof (Ptrofs.unsigned_range oo) as Ro.
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK eq_refl) as (?tA & ?leA & ?mA & ?tB & HK1 & HK2).
    assert (Ho1 : (PTree.set mario._t'3 v leA) ! mario._o = Some (Vptr bo oo))
      by (rewrite PTree.gso by discriminate; exact HoP).
    assert (Ht1 : (PTree.set mario._t'3 v leA) ! mario._targetAnim = Some (Vptr bt ot))
      by (rewrite PTree.gso by discriminate; exact HtgP).
    match type of HK1 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 56 Mint16signed bo oo LO_mario
                  eq_refl eq_refl Ho1 HK1) as (w1 & w1' & _ & _ & S1 & -> & _) end.
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK2 eq_refl) as (?tA & ?leA & ?mA & ?tB & HK3 & HK4).

    match type of HK3 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 60 Mptr bo oo LO_mario
                  eq_refl eq_refl Ho1 HK3) as (w2 & w2' & Hw2 & Hc2 & S2 & -> & _) end.
    apply eval_expr_Etempvar_val in Hw2. rewrite Ht1 in Hw2. injection Hw2 as <-.
    apply cast_ptr_ptr in Hc2. subst w2'.
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK4 eq_refl) as (?tA & ?leA & ?mA & ?tB & HK5 & HK6).
    match type of HK5 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 72 Mint32 bo oo LO_mario
                  eq_refl eq_refl Ho1 HK5) as (w3 & w3' & Hw3 & Hc3 & S3 & -> & _) end.
    inv Hw3; [ | match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end ].
    cbn in Hc3. inv Hc3.
    rewrite uadd in S1, S2, S3 by lia.
    match type of S3 with Mem.store _ _ _ _ _ = Some ?m3 => match type of FP1 with foot _ ?m0 _ =>
      assert (F3 : foot (Wa bo oo) m0 m3); [ | assert (X3 : sma_extra m3) ] end end.
    { refine (store_foot _ _ _ _ _ _ _ _ S3 _ _);
        [ intros i R; cbn [size_chunk] in R; right; split; [ reflexivity | right; lia ] | ].
      refine (store_foot _ _ _ _ _ _ _ _ S2 _ _);
        [ intros i R; change (size_chunk Mptr) with 4 in R; right; split; [ reflexivity | left; lia ] | ].
      refine (store_foot _ _ _ _ _ _ _ _ S1 _ _);
        [ intros i R; cbn [size_chunk] in R; right; split; [ reflexivity | left; lia ] | ].
      apply (foot_mono Wl); [ intros b z Hw; left; exact Hw | exact FP1 ]. }
    { split.
      - rewrite (Mem.load_store_other _ _ _ _ _ _ S3) by (right; left; change (size_chunk Mptr) with 4; lia).
        rewrite (Mem.load_store_same _ _ _ _ _ _ S2). reflexivity.
      - rewrite (Mem.load_store_same _ _ _ _ _ _ S3). reflexivity. }
    destruct (pw_walk (Wa bo oo) _ mario._o bo oo [(58, Mint16signed); (64, Mint16signed)] sma_extra
                [] rest_cells rest_extra _ _ _ _ _ _ _ HK6 eq_refl
                (conj Ho1 (fun x w (I : In (x, w) []) => match I with end)) (conj F3 X3)) as [[FB XB] _].
    destruct (ret_short _ _ _ _ _ _ _ _ _ _ _ HJ Hres) as [-> NP].
    split; [ exact NP | right; split; [ exact FB | exact XB ] ].
  - (* unchanged *)
    inv HK.
    destruct (ret_short _ _ _ _ _ _ _ _ _ _ _ HJ Hres) as [-> NP].
    split; [ exact NP | left; exact FP1 ].
Qed.

End SMA.

(* ---------------------------------------------------------------------- *)
(* set_mario_anim_with_accel: the same, plus animFrameAccelAssist (68) on  *)
(* a change, and animAccel (72) written on EVERY call                      *)
(* ---------------------------------------------------------------------- *)

(* the whole animInfo window animID .. animAccel *)
Definition AIc2 (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop :=
  b = bo /\ Ptrofs.unsigned oo + 56 <= z < Ptrofs.unsigned oo + 76.
Definition Wa2 (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop := Wl b z \/ AIc2 bo oo b z.
(* the animAccel cell alone *)
Definition A72 (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop :=
  b = bo /\ Ptrofs.unsigned oo + 72 <= z < Ptrofs.unsigned oo + 76.
Definition Wl72 (bo : block) (oo : ptrofs) (b : block) (z : Z) : Prop := Wl b z \/ A72 bo oo b z.

Section SMAA.
Variables (m : mem) (bM : block) (oM : ptrofs) (bo : block) (oo : ptrofs).
Hypothesis Hal : Mem.loadv Mptr m (Vptr bM (Ptrofs.add oM (Ptrofs.repr 160))) = Some (Vptr ab Ptrofs.zero).
Hypothesis Hmo : Mem.loadv Mptr m (Vptr bM (Ptrofs.add oM (Ptrofs.repr 136))) = Some (Vptr bo oo).
Hypothesis Hbuf : Mem.load Mptr m ab 8 = Some (Vptr bt ot).
Variables btab bga : block.
Variable otab : ptrofs.
Hypothesis Htp : Mem.load Mptr m ab 0 = Some (Vptr btab otab).
Hypothesis Hga : Genv.find_symbol (lp_ge lp) game_init._gMarioAnims = Some bga.
Hypothesis Htab : tab_all m btab otab bga.
Hypothesis Hotab : Ptrofs.unsigned otab + TABSZ <= Ptrofs.modulus.
Hypothesis Hot : Ptrofs.unsigned ot + BUFSZ < Ptrofs.modulus.
Hypothesis Hoo : Ptrofs.unsigned oo + 76 <= Ptrofs.modulus.

Definition smaa_extra (m' : mem) : Prop :=
  Mem.load Mptr m' bo (Ptrofs.unsigned oo + 60) = Some (Vptr bt ot).

Ltac lk H x v Hn := match type of H with exec_stmt _ _ _ ?le _ _ _ _ _ _ =>
  assert (Hn : le ! x = Some v) by reflexivity end.

Lemma rest2_cells : forall d ch i, In (d, ch) [(58, Mint16signed); (68, Mint32); (64, Mint16signed)] ->
  Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d)) <= i
    < Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d)) + size_chunk ch -> Wa2 bo oo bo i.
Proof.
  intros d ch i I R. pose proof (Ptrofs.unsigned_range oo).
  destruct I as [E | [E | [E | []]]]; injection E as <- <-; rewrite uadd in R by lia; cbn [size_chunk] in R;
    right; split; [ reflexivity | lia | reflexivity | lia | reflexivity | lia ].
Qed.

Lemma rest2_extra : forall d ch m1 v m2, In (d, ch) [(58, Mint16signed); (68, Mint32); (64, Mint16signed)] ->
  Mem.store ch m1 bo (Ptrofs.unsigned (Ptrofs.add oo (Ptrofs.repr d))) v = Some m2 ->
  smaa_extra m1 -> smaa_extra m2.
Proof.
  intros d ch m1 v m2 I S X1. pose proof (Ptrofs.unsigned_range oo).
  destruct I as [E | [E | [E | []]]]; injection E as <- <-; rewrite uadd in S by lia;
    unfold smaa_extra; rewrite (Mem.load_store_other _ _ _ _ _ _ S)
      by (right; cbn [size_chunk]; change (size_chunk Mptr) with 4; lia); exact X1.
Qed.

Ltac pl Hv q LO p d ch Hle L :=
  match type of Hv with eval_expr _ _ _ _ ?a _ =>
    pose proof (path_load q a p d ch _ _ _ _ _ LO eq_refl eq_refl Hle Hv) as L end.

Ltac sset H := inv H;
  match goal with Hx : eval_expr _ _ _ _ _ _ |- _ => rename Hx into Hv end.

Theorem smaa_foot : forall v2 v3 t m' vres,
  eval_funcall function_entry2 (lp_ge lp) m (Internal mario.f_set_mario_anim_with_accel)
    [Vptr bM oM; v2; v3] t m' vres ->
  (forall b o, vres <> Vptr b o)
  /\ (foot (Wl72 bo oo) m m' \/ (foot (Wa2 bo oo) m m' /\ smaa_extra m')).
Proof.
  intros v2 v3 t m' vres Hev.
  inv Hev.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    change (fn_vars mario.f_set_mario_anim_with_accel) with (@nil (ident * type)) in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbind end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into Hbody end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => rename Hfr into Hfree end.
  match goal with Hr : outcome_result_value _ _ _ _ |- _ => rename Hr into Hres end.
  change (blocks_of_env (lp_ge lp) empty_env) with (@nil (block * Z * Z)) in Hfree.
  inv Hfree.
  cbn [bind_parameter_temps mario.f_set_mario_anim_with_accel fn_params] in Hbind.
  injection Hbind as <-.
  assert (Hm : (PTree.set mario._accel v3 (PTree.set mario._targetAnimID v2 (PTree.set mario._m (Vptr bM oM)
                 (create_undef_temps (fn_temps mario.f_set_mario_anim_with_accel))))) ! mario._m
               = Some (Vptr bM oM)) by reflexivity.
  (* o = m->marioObj *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ Hbody eq_refl) as (?tA & ?leA & ?mA & ?tB & HA & HB).
  sset HA.
  pl Hv mario.prog LO_mario mario._m 136 Mptr Hm L.
  rewrite Hmo in L. injection L as <-. clear Hv.
  (* t'14 = m->animList; targetAnim = t'14->bufTarget *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HB eq_refl) as (?tA & ?leA & ?mA & ?tB & HC & HD).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HC eq_refl) as (?tA & ?leA & ?mA & ?tB & HC1 & HC2).
  lk HC1 mario._m (Vptr bM oM) Hm1.
  sset HC1. pl Hv mario.prog LO_mario mario._m 160 Mptr Hm1 L. rewrite Hal in L. injection L as <-. clear Hv.
  lk HC2 mario._t'14 (Vptr ab Ptrofs.zero) H14.
  sset HC2. pl Hv mario.prog LO_mario mario._t'14 8 Mptr H14 L.
  match type of L with Mem.loadv Mptr ?mm _ = _ =>
    change (Mem.loadv Mptr mm (Vptr ab (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)))) with (Mem.load Mptr mm ab 8) in L end.
  rewrite Hbuf in L. injection L as <-. clear Hv.
  (* the call load_patchable_table(m->animList, id) *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HD eq_refl) as (?tA & ?leA & ?mA & ?tB & HE & HF).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HE eq_refl) as (?tA & ?leA & ?mA & ?tB & HG & HH).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HG eq_refl) as (?tA & ?leA & ?mA & ?tB & HG1 & HG2).
  lk HG1 mario._m (Vptr bM oM) Hm2.
  sset HG1. pl Hv mario.prog LO_mario mario._m 160 Mptr Hm2 L. rewrite Hal in L. injection L as <-. clear Hv.
  lk HG2 mario._t'13 (Vptr ab Ptrofs.zero) H13.
  destruct (scall_evar_inv_opt _ _ _ _ _ _ _ _ _ _ _ _ HG2 (PTree.gempty _ _) eq_refl)
    as (bl & fd & tyargs & tyres & cc & vargs & vres1 & Hs & Hfd & Hcl & Hel & Hevl & -> & _).
  assert (Efd : fd = Internal memory.f_load_patchable_table).
  { eapply RestSurface.resolves_pin_fd;
      [ exact LO_memory | exact memory_defmap_lpt | exists bl; split; eassumption ]. }
  subst fd.
  destruct (lpt_args _ _ _ _ _ _ _ _ _ H13 Hcl Hel) as (vi & ->).
  assert (FC := lpt_foot _ _ _ _ Hbuf Htp Hga Htab Hotab Hot _ _ _ _ Hevl). clear Hcl Hel.
  (* if (t'1) { targetAnim->values = ..; targetAnim->index = ..; } *)
  lk HH mario._targetAnim (Vptr bt ot) Htg.
  lk HH mario._o (Vptr bo oo) Ho0.
  destruct (pw_walk Wl _ mario._targetAnim bt ot [(12, Mptr); (16, Mptr)] (fun _ => True)
              [(mario._o, Vptr bo oo)] (vals_cells Hot) (fun _ _ _ _ _ _ _ X => X) _ _ _ _ _ _ _ HH eq_refl
              (conj Htg (keep1 _ _ _ Ho0))
              (conj FC I)) as [[FP1 _] [HtgP HkP]].
  pose proof (HkP mario._o (Vptr bo oo) (or_introl eq_refl)) as HoP.
  clear HkP FC.
  pose proof (Ptrofs.unsigned_range oo) as Ro.
  (* t'3 = o->animInfo.animID; if (t'3 != id) { ... } *)
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HF eq_refl) as (?tA & ?leA & ?mA & ?tB & HI & HJ).
  destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HI eq_refl) as (?tA & ?leA & ?mA & ?tB & HI1 & HI2).
  sset HI1. clear Hv.
  inv HI2.
  match goal with Hx : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename Hx into HK; destruct b end.
  - (* the animation changed: animID, curAnim, then animYTrans / accelAssist / animFrame *)
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK eq_refl) as (?tA & ?leA & ?mA & ?tB & HK1 & HK2).
    assert (Ho1 : (PTree.set mario._t'3 v leA) ! mario._o = Some (Vptr bo oo))
      by (rewrite PTree.gso by discriminate; exact HoP).
    assert (Ht1 : (PTree.set mario._t'3 v leA) ! mario._targetAnim = Some (Vptr bt ot))
      by (rewrite PTree.gso by discriminate; exact HtgP).
    match type of HK1 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 56 Mint16signed bo oo LO_mario
                  eq_refl eq_refl Ho1 HK1) as (w1 & w1' & _ & _ & S1 & -> & _) end.
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HK2 eq_refl) as (?tA & ?leA & ?mA & ?tB & HK3 & HK6).
    match type of HK3 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 60 Mptr bo oo LO_mario
                  eq_refl eq_refl Ho1 HK3) as (w2 & w2' & Hw2 & Hc2 & S2 & -> & _) end.
    apply eval_expr_Etempvar_val in Hw2. rewrite Ht1 in Hw2. injection Hw2 as <-.
    apply cast_ptr_ptr in Hc2. subst w2'.
    rewrite uadd in S1, S2 by lia.
    match type of S2 with Mem.store _ _ _ _ _ = Some ?m3 => match type of FP1 with foot _ ?m0 _ =>
      assert (F3 : foot (Wa2 bo oo) m0 m3); [ | assert (X3 : smaa_extra m3) ] end end.
    { refine (store_foot _ _ _ _ _ _ _ _ S2 _ _);
        [ intros i R; change (size_chunk Mptr) with 4 in R; right; split; [ reflexivity | lia ] | ].
      refine (store_foot _ _ _ _ _ _ _ _ S1 _ _);
        [ intros i R; cbn [size_chunk] in R; right; split; [ reflexivity | lia ] | ].
      apply (foot_mono Wl); [intros b z Hw; left; exact Hw | exact FP1]. }
    { unfold smaa_extra. rewrite (Mem.load_store_same _ _ _ _ _ _ S2). reflexivity. }
    destruct (pw_walk (Wa2 bo oo) _ mario._o bo oo [(58, Mint16signed); (68, Mint32); (64, Mint16signed)]
                smaa_extra [] rest2_cells rest2_extra _ _ _ _ _ _ _ HK6 eq_refl
                (conj Ho1 (fun x w (I : In (x, w) []) => match I with end)) (conj F3 X3))
      as [[FB XB] [HoB _]].
    (* animAccel = accel; return animFrame *)
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HJ eq_refl) as (?tA & ?leA & ?mA & ?tB & HL1 & HL2).
    match type of HL1 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 72 Mint32 bo oo LO_mario
                  eq_refl eq_refl HoB HL1) as (w3 & w3' & _ & _ & S3 & -> & _) end.
    rewrite uadd in S3 by lia.
    destruct (ret_short _ _ _ _ _ _ _ _ _ _ _ HL2 Hres) as [-> NP].
    split; [ exact NP | right; split ].
    + refine (store_foot _ _ _ _ _ _ _ _ S3 _ FB).
      intros i R; cbn [size_chunk] in R; right; split; [ reflexivity | lia ].
    + unfold smaa_extra in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S3)
        by (right; left; change (size_chunk Mptr) with 4; lia). exact XB.
  - (* unchanged: only animAccel = accel *)
    inv HK.
    assert (Ho1 : (PTree.set mario._t'3 v leA) ! mario._o = Some (Vptr bo oo))
      by (rewrite PTree.gso by discriminate; exact HoP).
    destruct (seq_plain _ _ _ _ _ _ _ _ _ _ HJ eq_refl) as (?tA & ?leA & ?mA & ?tB & HL1 & HL2).
    match type of HL1 with exec_stmt _ _ _ _ _ (Sassign ?a1 _) _ _ _ _ =>
      destruct (path_store mario.prog a1 _ _ _ _ _ _ _ mario._o 72 Mint32 bo oo LO_mario
                  eq_refl eq_refl Ho1 HL1) as (w3 & w3' & _ & _ & S3 & -> & _) end.
    rewrite uadd in S3 by lia.
    destruct (ret_short _ _ _ _ _ _ _ _ _ _ _ HL2 Hres) as [-> NP].
    split; [ exact NP | left ].
    refine (store_foot _ _ _ _ _ _ _ _ S3 _ _).
    + intros i R; cbn [size_chunk] in R; right; split; [ reflexivity | lia ].
    + apply (foot_mono Wl); [intros b z Hw; left; exact Hw | exact FP1].
Qed.

End SMAA.

End SF.
