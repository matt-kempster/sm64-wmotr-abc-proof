(* ===================================================================== *)
(* LinkBox (GOAL 2, toward ObjStep.ter_ctr_row): LinkWalk on the   *)
(* real spawning natives.                                                   *)
(*   l_tab_sem    every body of LinkWalk.ltab keeps LInv and LRel           *)
(*   contents_leaf  exclamation_box_spawn_contents: the row it picks is one *)
(*                of the 15 before the end mark, so TABS gives its script   *)
(*   linv_of      LInv from obj_w's and lvl_w's clauses                     *)
(*   ter_nat_ok   the box's action 1, the lid's init and loop, the coin     *)
(*                formation's init; act4_ok: the box's action 4             *)
(*   coinf_loop_ok  the coin formation's loop: the walk, then one store     *)
(*                through the slot's respawnInfo (ow_resp says where)       *)
(* ===================================================================== *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util wmotr_level_data.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld TailFoot Tabs ObjMake RenderAnim FfWorld BhvVM ObjAlloc UnloadLoop ObjLoop SpawnNv.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Module RA := RenderAnim.
Module OLP := object_list_processor.

(* ---------------------------------------------------------------------- *)
(* 1. The contents table.                                                   *)
(* ---------------------------------------------------------------------- *)
Notation CL := (gvar_init BO.v_sExclamationBoxContents).
Lemma cont_cells : forall n, (n <= 15)%nat -> exists i, In (8 * Z.of_nat n, Init_int8 i) (Tabs.cells 0 CL)
  /\ ((n < 15)%nat -> Int.eq (Int.zero_ext 8 i) (Int.repr 99) = false
        /\ exists s, In (8 * Z.of_nat n + 4, Init_addrof s Ptrofs.zero) (Tabs.cells 0 CL) /\ In s bset)
  /\ (n = 15%nat -> Int.zero_ext 8 i = Int.repr 99).
Proof.
  assert (C : forallb (fun n => existsb (fun c => match c with
      | (z, Init_int8 i) => Z.eqb z (8 * Z.of_nat n) && (if Nat.ltb n 15 then negb (Int.eq (Int.zero_ext 8 i) (Int.repr 99))
            && existsb (fun c' => match c' with (z', Init_addrof s o) => Z.eqb z' (8 * Z.of_nat n + 4) && mem_i s bset && Ptrofs.eq o Ptrofs.zero | _ => false end) (Tabs.cells 0 CL)
          else Int.eq (Int.zero_ext 8 i) (Int.repr 99))
      | _ => false end) (Tabs.cells 0 CL)) (seq 0 16) = true) by (vm_compute; reflexivity).
  intros n Hn. pose proof (proj1 (forallb_forall _ _) C n ltac:(apply in_seq; lia)) as H. cbv beta in H. clear C.
  apply existsb_exists in H as ([z c] & Hin & H). destruct c; try discriminate H.
  apply andb_prop in H as [Hz H]. apply Z.eqb_eq in Hz. subst z. exists i. split; [ exact Hin | ].
  destruct (Nat.ltb n 15) eqn:E.
  - apply Nat.ltb_lt in E. split; [ | lia ]. intros _. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H1.
    split; [ exact H1 | ]. apply existsb_exists in H2 as ([z c] & Hin2 & H2). destruct c; try discriminate H2.
    apply andb_prop in H2 as [H2 H3]. apply andb_prop in H2 as [H2 H4]. apply Z.eqb_eq in H2. subst z.
    apply Ptrofs.same_if_eq in H3. subst i1. exists i0. split; [ exact Hin2 | exact (mem_i_true _ _ H4) ].
  - apply Nat.ltb_ge in E. split; [ lia | ]. intros _. exact (Int.same_if_eq _ _ H).
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. The body, cut.                                                        *)
(* ---------------------------------------------------------------------- *)
Definition fst_s (s : statement) := match s with Ssequence a _ => a | _ => Sskip end.
Definition snd_s (s : statement) := match s with Ssequence _ b => b | _ => Sskip end.
Definition then_s (s : statement) := match s with Sifthenelse _ a _ => a | _ => Sskip end.
Definition lbody (s : statement) := match s with Sloop a _ => a | _ => Sskip end.
Notation FB := (fn_body BO.f_exclamation_box_spawn_contents).
Definition BODY : statement := Eval cbv in lbody (snd_s FB).
Definition BR : statement := Eval cbv in then_s (snd_s (fst_s (snd_s BODY))).
Definition PRE3 : statement := Eval cbv in fst_s (fst_s BR).
Definition CALLS : statement := Eval cbv in snd_s (snd_s (snd_s PRE3)).
Notation cty := (Tstruct BO._ExclamationBoxContents noattr).
Notation fld f ty := (Efield (Ederef (Etempvar BO._contents (tptr cty)) cty) f ty).
Definition INC : statement := Sset BO._contents (Ebinop Oadd (Etempvar BO._contents (tptr cty)) (Econst_int (Int.repr 1) tint) (tptr cty)).
Notation OBT := (tptr (Tstruct BO._Object noattr)).
Lemma fb_eq : FB = Ssequence (Sset BO._contentsObj (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid))) (Sloop BODY Sskip).
Proof. reflexivity. Qed.
Lemma body_eq : BODY = Ssequence
  (Ssequence (Sset BO._t'16 (fld BO._id tuchar))
     (Sifthenelse (Ebinop One (Etempvar BO._t'16 tuchar) (Econst_int (Int.repr 99) tint) tint) Sskip Sbreak))
  (Ssequence (Ssequence (Sset BO._t'2 (fld BO._id tuchar))
       (Sifthenelse (Ebinop Oeq (Etempvar BO._targetContentsID tuchar) (Etempvar BO._t'2 tuchar) tint) BR Sskip)) INC).
Proof. reflexivity. Qed.
Lemma br_eq : BR = Ssequence (Ssequence PRE3 (snd_s (fst_s BR))) (snd_s BR).
Proof. reflexivity. Qed.
Lemma pre3_eq : PRE3 = Ssequence (Sset BO._t'13 (Evar BO._gCurrentObject OBT))
  (Ssequence (Sset BO._t'14 (fld BO._model tuchar)) (Ssequence (Sset BO._t'15 (fld BO._behavior (tptr tuint))) CALLS)).
Proof. reflexivity. Qed.

Notation sself := [BO._t'13; BO._t'7; BO._t'8; BO._t'4; BO._t'5].
Notation sfr := ([BO._t'1; BO._contentsObj], @nil ident).
Notation CEB := (prog_comp_env BO.prog).
Notation cchk sb s := (l_chk bset CEB ltab_of lrft sself [] sfr sb [] [] false s).
Lemma chk_call : cchk [BO._t'15] CALLS = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_set13 : cchk [] (Sset BO._t'13 (Evar BO._gCurrentObject OBT)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_mid : cchk [] (snd_s (fst_s BR)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma chk_rest : cchk [] (snd_s BR) = true. Proof. vm_compute. reflexivity. Qed.

(* the coin formation's loop: the switch, then the respawn call *)
Definition CFW : statement := Eval cbv in fst_s (fn_body BO.f_bhv_coin_formation_loop).
Notation cfself := [BO._t'1; BO._t'2; BO._t'4; BO._t'6; BO._t'7; BO._t'9; BO._t'10; BO._t'12; BO._t'14; BO._t'15; BO._t'17; BO._t'19].
Definition CFC : statement := Eval cbv in snd_s (snd_s (snd_s (snd_s (fn_body BO.f_bhv_coin_formation_loop)))).
Definition CF2 : expr := Eval cbv in match snd_s (snd_s (fn_body BO.f_bhv_coin_formation_loop)) with Ssequence (Sset _ a) _ => a | _ => Econst_int Int.zero tint end.
Definition CF3 : expr := Eval cbv in match snd_s (snd_s (snd_s (fn_body BO.f_bhv_coin_formation_loop))) with Ssequence (Sset _ a) _ => a | _ => Econst_int Int.zero tint end.
Lemma cf_eq : fn_body BO.f_bhv_coin_formation_loop = Ssequence CFW (Ssequence (Sset BO._t'1 (Evar BO._gCurrentObject OBT))
  (Ssequence (Sset BO._t'2 CF2) (Ssequence (Sset BO._t'3 CF3) CFC))).
Proof. reflexivity. Qed.
Lemma chk_cf : l_chk bset CEB ltab_of lrft cfself [] ([], []) [] [] [] false CFW = true. Proof. vm_compute. reflexivity. Qed.

(* a statement that can only end by break *)
Fixpoint brk (s : statement) : bool :=
  match s with Ssequence a b => ObjMake.nb a && brk b | Sbreak => true | _ => false end.
Lemma brk_out : forall (ge : genv) s e le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out -> brk s = true -> out = Out_break.
Proof.
  intros ge. induction s; intros en len m t le' m' out Hx H; cbn [brk] in H; try discriminate H.
  - apply andb_prop in H as [H1 H2]. inv Hx.
    + eapply IHs2; eassumption.
    + exfalso. match goal with Hne : out <> Out_normal |- _ => apply Hne end. eapply ObjMake.nb_normal; eassumption.
  - inv Hx. reflexivity.
Qed.
Lemma brk_br : brk BR = true. Proof. vm_compute. reflexivity. Qed.

(* ---------------------------------------------------------------------- *)
(* 3. On the real program.                                                  *)
(* ---------------------------------------------------------------------- *)
Section BOX.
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
  Notation SEM := (l_sem lp pool gB la fl gol k0 nb0).
  Notation INV := (LInv lp pool gB la fl gol k0 nb0).
  Notation REL := (LRel lp pool k0 nb0).
  Notation TM := (Tm lp pool gB k0 nb0).

  Lemma rot_leaf : forall b fd, Genv.find_symbol G math_util._mtxf_rotate_zxy_and_translate = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> SEM fd [AM; any; any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva HI.
    assert (Efd : fd = Internal math_util.f_mtxf_rotate_zxy_and_translate)
      by (refine (is_fn lp H12 13 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    rewrite Efd in Hev. inversion Hva as [| ? vd ? l1 P1 F1]; subst. inversion F1 as [| ? va ? l2 _ F2]; subst.
    inversion F2 as [| ? vb ? l3 _ F3]; subst. inv F3. cbn [akv] in P1.
    pose proof (TailFoot.rot_spec lp H12 pool gB Hp HgB vd va vb m t m' vres Hev (fun b0 o E => proj1 (P1 b0 o E))) as U.
    assert (R : TailFoot.regok vd).
    { intros b0 o E. destruct (P1 b0 o E) as (_ & j & d & Hj & D1 & D2 & _ & ->).
      change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    specialize (U R).
    destruct (d_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' HI) as (I' & R').
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b0 z Hd _ (d0 & E & Hz).
      destruct (P1 b0 d0 E) as (-> & j & d & Hj & D1 & D2 & D3 & Eo).
      destruct Hd as [(Q & _) | (_ & Q)]; [ exact (pool_PB lp pool gB Hp HgB nb0 Q) | ].
      refine (lk_off j d 64 z Hj D1 D2 D3 _ Q). lia. }
    split; [ exact I' | split; [ exact R' | discriminate ] ].
  Qed.

  Lemma l_tab_good : forall f ks, a_find f ltab_of = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> l_good lp pool gB la fl gol k0 nb0 ltab_of lrft fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff. destruct (a_find_split ltab l_leaves f ks H) as [(i & Hin) | Hl'].
    - pose proof (proj1 (forallb_forall _ _) ltab_ok _ Hin) as Hc. unfold l_ent_ok, s_body in Hc.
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
        exact (rot_leaf b fd Hs Hff) | discriminate Hl' ].
  Qed.
  Theorem l_tab_sem : forall f ks, a_find f ltab_of = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> SEM fd ks (mem_i f lrft).
  Proof.
    intros f ks H b fd Hs Hff.
    exact (l_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 ltab_of lrft l_tab_good fd ks _ (l_tab_good f ks H b fd Hs Hff)).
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
    apply (tm_set lp pool gB k0 nb0 _ _ _ _ _ le T id v eq_refl); intros Hm; try congruence; discriminate Hm.
  Qed.
  Lemma id_load : forall le m n v, INV m -> at_n n le -> eval_expr G empty_env le m (fld BO._id tuchar) v ->
    exists i, v = Vint i /\ ((n < 15)%nat -> Int.eq i (Int.repr 99) = false) /\ (n = 15%nat -> i = Int.repr 99).
  Proof.
    intros le m n v HI (Hn & Hc & _) Hev.
    destruct (RA.ev_fld G empty_env _ _ _ _ _ _ _ Mint8unsigned 0 (fo_c BO._id 0 ltac:(vm_compute; reflexivity)) (eq_refl (access_mode tuchar)) Hev) as (b & o & Eb & L).
    rewrite Hc in Eb. assert (Q : b = tb /\ o = Ptrofs.repr (8 * Z.of_nat n)) by (split; congruence). destruct Q as (-> & ->). unfold Mem.loadv in L. rewrite (off_n n 0 Hn ltac:(lia)), Z.add_0_r in L.
    destruct (cont_cells n Hn) as (i & Hin & A & B).
    pose proof (Tabs.read_cell G m (i_tb _ _ _ _ _ _ _ _ _ HI) BO._sExclamationBoxContents CL tb _ _ ltac:(right; right; right; left; reflexivity) Htb Hin) as C.
    cbn [Tabs.cell_val] in C. rewrite L in C. injection C as ->. exists (Int.zero_ext 8 i).
    split; [ reflexivity | split; [ intros X; exact (proj1 (A X)) | exact B ] ].
  Qed.

  Lemma br_ok : forall le m n t le' m' out, INV m -> at_n n le -> (n < 15)%nat ->
    exec_stmt function_entry2 G empty_env le m BR t le' m' out -> INV m' /\ REL m m'.
  Proof.
    intros le m n t le' m' out HI (Hn & Hc & T) Hlt Hx.
    pose proof (l_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 ltab_of lrft l_tab_good empty_env) as W.
    assert (PR : forall le m t le' m' out, INV m -> at_n n le -> exec_stmt function_entry2 G empty_env le m PRE3 t le' m' out ->
              INV m' /\ REL m m' /\ TM sself [] sfr [] [] le').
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
      rewrite PTree.gso in Eb by RA.neq. rewrite Hc1 in Eb. assert (Q : b = tb /\ o = Ptrofs.repr (8 * Z.of_nat n)) by (split; congruence). destruct Q as (-> & ->). unfold Mem.loadv in L. rewrite (off_n n 4 Hn ltac:(lia)) in L.
      destruct (cont_cells n Hn) as (i & _ & A & _). destruct (A Hlt) as (_ & s & Hin & Hs).
      pose proof (Tabs.read_cell G m (i_tb _ _ _ _ _ _ _ _ _ HI) BO._sExclamationBoxContents CL tb _ _ ltac:(right; right; right; left; reflexivity) Htb Hin) as C.
      destruct C as (w & Lw & (bs & Sbs & ->)). rewrite L in Lw. injection Lw as ->.
      assert (T5 : TM sself [] sfr [BO._t'15] [] (PTree.set BO._t'15 (Vptr bs Ptrofs.zero) (PTree.set BO._t'14 v3 le1))).
      { pose proof (tset _ BO._t'15 (Vptr bs Ptrofs.zero) (tset _ BO._t'14 v3 T1 eq_refl) eq_refl) as [Q1 Q2 Q3 _ Q5].
        constructor; try assumption. intros t0 v0 Hg Hm. cbn [mem_i existsb] in Hm. rewrite orb_false_r in Hm. apply Pos.eqb_eq in Hm. subst t0.
        rewrite PTree.gss in Hg. injection Hg as <-. exists s, bs. auto. }
      destruct (W _ _ _ _ _ _ _ X6 CEB sself [] sfr [BO._t'15] [] [] false ceb_ext chk_call T5 ei0 HI) as (I6 & R6 & T6).
      refine (conj I6 (conj R6 _)). destruct T6 as [Q1 Q2 Q3 _ Q5]. constructor; try assumption. intros t0 v0 _ Hm. discriminate Hm. }
    rewrite br_eq in Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)].
    - assert (A1 : INV m1 /\ REL m m1 /\ TM sself [] sfr [] [] le1).
      { apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | contradiction ].
        destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & T3).
        destruct (W _ _ _ _ _ _ _ X4 CEB sself [] sfr [] [] [] false ceb_ext chk_mid T3 ei0 I3) as (I4 & R4 & T4).
        exact (conj I4 (conj (rel_trans _ _ _ _ _ _ _ R3 R4) T4)). }
      destruct A1 as (I1 & R1 & T1).
      destruct (W _ _ _ _ _ _ _ X2 CEB sself [] sfr [] [] [] false ceb_ext chk_rest T1 ei0 I1) as (I2 & R2 & _).
      exact (conj I2 (rel_trans _ _ _ _ _ _ _ R1 R2)).
    - apply RA.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & _)].
      + destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & T3).
        destruct (W _ _ _ _ _ _ _ X4 CEB sself [] sfr [] [] [] false ceb_ext chk_mid T3 ei0 I3) as (I4 & R4 & T4).
        exact (conj I4 (rel_trans _ _ _ _ _ _ _ R3 R4)).
      + destruct (PR _ _ _ _ _ _ HI (conj Hn (conj Hc T)) X3) as (I3 & R3 & _). exact (conj I3 R3).
  Qed.

  Lemma body_ok : forall le m n t le' m' out, INV m -> at_n n le ->
    exec_stmt function_entry2 G empty_env le m BODY t le' m' out ->
    INV m' /\ REL m m' /\ (out = Out_break \/ (out = Out_normal /\ (n < 15)%nat /\ at_n (S n) le')).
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
        split; [ exact HI | split; [ apply rel_refl | left; reflexivity ] ]. }
    destruct (HD _ _ _ _ X1) as (-> & [E | (_ & Hlt & A1)]); [ discriminate E | ]. clear HD X1 A le.
    (* the match *)
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)].
    - (* no match: the next row *)
      apply RA.seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)]; [ | contradiction ].
      apply RA.set_inv in X5 as (v & _ & -> & -> & _). destruct A1 as (Hn & Hc & T).
      apply RA.if_inv in X6 as (vc & b & _ & _ & X6). destruct b.
      { pose proof (brk_out G BR _ _ _ _ _ _ _ X6 brk_br) as E. discriminate E. }
      inv X6. unfold INC in X4. apply RA.set_inv in X4 as (w & Ew & -> & -> & ->).
      split; [ exact HI | split; [ apply rel_refl | right ] ]. split; [ reflexivity | split; [ exact Hlt | ] ].
      split; [ lia | split; [ | exact (tset _ BO._contents _ (tset _ BO._t'2 _ T eq_refl) eq_refl) ] ].
      rewrite PTree.gss. f_equal. apply RA.ev_binop in Ew as (u1 & u2 & U1 & U2 & U3).
      apply RA.ev_temp in U1. rewrite PTree.gso in U1 by RA.neq. rewrite Hc in U1. assert (Eu : u1 = Vptr tb (Ptrofs.repr (8 * Z.of_nat n))) by congruence. subst u1. apply RA.ev_const in U2. subst u2.
      cbn [sem_binary_operation typeof] in U3. unfold sem_add, classify_add in U3. cbn [typeconv remove_attributes change_attributes tptr tint] in U3.
      unfold sem_add_ptr_int in U3. apply (f_equal (fun o => match o with Some x => x | None => Vundef end)) in U3. cbv beta iota in U3. rewrite <- U3. f_equal.
      rewrite (sizeof_stable CEB G ceb_ext cty) by (vm_compute; reflexivity).
      change (sizeof CEB cty) with 8. change (ptrofs_of_int Signed (Int.repr 1)) with (Ptrofs.repr 1).
      rewrite ptrofs_mul_repr, ptrofs_add_repr. f_equal. lia.
    - (* the match, or an abort *)
      assert (Q : INV m' /\ REL m m' /\ out = Out_break).
      { apply RA.seq_inv in X3 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne2)];
          [ | apply RA.set_inv in X5 as (_ & _ & _ & _ & E); contradiction ].
        apply RA.set_inv in X5 as (v & _ & -> & -> & _). destruct A1 as (Hn & Hc & T).
        apply RA.if_inv in X6 as (vc & b & _ & _ & X6). destruct b; [ | inv X6; contradiction ].
        pose proof (brk_out G BR _ _ _ _ _ _ _ X6 brk_br) as E.
        assert (Hc' : (PTree.set BO._t'2 v le1) ! BO._contents = Some (Vptr tb (Ptrofs.repr (8 * Z.of_nat n)))) by (rewrite PTree.gso by RA.neq; exact Hc).
        destruct (br_ok _ m n _ _ _ _ HI (conj Hn (conj Hc' (tset _ BO._t'2 v T eq_refl))) Hlt X6) as (I' & R').
        auto. }
      destruct Q as (Q1 & Q2 & Q3). auto.
  Qed.

  Lemma loop_ok : forall f n, (15 - n <= f)%nat -> forall le m t le' m' out, INV m -> at_n n le ->
    exec_stmt function_entry2 G empty_env le m (Sloop BODY Sskip) t le' m' out -> INV m' /\ REL m m'.
  Proof.
    induction f as [| f IH]; intros n Hle le m t le' m' out HI A Hx; inv Hx;
      match goal with Hb1 : exec_stmt _ _ _ _ _ BODY _ _ _ _ |- _ => destruct (body_ok _ _ _ _ _ _ _ HI A Hb1) as (I1 & R1 & Q) end;
      try (exact (conj I1 R1));
      match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end;
      try (match goal with Ho : out_break_or_return Out_normal _ |- _ => inv Ho end);
      (destruct Q as [-> | (_ & Hlt & A2)]; [ match goal with Ho : out_normal_or_continue Out_break |- _ => inv Ho end | ]).
    - lia.
    - match goal with Hl1 : exec_stmt _ _ _ _ _ (Sloop _ _) _ _ _ _ |- _ =>
        destruct (IH (S n) ltac:(lia) _ _ _ _ _ _ I1 A2 Hl1) as (I2 & R2) end.
      exact (conj I2 (rel_trans _ _ _ _ _ _ _ R1 R2)).
  Qed.

  Theorem contents_leaf : forall b fd, Genv.find_symbol G BO._exclamation_box_spawn_contents = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> SEM fd [AG BO._sExclamationBoxContents; any] false.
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
      - apply (tm_set lp pool gB k0 nb0 _ _ _ _ _ le0 T0 BO._contentsObj (Vint (Int.repr 0)) eq_refl); intros Hm; try discriminate Hm.
        intros b0 o0 E. discriminate E. }
    destruct (loop_ok 15 0 ltac:(lia) _ _ _ _ _ _ HI A X2) as (I' & R').
    split; [ exact I' | split; [ exact R' | discriminate ] ].
  Qed.

  (* LInv from the clauses: obj_w's ow_gol, ow_rings, ow_free, ow_part,
     ow_resp, ow_gfx, ow_scr; the slot's list is not 12; lvl_w's audio and TABS *)
  Theorem linv_of : forall {lm : RLim} m rs fs, Ple nb0 (Mem.nextblock m) ->
    Mem.load Mint32 m gB 0 = Some (Vptr pool (Ptrofs.repr (k0 * OW.OSZ))) -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
    (exists i, (i < lm)%nat /\ In k0 (nth i rs [])) -> OW.resp_ok G pool m k0 -> OW.gfx_ok G pool m -> FfWorld.aud_w G m -> OW.scr_ok G m -> TABS G m -> LInv (LM := lm) lp pool gB la fl gol k0 nb0 m.
  Proof.
    intros lm m rs fs N C O L1 L2 L3 L4 RS GF A S T. constructor; [ exact N | exact C | exact O | exists rs, fs; exact (conj L1 (conj L2 (conj L3 L4))) | exact RS | exact GF | exact A | | exact T ].
    intros s b Hs Sb. pose proof (proj1 (forallb_forall _ _) bset_ok s Hs) as E. cbv beta in E. apply andb_prop in E as [E1 E2].
    apply existsb_exists in E2 as (x & Hx & E2). apply Pos.eqb_eq in E2. subst x.
    unfold sp_scr in E1. destruct (BhvVM.words s) as [| d l] eqn:W; [ discriminate E1 | ]. destruct d; try discriminate E1.
    destruct (S s b 0%nat (Init_int32 i) Sb Hx ltac:(rewrite W; reflexivity)) as (v & L & V). cbn [OW.init_val] in V. subst v.
    exists i. split; [ exact L | ]. cbv zeta in E1.
    apply andb_prop in E1 as [E1 X10]. apply andb_prop in E1 as [E1 X5]. apply andb_prop in E1 as [X13 X4].
    apply Z.ltb_lt in X13. apply negb_true_iff in X4, X5, X10. apply Z.eqb_neq in X4, X5, X10. exact (conj X13 (conj X4 (conj X5 X10))).
  Qed.

  (* ---- the natives ---- *)
  Definition tab1 : atab := (BO._exclamation_box_spawn_contents, [AG BO._sExclamationBoxContents; any]) :: ltab_of.
  Definition ter_nat : list ident := [BO._bhv_coin_formation_init;
    Ctypesdefs.ident_of_string "bhv_cannon_closed_init"; Ctypesdefs.ident_of_string "bhv_cannon_closed_loop"; BO._exclamation_box_act_1]%string.
  Lemma ter_nat_tab : forallb (fun f => match a_find f ltab_of with Some [] => true | _ => false end) ter_nat = true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem ter_nat_ok : forall f, In f ter_nat -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m t m' vr, eval_funcall function_entry2 G m fd [] t m' vr -> INV m -> INV m' /\ REL m m'.
  Proof.
    intros f Hin b fd Hs Hff m t m' vr Hev HI. pose proof (proj1 (forallb_forall _ _) ter_nat_tab f Hin) as E. cbv beta in E.
    destruct (a_find f ltab_of) as [[| k l]|] eqn:Ef; try discriminate E.
    destruct (l_tab_sem f [] Ef b fd Hs Hff m [] t m' vr Hev (Forall2_nil _) HI) as (A & B & _). exact (conj A B).
  Qed.
  Lemma act4_chk : l_fun bset CEB tab1 lrft false [] BO.f_exclamation_box_act_4 = true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem act4_ok : SEM (Internal BO.f_exclamation_box_act_4) [] false.
  Proof.
    refine (l_fun_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 tab1 lrft _ _ _ _ _).
    - intros f ks H b fd Hs Hff. right. unfold a_find, tab1 in H. cbn [find fst] in H.
      destruct (Pos.eqb BO._exclamation_box_spawn_contents f) eqn:E.
      + apply Pos.eqb_eq in E. subst f. cbn in H. injection H as <-. exact (contents_leaf b fd Hs Hff).
      + exact (l_tab_sem f ks H b fd Hs Hff).
    - left. exists BO.f_exclamation_box_act_4, CEB. split; [ reflexivity | split; [ exact ceb_ext | exact act4_chk ] ].
  Qed.
  (* ---- bhv_coin_formation_loop: the walk, then one respawn store ---- *)
  Lemma tm_undef : forall ts ss fr, TM ss [] (fr, []) [] [] (create_undef_temps ts).
  Proof.
    intros ts ss fr.
    assert (U : forall x v, (create_undef_temps ts) ! x = Some v -> v = Vundef) by (intros x v Hg; exact (MtxfBody.create_undef_temps_get _ _ _ Hg)).
    constructor.
    - intros x v Hg. split; intros _ b0 o0 E; rewrite (U x v Hg) in E; discriminate E.
    - intros x v Hg _ b0 o0 E. rewrite (U x v Hg) in E. discriminate E.
    - intros x v _ E. discriminate E.
    - intros x v _ E. discriminate E.
    - intros x v n _ E. discriminate E.
  Qed.
  (* where a respawn store may land *)
  Definition resp_tgt (b : block) : Prop :=
    Genv.find_symbol G area._gPlayerSpawnInfos = Some b \/ Genv.find_symbol G wmotr_level_data._wmotr_seg7_macro_objs = Some b
    \/ Ple (Genv.genv_next G) b.
  Theorem coinf_loop_ok : forall m t m' vr, INV m -> OW.spool_ok G m ->
    eval_funcall function_entry2 G m (Internal BO.f_bhv_coin_formation_loop) [] t m' vr ->
    exists m1, INV m1 /\ REL m m1 /\ (m' = m1 \/ exists ch b o i, Mem.store ch m1 b o (Vint i) = Some m' /\ resp_tgt b).
  Proof.
    intros m t m' vr HI SP Hev. apply ObjAlloc.fcall_inv0 in Hev as (le & le' & out & Hb0 & Hx & _); [ | reflexivity ].
    cbn [bind_parameter_temps fn_params BO.f_bhv_coin_formation_loop] in Hb0. injection Hb0 as <-.
    pose proof (tm_undef (fn_temps BO.f_bhv_coin_formation_loop) cfself []) as T0.
    pose proof (l_stmt_ok lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 ltab_of lrft l_tab_good empty_env) as W.
    rewrite cf_eq in Hx. apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)].
    2:{ destruct (W _ _ _ _ _ _ _ X1 CEB cfself [] ([], []) [] [] [] false ceb_ext chk_cf T0 ei0 HI) as (I1 & R1 & _).
        exists m'. split; [ exact I1 | split; [ exact R1 | left; reflexivity ] ]. }
    destruct (W _ _ _ _ _ _ _ X1 CEB cfself [] ([], []) [] [] [] false ceb_ext chk_cf T0 ei0 HI) as (I1 & R1 & T1).
    exists m1. split; [ exact I1 | split; [ exact R1 | ] ].
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | apply RA.set_inv in X3 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X3 as (v1 & E1 & -> & -> & _).
    assert (Ev1 : v1 = Vptr pool (Ptrofs.repr (k0 * OW.OSZ)))
      by (eapply (gco_load XA4 G nb0 pool gB _ HgB); [ exact ei0 | reflexivity | | exact (i_co _ _ _ _ _ _ _ _ _ I1) | exact E1 ]; reflexivity).
    subst v1. apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)]; [ | apply RA.set_inv in X5 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X5 as (v2 & _ & -> & -> & _).
    apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Hne)]; [ | apply RA.set_inv in X7 as (_ & _ & _ & _ & E); contradiction ].
    apply RA.set_inv in X7 as (v3 & _ & -> & -> & _).
    assert (HL : SpawnNv.LV [] (Mem.nextblock m1) empty_env).
    { split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; unfold empty_env in E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ] ]. }
    destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HL eq_refl X8) as (b1 & fd1 & va1 & vr1 & S1 & F1 & A1 & Q1 & _).
    assert (Efd : fd1 = Internal OLP.f_set_object_respawn_info_bits)
      by (refine (is_fn lp H12 16 _ _ _ _ _ S1 F1); vm_compute; reflexivity).
    rewrite Efd in Q1. inversion A1 as [| a1 al1 ty1 tyl1 w1 w1' vl1 P1 C1 A2]; subst. inversion A2 as [| a2 al2' ty2 tyl2 w2 w2' vl2 P2 C2 A3]; subst. inv A3.
    apply RA.ev_temp in P1. rewrite PTree.gso in P1 by RA.neq. rewrite PTree.gso in P1 by RA.neq. rewrite PTree.gss in P1. injection P1 as <-.
    pose proof (CensusV2.sem_cast_vptr_ptr _ _ _ _ _ _ _ C1) as ->.
    apply RA.ev_binop in P2 as (u1 & u2 & _ & U2 & U3). apply RA.ev_const in U2. subst u2.
    assert (Eb : exists bits, w2' = Vint bits).
    { destruct u1; cbn in U3; try discriminate U3. injection U3 as <-. cbn in C2. injection C2 as <-. eexists. reflexivity. }
    destruct Eb as (bits & ->).
    destruct (UnloadLoop.resp_walk G (ObjLoop.cenv_olp lp H12) pool m1 k0 bits _ _ _ Hk0 Q1) as [-> | (tt & b & o & ch & ii & Lt & Hch & Li & St)].
    { left. reflexivity. }
    right. exists ch, b, (Ptrofs.unsigned o), ii. split; [ exact St | ].
    destruct (i_rs _ _ _ _ _ _ _ _ _ I1) as (t0 & Lt0 & B1 & B2). rewrite Lt in Lt0. injection Lt0 as <-.
    destruct Hch as [(E & _) | (E & _)].
    - destruct (B1 E) as (b2 & o2 & Li2 & D). rewrite Li in Li2. injection Li2 as <- <-.
      destruct D as [(D & _) | (no & (bn & Sn & Ln) & _)]; [ left; exact D | right; right ].
      destruct SP as (P & no2 & so2 & HP & _ & (bn2 & Sn2 & Ln2) & _). rewrite Sn in Sn2. injection Sn2 as <-.
      rewrite (r_ld lp pool k0 nb0 Hnb0 _ m m1 _ _ _ (i_nb _ _ _ _ _ _ _ _ _ HI) R1 Sn eq_refl) in Ln. rewrite Ln2 in Ln. injection Ln as <- _. exact HP.
    - destruct (B2 E) as (b2 & o2 & Li2 & D & _). rewrite Li in Li2. injection Li2 as <- <-. right. left. exact D.
  Qed.
  (* a global neither allowed to the walk nor a respawn target *)
  Theorem coinf_loop_ld : forall m t m' vr, INV m -> OW.spool_ok G m ->
    eval_funcall function_entry2 G m (Internal BO.f_bhv_coin_formation_loop) [] t m' vr ->
    forall g bg ch z, Genv.find_symbol G g = Some bg ->
      mem_i g (area._gPlayerSpawnInfos :: wmotr_level_data._wmotr_seg7_macro_objs :: skipl) = false ->
      Mem.load ch m' bg z = Mem.load ch m bg z.
  Proof.
    intros m t m' vr HI SP Hev g bg ch z Sg E. destruct (coinf_loop_ok m t m' vr HI SP Hev) as (m1 & _ & R1 & D).
    cbn [mem_i existsb] in E. apply orb_false_iff in E as [E1 E]. apply orb_false_iff in E as [E2 E].
    transitivity (Mem.load ch m1 bg z); [ | exact (r_ld lp pool k0 nb0 Hnb0 ch m m1 g bg z (i_nb _ _ _ _ _ _ _ _ _ HI) R1 Sg E) ].
    destruct D as [-> | (c & b & o & i & St & Tg)]; [ reflexivity | ].
    apply (Mem.load_store_other _ _ _ _ _ _ St). left. intros ->. destruct Tg as [S | [S | S]].
    - exact (ne_g lp _ _ _ _ Sg S E1 eq_refl).
    - exact (ne_g lp _ _ _ _ Sg S E2 eq_refl).
    - exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sg) S)).
  Qed.
End BOX.
