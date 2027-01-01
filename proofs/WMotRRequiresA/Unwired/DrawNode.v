(* ======================================================================= *)
(* DrawNode.v (unwired, docs/drawing-plan.md step 7) -- DrawCall.NodeOk from  *)
(* clauses about m0 only, the memory the drawing starts from (NodeC), and the *)
(* scene walk with no assumption on its callbacks (walk_scene).               *)
(*   Bs    the places a callback's base pointers name                         *)
(*   JPc   cells a callback's guesses rest on: a held-object node's           *)
(*         playerIndex, Mario's marioBodyState and heldObj, gMarioObject and  *)
(*         that object's prevObj                                              *)
(* NodeC is owed by whoever builds ND and m0, with Graph, Lists and EvS.      *)
(* ND holds only the nodes of models that some object drawn in WMotR uses:    *)
(* Graph.g_fn asks that their functions are in G_CB, and chuckya's is not.    *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario_misc object_helpers behavior_actions level_geo envfx_snow math_util libultra_guNormalize memory rendering_graph_node.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList DrawLeaf DrawCall.
From SM64.Proofs.WMotRRequiresA Require DrawCbWalk DrawCb DrawEnvfx WpKit.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

(* the loads a callback's guesses rest on *)
Definition z302 (c : CB_.cb) : bool := forallb (fun p => negb (Pos.eqb (snd p) (CB_.b_id c)) || (fst p =? 302)) G_CB.
Definition noobj (c : CB_.cb) : bool := forallb (fun p => negb (CW.vcb (CB_.b_LK c) (fst (fst p)) (snd (fst p)) (snd p) && (snd (fst p) =? 28))) (CB_.b_W c).
Inductive lkind (c : CB_.cb) : CW.lsrc * memory_chunk * CW.ccl -> Prop :=
  | k_tg : forall g j z, In (g, z) G_TG -> (j = 2%nat /\ z = 24 \/ j = 3%nat /\ z = 302) -> lkind c (CW.LG g, Mint32, CW.CP j 0)
  | k_nx : forall i, (i = 0%nat \/ i = 1%nat) -> lkind c (CW.LF i 8, Mint32, CW.CP 1 0)
  | k_ob : noobj c = true -> lkind c (CW.LF 3 28, Mint32, CW.CP 2 0)
  | k_ix : z302 c = true -> lkind c (CW.LF 0 24, Mint32, CW.CI Int.zero)
  | k_bd : lkind c (CW.LF 4 152, Mint32, CW.CP 5 0)
  | k_hd : lkind c (CW.LF 4 124, Mint32, CW.CV)
  | k_pv : CB_.b_id c = BA._geo_move_mario_part_from_parent -> lkind c (CW.LF 2 108, Mint32, CW.CI Int.zero).
Lemma lk_kind : forall c, In c CB_.ALL -> Forall (lkind c) (CB_.b_LK c).
Proof.
  intros c I. unfold CB_.ALL, CB_.CBS in I. cbn [In] in I.
  repeat (destruct I as [ <- | I ]; [ cbn [CB_.b_LK CB_.mk CB_.HGH]; unfold CB_.HLK, CB_.NX, CB_.PLK; cbn [app];
    repeat (apply Forall_cons; [ first [ eapply k_tg; [ first [ left; reflexivity | right; left; reflexivity ] | tauto ] | apply k_nx; tauto | apply k_ob; vm_compute; reflexivity
      | apply k_ix; vm_compute; reflexivity | apply k_bd | apply k_hd | apply k_pv; reflexivity ] | ]); apply Forall_nil | ]). destruct I.
Qed.
Lemma GB_ok : forallb (fun c => forallb (fun p => Pos.eqb (fst p) mario_misc._gMarioStates && Nat.eqb (snd p) 4) (CB_.b_GB c)) CB_.ALL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cv_302 : forallb (fun c => negb (CW.vcb (CB_.b_LK c) 0 28 4) || z302 c) CB_.ALL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mv_row : forall c, In c CB_.ALL -> CB_.b_id c = BA._geo_move_mario_part_from_parent -> CB_.b_LK c = CB_.PLK /\ CB_.b_GB c = [].
Proof.
  intros c I E. unfold CB_.ALL, CB_.CBS in I. cbn [In] in I. repeat (destruct I as [ <- | I ]; [ first [ vm_compute in E; discriminate E | split; reflexivity ] | ]). destruct I.
Qed.
Lemma z302_ok : forall c z, z302 c = true -> In (z, CB_.b_id c) G_CB -> z = 302.
Proof.
  intros c z H I. unfold z302 in H. rewrite forallb_forall in H. specialize (H _ I). cbn [fst snd] in H. rewrite Pos.eqb_refl in H. cbn in H. apply Z.eqb_eq in H. exact H.
Qed.
Lemma vcb2 : forall LK j, CW.vcb LK j 2 2 = true.
Proof. reflexivity. Qed.
Lemma vcb28 : forall LK j d n, CW.vcb LK j d n = true -> d = 2 /\ n = 2 \/ j = 0%nat /\ d = 28 /\ n = 4.
Proof.
  intros LK j d n H. unfold CW.vcb in H. apply orb_true_iff in H as [ H | H ]; [ left | right ]; repeat (apply andb_prop in H as (H & ?)); repeat match goal with X : (_ =? _) = true |- _ => apply Z.eqb_eq in X end;
    repeat match goal with X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X end; auto.
Qed.

Section NODE.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Variables (bc hb : block) (hlo N : Z).
  Notation Msx := (Ms m0 ND bc hb hlo N).
  Notation Rx := (R lp G_WG G_PG m0).
  Notation Tx := (TGc lp G_TG).
  Hypothesis HG : Graph lp G_WG G_PG G_CB m0 SR ND.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.

  Definition JPc (b : block) (i : Z) : Prop :=
    (exists o, ND b o /\ tagv m0 b o 302 /\ at_ o 24 <= i < at_ o 24 + 4) \/
    (Genv.find_symbol ge mario_misc._gMarioStates = Some b /\ (152 <= i < 156 \/ 124 <= i < 128)) \/
    (Genv.find_symbol ge BA._gMarioObject = Some b /\ 0 <= i < 4) \/
    (exists bG o, Genv.find_symbol ge BA._gMarioObject = Some bG /\ Mem.load Mint32 m0 bG 0 = Some (Vptr b o) /\ at_ o 108 <= i < at_ o 108 + 4).
  Definition JP (m : mem) : Prop := Mem.unchanged_on JPc m0 m.
  Notation JCx := (JC lp m0 (JE lp m0 JP ND) ND bc hb hlo N).
  Notation Invc c := (Inv lp G_WP G_PG [] m0 (JX m0 (JCx c) ND)).

  (* the siblings behind a node *)
  Inductive Sib (nb : block) (no : ptrofs) : block -> ptrofs -> Prop :=
    | sib_1 : forall b o, Mem.load Mint32 m0 nb (at_ no 8) = Some (Vptr b o) -> Sib nb no b o
    | sib_s : forall b o b' o', Sib nb no b o -> Mem.load Mint32 m0 b (at_ o 8) = Some (Vptr b' o') -> Sib nb no b' o'.
  (* only geo_switch_mario_cap_on_off goes past the next one *)
  Definition far (c : CB_.cb) : bool := existsb (fun l => CW.lsrc_eqb (fst (fst l)) (CW.LF 1 8)) (CB_.b_LK c).
  Definition Bs (c : CB_.cb) (nb : block) (no : ptrofs) (j : nat) (b : block) (o : ptrofs) : Prop :=
    match j with
    | 0%nat => b = nb /\ o = no
    | 1%nat => Mem.load Mint32 m0 nb (at_ no 8) = Some (Vptr b o) \/ far c = true /\ Sib nb no b o
    | 2%nat | 9%nat => ND b o /\ tagv m0 b o 24
    | 3%nat => ND b o /\ tagv m0 b o 302
    | 4%nat => Genv.find_symbol ge mario_misc._gMarioStates = Some b /\ o = Ptrofs.zero
    | 5%nat => exists bM, Genv.find_symbol ge mario_misc._gMarioStates = Some bM /\ Mem.load Mint32 m0 bM 152 = Some (Vptr b o)
    | _ => False
    end.
  (* a callback of ND *)
  Definition Nm (c : CB_.cb) (nb : block) (no : ptrofs) : Prop := In c CB_.ALL /\ ND nb no /\ exists z b, In (z, CB_.b_id c) G_CB /\ tagv m0 nb no z /\
    Genv.find_symbol ge (CB_.b_id c) = Some b /\ Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero).
  (* a cell W that meets a layer or an objNode is that cell, and an objNode is followed *)
  Definition HdS (F : nat -> Z -> Z -> bool) (W : list (nat * Z * Z)) (bs : nat -> block -> ptrofs -> Prop) : Prop := forall j d n b o o' i, In (j, d, n) W -> bs j b o ->
    Ptrofs.unsigned (CW.plus o d) <= i < Ptrofs.unsigned (CW.plus o d) + n -> ND b o' ->
    (forall z, In z LYT -> tagv m0 b o' z -> at_ o' 2 <= i < at_ o' 2 + 2 -> d = 2 /\ n = 2 /\ Ptrofs.unsigned (CW.plus o d) = at_ o' 2) /\
    (tagv m0 b o' 302 -> at_ o' 28 <= i < at_ o' 28 + 4 -> F j d n = true /\ d = 28 /\ Ptrofs.unsigned (CW.plus o d) = at_ o' 28).
  Record NodeC : Prop := {
    c_jp : forall b i, JPc b i -> Mem.valid_block m0 b /\ Rx b i /\ ~ Wr m0 ND b i /\ ~ Msx b i /\ ~ Tx b i;
    c_idx : forall b o v, ND b o -> tagv m0 b o 302 -> Mem.load Mint32 m0 b (at_ o 24) = Some v -> v = Vint Int.zero;
    c_held : forall bM v, Genv.find_symbol ge mario_misc._gMarioStates = Some bM -> Mem.load Mint32 m0 bM 124 = Some v -> NTv m0 ND 24 v;
    c_prev : forall bG b o v, Genv.find_symbol ge BA._gMarioObject = Some bG -> Mem.load Mint32 m0 bG 0 = Some (Vptr b o) -> Mem.load Mint32 m0 b (at_ o 108) = Some v -> v = Vint Int.zero;
    c_off : forall c nb no, Nm c nb no -> OffW lp m0 SR ND bc hb hlo N (CW.Wc (CB_.b_W c) (Bs c nb no));
    c_off' : forall c nb no b i, Nm c nb no -> CW.Wc (CB_.b_W c) (Bs c nb no) b i -> ~ EvC lp m0 ND b i /\ ~ PB lp G_PG b /\ ~ JPc b i;
    c_hds : forall c nb no, Nm c nb no -> HdS (CW.vcb (CB_.b_LK c)) (CB_.b_W c) (Bs c nb no);
    c_sep : forall c nb no j d n b o, Nm c nb no -> In (j, d, n) (CB_.b_W c) -> CW.vcb (CB_.b_LK c) j d n = true -> Bs c nb no j b o -> Mem.valid_block m0 b /\ ~ HB lp G_WG m0 b /\
      forall j' d' n' o', In (j', d', n') (CB_.b_W c) -> Bs c nb no j' b o' ->
        (d' = d /\ n' = n /\ CW.vcb (CB_.b_LK c) j' d' n' = true /\ Ptrofs.unsigned (CW.plus o' d') = Ptrofs.unsigned (CW.plus o d)) \/
        Ptrofs.unsigned (CW.plus o' d') + (if n' =? 0 then 4 else n') <= Ptrofs.unsigned (CW.plus o d) \/ Ptrofs.unsigned (CW.plus o d) + n <= Ptrofs.unsigned (CW.plus o' d');
    c_ev : forall nb no, EvN lp m0 ND nb no -> OffW lp m0 SR ND bc hb hlo N (CW.Wc DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no)) /\
      (forall b i, CW.Wc DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no) b i -> ~ JPc b i) /\ HdS (fun _ _ _ => false) DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no) }.
  Hypothesis HC : NodeC.

  Lemma jp_ld : forall m b z, JP m -> (forall i, z <= i < z + 4 -> JPc b i) -> Mem.load Mint32 m b z = Mem.load Mint32 m0 b z.
  Proof.
    intros m b z J H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ J); [ | exact H ]. apply (c_jp HC b z). apply H. lia.
  Qed.
  Lemma jp_keep : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> (forall b i, JPc b i -> P b i) -> JP m -> JP m'.
  Proof. intros P m m' U H J. apply (Mem.unchanged_on_trans _ _ _ _ J). eapply Mem.unchanged_on_implies; [ exact U | auto ]. Qed.
  Lemma next_nd : forall b o b' o', ND b o -> Mem.load Mint32 m0 b (at_ o 8) = Some (Vptr b' o') -> ND b' o'.
  Proof.
    intros b o b' o' Nd L. destruct (g_next _ _ _ _ _ _ _ HG _ _ 8 _ Nd (or_introl eq_refl) L) as [ X | (b1 & o1 & X & N1) ]; [ discriminate X | injection X as <- <-; exact N1 ].
  Qed.
  Lemma sib_nd : forall nb no b o, ND nb no -> Sib nb no b o -> ND b o.
  Proof. intros nb no b o Nd S. induction S as [ b o L | b o b' o' _ IH L ]; [ exact (next_nd _ _ _ _ Nd L) | exact (next_nd _ _ _ _ IH L) ]. Qed.
  Lemma next_ld : forall m b o v, Mem.unchanged_on (Lk m0 ND) m0 m -> ND b o -> Mem.load Mint32 m b (at_ o 8) = Some v -> Mem.load Mint32 m0 b (at_ o 8) = Some v.
  Proof.
    intros m b o v U Nd L. assert (X : forall i, at_ o 8 <= i < at_ o 8 + 4 -> Lk m0 ND b i).
    { intros i Hi. exists o, 8, 4. split; [ exact Nd | split; [ left; right; left; reflexivity | exact Hi ] ]. }
    rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ | exact X ].
    apply (g_lk _ _ _ _ _ _ _ HG b (at_ o 8)). left. apply X. lia.
  Qed.

  Lemma bs_nd : forall c nb no b o, ND nb no -> Bs c nb no 1 b o -> ND b o.
  Proof. intros c nb no b o Nd [ L | (_ & S) ]; [ exact (next_nd _ _ _ _ Nd L) | exact (sib_nd _ _ _ _ Nd S) ]. Qed.

  Theorem reach_bs : forall c m nb no, Nm c nb no -> Mem.unchanged_on (Lk m0 ND) m0 m -> HD m0 ND m -> TgV lp m0 ND m -> JP m ->
    forall j b o, CB_.reach lp c m nb no j b o -> Bs c nb no j b o.
  Proof.
    intros c m nb no (Ic & Nd & z0 & bf & Iz & Tz & _) U (H1 & _) T J j b o X.
    pose proof (proj1 (Forall_forall _ _) (lk_kind _ Ic)) as A.
    pose proof GB_ok as G. rewrite forallb_forall in G. specialize (G _ Ic). cbv beta in G. rewrite forallb_forall in G.
    induction X as [ | g j b I S | g j b b' o' I S L | i d j b o b' o' I _ IH L | i d b o b' o' I _ IH L | b' o' V L ].
    - split; reflexivity.
    - specialize (G _ I). cbn [fst snd] in G. apply andb_prop in G as (G1 & G2). apply Pos.eqb_eq in G1. apply Nat.eqb_eq in G2. subst g j. split; [ exact S | reflexivity ].
    - specialize (A _ I). inversion A as [ g1 j1 z Ig Hj E1 | | | | | | ]. subst. rewrite Ptrofs.unsigned_zero in L.
      destruct (T _ _ _ _ Ig S L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | ]. injection Y as <- <-. destruct Hj as [ (-> & ->) | (-> & ->) ]; exact Y1.
    - specialize (A _ I). change (Ptrofs.unsigned (CW.plus o d)) with (at_ o d) in L. inversion A as [ | i1 Hi E1 | No E1 | | E1 | | ]; subst.
      + destruct Hi as [ -> | -> ].
        * destruct IH as (-> & ->). left. exact (next_ld _ _ _ _ U Nd L).
        * assert (Fa : far c = true) by (unfold far; apply existsb_exists; eexists; split; [ exact I | reflexivity ]). right. split; [ exact Fa | ].
          pose proof (next_ld _ _ _ _ U (bs_nd _ _ _ _ _ Nd IH) L) as L'. destruct IH as [ L1 | (_ & S) ]; eapply sib_s; [ apply sib_1; exact L1 | exact L' | exact S | exact L' ].
      + destruct IH as (N3 & T3). destruct (H1 _ _ _ N3 T3 L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | injection Y as <- <-; exact Y1 ].
      + destruct IH as (S & ->). exists b. split; [ exact S | ]. change (at_ Ptrofs.zero 152) with 152 in L. rewrite <- L. symmetry. apply jp_ld; [ exact J | ].
        intros i Hi. right. left. split; [ exact S | lia ].
    - specialize (A _ I). change (Ptrofs.unsigned (CW.plus o d)) with (at_ o d) in L. inversion A as [ | | | | | E1 | ]; subst.
      destruct IH as (S & ->). change (at_ Ptrofs.zero 124) with 124 in L. rewrite (jp_ld _ _ _ J) in L by (intros i Hi; right; left; split; [ exact S | lia ]).
      destruct (c_held HC _ _ S L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | injection Y as <- <-; exact Y1 ].
    - change (Ptrofs.unsigned (CW.plus no 28)) with (at_ no 28) in L. pose proof cv_302 as K. rewrite forallb_forall in K. specialize (K _ Ic). cbv beta in K. rewrite V in K. cbn in K.
      pose proof (z302_ok _ _ K Iz) as ->. destruct (H1 _ _ _ Nd Tz L) as [ Y | (b1 & o1 & Y & Y1) ]; [ discriminate Y | injection Y as <- <-; exact Y1 ].
  Qed.

  Lemma wc_mono : forall W (b1 b2 : nat -> block -> ptrofs -> Prop) b i, (forall j b o, b1 j b o -> b2 j b o) -> CW.Wc W b1 b i -> CW.Wc W b2 b i.
  Proof. intros W b1 b2 b i H (j & d & n & o & A & B & C). exists j, d, n, o. auto. Qed.
  Lemma hb_mono : forall m b, Mem.valid_block m0 b -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> ~ HB lp G_WG m0 b -> ~ HB lp CB_.C_WG m b.
  Proof.
    intros m b V Nb H [ (g & G & S) | X ]; [ apply H; left; exists g; split; [ exact (C_WG_in _ G) | exact S ] | exact (X (Plt_Ple_trans _ _ _ V Nb)) ].
  Qed.

  Theorem cells_ok : forall c m nb no, Nm c nb no -> Mem.unchanged_on (Lk m0 ND) m0 m -> HD m0 ND m -> TgV lp m0 ND m -> JP m -> Ple (Mem.nextblock m0) (Mem.nextblock m) ->
    (forall b i, Tx b i -> Mem.valid_block m0 b /\ Rx b i) ->
    (CB_.b_id c = BA._geo_move_mario_part_from_parent -> IsM lp m) -> CB_.Cells lp c m nb no.
  Proof.
    intros c m nb no Hn U D T J Nb Ht Hm. pose proof (reach_bs _ _ _ _ Hn U D T J) as RB. pose proof Hn as (Ic & Nd & z0 & bf & Iz & Tz & _).
    pose proof (proj1 (Forall_forall _ _) (lk_kind _ Ic)) as A.
    assert (WB : forall b i, CW.Wc (CB_.b_W c) (CB_.reach lp c m nb no) b i -> CW.Wc (CB_.b_W c) (Bs c nb no) b i) by (intros b i; apply wc_mono; exact RB).
    (* Mario's object, when it is the one drawn *)
    assert (Mv : CB_.b_id c = BA._geo_move_mario_part_from_parent -> forall b o, CB_.reach lp c m nb no 2 b o ->
      exists bG, Genv.find_symbol ge BA._gMarioObject = Some bG /\ Mem.load Mint32 m0 bG 0 = Some (Vptr b o)).
    { intros Q b o X. destruct (Hm Q) as (b1 & b2 & bo & oo & S1 & S2 & L1 & L2). destruct (mv_row _ Ic Q) as (El & Eg). exists b2. split; [ exact S2 | ].
      rewrite <- (jp_ld _ _ _ J) by (intros i Hi; right; right; left; split; [ exact S2 | lia ]). rewrite L2. f_equal.
      inversion X as [ | g j b' I S E1 | g j b0 b' o' I S L E1 | i d j b0 o0 b' o' I R0 L E1 | | ]; subst.
      - rewrite Eg in I. destruct I.
      - rewrite El in I. destruct I as [ I | [ I | [] ] ]; [ | discriminate I ]. injection I as <-. rewrite S1 in S. injection S as <-. rewrite Ptrofs.unsigned_zero, L1 in L. injection L as <- <-. reflexivity.
      - rewrite El in I. destruct I as [ I | [ I | [] ] ]; discriminate I. }
    constructor.
    - intros s ch z b o v I Sr L. specialize (A _ I). inversion A as [ | | | K E1 | | | Q E1 ]; subst; destruct Sr as (o3 & B & ->).
      + destruct (RB _ _ _ B) as (-> & ->). pose proof (z302_ok _ _ K Iz) as ->. right. change (Ptrofs.unsigned (CW.plus no 24)) with (at_ no 24) in L.
        rewrite (jp_ld _ _ _ J) in L by (intros i Hi; left; exists no; auto). exact (c_idx HC _ _ _ Nd Tz L).
      + destruct (Mv Q _ _ B) as (bG & S & LG). right. change (Ptrofs.unsigned (CW.plus o3 108)) with (at_ o3 108) in L.
        rewrite (jp_ld _ _ _ J) in L by (intros i Hi; right; right; right; exists bG, o3; auto). exact (c_prev HC _ _ _ _ S LG L).
    - intros s ch k b o i I Sr Hi. specialize (A _ I).
      assert (G : Mem.valid_block m0 b /\ ~ HB lp G_WG m0 b /\ ~ PB lp G_PG b /\ ~ CW.Wc (CB_.b_W c) (Bs c nb no) b i).
      { assert (Jc : JPc b i -> Mem.valid_block m0 b /\ ~ HB lp G_WG m0 b /\ ~ PB lp G_PG b /\ ~ CW.Wc (CB_.b_W c) (Bs c nb no) b i).
        { intros X. destruct (c_jp HC _ _ X) as (V & (X1 & X2) & _). split; [ exact V | split; [ exact X1 | split; [ exact X2 | ] ] ]. intros Y. exact (proj2 (proj2 (c_off' HC _ _ _ _ _ Hn Y)) X). }
        inversion A as [ g j z Ig Hj E1 | i1 Hi1 E1 | No E1 | K E1 | E1 | E1 | Q E1 ]; subst; cbn [CW.srcl size_chunk] in *.
        - destruct Sr as (S & ->). rewrite Ptrofs.unsigned_zero in Hi. assert (X : Tx b i) by (exists g, z; split; [ exact Ig | split; [ exact S | lia ] ]).
          destruct (Ht _ _ X) as (V & X1 & X2). split; [ exact V | split; [ exact X1 | split; [ exact X2 | ] ] ]. intros Y. exact (proj2 (proj2 (proj2 (proj2 (proj2 (c_off HC _ _ _ Hn _ _ Y))))) X).
        - destruct Sr as (o3 & B & ->). apply RB in B. assert (N3 : ND b o3) by (destruct Hi1 as [ -> | -> ]; [ destruct B as (-> & ->); exact Nd | exact (bs_nd _ _ _ _ _ Nd B) ]).
          assert (X : Lk m0 ND b i) by (exists o3, 8, 4; split; [ exact N3 | split; [ left; right; left; reflexivity | exact Hi ] ]).
          destruct (g_lk _ _ _ _ _ _ _ HG b i (or_introl X)) as (V & X1 & X2). split; [ exact V | split; [ exact X1 | split; [ exact X2 | ] ] ]. intros Y. exact (proj1 (proj2 (c_off HC _ _ _ Hn _ _ Y)) X).
        - destruct Sr as (o3 & B & ->). apply RB in B. destruct B as (N3 & T3). assert (X : Hd m0 ND b i) by (exists o3; split; [ exact N3 | left; split; [ exact T3 | exact Hi ] ]).
          destruct (g_lk _ _ _ _ _ _ _ HG b i (or_intror X)) as (V & X1 & X2). split; [ exact V | split; [ exact X1 | split; [ exact X2 | ] ] ].
          intros (j & d & n & o4 & Y1 & Y2 & Y3). unfold noobj in No. rewrite forallb_forall in No. specialize (No _ Y1). cbn [fst snd] in No.
          assert (Nz : n =? 0 = false) by (apply Z.eqb_neq; intros ->; exact (CB_.ALL_nc' _ _ _ Ic Y1)). rewrite Nz in Y3.
          destruct (proj2 (c_hds HC _ _ _ Hn _ _ _ _ _ _ _ Y1 Y2 Y3 N3) T3 Hi) as (F1 & -> & _). rewrite F1 in No. discriminate No.
        - destruct Sr as (o3 & B & ->). destruct (RB _ _ _ B) as (-> & ->). pose proof (z302_ok _ _ K Iz) as ->. apply Jc. left. exists no. auto.
        - destruct Sr as (o3 & B & ->). destruct (RB _ _ _ B) as (S & ->). apply Jc. right. left. split; [ exact S | ]. change (Ptrofs.unsigned (CW.plus Ptrofs.zero 152)) with 152 in Hi. lia.
        - destruct Sr as (o3 & B & ->). destruct (RB _ _ _ B) as (S & ->). apply Jc. right. left. split; [ exact S | ]. change (Ptrofs.unsigned (CW.plus Ptrofs.zero 124)) with 124 in Hi. lia.
        - destruct Sr as (o3 & B & ->). destruct (Mv Q _ _ B) as (bG & S & LG). apply Jc. right. right. right. exists bG, o3. auto. }
      destruct G as (V & X1 & X2 & X3). split; [ exact (Plt_Ple_trans _ _ _ V Nb) | split; [ exact (hb_mono _ _ V Nb X1) | split; [ exact X2 | intros Y; exact (X3 (WB _ _ Y)) ] ] ].
    - intros i d b o v I B L. specialize (A _ I). inversion A as [ | | | | | E1 | ]; subst. destruct (RB _ _ _ B) as (S & ->). change (Ptrofs.unsigned (CW.plus Ptrofs.zero 124)) with 124 in L.
      rewrite (jp_ld _ _ _ J) in L by (intros i Hi; right; left; split; [ exact S | lia ]). destruct (c_held HC _ _ S L) as [ Y | (b1 & o1 & Y & _) ]; eauto.
    - intros j d n b o I V B. destruct (c_sep HC _ _ _ _ _ _ _ _ Hn I V (RB _ _ _ B)) as (X1 & X2 & X3).
      split; [ exact (Plt_Ple_trans _ _ _ X1 Nb) | split; [ exact (hb_mono _ _ X1 Nb X2) | ] ]. intros j' d' n' o' I' B'. exact (X3 _ _ _ _ I' (RB _ _ _ B')).
    - intros b i X. exact (proj1 (proj2 (c_off' HC _ _ _ _ _ Hn (WB _ _ X)))).
  Qed.

  (* HD after stores to cells W *)
  Lemma hd_keep : forall F W bs m m', HdS F W bs -> (forall j d, ~ In (j, d, 0) W) -> HD m0 ND m -> Ple (Mem.nextblock m0) (Mem.nextblock m) ->
    Mem.unchanged_on (fun b i => Hd m0 ND b i /\ ~ CW.Wc W bs b i) m m' ->
    (forall j b o, In (j, 2, 2) W -> bs j b o -> (forall v, Mem.load Mint16signed m b (Ptrofs.unsigned (CW.plus o 2)) = Some v -> CW.fok v) ->
      forall v, Mem.load Mint16signed m' b (Ptrofs.unsigned (CW.plus o 2)) = Some v -> CW.fok v) ->
    (forall b o, ND b o -> tagv m0 b o 302 -> (forall i, at_ o 28 <= i < at_ o 28 + 4 -> ~ CW.Wc W bs b i) \/ forall v, Mem.load Mint32 m' b (at_ o 28) = Some v -> NTv m0 ND 24 v) -> HD m0 ND m'.
  Proof.
    intros F W bs m m' HS Nz (D1 & D2) Nb U Kf Ko.
    assert (V : forall b i, Hd m0 ND b i -> Mem.valid_block m b) by (intros b i X; exact (Plt_Ple_trans _ _ _ (proj1 (g_lk _ _ _ _ _ _ _ HG b i (or_intror X))) Nb)). split.
    - intros b o v Nd T L. destruct (Ko _ _ Nd T) as [ X | X ]; [ | exact (X _ L) ]. apply (D1 _ _ _ Nd T). rewrite <- L. symmetry.
      assert (Hc : forall i, at_ o 28 <= i < at_ o 28 + 4 -> Hd m0 ND b i) by (intros i Hi; exists o; split; [ exact Nd | left; split; [ exact T | exact Hi ] ]).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ apply (V b (at_ o 28)), Hc; lia | ]. intros i Hi. split; [ exact (Hc i Hi) | exact (X i Hi) ].
    - intros b o z i Nd Iz T L. destruct (Z_le_dec 0 (Int.signed i)) as [ A1 | A1 ]; [ destruct (Z_lt_dec (Int.signed i) 2048) as [ A2 | A2 ]; [ lia | ] | ]; exfalso.
      all: assert (K : 0 <= Int.signed i < 2048); [ | lia ]; apply (D2 _ _ _ _ Nd Iz T); rewrite <- L; symmetry.
      all: assert (Hc : forall i, at_ o 2 <= i < at_ o 2 + 2 -> Hd m0 ND b i) by (intros q Hq; exists o; split; [ exact Nd | right; split; [ exists z; split; assumption | exact Hq ] ]).
      all: apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ apply (V b (at_ o 2)), Hc; lia | ]; intros q Hq; split; [ exact (Hc q Hq) | ]; intros (j & d & n & o1 & X1 & X2 & X3).
      all: assert (Ez : n =? 0 = false) by (apply Z.eqb_neq; intros ->; exact (Nz _ _ X1)); rewrite Ez in X3.
      all: destruct (proj1 (HS _ _ _ _ _ _ _ X1 X2 X3 Nd) _ Iz T Hq) as (-> & -> & Ea); pose proof (Kf _ _ _ X1 X2) as Y; rewrite Ea in Y.
      all: assert (Z0 : 0 <= Int.signed i < 2048) by (apply (Y (fun v Lv q0 Eq => D2 _ _ _ _ Nd Iz T (eq_trans Lv (f_equal Some Eq))) _ L i eq_refl)); lia.
  Qed.

  Hypothesis HL : Lists lp m0 SR ND bc hb hlo N.
  (* gCurGraphNodeObject and gCurGraphNodeHeldObject are no node's block and not the lists' heap *)
  Hypothesis HTs : forall g z b, In (g, z) G_TG -> Genv.find_symbol ge g = Some b -> (forall i, 0 <= i < 4 -> SR b i) /\ (forall o, ~ ND b o) /\ b <> hb.
  Lemma HT : forall b i, Tx b i -> Mem.valid_block m0 b /\ Rx b i /\ SR b i /\ ~ Lk m0 ND b i /\ ~ Hd m0 ND b i /\ ~ Wr m0 ND b i /\ ~ Msx b i /\ ~ EvC lp m0 ND b i.
  Proof.
    intros b i (g & z & I & S & Hi). destruct (HTs _ _ _ I S) as (Sr & Nn & Nh). pose proof (in_map fst _ _ I) as I'. cbn [fst] in I'.
    assert (Ne : forall L g', disj (map fst G_TG) L = true -> In g' L -> Genv.find_symbol ge g' <> Some b) by (intros L g' D G S'; exact (disj_ne lp _ _ _ _ _ D I' G S S')).
    split; [ exact (Hglob _ _ S) | split; [ split | split; [ exact (Sr i Hi) | split; [ | split; [ | split; [ | split ] ] ] ] ] ].
    - intros [ (g' & G & S') | X ]; [ exact (Ne G_WG g' eq_refl G S') | exact (X (Hglob _ _ S)) ].
    - intros (g' & G & S'). exact (Ne G_PG g' eq_refl G S').
    - intros (o & _ & _ & X & _). exact (Nn o X).
    - intros (o & X & _). exact (Nn o X).
    - intros [ (o & X & _) | [ (o & (b1 & o1 & z1 & X1 & X2 & X3 & X4) & _) | (o & _ & _ & _ & X & _) ] ]; [ exact (Nn o X) | | exact (Nn o X) ].
      destruct (g_shc _ _ _ _ _ _ _ HG _ _ _ _ X1 X2 X3 X4) as [ Y | (b2 & o2 & Y & X) ]; [ discriminate Y | injection Y as <- <-; exact (Nn _ X) ].
    - intros [ -> | [ (o & X & _) | (X & _) ] ]; [ | exact (Nn o X) | exact (Nh X) ]. exact (Ne [RGN._gCurGraphNodeMasterList] _ eq_refl (or_introl eq_refl) (l_cur _ _ _ _ _ _ _ _ HL)).
    - intros [ (o & (X & _) & _) | (X & _) ]; [ exact (Nn o X) | exact (Ne [envfx_snow._gEnvFxMode] _ eq_refl (or_introl eq_refl) X) ].
  Qed.
  Hypothesis HE : EvS lp m0 ND bc hb hlo N.
  Hypothesis HB_ : Bod lp.
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.

  Theorem node_ok : NodeOk lp m0 SR JP ND bc hb hlo N.
  Proof.
    constructor.
    - intros cc c x r T0 z b nb no m Ic Tc Cl Iz Nd Tz S L Iv Hm.
      assert (Hn : Nm c nb no) by (split; [ exact Ic | split; [ exact Nd | exists z, b; auto ] ]).
      pose proof (i_nb _ _ _ _ _ _ _ Iv) as Nb. destruct (i_jx _ _ _ _ _ _ _ Iv) as (U & D & (_ & ((_ & J) & _ & T) & _)).
      pose proof (reach_bs _ _ _ _ Hn U D T J) as RB.
      assert (WB : forall b i, WcC lp c m nb no b i -> CW.Wc (CB_.b_W c) (Bs c nb no) b i) by (intros b0 i; apply wc_mono; exact RB).
      pose proof (cells_ok _ _ _ _ Hn U D T J Nb (fun b i X => conj (proj1 (HT b i X)) (proj1 (proj2 (HT b i X)))) Hm) as CC.
      split; [ constructor | right ].
      + exact CC.
      + intros b0 i X. exact (c_off HC _ _ _ Hn _ _ (WB _ _ X)).
      + intros b0 i X. exact (proj1 (c_off' HC _ _ _ _ _ Hn (WB _ _ X))).
      + intros m' U'. apply (jp_keep _ _ _ U'). intros b0 i X. split; [ exact (proj1 (proj2 (c_jp HC _ _ X))) | ]. intros Y. exact (proj2 (proj2 (c_off' HC _ _ _ _ _ Hn (WB _ _ Y))) X).
      + intros b0 fd mt t m' v S' Fd E.
        assert (Vg : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) by (intros g b1 S0; exact (Plt_Ple_trans _ _ _ (Hglob g b1 S0) Nb)).
        pose proof (CB_.cb_call lp c Ic (bo_ce _ HB_) (bo_uo _ HB_)
          (fun id r1 J1 => bo_f _ HB_ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (proj2 (in_flat_map _ _ _) (ex_intro _ c (conj Ic (in_map (fun p => (fst p, CW.c_f (snd p))) _ _ J1)))))))))))
          (fun id r1 J1 => bo_f _ HB_ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_map (fun p => (fst p, CB_.v_f (snd p))) _ _ J1))))))))
          Hsqrt m nb no mt t m' v b0 fd x r T0 Tc Cl Vg (i_pg _ _ _ _ _ _ _ Iv) CC S' Fd E) as (I' & U').
        destruct (i_jx _ _ _ _ _ _ _ I') as (_ & _ & Jf).
        assert (HS : HdS (CW.vcb (CB_.b_LK c)) (CB_.b_W c) (CB_.reach lp c m nb no)) by (intros j d n b1 o o' i X1 X2; exact (c_hds HC _ _ _ Hn _ _ _ _ _ _ _ X1 (RB _ _ _ X2))).
        refine (hd_keep _ _ _ m m' HS (fun j d => CB_.ALL_nc' _ _ _ Ic) D Nb _ (fun j b1 o X1 X2 => Jf _ _ _ _ _ X1 (vcb2 _ _) X2) _).
        * eapply Mem.unchanged_on_implies; [ exact U' | ]. intros b1 i (X & Y) V. destruct (g_lk _ _ _ _ _ _ _ HG b1 i (or_intror X)) as (V0 & X1 & X2).
          split; [ exact V | split; [ split; [ exact (hb_mono _ _ V0 Nb X1) | exact X2 ] | exact Y ] ].
        * intros b1 o N1 T1.
          assert (Nw : ~ (In (0%nat, 28, 4) (CB_.b_W c) /\ CW.vcb (CB_.b_LK c) 0 28 4 = true /\ b1 = nb /\ at_ no 28 = at_ o 28) -> forall i, at_ o 28 <= i < at_ o 28 + 4 -> ~ CW.Wc (CB_.b_W c) (CB_.reach lp c m nb no) b1 i).
          { intros Q i Hi (j & d & n & o1 & X1 & X2 & X3). assert (Ez : n =? 0 = false) by (apply Z.eqb_neq; intros ->; exact (CB_.ALL_nc' _ _ _ Ic X1)). rewrite Ez in X3.
            destruct (proj2 (HS _ _ _ _ _ _ _ X1 X2 X3 N1) T1 Hi) as (F1 & -> & Ea). destruct (vcb28 _ _ _ _ F1) as [ (X & _) | (-> & _ & ->) ]; [ discriminate X | ].
            destruct (RB _ _ _ X2) as (-> & ->). apply Q. auto. }
          destruct (in_dec (fun a b : nat * Z * Z => ltac:(decide equality; [ apply Z.eq_dec | decide equality; [ apply Z.eq_dec | decide equality ] ])) (0%nat, 28, 4) (CB_.b_W c)) as [ A1 | A1 ]; [ | left; apply Nw; tauto ].
          destruct (CW.vcb (CB_.b_LK c) 0 28 4) eqn:A2; [ | left; apply Nw; intros (_ & X & _); discriminate X ].
          destruct (eq_block b1 nb) as [ -> | A3 ]; [ | left; apply Nw; tauto ]. destruct (Z.eq_dec (at_ no 28) (at_ o 28)) as [ A4 | A4 ]; [ right | left; apply Nw; tauto ].
          assert (T3 : tagv m0 nb no 302) by (pose proof cv_302 as K; rewrite forallb_forall in K; specialize (K _ Ic); cbv beta in K; rewrite A2 in K; cbn in K; rewrite <- (z302_ok _ _ K Iz); exact Tz).
          intros w Lw. rewrite <- A4 in Lw. specialize (Jf _ _ _ _ _ A1 A2 (CB_.re_node _ _ _ _ _)). change (Ptrofs.unsigned (CW.plus no 28)) with (at_ no 28) in Jf.
          assert (P0 : CW.CK (CB_.reach lp c m nb no) 28 m nb (at_ no 28)).
          { intros y Ly. change (CW.chd 28) with Mint32 in Ly. destruct (proj1 D _ _ _ Nd T3 Ly) as [ -> | (b2 & o2 & -> & _) ]; [ left; reflexivity | right; exists b2, o2; split; [ reflexivity | exact (CB_.re_old _ _ _ _ _ _ _ A2 Ly) ] ]. }
          destruct (Jf P0 _ Lw) as [ -> | (b2 & o2 & -> & B2) ]; [ left; reflexivity | right; exists b2, o2; split; [ reflexivity | exact (RB _ _ _ B2) ] ].
    - intros cc nb no m Ev Iv. destruct (c_ev HC _ _ Ev) as (O & Oj & HS). split; [ exact O | split ].
      + intros b fd mt t m' v S Fd E. pose proof (i_nb _ _ _ _ _ _ _ Iv) as Nb. destruct (i_jx _ _ _ _ _ _ _ Iv) as (_ & D & (_ & (_ & (Ec & Em) & _) & _)). destruct (Ec _ _ Ev) as (w & Lw & Zw).
        destruct (es_fit _ _ _ _ _ _ _ HE _ _ Ev) as (Ft & Nmd).
        destruct (es_off _ _ _ _ _ _ _ HE nb (Ptrofs.unsigned no + 24)) as (Vn & (Nh & Np) & _); [ left; exists no; split; [ exact Ev | lia ] | ].
        assert (Vg : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b) by (intros g b1 S0; exact (Plt_Ple_trans _ _ _ (Hglob g b1 S0) Nb)).
        destruct (DrawEnvfx.envfx_call lp (bo_ce _ HB_) (bo_uo _ HB_) (fun id f J => bo_f _ HB_ id f (in_or_app _ _ _ (or_introl J))) m nb no w Vg (i_pg _ _ _ _ _ _ _ Iv)
          (conj (Plt_Ple_trans _ _ _ Vn Nb) (conj (hb_mono _ _ Vn Nb Nh) (conj Np Nmd))) Ft (conj Lw Zw) Em _ _ _ _ _ _ S Fd E) as ((I' & U') & _).
        pose proof (i_jx _ _ _ _ _ _ _ I') as Fl.
        assert (P2 : Ptrofs.unsigned (CW.plus no 2) = Ptrofs.unsigned no + 2).
        { unfold CW.plus. rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 2) by (change Ptrofs.max_unsigned with 4294967295; lia). pose proof (Ptrofs.unsigned_range no). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with (Ptrofs.modulus - 1). lia. }
        refine (hd_keep _ _ _ m m' HS _ D Nb _ _ _).
        * intros j d [ X | [ X | [] ] ]; discriminate X.
        * eapply Mem.unchanged_on_implies; [ exact U' | ]. intros b1 i (X & Y) V. destruct (g_lk _ _ _ _ _ _ _ HG b1 i (or_intror X)) as (V0 & X1 & X2).
          split; [ exact V | split; [ split; [ exact (hb_mono _ _ V0 Nb X1) | exact X2 ] | exact Y ] ].
        * intros j b1 o _ (_ & -> & ->). rewrite P2. exact Fl.
        * intros b1 o N1 T1. left. intros i Hi (j & d & n & o1 & X1 & X2 & X3). assert (Ez : n =? 0 = false) by (destruct X1 as [ X | [ X | [] ] ]; injection X as <- <- <-; reflexivity). rewrite Ez in X3.
          destruct (proj2 (HS _ _ _ _ _ _ _ X1 X2 X3 N1) T1 Hi) as (X & _). discriminate X.
      + intros m' U'. apply (jp_keep _ _ _ U'). intros b0 i X. split; [ exact (proj1 (proj2 (c_jp HC _ _ X))) | ]. intros Y. exact (Oj _ _ Y X).
  Qed.

  Lemma jp_walk : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wr m0 ND b i /\ ~ Msx b i /\ ~ Tx b i) m m' -> JP m -> JP m'.
  Proof. intros m m' U. apply (jp_keep _ _ _ U). intros b i X. exact (proj2 (c_jp HC _ _ X)). Qed.

  (* the walk: by contract only guLookAtReflect and guPerspective *)
  Hypothesis Hce : forall id co, (prog_comp_env RGN.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis HR : Res lp.
  Hypothesis Hlb : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hal : forall f b, In f [(RGN._alloc_only_pool_alloc, memory.f_alloc_only_pool_alloc); (RGN._geo_append_display_list, RGN.f_geo_append_display_list);
    (RGN._geo_process_master_list, RGN.f_geo_process_master_list)] -> Genv.find_symbol ge (fst f) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (snd f)).
  Hypothesis Hln : forall c, Lf lp m0 SR (JCx c) ND G_LN.
  Theorem walk_scene : forall c id r m v vr m', In (id, r) G_GT -> Invc c m -> clv lp G_WG m0 ND (cls_of r) v -> WpKit.calls ge id [v] m vr m' ->
    RG lp G_WP G_WG G_PG m0 SR (JCx c) ND m m'.
  Proof. eapply walk_all; try eassumption; [ exact jp_walk | exact HT | exact node_ok ]. Qed.
End NODE.
