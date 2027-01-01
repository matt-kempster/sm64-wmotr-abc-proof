(* ======================================================================= *)
(* DrawCall.v (unwired, docs/drawing-plan.md step 7) -- the scene graph walk  *)
(* with its leaves and its geo callbacks proved.                              *)
(* NodeOk is proved in DrawNode, from clauses about m0 only.                  *)
(* ======================================================================= *)
From Coq Require Import String ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions rendering_graph_node level_geo envfx_snow math_util skybox libultra_guNormalize memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList DrawLeaf.
From SM64.Proofs.WMotRRequiresA Require WpKit DrawCbWalk DrawCb DrawSky DrawEnvfx.
Import ListNotations.
Local Open Scope Z_scope.
Module CW := DrawCbWalk.
Module CB_ := DrawCb.
Module BA := behavior_actions.
Set Default Timeout 60.

Definition cx_ok (x : int) (id : ident) : bool := existsb (fun c => Pos.eqb (CB_.b_id c) id &&
  match CB_.b_T c with (i, r) :: _ => Pos.eqb i id && match CW.c_cl r with [CW.CI z; CW.CP O 0; CW.KAny] => Int.eq z x | _ => false end | [] => false end) CB_.ALL.
Definition own (id : ident) : bool := Pos.eqb id level_geo._geo_skybox_main || Pos.eqb id level_geo._geo_envfx_main.
Lemma G_CB_ok : forallb (fun p => if own (snd p) then negb (fst p =? 302) else cx_ok Int.one (snd p) && (negb (fst p =? 302) || cx_ok (Int.repr 5) (snd p))) G_CB = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cx_in : forall x id, cx_ok x id = true -> exists c r T0, In c CB_.ALL /\ CB_.b_id c = id /\ CB_.b_T c = (CB_.b_id c, r) :: T0 /\
  CW.c_cl r = [CW.CI x; CW.CP 0 0; CW.KAny].
Proof.
  intros x id H. apply existsb_exists in H as (c & I & H). apply andb_prop in H as (E & H). apply Pos.eqb_eq in E.
  destruct (CB_.b_T c) as [ | (i, r) T0 ] eqn:Tc; [ discriminate H | ]. apply andb_prop in H as (E2 & H). apply Pos.eqb_eq in E2. subst i.
  exists c, r, T0. split; [ exact I | split; [ exact E | split; [ rewrite E; exact Tc | ] ] ].
  destruct (CW.c_cl r) as [ | [ | | | z | ] [ | [ | | [ | j ] [ | q | q ] | | ] [ | [ | | | | ] [ | ] ] ] ]; try discriminate H.
  apply Int.same_if_eq in H. subst z. reflexivity.
Qed.
Lemma C_WG_in : incl CB_.C_WG G_WG.
Proof.
  assert (H : forallb (fun x => mem_id x G_WG) CB_.C_WG = true) by (vm_compute; reflexivity).
  intros x I. rewrite forallb_forall in H. exact (MtxfBody.mem_id_In _ _ (H _ I)).
Qed.

Lemma mv_body : forall c, In c CB_.ALL -> CB_.b_id c = BA._geo_move_mario_part_from_parent ->
  In (BA._geo_move_mario_part_from_parent, BA.f_geo_move_mario_part_from_parent) (map (fun p => (fst p, CW.c_f (snd p))) (CB_.b_T c)).
Proof.
  intros c I E. unfold CB_.ALL, CB_.CBS in I. cbn [In] in I. repeat (destruct I as [ <- | I ]; [ first [ vm_compute in E; discriminate E | left; reflexivity ] | ]). destruct I.
Qed.

Section TAB.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JP : mem -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Variables (bc hb : block) (hlo N : Z).
  Notation Msx := (Ms m0 ND bc hb hlo N).
  Notation Rx := (R lp G_WG G_PG m0).

  (* the weather node: its mode is 0, and so is gEnvFxMode; no particle is drawn in WMotR *)
  Definition EvN (nb : block) (no : ptrofs) : Prop := ND nb no /\ tagv m0 nb no 298 /\
    exists b, Genv.find_symbol ge level_geo._geo_envfx_main = Some b /\ Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero).
  Definition Env0 (m : mem) : Prop := (forall nb no, EvN nb no -> DrawEnvfx.cell0 nb no m) /\
    (forall b v, Genv.find_symbol ge envfx_snow._gEnvFxMode = Some b -> Mem.load Mint8signed m b 0 = Some v -> v = Vundef \/ v = Vint Int.zero).
  Definition EvC (b : block) (i : Z) : Prop :=
    (exists o, EvN b o /\ Ptrofs.unsigned o + 24 <= i < Ptrofs.unsigned o + 28) \/ (Genv.find_symbol ge envfx_snow._gEnvFxMode = Some b /\ i = 0).
  Notation Tx := (TGc lp G_TG).
  (* gCurGraphNodeObject and gCurGraphNodeHeldObject: NULL or a node of their type *)
  Definition TgV (m : mem) : Prop := forall g z b v, In (g, z) G_TG -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b 0 = Some v -> NTv m0 ND z v.
  Definition JE (m : mem) : Prop := (Ple (Mem.nextblock m0) (Mem.nextblock m) /\ JP m) /\ Env0 m /\ TgV m.
  Notation JCx := (JC lp m0 JE ND bc hb hlo N).
  Notation Invc c := (Inv lp G_WP G_PG [] m0 (JX m0 (JCx c) ND)).
  Notation RGc c := (RG lp G_WP G_WG G_PG m0 SR (JCx c) ND).
  Hypothesis HG : Graph lp G_WG G_PG G_CB m0 SR ND.
  Hypothesis HL : Lists lp m0 SR ND bc hb hlo N.
  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hjp : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wr m0 ND b i /\ ~ Msx b i /\ ~ Tx b i) m m' -> JP m -> JP m'.
  (* the cells of the typed globals, off all else *)
  Hypothesis HT : forall b i, Tx b i -> Mem.valid_block m0 b /\ Rx b i /\ SR b i /\ ~ Lk m0 ND b i /\ ~ Hd m0 ND b i /\ ~ Wr m0 ND b i /\ ~ Msx b i /\ ~ EvC b i.
  Lemma tx_in : forall g z b i, In (g, z) G_TG -> Genv.find_symbol ge g = Some b -> 0 <= i < 4 -> Tx b i.
  Proof. intros g z b i I S Hi. exists g, z. auto. Qed.
  Lemma tgv_keep : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> (forall b i, Tx b i -> P b i) -> TgV m -> TgV m'.
  Proof.
    intros P m m' U Nb H T g z b v I S L. apply (T g z b v I S). rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
    - exact (Plt_Ple_trans _ _ _ (proj1 (HT b 0 (tx_in _ _ _ _ I S (conj (Z.le_refl 0) eq_refl)))) Nb).
    - intros i Hi. cbn [size_chunk] in Hi. apply H. eapply tx_in; eassumption.
  Qed.
  Lemma hto : Tgo lp G_WG G_PG G_TG m0 SR ND.
  Proof. intros b i X. destruct (HT _ _ X) as (V & ((A & B) & C & D & E & F & _)). split; [ intros Y; exact (A Y) | ]. repeat split; try assumption. intros Y. exact (F (or_introl Y)). Qed.
  Record EvS : Prop := {
    es_off : forall b i, EvC b i -> Mem.valid_block m0 b /\ Rx b i /\ ~ Wr m0 ND b i /\ ~ Msx b i;
    es_fit : forall b o, EvN b o -> Ptrofs.unsigned o + 28 < Ptrofs.modulus /\ Genv.find_symbol ge envfx_snow._gEnvFxMode <> Some b;
    es_one : forall b o b' o', EvN b o -> EvN b' o' -> b = b' /\ o = o' }.
  Hypothesis HE : EvS.

  (* a change off a set kept from EvC *)
  Lemma env0_keep : forall (P : block -> Z -> Prop) m m', Mem.unchanged_on P m m' -> Ple (Mem.nextblock m0) (Mem.nextblock m) -> (forall b i, EvC b i -> P b i) -> Env0 m -> Env0 m'.
  Proof.
    intros P m m' U Nb H (A & B). split.
    - intros nb no E. destruct (A _ _ E) as (w & L & Z0). exists w. split; [ | exact Z0 ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ].
      intros i Hi. cbn [size_chunk] in Hi. apply H. left. exists no. split; [ exact E | lia ].
    - intros b v S L. apply (B b v S). rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      + exact (Plt_Ple_trans _ _ _ (Hglob _ _ S) Nb).
      + intros i Hi. cbn [size_chunk] in Hi. apply H. right. split; [ exact S | lia ].
  Qed.

  (* names resolve to the bodies *)
  Definition EV_F : list (ident * Clight.function) := [(level_geo._geo_envfx_main, level_geo.f_geo_envfx_main);
    (math_util._vec3f_to_vec3s, math_util.f_vec3f_to_vec3s); (math_util._vec3s_copy, math_util.f_vec3s_copy)] ++ map (fun p => (fst p, CW.c_f (snd p))) DrawEnvfx.E_T.
  Definition SK_F : list (ident * Clight.function) := (skybox._init_skybox_display_list, skybox.f_init_skybox_display_list) ::
    map (fun p => (fst p, CW.c_f (snd p))) (DrawSky.S_T ++ DrawSky.SKT).
  Definition CB_F : list (ident * Clight.function) := flat_map (fun c => map (fun p => (fst p, CW.c_f (snd p))) (CB_.b_T c)) CB_.ALL ++ map (fun p => (fst p, CB_.v_f (snd p))) CB_.VT.
  Record Bod : Prop := {
    bo_f : forall id f, In (id, f) (EV_F ++ SK_F ++ CB_F) -> exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f);
    bo_ce : forall ce id co, In ce CB_.C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv ge) ! id = Some co;
    bo_uo : forall S f z co d bf, In (S, f, z) CB_.C_UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full }.
  Hypothesis HB_ : Bod.
  Hypothesis Hsqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd vs t m' v -> m' = m.

  Definition WcC (c : CB_.cb) (m : mem) (nb : block) (no : ptrofs) : block -> Z -> Prop := CW.Wc (CB_.b_W c) (CB_.reach lp c m nb no).
  (* the cells W of a callback are off everything the walk relies on *)
  Definition OffW (W : block -> Z -> Prop) : Prop := forall b i, W b i ->
    SR b i /\ ~ Lk m0 ND b i /\ ~ Th m0 ND b i /\ ~ Msx b i /\ (Genv.find_symbol ge RGN._gDisplayListHeap = Some b -> ~ 0 <= i < 4) /\ ~ Tx b i.
  Record CbN (c : CB_.cb) (m : mem) (nb : block) (no : ptrofs) : Prop := {
    cn_cells : CB_.Cells lp c m nb no;
    cn_off : OffW (WcC c m nb no);
    cn_ev : forall b i, WcC c m nb no b i -> ~ EvC b i;
    cn_jp : forall m', Mem.unchanged_on (fun b i => Rx b i /\ ~ WcC c m nb no b i) m m' -> JP m -> JP m' }.
  (* a callback leaves layers below 8, and objNode an object *)
  Definition HdK (id : ident) (x : int) (m : mem) (nb : block) (no : ptrofs) : Prop := forall b fd mt t m' v, Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [Vint x; Vptr nb no; mt] t m' v -> HD m0 ND m'.
  (* the object being drawn is Mario's *)
  Definition IsM (m : mem) : Prop := exists b1 b2 b o, Genv.find_symbol ge BA._gCurGraphNodeObject = Some b1 /\ Genv.find_symbol ge BA._gMarioObject = Some b2 /\
    Mem.load Mint32 m b1 0 = Some (Vptr b o) /\ Mem.load Mint32 m b2 0 = Some (Vptr b o).
  Lemma IsM_dec : forall m, IsM m \/ ~ IsM m.
  Proof.
    intros m. unfold IsM. destruct (Genv.find_symbol ge BA._gCurGraphNodeObject) as [ b1 | ]; [ | right; intros (? & ? & ? & ? & X & _); discriminate X ].
    destruct (Genv.find_symbol ge BA._gMarioObject) as [ b2 | ]; [ | right; intros (? & ? & ? & ? & _ & X & _); discriminate X ].
    destruct (Mem.load Mint32 m b1 0) as [ [ | | | | | b o ] | ] eqn:L1; try (right; intros (c1 & c2 & ? & ? & X & _ & Y & _); injection X as <-; congruence).
    destruct (Mem.load Mint32 m b2 0) as [ w | ] eqn:L2; [ | right; intros (c1 & c2 & ? & ? & _ & X & _ & Y); injection X as <-; congruence ].
    destruct (Val.eq w (Vptr b o)) as [ -> | Nw ]; [ left; exists b1, b2, b, o; auto | right ].
    intros (c1 & c2 & b' & o' & X1 & X2 & Y1 & Y2). injection X1 as <-. injection X2 as <-. congruence.
  Qed.
  Record NodeOk : Prop := {
    no_cb : forall cc c x r T0 z b nb no m, In c CB_.ALL -> CB_.b_T c = (CB_.b_id c, r) :: T0 -> CW.c_cl r = [CW.CI x; CW.CP 0 0; CW.KAny] -> In (z, CB_.b_id c) G_CB ->
      ND nb no -> tagv m0 nb no z -> Genv.find_symbol ge (CB_.b_id c) = Some b -> Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero) -> Invc cc m ->
      (CB_.b_id c = BA._geo_move_mario_part_from_parent -> IsM m) -> CbN c m nb no /\ ((forall b i, WcC c m nb no b i -> ~ Hd m0 ND b i) \/ HdK (CB_.b_id c) x m nb no);
    no_ev : forall cc nb no m, EvN nb no -> Invc cc m -> OffW (CW.Wc DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no)) /\ HdK level_geo._geo_envfx_main Int.one m nb no /\
      (forall m', Mem.unchanged_on (fun b i => Rx b i /\ ~ CW.Wc DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no) b i) m m' -> JP m -> JP m') }.
  Hypothesis HN_ : NodeOk.

  Lemma hl3 : forall b i, Lk m0 ND b i \/ Hd m0 ND b i \/ Th m0 ND b i -> Mem.valid_block m0 b /\ ~ HB lp G_WG m0 b /\ ~ PB lp G_PG b.
  Proof.
    intros b i [ X | [ X | X ] ]; [ exact (g_lk _ _ _ _ _ _ _ HG _ _ (or_introl X)) | exact (g_lk _ _ _ _ _ _ _ HG _ _ (or_intror X)) | ].
    destruct (g_wr _ _ _ _ _ _ _ HG b i (or_introl X)) as (A & B & C & _). auto.
  Qed.
  Lemma je_keep : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wr m0 ND b i /\ ~ Msx b i) m m' -> JE m -> JE m'.
  Proof.
    intros m m' U ((Nb & A) & B & C). split; [ split; [ exact (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)) | ] | split ].
    - refine (Hjp _ _ _ A). eapply Mem.unchanged_on_implies; [ exact U | intros b i (X & Y & Z0 & _) _; auto ].
    - refine (env0_keep _ _ _ U Nb _ B). intros b i E. destruct (es_off HE _ _ E) as (_ & X & Y & Z0). auto.
    - refine (tgv_keep _ _ _ U Nb _ C). intros b i E. destruct (HT _ _ E) as (_ & X & _ & _ & _ & Y & Z0 & _). auto.
  Qed.
  (* a store to a typed global *)
  Lemma je_tg : Tgk lp G_TG m0 JE ND.
  Proof.
    intros g z b v m m' I S Nv St ((Nb & A) & B & C).
    assert (U : Mem.unchanged_on (fun b' i => b' <> b \/ ~ 0 <= i < 4) m m').
    { eapply Mem.store_unchanged_on; [ exact St | ]. intros i Hi [ X | X ]; [ exact (X eq_refl) | exact (X Hi) ]. }
    assert (O : forall b' i, ~ Tx b' i -> b' <> b \/ ~ 0 <= i < 4).
    { intros b' i X. destruct (eq_block b' b) as [ -> | Ne ]; [ right; intros Hi; exact (X (tx_in _ _ _ _ I S Hi)) | left; exact Ne ]. }
    split; [ split; [ exact (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)) | ] | split ].
    - refine (Hjp _ _ _ A). eapply Mem.unchanged_on_implies; [ exact U | intros b' i (_ & _ & _ & X) _; exact (O _ _ X) ].
    - refine (env0_keep _ _ _ U Nb _ B). intros b' i E. apply O. intros X. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HT _ _ X))))))) E).
    - intros g' z' b' v' I' S' L. destruct (Pos.eq_dec g' g) as [ -> | Ng ].
      + rewrite S in S'. injection S' as <-. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in L. injection L as <-.
        assert (z' = z) by (cbn [G_TG In] in I, I'; destruct I as [ I | [ I | [] ] ]; destruct I' as [ I' | [ I' | [] ] ];
          injection I as <- <-; first [ discriminate I' | injection I' as <-; reflexivity ]). subst z'.
        destruct Nv as [ -> | (b1 & o1 & -> & X) ]; [ left; reflexivity | right; exists b1, o1; split; [ reflexivity | exact X ] ].
      + apply (C g' z' b' v' I' S'). rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (Genv.global_addresses_distinct ge Ng S' S).
  Qed.
  (* the lists and the walk's own facts, over a change in W *)
  Lemma jc_off : forall c W m m', OffW W -> Mem.unchanged_on (fun b i => Rx b i /\ ~ W b i) m m' -> (JE m -> JE m') -> JCx c m -> JCx c m'.
  Proof.
    intros c W m m' O U HJ (A & B & C).
    assert (X : ML lp m0 ND bc hb hlo N m' /\ Mem.load Mint32 m' bc 0 = Mem.load Mint32 m bc 0).
    { eapply ml_keep; [ exact HL | exact U | | | exact A ].
      - intros b i M. destruct (l_ms _ _ _ _ _ _ _ _ HL _ _ M) as (_ & X & Y & _). split; [ split; assumption | ]. intros K. exact (proj1 (proj2 (proj2 (proj2 (O _ _ K)))) M).
      - intros gb i S Hi. destruct (l_g _ _ _ _ _ _ _ _ HL _ _ S Hi) as (X & Y & _). split; [ split; assumption | ]. intros K. exact (proj1 (proj2 (proj2 (proj2 (proj2 (O _ _ K))))) S Hi). }
    destruct X as (X & Y). split; [ exact X | split; [ exact (HJ B) | congruence ] ].
  Qed.

  Theorem cb_all : forall cc z id b fd m nb no c mt t m' v, In (z, id) G_CB -> Genv.find_symbol ge id = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> ND nb no -> tagv m0 nb no z -> Mem.load Mint32 m0 nb (at_ no 20) = Some (Vptr b Ptrofs.zero) ->
    c = Int.one \/ (c = Int.repr 5 /\ z = 302) -> HPv lp G_WG m0 mt -> Invc cc m ->
    eval_funcall function_entry2 ge m fd [Vint c; Vptr nb no; mt] t m' v -> RGc cc m m'.
  Proof.
    intros cc z id b fd m nb no x mt t m' v I S F Nd T L Hx _ Iv E.
    pose proof (i_nb _ _ _ _ _ _ _ Iv) as Nb.
    pose proof G_CB_ok as K. rewrite forallb_forall in K. specialize (K _ I). cbn [fst snd] in K.
    destruct (own id) eqn:Ow.
    - assert (Hx1 : x = Int.one) by (destruct Hx as [ Hx | (_ & ->) ]; [ exact Hx | discriminate K ]). subst x.
      apply orb_prop in Ow as [ Ow | Ow ]; apply Pos.eqb_eq in Ow; subst id.
      + eapply (DrawSky.sky_graph lp (bo_ce HB_) (bo_uo HB_)); try eassumption.
        * intros id f J. apply (bo_f HB_). apply in_or_app. right. apply in_or_app. left. exact J.
        * exact C_WG_in.
        * exact hl3.
        * intros U. apply (jc_off cc (fun _ _ => False)); [ intros b0 i0 [] | eapply Mem.unchanged_on_implies; [ exact U | intros b0 i0 (X & _) _; exact X ] | ].
          apply je_keep. eapply Mem.unchanged_on_implies; [ exact U | intros b0 i0 (X & _) _; exact X ].
      + assert (Ev : EvN nb no) by (split; [ exact Nd | split; [ | exists b; split; assumption ] ];
          assert (Q : z = 298) by (clear - I; repeat (destruct I as [ I | I ]; [ first [ discriminate I | injection I as <-; reflexivity ] | ]); destruct I); subst z; exact T).
        destruct (no_ev HN_ cc nb no m Ev Iv) as (O & Hh & Hp). destruct (es_fit HE _ _ Ev) as (Ft & Nm).
        destruct (i_jx _ _ _ _ _ _ _ Iv) as (_ & _ & (_ & (_ & (Ec & Em) & _) & _)). destruct (Ec _ _ Ev) as (w & Lw & Zw).
        assert (Evb : Mem.valid_block m0 nb /\ Rx nb (Ptrofs.unsigned no + 24)) by (destruct (es_off HE nb (Ptrofs.unsigned no + 24)) as (A & B & _); [ left; exists no; split; [ exact Ev | lia ] | split; assumption ]).
        destruct Evb as (Vn & (Nh & Np)).
        refine (proj1 (DrawEnvfx.envfx_graph lp (bo_ce HB_) (bo_uo HB_) _ G_WG m0 SR (JCx cc) ND m nb no w mt t m' v b fd C_WG_in Hglob hl3 _ _ _ Np _ Ft Lw Zw Em _ (or_intror (Hh _ _ _ _ _ _ S F E)) S F Iv E)).
        * intros id f J. apply (bo_f HB_). apply in_or_app. left. exact J.
        * intros U C0. apply (jc_off cc _ _ _ O U). intros ((_ & A) & _ & C1). split; [ exact (conj (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)) (Hp _ U A)) | split; [ split | ] ].
          3: { refine (tgv_keep _ _ _ U Nb _ C1). intros b0 i X. split; [ exact (proj1 (proj2 (HT _ _ X))) | intros Y; exact (proj2 (proj2 (proj2 (proj2 (proj2 (O _ _ Y))))) X) ]. }
          -- intros nb' no' Ev'. destruct (es_one HE _ _ _ _ Ev Ev') as (<- & <-). exact C0.
          -- intros b1 v1 S1 L1. apply (Em b1 v1 S1). rewrite <- L1. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
             ++ exact (Plt_Ple_trans _ _ _ (Hglob _ _ S1) Nb).
             ++ intros i Hi. cbn [size_chunk] in Hi. assert (i = 0) by lia. subst i. split; [ exact (proj1 (proj2 (es_off HE b1 0 (or_intror (conj S1 eq_refl))))) | ].
                intros (j & d & n & o & _ & (_ & -> & _) & _). exact (Nm S1).
        * exact (Plt_Ple_trans _ _ _ Vn Nb).
        * intros [ (g & G & S1) | X ]; [ apply Nh; left; exists g; split; [ exact (C_WG_in _ G) | exact S1 ] | exact (X (Plt_Ple_trans _ _ _ Vn Nb)) ].
        * exact Nm.
        * intros b0 i X. destruct (O _ _ X) as (A & B & C & _). auto.
    - apply andb_prop in K as (K1 & K2).
      assert (Cx : cx_ok x id = true) by (destruct Hx as [ -> | (-> & ->) ]; [ exact K1 | exact K2 ]).
      destruct (cx_in _ _ Cx) as (c & r & T0 & Ic & <- & Tc & Cl).
      assert (Dm : CB_.b_id c = BA._geo_move_mario_part_from_parent /\ ~ IsM m \/ (CB_.b_id c = BA._geo_move_mario_part_from_parent -> IsM m)).
      { destruct (Pos.eq_dec (CB_.b_id c) BA._geo_move_mario_part_from_parent) as [ Q | Q ]; [ | right; intros X; destruct (Q X) ]. destruct (IsM_dec m) as [ X | X ]; [ right; auto | left; auto ]. }
      destruct Dm as [ (Q & Nm) | Dm ].
      { assert (Fb : fd = Internal BA.f_geo_move_mario_part_from_parent).
        { destruct (bo_f HB_ BA._geo_move_mario_part_from_parent BA.f_geo_move_mario_part_from_parent) as (b' & S' & F').
          - apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. apply in_flat_map. exists c. split; [ exact Ic | ]. apply mv_body; assumption.
          - rewrite Q, S' in S. injection S as <-. rewrite F in F'. injection F' as ->. reflexivity. }
        subst fd. assert (Vg : forall g b0, Genv.find_symbol ge g = Some b0 -> Mem.valid_block m b0) by (intros g b0 S0; exact (Plt_Ple_trans _ _ _ (Hglob g b0 S0) Nb)).
        pose proof (CB_.mv_skip lp m _ _ _ _ Vg (fun b1 b2 b0 o0 S1 S2 L1 L2 => Nm (ex_intro _ b1 (ex_intro _ b2 (ex_intro _ b0 (ex_intro _ o0 (conj S1 (conj S2 (conj L1 L2)))))))) E) as U.
        assert (Rl : Rel lp G_WP CB_.C_WG G_PG [] m (fun _ _ => False) (fun _ => True) m m').
        { split; [ constructor; [ exact (Mem.unchanged_on_nextblock _ _ _ U) | | intros g b0 w [] | exact Logic.I ] | ].
          - intros g b0 G S0. destruct (i_pg _ _ _ _ _ _ _ Iv g b0 G S0) as (w & Lw & Sw). exists w. split; [ | exact Sw ].
            apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i _; exact (Vg _ _ S0) | exact Lw ].
          - eapply Mem.unchanged_on_implies; [ exact U | intros b0 i _ V0; exact V0 ]. }
        refine (CB_.rel_graph lp G_WG m0 SR (JCx cc) ND (fun _ _ => False) (fun _ => True) _ _ C_WG_in hl3 _ _ _ Iv Rl); [ | intros b0 i0 [] | left; intros b0 i0 [] ].
        intros U'. apply (jc_off cc (fun _ _ => False)); [ intros b0 i0 [] | eapply Mem.unchanged_on_implies; [ exact U' | intros b0 i0 (X & _) _; exact (conj X (fun f : False => f)) ] | ].
        apply je_keep. eapply Mem.unchanged_on_implies; [ exact U' | intros b0 i0 (X & _) _; exact (conj X (fun f : False => f)) ]. }
      destruct (no_cb HN_ cc c x r T0 z b nb no m Ic Tc Cl I Nd T S L Iv Dm) as ([ Cc O Ce Cj ] & Ch).
      eapply (CB_.cb_graph lp c Ic (bo_ce HB_) (bo_uo HB_) _ _ Hsqrt G_WG m0 SR (JCx cc) ND m nb no mt t m' v b fd x r T0 Tc Cl C_WG_in Hglob hl3 _ Cc _ _ S F Iv E).
      Unshelve.
      + intros id r1 J. apply (bo_f HB_). apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. apply in_flat_map. exists c. split; [ exact Ic | ].
        apply in_map_iff. exists (id, r1). split; [ reflexivity | exact J ].
      + intros id r1 J. apply (bo_f HB_). apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_map_iff. exists (id, r1). split; [ reflexivity | exact J ].
      + intros U. apply (jc_off cc _ _ _ O U). intros ((_ & A) & B & C1). split; [ exact (conj (Ple_trans _ _ _ Nb (Mem.unchanged_on_nextblock _ _ _ U)) (Cj _ U A)) | split ].
        2: { refine (tgv_keep _ _ _ U Nb _ C1). intros b0 i X. split; [ exact (proj1 (proj2 (HT _ _ X))) | intros Y; exact (proj2 (proj2 (proj2 (proj2 (proj2 (O _ _ Y))))) X) ]. }
        refine (env0_keep _ _ _ U Nb _ B).
        intros b0 i X. split; [ exact (proj1 (proj2 (es_off HE _ _ X))) | intros Y; exact (Ce _ _ Y X) ].
      + intros b0 i X. destruct (O _ _ X) as (A & B & C & _). auto.
      + destruct Ch as [ Ch | Ch ]; [ left; exact Ch | right; exact (Ch _ _ _ _ _ _ S F E) ].
  Qed.

  (* the walk: by contract only guLookAtReflect and guPerspective *)
  Hypothesis Hce : forall id co, (prog_comp_env RGN.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis HR : Res lp.
  Hypothesis Hlb : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Hypothesis Hal : forall f b, In f [(RGN._alloc_only_pool_alloc, memory.f_alloc_only_pool_alloc); (RGN._geo_append_display_list, RGN.f_geo_append_display_list);
    (RGN._geo_process_master_list, RGN.f_geo_process_master_list)] -> Genv.find_symbol ge (fst f) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (snd f)).
  Hypothesis Hln : forall c, Lf lp m0 SR (JCx c) ND G_LN.
  Theorem walk_all : forall c id r m v vr m', In (id, r) G_GT -> Invc c m -> clv lp G_WG m0 ND (cls_of r) v -> WpKit.calls ge id [v] m vr m' -> RGc c m m'.
  Proof.
    pose proof je_keep as Hje. pose proof hto as Hto. pose proof je_tg as Hte.
    assert (Htm : forall b i, Tx b i -> ~ Msx b i) by (intros b i X; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HT _ _ X))))))))).
    intros c. eapply tab_all; try eassumption; try exact cb_all.
    - intros b. exact (Hal _ b (or_introl eq_refl)).
    - intros b. exact (Hal _ b (or_intror (or_introl eq_refl))).
    - intros b. exact (Hal _ b (or_intror (or_intror (or_introl eq_refl)))).
    - intros c1. apply lf_split; [ | exact (Hln c1) ]. eapply leaf_ok; try eassumption.
      intros m m' U. eapply jc_keep; eassumption.
  Qed.
End TAB.
