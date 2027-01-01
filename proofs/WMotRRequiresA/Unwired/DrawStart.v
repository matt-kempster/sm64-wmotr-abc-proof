(* ======================================================================= *)
(* DrawStart.v (unwired, docs/drawing-plan.md step 7) -- a whole call of      *)
(* geo_process_root.                                                         *)
(*   DrawStart m   everything asked of the memory m a drawing starts from     *)
(*   Prg           the program: names resolve to the generated bodies, and    *)
(*                 the two SDK calls of G_LN by contract                      *)
(*   root_call     DrawStart m -> what the call keeps (Kept)                  *)
(*   kept_start    the clause again, read in the memory after the call        *)
(*   kept_rest     rest_cells11, Mario's cells and plat_still                 *)
(*   draw_root     the three together                                         *)
(* All clauses are read in the memory BEFORE the heap exists (m0 of the       *)
(* walk): nothing has to be moved to the memory with the heap.               *)
(* p_pool asks main_pool_free to be DrawHeap.free_fix: the body generated on  *)
(* branch draw-link, not the one generated/ has here.                        *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory game_init mario_misc behavior_actions envfx_snow camera level_update object_list_processor platform_displacement surface_load.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList DrawLeaf DrawCall DrawNode DrawMenuKeep DrawRoot.
From SM64.Proofs.WMotRRequiresA Require DrawHeap DrawEnvfx WpKit FootWalk PollFlank PlatformKeep ObjWorld.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module RGN := rendering_graph_node.
Module DH := DrawHeap.
Module ME := memory.

Lemma root_top : exists a c, fn_body RGN.f_geo_process_root = Ssequence (Sset RGN._t'7 a) (Sifthenelse c root_in Sskip).
Proof. eexists _, _. reflexivity. Qed.
Lemma root_a_nb : forallb nb ROOT_A = true. Proof. vm_compute. reflexivity. Qed.
Lemma root_row : par_chk (rw_ RGN.f_geo_process_root []) R_fl R_sl = true. Proof. vm_compute. reflexivity. Qed.
Lemma call_inv : forall ge e le m o f a r c al t le' m' out, e ! f = None -> exec_stmt function_entry2 ge e le m (Scall o (Evar f (Tfunction a r c)) al) t le' m' out ->
  exists b fd vs v, Genv.find_symbol ge f = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd /\ eval_exprlist ge e le m al a vs /\
    eval_funcall function_entry2 ge m fd vs t m' v /\ le' = set_opttemp o v le /\ out = Out_normal.
Proof.
  intros ge e le m o f a r c al t le' m' out N X. inv X. match goal with H : classify_fun _ = _ |- _ => cbn in H; injection H as <- <- <- end.
  match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv H end. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end; [ congruence | ].
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; try (match goal with H : access_mode _ = _ |- _ => discriminate H end).
  eexists _, _, _, _. repeat split; eassumption.
Qed.
Lemma get_tmp : forall ge e le m x ty v, eval_expr ge e le m (Etempvar x ty) v -> le ! x = Some v.
Proof. intros ge e le m x ty v H. inv H; [ assumption | ]. match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end. Qed.
Ltac sq H := inv H; [ | match goal with N : Out_normal <> Out_normal |- _ => destruct (N eq_refl) end ].

(* d_w and d_k ask nothing false of these: no cursor and none of the walk's own globals is among them *)
Lemma pool_off : disj [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL; ME._sPoolListHeadR; RGN._gShowDebugText] (G_WG ++ G_PG) = true.
Proof. vm_compute. reflexivity. Qed.

Section START.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  (* gMarioStates, the three pool statics, gCurGraphNodeMasterList, the main pool's block *)
  Variables (bm bF bL bR bc pb : block) (lo hi : Z).
  Variable SR : block -> Z -> Prop.
  Variable ND : block -> ptrofs -> Prop.
  Notation Nh := (hi - lo - 48).

  (* what the call writes besides the walk's SR *)
  Definition PoolW (b : block) (i : Z) : Prop := DH.Frz pb bF bL lo hi b i \/ Genv.find_symbol ge RGN._gDisplayListHeap = Some b.
  Definition SRt (b : block) (i : Z) : Prop := SR b i \/ PoolW b i.
  Definition PKg : list ident := [ME._sPoolFreeSpace; ME._sPoolListHeadL; ME._sPoolListHeadR; RGN._gShowDebugText].
  (* what must hold its value while the heap is out *)
  Definition PoolK (b : block) (i : Z) : Prop := (b = pb /\ (lo + 4 <= i < lo + 8 \/ hi - 12 <= i < hi - 8)) \/
    exists g, In g PKg /\ Genv.find_symbol ge g = Some b /\ 0 <= i < 4.

  Record DrawStart (m : mem) : Prop := {
    (* the scene *)
    d_graph : Graph lp G_WG G_PG G_CB m SR ND;
    d_lists : Lists lp m SR ND bc pb (lo + 16) Nh;
    d_ev : EvS lp m ND bc pb (lo + 16) Nh;
    d_node : NodeC lp m SR ND bc pb (lo + 16) Nh;
    d_tg : forall g z b, In (g, z) G_TG -> Genv.find_symbol ge g = Some b -> (forall i, 0 <= i < 4 -> SR b i) /\ (forall o, ~ ND b o) /\ b <> pb;
    d_hd : HD m ND m;
    d_env : Env0 lp m ND m;
    d_tgv : TgV lp m ND m;
    d_cur : Mem.load Mint32 m bc 0 = Some (Vint Int.zero);
    (* the display list cursors point into gGfxPools *)
    d_pg : forall g b, In g G_PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp G_WP v;
    d_dbg : forall b, Genv.find_symbol ge RGN._gShowDebugText = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero);
    (* the main pool: its free part is [lo + 16, hi) *)
    d_sym : Genv.find_symbol ge ME._sPoolFreeSpace = Some bF /\ Genv.find_symbol ge ME._sPoolListHeadL = Some bL /\ Genv.find_symbol ge ME._sPoolListHeadR = Some bR;
    d_rng : 0 <= lo /\ lo + 64 <= hi /\ hi + 16 <= 4294967295 /\ hi - lo <= 2 ^ 30 /\ (hi - lo) mod 16 = 0;
    d_mp : DH.MP pb bF bL bR lo hi m;
    d_pb : forall g, In g (RGN._gDisplayListHeap :: PKg) -> Genv.find_symbol ge g <> Some pb;
    d_w : forall b i, PoolW b i -> ~ HB lp G_WG m b /\ ~ PB lp G_PG b /\ ~ Lk m ND b i /\ ~ Hd m ND b i /\ ~ Wr m ND b i /\ ~ JPc lp m ND b i /\
      ~ EvC lp m ND b i /\ ~ TGc lp G_TG b i /\ b <> bc;
    d_k : forall b i, PoolK b i -> ~ HB lp G_WG m b /\ ~ PB lp G_PG b /\ ~ SR b i;
    (* the game's own cells *)
    d_off : SOff lp bm m m SRt ND;
    d_plat : forall pool k i, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> k * 608 + 276 <= i < k * 608 + 288 -> ~ SRt pool i }.

  Record Prg : Prop := {
    p_res : Res lp;
    p_bod : Bod lp;
    p_sqrt : forall b fd m vs t m' v, Genv.find_symbol ge libultra_guNormalize._sqrtf = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
      eval_funcall function_entry2 ge m fd vs t m' v -> m' = m;
    p_leaf : forall id f, In (id, f) (map (fun p => (fst p, r_f (snd p))) TL ++ map (fun p => (fst p, v_f (snd p))) VR) ->
      exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f);
    p_list : forall f b, In f [(RGN._alloc_only_pool_alloc, memory.f_alloc_only_pool_alloc); (RGN._geo_append_display_list, RGN.f_geo_append_display_list);
      (RGN._geo_process_master_list, RGN.f_geo_process_master_list)] -> Genv.find_symbol ge (fst f) = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (snd f));
    p_cs : forall id co, (prog_comp_env WpKit.SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co;
    p_cm : forall id co, (prog_comp_env ME.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co;
    p_pool : forall id f b, In (id, f) [(ME._main_pool_available, ME.f_main_pool_available); (ME._alloc_only_pool_init, ME.f_alloc_only_pool_init);
      (ME._main_pool_alloc, ME.f_main_pool_alloc); (ME._main_pool_free, DH.free_fix)] -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f);
    (* guLookAtReflect, guPerspective *)
    p_sdk : forall m0 JZ, (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) -> Graph lp G_WG G_PG G_CB m0 SR ND ->
      (forall m m', Mem.unchanged_on (fun b i => DrawWalk.R lp G_WG G_PG m0 b i /\ ~ Wr m0 ND b i) m m' -> JZ m -> JZ m') -> Lf lp m0 SR JZ ND G_LN }.

  (* the part of the clause that is about values, read at m with the nodes of m0 *)
  Record Core (m0 m : mem) : Prop := {
    k_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
    k_lk : Mem.unchanged_on (Lk m0 ND) m0 m;
    k_hd : HD m0 ND m;
    k_jp : JP lp m0 ND m;
    k_env : Env0 lp m0 ND m;
    k_tgv : TgV lp m0 ND m;
    k_cur : Mem.load Mint32 m bc 0 = Some (Vint Int.zero);
    k_pg : forall g b, In g G_PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp G_WP v;
    k_dbg : forall b, Genv.find_symbol ge RGN._gShowDebugText = Some b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero) }.
  Record Kept (m0 m : mem) : Prop := {
    k_core : Core m0 m;
    k_mp : DH.MP pb bF bL bR lo hi m;
    k_u : Mem.unchanged_on (Q lp G_WG G_PG m0 SRt) m0 m;
    k_th : TH m0 ND m0 m }.

  Section AT.
  Variable m0 : mem.
  Hypothesis HD0 : DrawStart m0.
  Notation Rx := (DrawWalk.R lp G_WG G_PG m0).
  Notation Wrx := (Wr m0 ND).
  Notation JPx := (JP lp m0 ND).
  Notation JEx := (JE lp m0 JPx ND).
  Notation JCx := (JC lp m0 JEx ND bc pb (lo + 16) Nh).
  Let Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b := s_val _ _ _ _ _ _ (d_off _ HD0).
  Let HG := d_graph _ HD0.
  Let HL := d_lists _ HD0.
  Let HC := d_node _ HD0.

  Lemma nhb_v : forall b, ~ HB lp G_WG m0 b -> Mem.valid_block m0 b.
  Proof. intros b H. destruct (plt b (Mem.nextblock m0)) as [ V | V ]; [ exact V | destruct H; right; exact V ]. Qed.
  (* the cells Core reads *)
  Inductive CC (b : block) (i : Z) : Prop :=
    | cc_lk : Lk m0 ND b i -> CC b i | cc_hd : Hd m0 ND b i -> CC b i | cc_jp : JPc lp m0 ND b i -> CC b i | cc_ev : EvC lp m0 ND b i -> CC b i
    | cc_tg : TGc lp G_TG b i -> CC b i | cc_bc : b = bc -> CC b i | cc_pg : PB lp G_PG b -> CC b i
    | cc_dbg : Genv.find_symbol ge RGN._gShowDebugText = Some b -> CC b i.
  Lemma HTx : forall b i, TGc lp G_TG b i -> Mem.valid_block m0 b /\ Rx b i /\ SR b i /\ ~ Lk m0 ND b i /\ ~ Hd m0 ND b i /\ ~ Wrx b i /\ ~ Ms m0 ND bc pb (lo + 16) Nh b i /\ ~ EvC lp m0 ND b i.
  Proof. eapply HT; try eassumption; first [ exact (d_tg _ HD0) | exact (d_ev _ HD0) ]. Qed.
  Lemma dbg_k : forall b, Genv.find_symbol ge RGN._gShowDebugText = Some b -> PoolK b 0.
  Proof. intros b S. right. exists RGN._gShowDebugText. split; [ right; right; right; left; reflexivity | split; [ exact S | lia ] ]. Qed.
  Lemma cc_v : forall b i, CC b i -> ~ HB lp G_WG m0 b.
  Proof.
    intros b i [ H | H | H | H | H | H | H | H ].
    - exact (proj1 (proj2 (g_lk _ _ _ _ _ _ _ HG _ _ (or_introl H)))).
    - exact (proj1 (proj2 (g_lk _ _ _ _ _ _ _ HG _ _ (or_intror H)))).
    - exact (proj1 (proj1 (proj2 (c_jp _ _ _ _ _ _ _ _ HC _ _ H)))).
    - exact (proj1 (proj1 (proj2 (es_off _ _ _ _ _ _ _ (d_ev _ HD0) _ _ H)))).
    - exact (proj1 (proj1 (proj2 (HTx _ _ H)))).
    - exact (proj1 (proj2 (l_ms _ _ _ _ _ _ _ _ HL b i (or_introl H)))).
    - destruct H as (g & G & S). exact (glob_nHB lp G_WG m0 Hglob G_PG g b eq_refl G S).
    - exact (proj1 (d_k _ HD0 _ _ (dbg_k _ H))).
  Qed.
  Lemma dbg_w : forall b i, Genv.find_symbol ge RGN._gShowDebugText = Some b -> ~ PoolW b i.
  Proof.
    intros b i S [ [ -> | [ -> | (-> & _) ] ] | S' ]; destruct (d_sym _ HD0) as (A & B & _).
    - pose proof (Genv.genv_vars_inj _ _ _ S A) as E. discriminate E.
    - pose proof (Genv.genv_vars_inj _ _ _ S B) as E. discriminate E.
    - exact (d_pb _ HD0 RGN._gShowDebugText ltac:(cbn; tauto) S).
    - pose proof (Genv.genv_vars_inj _ _ _ S S') as E. discriminate E.
  Qed.
  Lemma cc_w : forall b i, CC b i -> ~ PoolW b i.
  Proof.
    intros b i H W. destruct (d_w _ HD0 _ _ W) as (_ & A2 & A3 & A4 & _ & A6 & A7 & A8 & A9).
    destruct H as [ H | H | H | H | H | H | H | H ]; try tauto. exact (dbg_w _ _ H W).
  Qed.

  Lemma ld_u : forall (P : block -> Z -> Prop) a c ch b z, Mem.unchanged_on P a c -> Ple (Mem.nextblock m0) (Mem.nextblock a) -> Mem.valid_block m0 b ->
    (forall i, z <= i < z + size_chunk ch -> P b i) -> Mem.load ch c b z = Mem.load ch a b z.
  Proof. intros P a c ch b z U Nb V H. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U); [ exact (Plt_Ple_trans _ _ _ V Nb) | exact H ]. Qed.
  Lemma hd_mv : forall (P : block -> Z -> Prop) a c, Mem.unchanged_on P a c -> Ple (Mem.nextblock m0) (Mem.nextblock a) -> (forall b i, Hd m0 ND b i -> P b i) -> HD m0 ND a -> HD m0 ND c.
  Proof.
    intros P a c U Nb H (D1 & D2). split.
    - intros b o v Nd T Ld. apply (D1 b o v Nd T). rewrite <- Ld. symmetry.
      assert (X : forall i, at_ o 28 <= i < at_ o 28 + 4 -> Hd m0 ND b i) by (intros i Hi; exists o; split; [ exact Nd | left; split; [ exact T | exact Hi ] ]).
      apply (ld_u P); try assumption; [ apply (g_lk _ _ _ _ _ _ _ HG b (at_ o 28)); right; apply X; lia | intros i Hi; exact (H _ _ (X i Hi)) ].
    - intros b o z i Nd Iz T Ld. apply (D2 b o z i Nd Iz T). rewrite <- Ld. symmetry.
      assert (X : forall i, at_ o 2 <= i < at_ o 2 + 2 -> Hd m0 ND b i) by (intros q Hq; exists o; split; [ exact Nd | right; split; [ exists z; split; assumption | exact Hq ] ]).
      apply (ld_u P); try assumption; [ apply (g_lk _ _ _ _ _ _ _ HG b (at_ o 2)); right; apply X; lia | intros q Hq; exact (H _ _ (X q Hq)) ].
  Qed.
  Lemma core_mv : forall (P : block -> Z -> Prop) a c, Mem.unchanged_on P a c -> (forall b i, CC b i -> P b i) -> Core m0 a -> Core m0 c.
  Proof.
    intros P a c U H [ K1 K2 K3 K4 K5 K6 K7 K8 K9 ].
    assert (Nb : Ple (Mem.nextblock m0) (Mem.nextblock c)) by exact (Ple_trans _ _ _ K1 (Mem.unchanged_on_nextblock _ _ _ U)).
    constructor; [ exact Nb | | | | | | | | ].
    - apply (Mem.unchanged_on_trans _ _ _ _ K2). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i X _. exact (H _ _ (cc_lk _ _ X)).
    - apply (hd_mv P a); try assumption. intros b i X. exact (H _ _ (cc_hd _ _ X)).
    - apply (Mem.unchanged_on_trans _ _ _ _ K4). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i X _. exact (H _ _ (cc_jp _ _ X)).
    - eapply env0_keep; try eassumption. intros b i X. exact (H _ _ (cc_ev _ _ X)).
    - eapply tgv_keep; try eassumption; [ exact HTx | ]. intros b i X. exact (H _ _ (cc_tg _ _ X)).
    - rewrite <- K7. apply (ld_u P); try assumption; [ exact (Hglob _ _ (l_cur _ _ _ _ _ _ _ _ HL)) | intros i _; exact (H _ _ (cc_bc _ _ eq_refl)) ].
    - intros g b G S. destruct (K8 _ _ G S) as (v & Lv & Sv). exists v. split; [ | exact Sv ]. rewrite <- Lv. apply (ld_u P); try assumption; [ exact (Hglob _ _ S) | ].
      intros i _. apply H, cc_pg. exists g. auto.
    - intros b S. rewrite <- (K9 b S). apply (ld_u P); try assumption; [ exact (Hglob _ _ S) | intros i _; exact (H _ _ (cc_dbg _ _ S)) ].
  Qed.
  Lemma core_0 : Core m0 m0.
  Proof.
    destruct HD0. constructor; try assumption; first [ apply Ple_refl | apply Mem.unchanged_on_refl ].
  Qed.
  Lemma th_eq : forall (P : block -> Z -> Prop) a c, Mem.unchanged_on P a c -> Ple (Mem.nextblock m0) (Mem.nextblock a) -> (forall b i, Th m0 ND b i -> P b i) -> TH m0 ND a c.
  Proof.
    intros P a c U Nb H b o Nd T. left. assert (X : forall i, at_ o O_THR <= i < at_ o O_THR + 4 -> Th m0 ND b i) by (intros i Hi; exists o; auto).
    apply (ld_u P); try assumption; [ apply (g_wr _ _ _ _ _ _ _ HG b (at_ o O_THR)); left; apply X; lia | intros i Hi; exact (H _ _ (X i Hi)) ].
  Qed.
  Lemma th_tr : forall a b c, TH m0 ND a b -> TH m0 ND b c -> TH m0 ND a c.
  Proof. intros a b c H1 H2 x o Nd T. destruct (H2 x o Nd T) as [ E | E ]; [ rewrite E; exact (H1 x o Nd T) | right; exact E ]. Qed.
  Lemma mp_mv : forall (P : block -> Z -> Prop) a c, Mem.unchanged_on P a c -> Ple (Mem.nextblock m0) (Mem.nextblock a) -> (forall b i, PoolK b i -> P b i) ->
    DH.MP pb bF bL bR lo hi a -> DH.MP pb bF bL bR lo hi c.
  Proof.
    intros P a c U Nb H (A & B & C). destruct (d_sym _ HD0) as (S1 & S2 & S3).
    split; [ rewrite <- A | split; [ rewrite <- B | rewrite <- C ] ]; (apply (ld_u P); try assumption; [ eapply Hglob; eassumption | intros i Hi; cbn in Hi; apply H; right; eexists; split; [ | split; [ eassumption | lia ] ]; cbn; tauto ]).
  Qed.
  Lemma kept_hb : forall a c, Mem.unchanged_on (fun b _ => ~ HB lp G_WG m0 b) a c -> Kept m0 a -> Kept m0 c.
  Proof.
    intros a c U [ K1 K2 K3 K4 ]. pose proof (k_nb _ _ K1) as Nb. constructor.
    - exact (core_mv _ _ _ U (fun b i => cc_v b i) K1).
    - exact (mp_mv _ _ _ U Nb (fun b i X => proj1 (d_k _ HD0 _ _ X)) K2).
    - apply (Mem.unchanged_on_trans _ _ _ _ K3). eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (_ & (X & _) & _) _. exact X.
    - apply (th_tr _ _ _ K4). apply (th_eq _ _ _ U Nb). intros b i X. exact (proj1 (proj2 (g_wr _ _ _ _ _ _ _ HG b i (or_introl X)))).
  Qed.
  Lemma kept_0 : Kept m0 m0.
  Proof. constructor; [ exact core_0 | exact (d_mp _ HD0) | apply Mem.unchanged_on_refl | intros b o _ _; left; reflexivity ]. Qed.
  (* --- the call --- *)
  Hypothesis HP : Prg.
  Let Hjp : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wrx b i /\ ~ Ms m0 ND bc pb (lo + 16) Nh b i /\ ~ TGc lp G_TG b i) m m' -> JPx m -> JPx m'.
  Proof. eapply jp_walk; exact HC. Qed.
  Lemma je_mv : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wrx b i /\ ~ Ms m0 ND bc pb (lo + 16) Nh b i) m m' -> JEx m -> JEx m'.
  Proof. eapply je_keep; try eassumption; first [ exact HTx | exact (d_ev _ HD0) ]. Qed.
  Lemma jc_mv : forall c m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wrx b i) m m' -> JCx c m -> JCx c m'.
  Proof. eapply jc_keep; try eassumption; exact je_mv. Qed.
  Lemma je_tg_ : Tgk lp G_TG m0 JEx ND.
  Proof. eapply je_tg; try eassumption; first [ exact HTx | exact (d_ev _ HD0) | exact Hjp ]. Qed.

  Lemma hto_ : Tgo lp G_WG G_PG G_TG m0 SR ND.
  Proof. eapply hto; exact HTx. Qed.
  Lemma jc_tg_ : forall c, Tgk lp G_TG m0 (JCx c) ND.
  Proof. eapply jc_tg; try eassumption; first [ exact je_tg_ | exact (fun b i X => proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (HTx b i X)))))))) | idtac ]. Qed.

  (* what alloc_display_list, called before the heap exists, leaves *)
  Definition JZ1 (m : mem) : Prop := Mem.unchanged_on (fun b i => Rx b i /\ ~ Wrx b i) m0 m.
  Lemma jz1_mv : forall m m', Mem.unchanged_on (fun b i => Rx b i /\ ~ Wrx b i) m m' -> JZ1 m -> JZ1 m'.
  Proof. intros m m' U H. exact (Mem.unchanged_on_trans _ _ _ _ H U). Qed.
  Lemma inv_core : forall JZ m, Core m0 m -> JZ m -> Inv lp G_WP G_PG [] m0 (JX m0 JZ ND) m.
  Proof. intros JZ m [ K1 K2 K3 _ _ _ _ K8 _ ] Z. constructor; [ exact K1 | exact K8 | intros g b v [] | split; [ exact K2 | split; [ exact K3 | exact Z ] ] ]. Qed.
  Lemma ccR : forall b i, (JPc lp m0 ND b i \/ EvC lp m0 ND b i \/ TGc lp G_TG b i \/ b = bc \/ Genv.find_symbol ge RGN._gShowDebugText = Some b /\ 0 <= i < 4) -> Rx b i /\ ~ Wrx b i.
  Proof.
    intros b i [ H | [ H | [ H | [ H | (H & Hi) ] ] ] ].
    - destruct (c_jp _ _ _ _ _ _ _ _ HC _ _ H) as (_ & A & B & _). auto.
    - destruct (es_off _ _ _ _ _ _ _ (d_ev _ HD0) _ _ H) as (_ & A & B & _). auto.
    - destruct (HTx _ _ H) as (_ & A & _ & _ & _ & B & _). auto.
    - destruct (l_ms _ _ _ _ _ _ _ _ HL b i (or_introl H)) as (_ & A & B & _ & _ & _ & C). split; [ split; assumption | exact C ].
    - assert (K : PoolK b i) by (right; exists RGN._gShowDebugText; split; [ right; right; right; left; reflexivity | auto ]).
      destruct (d_k _ HD0 _ _ K) as (A & B & C). split; [ split; assumption | ]. intros W. exact (C (proj1 (proj2 (proj2 (proj2 (g_wr _ _ _ _ _ _ _ HG _ _ W)))))).
  Qed.
  Lemma pkR : forall b i, PoolK b i -> Rx b i /\ ~ Wrx b i.
  Proof.
    intros b i K. destruct (d_k _ HD0 _ _ K) as (A & B & C). split; [ split; assumption | ]. intros W. exact (C (proj1 (proj2 (proj2 (proj2 (g_wr _ _ _ _ _ _ _ HG _ _ W)))))).
  Qed.
  Lemma core_1 : forall m, Inv lp G_WP G_PG [] m0 (JX m0 JZ1 ND) m -> Core m0 m.
  Proof.
    intros m [ I1 I2 _ (I4 & I5 & I6) ]. destruct core_0 as [ K1 _ _ K4 K5 K6 K7 _ K9 ]. unfold JZ1 in I6.
    constructor; try assumption.
    - eapply Mem.unchanged_on_implies; [ exact I6 | ]. intros b i X _. apply ccR. tauto.
    - eapply env0_keep; try eassumption. intros b i X. apply ccR. tauto.
    - eapply tgv_keep; try eassumption; [ exact HTx | ]. intros b i X. apply ccR. tauto.
    - rewrite <- K7. apply (ld_u _ _ _ _ _ _ I6 K1); [ exact (Hglob _ _ (l_cur _ _ _ _ _ _ _ _ HL)) | intros i _; apply ccR; tauto ].
    - intros b S. rewrite <- (K9 b S). apply (ld_u _ _ _ _ _ _ I6 K1); [ exact (Hglob _ _ S) | intros i Hi; cbn in Hi; apply ccR; right; right; right; right; split; [ exact S | lia ] ].
  Qed.
  Lemma core_jc : forall m, Core m0 m -> Mem.load Mint32 m pb (lo + 16) = Some (Vint (Int.repr Nh)) -> Mem.load Mint32 m pb (lo + 20) = Some (Vint (Int.repr 0)) ->
    Mem.load Mint32 m pb (lo + 28) = Some (Vptr pb (Ptrofs.repr (lo + 32))) ->
    (forall gb, Genv.find_symbol ge RGN._gDisplayListHeap = Some gb -> Mem.load Mint32 m gb 0 = Some (Vptr pb (Ptrofs.repr (lo + 16)))) -> JCx (Some (Vint Int.zero)) m.
  Proof.
    intros m [ K1 K2 K3 K4 K5 K6 K7 K8 K9 ] H1 H2 H3 Hg. split; [ constructor | split; [ | exact K7 ] ].
    - exact K1.
    - exact Hg.
    - exists 0. pose proof (d_rng _ HD0). split; [ lia | ]. replace (lo + 16 + 12) with (lo + 28) by lia. replace (lo + 16 + 4) with (lo + 20) by lia.
      replace (lo + 16 + 16 + 0) with (lo + 32) by lia. auto.
    - intros v Lv. rewrite K7 in Lv. injection Lv as <-. left. reflexivity.
    - split; [ split; [ exact K1 | exact K4 ] | split; [ exact K5 | exact K6 ] ].
  Qed.
  Lemma lf_root : forall c, Lf lp m0 SR (JCx c) ND R_LF.
  Proof.
    intros c fid cs g b fd m vs t m' v I S F Iv A E. destruct I as [ Q | I ].
    - injection Q as <- <- <-. split; [ | discriminate ]. inv A. match goal with X : Forall2 _ [] _ |- _ => inv X end.
      eapply walk_scene with (id := RGN._geo_process_node_and_siblings) (r := g1 RGN.f_geo_process_node_and_siblings); try eassumption.
      all: first [ exact (d_tg _ HD0) | exact (d_ev _ HD0) | apply HP | (intros c1; apply (p_sdk HP); [ exact Hglob | exact HG | exact (jc_mv c1) ]) | (left; reflexivity) | (exists b, fd, t; repeat split; eassumption) | idtac ].
    - eapply (root_leaves lp (p_leaf HP) (p_sqrt HP) m0 Hglob); try eassumption. exact (jc_mv c).
  Qed.
  Lemma cb_root : forall c, Cb lp m0 SR (JCx c) ND G_CB.
  Proof.
    intros c z id b fd m nb no c1 mt t m' v. intros. eapply cb_all; try eassumption;
      first [ exact (d_ev _ HD0) | exact HTx | exact Hjp | apply HP | idtac ].
    eapply node_ok; try eassumption; first [ exact (d_ev _ HD0) | exact (d_tg _ HD0) | apply HP | idtac ].
  Qed.
  Notation STx := (ST lp G_WP G_WG m0 ND R_fl R_sl R_nd RGN._node None 1%positive Ptrofs.zero).
  Notation Envx := (DrawWalk.FW.Env lp G_WG m0 [RGN._filler]).
  Lemma st_set : forall le x v, STx le -> mem_id x R_sl = false -> find_g x R_nd = None -> (mem_id x R_fl = false -> HPv lp G_WG m0 v) -> STx (PTree.set x v le).
  Proof.
    intros le x v [ S1 S2 _ ] A B C. constructor; [ | | discriminate ].
    - apply Pt_set; [ exact S1 | exact C | discriminate | congruence ].
    - intros t c w Ht L. destruct (peq t x) as [ -> | Ne ]; [ congruence | ]. rewrite PTree.gso in L by exact Ne. exact (S2 _ _ _ Ht L).
  Qed.
  Lemma env_none : forall e x, Envx e -> mem_id x [RGN._filler] = false -> e ! x = None.
  Proof. intros e x (_ & H & _) N. exact (H x N). Qed.
  Lemma ao_size : sizeof ge (Tstruct RGN._AllocOnlyPool noattr) = 16.
  Proof.
    assert (X : option_map co_sizeof ((prog_comp_env ME.prog) ! RGN._AllocOnlyPool) = Some 16) by (vm_compute; reflexivity).
    cbn [sizeof]. destruct ((prog_comp_env ME.prog) ! RGN._AllocOnlyPool) as [ co | ] eqn:E; [ | discriminate X ]. rewrite (p_cm HP _ _ E). cbn [option_map] in X. congruence.
  Qed.

  (* the viewport and the heap *)
  Lemma root_a : forall e le m t le' m', Envx e -> STx le -> Core m0 m -> JZ1 m -> TH m0 ND m0 m ->
    exec_stmt function_entry2 ge e le m (seqs ROOT_A Sskip) t le' m' Out_normal ->
    STx le' /\ Core m0 m' /\ JCx (Some (Vint Int.zero)) m' /\ DH.PL pb bF bL bR lo hi m' /\ Mem.unchanged_on (Q lp G_WG G_PG m0 SRt) m0 m' /\ TH m0 ND m0 m'.
  Proof.
    intros e le m t le' m' HE HS K Z HT0 X. cbv [ROOT_A seqs fold_right] in X.
    destruct (d_sym _ HD0) as (SF & SL_ & SR_0). pose proof (d_rng _ HD0) as Hr.
    assert (Pb : pb <> bF /\ pb <> bL /\ pb <> bR).
    { repeat split; intros E; [ apply (d_pb _ HD0 ME._sPoolFreeSpace) | apply (d_pb _ HD0 ME._sPoolListHeadL) | apply (d_pb _ HD0 ME._sPoolListHeadR) ]; try (cbn; tauto); congruence. }
    sq X. match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) (Sset _ _)) _ _ _ _ |- _ => rename H into X1 end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) Sskip) _ _ _ _ |- _ => rename H into X2 end.
    sq X1. match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => apply call_inv in H; [ | apply env_none; [ exact HE | reflexivity ] ]; destruct H as (b1 & fd1 & vs1 & v1 & S1 & F1 & A1 & E1 & -> & _) end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply get_tmp in H; cbn [set_opttemp] in H; rewrite PTree.gss in H; injection H as <- end.
    inv A1. match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
    destruct (root_leaves lp (p_leaf HP) (p_sqrt HP) m0 Hglob G_CB SR JZ1 ND HG jz1_mv RGN._alloc_display_list [CAny] true _ _ _ _ _ _ _ ltac:(left; reflexivity) S1 F1
      (inv_core _ _ K Z) ltac:(constructor; [ exact I | constructor ]) E1) as ((Ra & Rt) & Gd). specialize (Gd eq_refl).
    pose proof (proj1 Ra) as Ia. pose proof (core_1 _ Ia) as Ka. pose proof (proj2 (proj2 (i_jx _ _ _ _ _ _ _ Ia))) as Za.
    pose proof (th_tr _ _ _ HT0 Rt) as Ta.
    pose proof (mp_mv _ _ _ Za (Ple_refl _) (fun b i P => pkR b i P) (d_mp _ HD0)) as Ma.
    sq X2. match goal with H : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv H end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Ssequence _ _) _) _ _ _ _ |- _ => sq H end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Scall _ _ _) _) _ _ _ _ |- _ => sq H end.
    repeat match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => apply call_inv in H; [ | apply env_none; [ exact HE | reflexivity ] ] end.
    match goal with H : exists b fd vs v, _ /\ _ /\ eval_exprlist _ _ _ _ (_ :: _) _ _ /\ _ |- _ => destruct H as (b3 & fd3 & vs3 & v3 & S3 & F3 & A3 & E3 & -> & _) end.
    match goal with H : ex _ |- _ => destruct H as (b2 & fd2 & vs2 & va2 & S2 & F2 & A2 & E2 & -> & _) end.
    rewrite (p_pool HP _ _ _ (or_introl eq_refl) S2) in F2. injection F2 as <-. inv A2.
    eapply DH.avail_ok in E2; [ | exact (p_cs HP) | exact SF | exact Pb | exact Ma ]. destruct E2 as (-> & ->).
    rewrite (p_pool HP _ _ _ (or_intror (or_introl eq_refl)) S3) in F3. injection F3 as <-.
    assert (V3 : vs3 = [Vint (Int.repr Nh); Vint (Int.repr 0)]).
    { inv A3. match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end. match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ] end.
      match goal with H : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ] end.
      match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply get_tmp in H; cbn [set_opttemp] in H; rewrite PTree.gss in H; injection H as <- end.
      match goal with H : eval_expr _ _ _ _ (Esizeof _ _) _ |- _ => inv H; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ] end.
      pose proof ao_size as Sz. match goal with H : context [Ptrofs.repr (sizeof ?g ?ty)] |- _ => change (sizeof g ty) with (sizeof ge (Tstruct RGN._AllocOnlyPool noattr)) in H; rewrite Sz in H end.
      match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some ?v |- _ =>
        assert (Y : Some (Vint (Int.sub (Int.repr (hi - lo - 32)) (Int.repr 16))) = Some v) by exact H; clear H; injection Y as <- end.
      repeat match goal with H : sem_cast (Vint ?q) _ _ _ = Some ?v |- _ => assert (Y : Some (Vint q) = Some v) by exact H; clear H; injection Y as <- end.
      f_equal. f_equal. unfold Int.sub. apply Int.eqm_samerepr.
      change (Int.unsigned (Int.repr 16)) with 16. replace (hi - lo - 48) with (hi - lo - 32 - 16) by lia. apply Int.eqm_sub; [ apply Int.eqm_sym, Int.eqm_unsigned_repr | apply Int.eqm_refl ]. }
    subst vs3. clear A3.
    eapply DH.init_ok in E3; [ | exact (p_cs HP) | exact (p_cm HP) | exact SF | exact SL_ | exact SR_0 | exact Hr | exact Pb | (intros b Sb; exact (p_pool HP _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sb)) | exact Ma ].
    destruct E3 as (-> & U3 & P3 & Hh).
    match goal with H : exec_stmt _ _ _ _ _ (Sassign _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply get_tmp in H; cbn [set_opttemp] in H; rewrite PTree.gss in H; injection H as <- end.
    match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end; [ match goal with H : e ! ?q = Some _ |- _ => rewrite (env_none e q HE eq_refl) in H; discriminate H end | ].
    match goal with _ : e ! ?x = None, H : Genv.find_symbol _ ?x = Some ?g |- _ => rename H into Sg; rename g into gb end.
    change (Genv.find_symbol ge RGN._gDisplayListHeap = Some gb) in Sg.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    match goal with H : assign_loc _ _ _ _ _ _ _ _ |- _ => inv H end; try match goal with H : access_mode _ = _ |- _ => discriminate H end.
    match goal with H : access_mode _ = By_value _ |- _ => cbn in H; injection H as <- end.
    match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in H; rewrite Ptrofs.unsigned_zero in H; rename H into St end.
    match type of St with Mem.store _ ?mb _ _ _ = _ => match type of Ka with Core _ ?ma =>
      assert (Uw : Mem.unchanged_on (fun b i => ~ PoolW b i) ma m') by
        (eapply Mem.unchanged_on_trans with (m2 := mb); [ eapply Mem.unchanged_on_implies; [ exact U3 | intros b i N _ F; apply N; left; exact F ]
          | eapply Mem.store_unchanged_on; [ exact St | intros i _ N; apply N; right; exact Sg ] ]);
      assert (Lo : forall b z v, b <> gb -> Mem.load Mint32 mb b z = Some v -> Mem.load Mint32 m' b z = Some v)
        by (intros b z v N Lv; rewrite <- Lv; eapply Mem.load_store_other; [ exact St | left; exact N ]) end end.
    assert (Kw : Core m0 m') by exact (core_mv _ _ _ Uw cc_w Ka).
    assert (Ng : forall g b, In g PKg -> Genv.find_symbol ge g = Some b -> b <> gb).
    { intros g b G Sb ->. pose proof (Genv.genv_vars_inj _ _ _ Sb Sg) as E. subst g. cbn in G. repeat (destruct G as [ G | G ]; [ discriminate G | ]). exact G. }
    assert (Np : pb <> gb) by (intros E; apply (d_pb _ HD0 _ (or_introl eq_refl)); rewrite E; exact Sg).
    split; [ | split; [ exact Kw | split; [ | split; [ | split ] ] ] ].
    - cbn [set_opttemp]. repeat (apply st_set; [ | reflexivity | reflexivity | first [ discriminate | (intros _; exact Gd) ] ]). exact HS.
    - destruct Hh as (Hh1 & Hh2 & Hh3 & Hh4). apply (core_jc _ Kw); try (apply Lo; assumption).
      intros g Sg'. rewrite Sg in Sg'. injection Sg' as <-. exact (Mem.load_store_same _ _ _ _ _ _ St).
    - destruct P3 as (Q1 & Q2 & Q3 & Q4 & Q5). repeat split; (apply Lo; [ | assumption ]); try exact Np; (eapply Ng; [ | eassumption ]; cbn; tauto).
    - eapply Mem.unchanged_on_trans with (m2 := _); [ eapply Mem.unchanged_on_implies; [ exact Za | ] | eapply Mem.unchanged_on_implies; [ exact Uw | ] ].
      + intros b i (_ & Y & N) _. split; [ exact Y | ]. intros W. apply N. left. exact (proj1 (proj2 (proj2 (proj2 (g_wr _ _ _ _ _ _ _ HG _ _ W))))).
      + intros b i (_ & _ & N) _ W. apply N. right. exact W.
    - apply (th_tr _ _ _ Ta). apply (th_eq _ _ _ Uw (k_nb _ _ Ka)). intros b i T W. destruct (d_w _ HD0 _ _ W) as (_ & _ & _ & _ & X & _). exact (X (or_introl T)).
  Qed.
  (* gShowDebugText is 0, so only main_pool_free runs *)
  Lemma root_c : forall e le m t le' m' out, Envx e -> Core m0 m -> DH.PL pb bF bL bR lo hi m -> JCx (Some (Vint Int.zero)) m ->
    exec_stmt function_entry2 ge e le m ROOT_C t le' m' out -> out = Out_normal /\ Mem.unchanged_on (fun b i => ~ PoolW b i) m m' /\ DH.MP pb bF bL bR lo hi m'.
  Proof.
    intros e le m t le' m' out HE K P J X. destruct (d_sym _ HD0) as (SF & SL_ & SR_0). pose proof (d_rng _ HD0) as Hr.
    assert (Pb : pb <> bF /\ pb <> bL /\ pb <> bR).
    { repeat split; intros E; [ apply (d_pb _ HD0 ME._sPoolFreeSpace) | apply (d_pb _ HD0 ME._sPoolListHeadL) | apply (d_pb _ HD0 ME._sPoolListHeadR) ]; try (cbn; tauto); congruence. }
    assert (Y : forall x ty v le1 m1, access_mode ty <> By_reference -> access_mode ty <> By_copy -> e ! x = None -> eval_expr ge e le1 m1 (Evar x ty) v ->
      exists b ch, Genv.find_symbol ge x = Some b /\ access_mode ty = By_value ch /\ Mem.load ch m1 b 0 = Some v).
    { intros x ty v le1 m1 N1 N2 N Ev. inv Ev. match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end; [ congruence | ].
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; try contradiction. eexists _, _. repeat split; eassumption. }
    destruct root_cut as (dbg & x & ty & ty' & _). cbv [ROOT_C] in X.
    assert (Dn : forall a le1 m1 t1 o1 s1, exec_stmt function_entry2 ge e le m (Ssequence (Sset RGN._t'9 (Evar RGN._gShowDebugText tschar)) (Sifthenelse (Etempvar RGN._t'9 tschar) s1 a)) t1 le1 m1 o1 ->
      a = Sskip -> m1 = m /\ o1 = Out_normal).
    { intros a le1 m1 t1 o1 s1 Z ->. inv Z; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence ].
      match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply Y in H; [ | (intros Z0; cbn in Z0; discriminate Z0) | (intros Z0; cbn in Z0; discriminate Z0) | apply env_none; [ exact HE | reflexivity ] ]; destruct H as (b & ch & Sb & Ch & Lb) end.
      cbn in Ch. injection Ch as <-. rewrite (k_dbg _ _ K _ Sb) in Lb. injection Lb as <-.
      match goal with H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H end.
      match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply get_tmp in H; rewrite PTree.gss in H; injection H as <- end.
      match goal with H : bool_val _ _ _ = Some ?q |- _ => assert (K0 : Some (negb (Int.eq Int.zero Int.zero)) = Some q) by exact H; rewrite Int.eq_true in K0; cbn [negb] in K0; injection K0 as <- end.
      match goal with H : exec_stmt _ _ _ _ _ ?q _ _ _ _ |- _ => change q with Sskip in H; inv H end. auto. }
    inv X; [ | match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ => apply Dn in H; [ destruct H; congruence | reflexivity ] end ].
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Sifthenelse _ _ _)) _ _ _ _ |- _ => apply Dn in H; [ destruct H as (-> & _) | reflexivity ] end.
    match goal with H : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) (Scall _ _ _)) _ _ _ _ |- _ => inv H; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence ] end.
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Evar _ _) _ |- _ => apply Y in H; [ | (intros Z0; cbn in Z0; discriminate Z0) | (intros Z0; cbn in Z0; discriminate Z0) | apply env_none; [ exact HE | reflexivity ] ]; destruct H as (b & ch & Sb & Ch & Lb) end.
    cbn in Ch. injection Ch as <-.
    match type of Lb with _ = Some ?q => assert (E0 : Some q = Some (Vptr pb (Ptrofs.repr (lo + 16)))) by exact (eq_trans (eq_sym Lb) (ml_g _ _ _ _ _ _ _ _ (proj1 J) _ Sb)) end. injection E0 as ->.
    match goal with H : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => apply call_inv in H; [ | apply env_none; [ exact HE | reflexivity ] ]; destruct H as (b1 & fd1 & vs1 & v1 & S1 & F1 & A1 & E1 & _ & ->) end.
    rewrite (p_pool HP _ _ _ (or_intror (or_intror (or_intror (or_introl eq_refl)))) S1) in F1. injection F1 as <-.
    inv A1. match goal with H : eval_exprlist _ _ _ _ [] _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => apply get_tmp in H; rewrite PTree.gss in H; injection H as <- end.
    match goal with H : sem_cast _ _ _ _ = Some _ |- _ => cbn in H; injection H as <- end.
    eapply DH.free_ok in E1; [ | exact (p_cs HP) | exact (p_cm HP) | exact SF | exact SL_ | exact SR_0 | exact Hr | exact Pb | exact P ].
    destruct E1 as (U & M). split; [ reflexivity | split; [ | exact M ] ]. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b2 i N _ F. apply N. left. exact F.
  Qed.

  Theorem root_call : forall v y z w t m' r, NDv ND v -> eval_funcall function_entry2 ge m0 (Internal RGN.f_geo_process_root) [v; y; z; w] t m' r -> Kept m0 m'.
  Proof.
    intros v y z w t m' r Nv E. inv E.
    match goal with H : function_entry2 _ _ _ _ _ _ _ |- _ => rename H into En end. match goal with H : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename H into X end.
    match goal with H : Mem.free_list _ _ = Some _ |- _ => rename H into Fr end.
    match type of En with function_entry2 _ _ _ _ ?a ?l ?n => rename a into e_0; rename l into le_0; rename n into m_1 end.
    assert (I0 : Inv lp G_WP G_PG [] m0 (fun _ => True) m0) by (constructor; [ apply Ple_refl | exact (d_pg _ HD0) | intros g b u [] | exact Logic.I ]).
    destruct (entry_gen lp G_WP G_WG G_PG [] m0 SR (fun _ => True) Hglob eq_refl eq_refl (fun _ _ _ H => H) _ _ _ _ _ _ _ _ root_row I0
      ltac:(repeat (apply Forall2_cons; [ exact Logic.I | ]); apply Forall2_nil) En) as (HE & Pt0 & _).
    change (lvsF _) with [RGN._filler] in HE.
    assert (S0 : STx le_0 /\ Mem.unchanged_on (fun b _ => ~ HB lp G_WG m0 b) m0 m_1).
    { inv En. match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [bind_parameter_temps fn_params RGN.f_geo_process_root] in H; injection H as <- end. split.
      - constructor; [ exact Pt0 | | discriminate ]. intros t0 c u Ht L.
        destruct (peq t0 RGN._node) as [ -> | Ne ].
        + rewrite !PTree.gso in L by discriminate. rewrite PTree.gss in L. injection L as <-. cbv in Ht. injection Ht as <-. right. exact Nv.
        + left. assert (T : t0 = RGN._t'14 \/ t0 = RGN._t'15).
          { apply find_g_in in Ht. cbn in Ht. destruct Ht as [ Hx | [ Hx | [ Hx | [] ] ] ]; injection Hx as <- _; [ destruct (Ne eq_refl) | left; reflexivity | right; reflexivity ]. }
          destruct T as [ -> | -> ]; rewrite !PTree.gso in L by discriminate; rewrite PTree.gss in L; injection L as <-; reflexivity.
      - match goal with H : alloc_variables _ _ _ _ _ _ |- _ => rename H into Av end. enough (G : forall P, Mem.unchanged_on P m0 m_1) by apply G. intros P. clear - Av. revert Av.
        generalize empty_env as e0. generalize (fn_vars RGN.f_geo_process_root) as vars. intros vars e0 Av. induction Av as [ | e0 m id ty vars m1 b1 m2 e2 Ha Hr IH ]; [ apply Mem.unchanged_on_refl | ].
        exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) IH). }
    destruct S0 as (HS & Ue). pose proof (kept_hb _ _ Ue kept_0) as K1. clear En Pt0 I0.
    assert (Fin : forall mq, Mem.free_list mq (blocks_of_env ge e_0) = Some m' -> Kept m0 mq -> Kept m0 m').
    { intros mq F K. refine (kept_hb _ _ _ K). apply (PollFlank.free_env_unch ge e_0 mq _ _ F). intros x b ty Hx q Nb. exact (Nb (proj1 HE x b ty Hx)). }
    destruct root_top as (a & c & Bd). rewrite Bd in X. clear Bd.
    inv X; [ | match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end; congruence ].
    match goal with H : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inv H end.
    match goal with H : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename H into X; destruct b end; [ | inv X; exact (Fin _ Fr K1) ].
    apply (Fin _ Fr). clear Fin Fr. rewrite root_shape in X.
    apply seqs_cut in X; [ | exact root_a_nb ]. destruct X as (ta & lea & ma & tb & Xa & Xb).
    apply root_a in Xa; [ | exact HE | apply st_set; [ exact HS | reflexivity | reflexivity | discriminate ] | exact (k_core _ _ K1) | | exact (k_th _ _ K1) ].
    2: { eapply Mem.unchanged_on_implies; [ exact Ue | ]. intros b i ((N & _) & _) _. exact N. }
    destruct Xa as (Sa & Ka & Ja & Pa & Ua & Ta).
    destruct (root_b lp m0 SR (JCx (Some (Vint Int.zero))) ND HG hto_ (jc_tg_ _) Hglob (jc_mv _) (r_ce _ (p_res HP)) (lf_root _) (cb_root _)
      _ _ _ _ _ _ _ _ _ HE Sa (inv_core _ _ Ka Ja) Xb) as (leq2 & mq2 & tq2 & ((I2 & U2) & T2) & S2 & Xc).
    assert (Dv : forall b i ch (u0 : val), PoolK b i -> (forall q, i <= q < i + size_chunk ch -> PoolK b q) -> Mem.load ch ma b i = Some u0 -> Mem.load ch mq2 b i = Some u0).
    { intros b i ch u0 P0 P1 Lv. rewrite <- Lv. apply (ld_u _ _ _ _ _ _ U2 (k_nb _ _ Ka)); [ exact (nhb_v _ (proj1 (d_k _ HD0 _ _ P0))) | ].
      intros q Hq. destruct (d_k _ HD0 _ _ (P1 q Hq)) as (A & B & C). split; [ exact (nhb_v _ A) | split; [ split; assumption | exact C ] ]. }
    assert (K2 : Core m0 mq2).
    { destruct I2 as [ I21 I22 _ (I23 & I24 & _ & ((_ & I25) & I26 & I27) & I28) ]. constructor; try assumption.
      intros b Sb. apply (Dv b 0 Mint8signed); [ exact (dbg_k _ Sb) | | exact (k_dbg _ _ Ka _ Sb) ]. intros q Hq. cbn in Hq. replace q with 0 by lia. exact (dbg_k _ Sb). }
    assert (P2 : DH.PL pb bF bL bR lo hi mq2).
    { destruct (d_sym _ HD0) as (SF & SL_ & SR_0). destruct Pa as (Q1 & Q2 & Q3 & Q4 & Q5).
      assert (G : forall g b q, In g PKg -> Genv.find_symbol ge g = Some b -> 0 <= q < 4 -> PoolK b q) by (intros g b q G Sb Hq; right; exists g; auto).
      repeat split; (apply Dv; [ | intros q Hq; cbn in Hq | assumption ]);
        first [ left; split; [ reflexivity | lia ] | (eapply G; [ | eassumption | lia ]; cbn; tauto) ]. }
    pose proof (proj2 (proj2 (i_jx _ _ _ _ _ _ _ I2))) as J2.
    apply root_c in Xc; [ | exact HE | exact K2 | exact P2 | exact J2 ]. destruct Xc as (_ & U3 & M3). constructor.
    - exact (core_mv _ _ _ U3 cc_w K2).
    - exact M3.
    - apply (Mem.unchanged_on_trans _ _ _ _ Ua). eapply Mem.unchanged_on_trans with (m2 := mq2).
      + eapply Mem.unchanged_on_implies; [ exact U2 | ]. intros b i (V & Y & N) _. split; [ exact V | split; [ exact Y | ] ]. intros S. apply N. left. exact S.
      + eapply Mem.unchanged_on_implies; [ exact U3 | ]. intros b i (_ & _ & N) _ W. apply N. right. exact W.
    - apply (th_tr _ _ _ Ta). apply (th_tr _ _ _ T2). apply (th_eq _ _ _ U3 (k_nb _ _ K2)). intros b i T W. destruct (d_w _ HD0 _ _ W) as (_ & _ & _ & _ & X & _). exact (X (or_introl T)).
  Qed.
  Theorem kept_rest : forall m', Kept m0 m' -> rest_cells11 lp bm m0 m' /\ (forall ch z, Mem.load ch m' bm z = Mem.load ch m0 bm z) /\
    (PlatformKeep.plat_still lp m0 -> PlatformKeep.plat_still lp m').
  Proof.
    intros m' [ K _ U T ]. pose proof (d_off _ HD0) as HO.
    assert (RR : RG lp G_WP G_WG G_PG m0 SRt (fun _ => True) ND m0 m') by (split; [ split; [ exact (inv_core _ _ K I) | exact U ] | exact T ]).
    split; [ exact (scene_rest_cells _ _ _ _ _ _ _ _ HO RR) | split ].
    - intros ch z. exact (glob_ld _ _ _ _ _ _ _ _ HO RR level_update._gMarioStates bm ch z (or_intror (or_introl eq_refl)) ltac:(discriminate) (s_bm _ _ _ _ _ _ HO)).
    - intros H bp v S L.
      rewrite (glob_ld _ _ _ _ _ _ _ _ HO RR platform_displacement._gMarioPlatform bp _ _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))) ltac:(discriminate) S) in L.
      destruct (H bp v S L) as [ E | (pb0 & po & E & Sp & F & Al) ]; [ left; exact E | right ].
      exists pb0, po. split; [ exact E | split; [ exact Sp | split; [ | exact Al ] ] ]. intros k Hk. rewrite <- (F k Hk). cbn [Mem.loadv].
      destruct Al as (j & Hj & Ej). assert (Kr : 35 <= k <= 37) by (cbn [In] in Hk; lia).
      assert (Ea : Ptrofs.unsigned (Ptrofs.add po (Ptrofs.repr (136 + 4 * k))) = j * 608 + (136 + 4 * k)).
      { rewrite ObjWorld.uadd_small by (change Ptrofs.max_unsigned with 4294967295; lia). lia. }
      rewrite Ea. eapply DrawScene.ld_eq; try exact HO; try exact RR; [ exact (Hglob _ _ Sp) | exact (DrawScene.kept_ns _ _ _ (or_intror (or_intror (or_introl eq_refl))) Sp) | ].
      intros i Hi. cbn [size_chunk] in Hi. apply (d_plat _ HD0 pb0 j i Sp). lia.
  Qed.

  (* --- the clause, read in a later memory with the same links --- *)
  Section MOVE.
  Variable m' : mem.
  Hypothesis HK : Kept m0 m'.
  Let K : Core m0 m' := k_core _ _ HK.
  Let Ul := k_lk _ _ K.
  Lemma lk_ld : forall ch b z, (forall i, z <= i < z + size_chunk ch -> Lk m0 ND b i) -> Mem.load ch m' b z = Mem.load ch m0 b z.
  Proof.
    intros ch b z H. apply (ld_u _ _ _ _ _ _ Ul (Ple_refl _)); [ | exact H ]. apply (g_lk _ _ _ _ _ _ _ HG b z). left. apply H. pose proof (size_chunk_pos ch). lia.
  Qed.
  Lemma jp_ld_ : forall b z, (forall i, z <= i < z + 4 -> JPc lp m0 ND b i) -> Mem.load Mint32 m' b z = Mem.load Mint32 m0 b z.
  Proof.
    intros b z H. apply (ld_u _ _ _ _ _ _ (k_jp _ _ K) (Ple_refl _)); [ | exact H ]. apply (c_jp _ _ _ _ _ _ _ _ HC b z). apply H. lia.
  Qed.
  Lemma vld : forall b, Mem.valid_block m0 b -> Mem.valid_block m' b. Proof. intros b V. exact (Plt_Ple_trans _ _ _ V (k_nb _ _ K)). Qed.
  Lemma nhb : forall b, ~ HB lp G_WG m0 b -> ~ HB lp G_WG m' b.
  Proof. intros b N [ H | H ]; [ exact (N (or_introl H)) | exact (H (vld _ (nhb_v _ N))) ]. Qed.
  Lemma rr : forall b i, Rx b i -> DrawWalk.R lp G_WG G_PG m' b i. Proof. intros b i (A & B). split; [ exact (nhb _ A) | exact B ]. Qed.
  Lemma tg : forall b o z, ND b o -> (tagv m' b o z <-> tagv m0 b o z).
  Proof.
    intros b o z Nd. unfold tagv. rewrite (lk_ld Mint16signed b (at_ o 0)); [ reflexivity | ]. intros i Hi. exists o, 0, 2. split; [ exact Nd | split; [ left; left; reflexivity | exact Hi ] ].
  Qed.
  Lemma l4 : forall b o d, ND b o -> d = 8 \/ d = 16 -> Mem.load Mint32 m' b (at_ o d) = Mem.load Mint32 m0 b (at_ o d).
  Proof. intros b o d Nd D. apply lk_ld. intros i Hi. exists o, d, 4. split; [ exact Nd | split; [ left; cbn; destruct D as [ -> | -> ]; tauto | exact Hi ] ]. Qed.
  Lemma l20 : forall b o z, ND b o -> tagv m0 b o z -> In z LT -> Mem.load Mint32 m' b (at_ o 20) = Mem.load Mint32 m0 b (at_ o 20).
  Proof. intros b o z Nd T I. apply lk_ld. intros i Hi. exists o, 20, 4. split; [ exact Nd | split; [ right; repeat split; exists z; auto | exact Hi ] ]. Qed.
  Lemma ntv : forall z v, NTv m' ND z v <-> NTv m0 ND z v.
  Proof. intros z v. split; (intros [ H | (b & o & E & Nd & T) ]; [ left; exact H | right; exists b, o; split; [ exact E | split; [ exact Nd | apply tg; assumption ] ] ]). Qed.
  Lemma lkE : forall b i, Lk m' ND b i <-> Lk m0 ND b i.
  Proof.
    intros b i. split; intros (o & d & n & Nd & H & Hi); exists o, d, n; (split; [ exact Nd | split; [ | exact Hi ] ]);
      (destruct H as [ H | (A & B & z & T & I) ]; [ left; exact H | right; split; [ exact A | split; [ exact B | exists z; split; [ apply tg; assumption | exact I ] ] ] ]).
  Qed.
  Lemma hdE : forall b i, Hd m' ND b i <-> Hd m0 ND b i.
  Proof.
    intros b i. split; intros (o & Nd & H); exists o; (split; [ exact Nd | ]);
      (destruct H as [ (T & H) | ((z & I & T) & H) ]; [ left; split; [ apply tg; assumption | exact H ] | right; split; [ exists z; split; [ exact I | apply tg; assumption ] | exact H ] ]).
  Qed.
  Lemma thE : forall b i, Th m' ND b i <-> Th m0 ND b i.
  Proof. intros b i. split; intros (o & Nd & T & H); exists o; (split; [ exact Nd | split; [ apply tg; assumption | exact H ] ]). Qed.
  Lemma shE : forall b o, ShC m' ND b o <-> ShC m0 ND b o.
  Proof.
    assert (A : forall z, z = 24 \/ z = 41 -> In z LT) by (intros z [ -> | -> ]; cbn; tauto).
    intros b o. split; intros (b1 & o1 & z & Nd & T & Z & L); exists b1, o1, z; (split; [ exact Nd | ]).
    - apply tg in T; [ | exact Nd ]. split; [ exact T | split; [ exact Z | ] ]. rewrite (l20 _ _ _ Nd T (A _ Z)) in L. exact L.
    - split; [ apply tg; assumption | split; [ exact Z | ] ]. rewrite (l20 _ _ _ Nd T (A _ Z)). exact L.
  Qed.
  Lemma nwE : forall b i, NW m' ND b i <-> NW m0 ND b i.
  Proof.
    intros b i. split; (intros [ (o & S & H) | (o & z & d & n & Nd & T & H) ]; [ left; exists o; split; [ apply shE; exact S | exact H ] | right; exists o, z, d, n; split; [ exact Nd | split; [ apply tg; assumption | exact H ] ] ]).
  Qed.
  Lemma wrE : forall b i, Wr m' ND b i <-> Wr m0 ND b i.
  Proof. intros b i. unfold Wr. rewrite thE, nwE. reflexivity. Qed.
  Lemma msE : forall b i, Ms m' ND bc pb (lo + 16) Nh b i <-> Ms m0 ND bc pb (lo + 16) Nh b i.
  Proof.
    assert (A : forall b i, Mn m' ND b i <-> Mn m0 ND b i) by (intros b i; split; intros (o & Nd & T & H); exists o; (split; [ exact Nd | split; [ apply tg; assumption | exact H ] ])).
    intros b i. unfold Ms. rewrite A. reflexivity.
  Qed.
  Lemma mnE : forall b i, Mn m' ND b i <-> Mn m0 ND b i.
  Proof. intros b i; split; intros (o & Nd & T & H); exists o; (split; [ exact Nd | split; [ apply tg; assumption | exact H ] ]). Qed.
  Lemma evnE : forall b o, EvN lp m' ND b o <-> EvN lp m0 ND b o.
  Proof.
    assert (A : In 298 LT) by (cbn; tauto).
    intros b o. split; intros (Nd & T & f & S & L).
    - apply tg in T; [ | exact Nd ]. split; [ exact Nd | split; [ exact T | exists f; split; [ exact S | rewrite (l20 _ _ _ Nd T A) in L; exact L ] ] ].
    - split; [ exact Nd | split; [ apply tg; assumption | exists f; split; [ exact S | rewrite (l20 _ _ _ Nd T A); exact L ] ] ].
  Qed.
  Lemma evcE : forall b i, EvC lp m' ND b i <-> EvC lp m0 ND b i.
  Proof. intros b i. split; (intros [ (o & E & H) | H ]; [ left; exists o; split; [ apply evnE; exact E | exact H ] | right; exact H ]). Qed.
  Lemma moE : forall b, Genv.find_symbol ge behavior_actions._gMarioObject = Some b -> Mem.load Mint32 m' b 0 = Mem.load Mint32 m0 b 0.
  Proof. intros b S. apply jp_ld_. intros i Hi. right. right. left. split; [ exact S | lia ]. Qed.
  Lemma jpE : forall b i, JPc lp m' ND b i <-> JPc lp m0 ND b i.
  Proof.
    intros b i. unfold JPc. split; (intros [ (o & Nd & T & H) | [ H | [ H | (bG & o & S & L & H) ] ] ];
      [ left; exists o; split; [ exact Nd | split; [ apply tg; assumption | exact H ] ] | right; left; exact H | right; right; left; exact H
      | right; right; right; exists bG, o; split; [ exact S | split; [ | exact H ] ] ]).
    - rewrite (moE _ S) in L. exact L.
    - rewrite (moE _ S). exact L.
  Qed.
  Lemma nmE : forall c b o, Nm lp m' ND c b o -> Nm lp m0 ND c b o.
  Proof.
    intros c b o (I & Nd & z & f & J & T & S & L). apply tg in T; [ | exact Nd ]. split; [ exact I | split; [ exact Nd | exists z, f; split; [ exact J | split; [ exact T | split; [ exact S | ] ] ] ] ].
    rewrite (l20 _ _ z Nd T) in L; [ exact L | ].
    assert (A : forallb (fun p => existsb (Z.eqb (fst p)) LT) G_CB = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in A. specialize (A _ J). apply existsb_exists in A as (z' & A & B). apply Z.eqb_eq in B. cbn [fst] in B. subst z'. exact A.
  Qed.
  Lemma sibE : forall nb no b o, ND nb no -> Sib m' nb no b o -> Sib m0 nb no b o.
  Proof.
    intros nb no b o Nd S. induction S as [ b o L | b o b1 o1 S IH L ].
    - apply sib_1. rewrite (l4 _ _ 8 Nd (or_introl eq_refl)) in L. exact L.
    - eapply sib_s; [ exact IH | ]. rewrite (l4 _ _ 8 (sib_nd _ _ _ _ HG _ _ _ _ Nd IH) (or_introl eq_refl)) in L. exact L.
  Qed.
  Lemma bsE : forall c nb no j b o, ND nb no -> Bs lp m' ND c nb no j b o -> Bs lp m0 ND c nb no j b o.
  Proof.
    intros c nb no j b o Nd H. destruct j as [ | [ | [ | [ | [ | [ | [ | [ | [ | [ | j ] ] ] ] ] ] ] ] ] ]; cbn [Bs] in *; try exact H.
    - destruct H as [ L | (F & S) ]; [ left; rewrite (l4 _ _ 8 Nd (or_introl eq_refl)) in L; exact L | right; split; [ exact F | exact (sibE _ _ _ _ Nd S) ] ].
    - destruct H as (N1 & T). split; [ exact N1 | apply tg; assumption ].
    - destruct H as (N1 & T). split; [ exact N1 | apply tg; assumption ].
    - destruct H as (bM & S & L). exists bM. split; [ exact S | ]. rewrite jp_ld_ in L; [ exact L | ]. intros i Hi. right. left. split; [ exact S | left; exact Hi ].
    - destruct H as (N1 & T). split; [ exact N1 | apply tg; assumption ].
  Qed.
  Lemma offE : forall (W W' : block -> Z -> Prop), (forall b i, W' b i -> W b i) -> OffW lp m0 SR ND bc pb (lo + 16) Nh W -> OffW lp m' SR ND bc pb (lo + 16) Nh W'.
  Proof. intros W W' H O b i X. destruct (O b i (H _ _ X)) as (A1 & A2 & A3 & A4 & A5 & A6). rewrite lkE, thE, msE. auto 10. Qed.
  Lemma wcE : forall W (bs bs' : nat -> block -> ptrofs -> Prop), (forall j b o, bs' j b o -> bs j b o) -> forall b i, CW.Wc W bs' b i -> CW.Wc W bs b i.
  Proof. intros W bs bs' H b i (j & d & n & o & A & B & C). exists j, d, n, o. auto. Qed.
  Lemma hdsE : forall F W (bs bs' : nat -> block -> ptrofs -> Prop), (forall j b o, bs' j b o -> bs j b o) -> HdS m0 ND F W bs -> HdS m' ND F W bs'.
  Proof.
    intros F W bs bs' H A j d n b o o' i I B Hi Nd. destruct (A _ _ _ _ _ _ _ I (H _ _ _ B) Hi Nd) as (A1 & A2). split.
    - intros z Iz T. apply (A1 z Iz). apply tg; assumption.
    - intros T. apply A2. apply tg; assumption.
  Qed.

  Theorem kept_start : DrawStart m'.
  Proof.
    destruct (kept_rest _ HK) as (RC & _ & _).
    pose proof HK as [ [ K1 K2 K3 K4 K5 K6 K7 K8 K9 ] KM KU KT ].
    assert (RR : RG lp G_WP G_WG G_PG m0 SRt (fun _ => True) ND m0 m') by (split; [ split; [ exact (inv_core _ _ K I) | exact KU ] | exact KT ]).
    constructor; try assumption; try apply HD0.
    - destruct HG as [ G1 G2 G3 G4 G5 G6 G7 G8 ]. constructor.
      + intros b i. rewrite lkE, hdE. intros H. destruct (G1 _ _ H) as (A & B & C). auto using vld, nhb.
      + intros b i. rewrite lkE, hdE, wrE. intros H. destruct (G2 _ _ H) as (A & B & C & D). auto using vld, nhb.
      + intros b i. rewrite nwE, thE. apply G3.
      + intros b o z d n Nd T. apply tg in T; [ | exact Nd ]. exact (G4 _ _ _ _ _ Nd T).
      + intros b o d v Nd D L. rewrite (l4 _ _ _ Nd D) in L. exact (G5 _ _ _ _ Nd D L).
      + intros b o z v Nd T Z L. apply tg in T; [ | exact Nd ]. rewrite (l20 _ _ _ Nd T) in L by (destruct Z as [ -> | -> ]; cbn; tauto). exact (G6 _ _ _ _ Nd T Z L).
      + intros b o z v Nd T Z L. apply tg in T; [ | exact Nd ]. rewrite (l20 _ _ _ Nd T) in L; [ exact (G7 _ _ _ _ Nd T Z L) | ].
        assert (A : forallb (fun z => existsb (Z.eqb z) LT) FT = true) by (vm_compute; reflexivity).
        rewrite forallb_forall in A. specialize (A _ Z). apply existsb_exists in A as (z' & A & B). apply Z.eqb_eq in B. subst z'. exact A.
      + intros b o o' Nd T Nd' T'. apply tg in T; [ | exact Nd ]. apply tg in T'; [ | exact Nd' ]. exact (G8 _ _ _ Nd T Nd' T').
    - destruct HL as [ L1 L2 L3 L4 L5 L6 L7 ]. constructor; try assumption.
      + intros b i. rewrite msE, lkE, hdE, wrE. intros H. destruct (L3 _ _ H) as (A & B & C & D). auto using vld, nhb.
      + intros gb i S Hi. rewrite msE, wrE. destruct (L4 _ _ S Hi) as (A & B). split; [ exact (nhb _ A) | exact B ].
      + intros b o Nd T. apply tg in T; [ | exact Nd ]. exact (L5 _ _ Nd T).
      + destruct L6 as (A & B). split; [ exact A | ]. intros i. rewrite mnE. apply B.
      + intros b i. rewrite mnE. apply L7.
    - destruct (d_ev _ HD0) as [ E1 E2 E3 ]. constructor.
      + intros b i. rewrite evcE, wrE, msE. intros H. destruct (E1 _ _ H) as (A & B & C). split; [ exact (vld _ A) | split; [ exact (rr _ _ B) | exact C ] ].
      + intros b o H. apply evnE in H. exact (E2 _ _ H).
      + intros b o b1 o1 H1 H2. apply evnE in H1, H2. exact (E3 _ _ _ _ H1 H2).
    - destruct HC as [ C1 C2 C3 C4 C5 C6 C7 C8 C9 ]. constructor.
      + intros b i. rewrite jpE, wrE, msE. intros H. destruct (C1 _ _ H) as (A & B & C). split; [ exact (vld _ A) | split; [ exact (rr _ _ B) | exact C ] ].
      + intros b o v Nd T L. apply tg in T; [ | exact Nd ]. apply (C2 b o v Nd T). rewrite <- L. symmetry. apply jp_ld_. intros i Hi. left. exists o. auto.
      + intros b v S L. apply ntv. apply (C3 b v S). rewrite <- L. symmetry. apply jp_ld_. intros i Hi. right. left. split; [ exact S | right; exact Hi ].
      + intros bG b o v S L Lv. rewrite (moE _ S) in L. apply (C4 _ _ _ _ S L). rewrite <- Lv. symmetry. apply jp_ld_. intros i Hi. right. right. right. exists bG, o. auto.
      + intros c nb no H. apply nmE in H. pose proof (proj1 (proj2 H)) as Nd. refine (offE _ _ _ (C5 _ _ _ H)). apply wcE. intros j b o. exact (bsE _ _ _ _ _ _ Nd).
      + intros c nb no b i H X. apply nmE in H. pose proof (proj1 (proj2 H)) as Nd. rewrite evcE, jpE. refine (C6 _ _ _ _ _ H (wcE _ _ _ _ _ _ X)). intros j b1 o. exact (bsE _ _ _ _ _ _ Nd).
      + intros c nb no H. apply nmE in H. pose proof (proj1 (proj2 H)) as Nd. refine (hdsE _ _ _ _ _ (C7 _ _ _ H)). intros j b1 o. exact (bsE _ _ _ _ _ _ Nd).
      + intros c nb no j d n b o H I0 V B. apply nmE in H. pose proof (proj1 (proj2 H)) as Nd. destruct (C8 _ _ _ _ _ _ _ _ H I0 V (bsE _ _ _ _ _ _ Nd B)) as (A1 & A2 & A3).
        split; [ exact (vld _ A1) | split; [ exact (nhb _ A2) | ] ]. intros j' d' n' o' I1 B1. exact (A3 _ _ _ _ I1 (bsE _ _ _ _ _ _ Nd B1)).
      + intros nb no H. apply evnE in H. destruct (C9 _ _ H) as (A1 & A2 & A3). split; [ refine (offE _ _ _ A1); auto | split; [ | refine (hdsE _ _ _ _ _ A3); auto ] ].
        intros b i X. rewrite jpE. exact (A2 b i X).
    - destruct K3 as (D1 & D2). split.
      + intros b o v Nd T L. apply tg in T; [ | exact Nd ]. apply ntv. exact (D1 _ _ _ Nd T L).
      + intros b o z i Nd Iz T L. apply tg in T; [ | exact Nd ]. exact (D2 _ _ _ _ Nd Iz T L).
    - destruct K5 as (A & B). split; [ | exact B ]. intros nb no H. apply evnE in H. exact (A _ _ H).
    - intros g z b v I0 S L. apply ntv. exact (K6 _ _ _ _ I0 S L).
    - intros b i W. rewrite lkE, hdE, wrE, jpE, evcE. destruct (d_w _ HD0 _ _ W) as (A & B). split; [ exact (nhb _ A) | exact B ].
    - intros b i W. destruct (d_k _ HD0 _ _ W) as (A & B). split; [ exact (nhb _ A) | exact B ].
    - pose proof (d_off _ HD0) as HO. assert (Gl : forall g b ch z, In g rest_globals11 -> Genv.find_symbol ge g = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z)
        by (intros g b ch z G S; exact (rc_glob _ _ _ _ RC _ _ G S ch z)).
      destruct HO as [ O1 O2 O3 O4 O5 O6 O7 O8 ]. constructor; try assumption.
      + intros g b S. exact (vld _ (O1 _ _ S)).
      + apply Ple_refl.
      + intros pool k S. destruct (O6 pool k S) as [ (o & Nd & T & E) | F ]; [ left; exists o; split; [ exact Nd | split; [ apply tg; assumption | exact E ] ] | right; exact F ].
      + intros bg b o S L. rewrite (Gl camera._gCamera _ _ _ ltac:(cbn; tauto) S) in L. destruct (O7 _ _ _ S L) as (A & B). split; [ exact (vld _ A) | exact B ].
      + intros P no so (b1 & S1 & L1) (b2 & S2 & L2). rewrite (Gl surface_load._sSurfaceNodePool _ _ _ ltac:(cbn; tauto) S1) in L1. rewrite (Gl surface_load._sSurfacePool _ _ _ ltac:(cbn; tauto) S2) in L2.
        destruct (O8 P no so (ex_intro _ b1 (conj S1 L1)) (ex_intro _ b2 (conj S2 L2))) as (A & B). split; [ exact (vld _ A) | exact B ].
  Qed.
  End MOVE.
  End AT.

  Theorem draw_root : Prg -> forall m v y z w t m' r, DrawStart m -> NDv ND v ->
    eval_funcall function_entry2 ge m (Internal RGN.f_geo_process_root) [v; y; z; w] t m' r ->
    DrawStart m' /\ rest_cells11 lp bm m m' /\ (forall ch i, Mem.load ch m' bm i = Mem.load ch m bm i) /\
    (PlatformKeep.plat_still lp m -> PlatformKeep.plat_still lp m') /\ Mem.unchanged_on (Q lp G_WG G_PG m SRt) m m'.
  Proof.
    intros HP m v y z w t m' r D N E. pose proof (root_call m D HP _ _ _ _ _ _ _ N E) as K. destruct (kept_rest m D _ K) as (A & B & C).
    split; [ exact (kept_start m D _ K) | split; [ exact A | split; [ exact B | split; [ exact C | exact (k_u _ _ K) ] ] ] ].
  Qed.
End START.
