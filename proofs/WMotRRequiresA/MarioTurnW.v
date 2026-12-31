(* MarioTurnW.v -- Mario's own turn (docs/mario-turn-plan.md): TurnRow.turn_nt at bhvMario, from the real code and one open fact, *)
(* mario_dry (MarioDryRow): the number execute_mario_action returns, on real calls, asks for no water particle.               *)
(* The proof is MarioEnd.mario_turn's, with MarioTail.JW beside its stage after bhv_mario_update.                                *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Events Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require level_update object_list_processor behavior_script behavior_data area surface_load mario camera spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve AGates SpawnInit MWFReal NoAImpliesNoFlyLinked HeightInvariant.
From SM64.Proofs Require OsDmaFloor.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FpuFloor ExtInert LidHold HoldFrame.
From SM64.Proofs.WMotRRequiresA Require AudioInv DmaContent ObjWorld ObjLoop ObjPhase ObjStep StepFree SurfXf BhvVM BhvStep ClearKeep SqrtIeee FfWorld ListRel.
From SM64.Proofs.WMotRRequiresA Require LidPlace LidUpd SlotUpd SlotMore CoinHold NonTerWalk NonTerTurn BuddyFit ObjLists TurnTab UnloadRows MarioRaw MarioTurn MarioRel MarioEnd MarioCou EmaCall TurnRow.
From SM64.Proofs.WMotRRequiresA Require MarioCopyOw MarioSpawn MarioCall MarioCouV MarioLoopJ MarioTail MarioDryRow SplashTurn BuddyRow SpawnerTurn WalkDone.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque CM.load.
Notation fr := SurfXf.fr.
Notation bhvM := behavior_data._bhvMario.
Set Default Timeout 120.
Ltac nxt MC := match type of MC with ?A -> _ => let h := fresh in assert (h : A); [ | specialize (MC h); clear h ] end.

Section W.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hdma : OsDmaFloor.os_dma_floor.
Hypothesis Hdma_anim : DmaContent.pi_dma_anim_read_spec.
Hypothesis Hsq : sqrtf_spec.
Hypothesis Hsqf : sqrtf_float.
Hypothesis SV : SqrtIeee.sqrtf_ieee.
Notation An := (@ClearKeep.Pobjc lp bm bc oc0 SafeB ClearKeep.pf_off).
Notation mario_dry := (MarioDryRow.mario_dry lp bm bc oc0 SafeB).

Section SYMS.
Variables pool la fl bpg gol gmo bco bcc bnp bsp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G object_list_processor._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G object_list_processor._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G object_list_processor._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc.
Hypothesis Snp : Genv.find_symbol G surface_load._sSurfaceNodePool = Some bnp.
Hypothesis Ssp : Genv.find_symbol G surface_load._sSurfacePool = Some bsp.
Hypothesis Hpf : MarioDryRow.PFB lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp.
Notation Xt := (MarioCopyOw.Xt lp).
Notation DA := MarioEnd.DA.
Notation HIT k0 := (MarioEnd.HIT pool k0).
Notation EN k0 := (MarioEnd.EN pool bcc k0).
Notation GHx k0 := (MarioEnd.GHx lp bm bc oc0 SafeB pool bcc k0).
Notation still k0 m := (LidPlace.bstill m pool (k0 * ObjWorld.OSZ)).
Notation QA PB no so k rs m0 := (MarioEnd.QA lp bm bc oc0 SafeB pool la bco bcc PB no so k rs m0).
Notation QB PB no so k m0 := (MarioEnd.QB lp bm bc oc0 SafeB pool la fl gol gmo bco bnp PB no so k m0).
Notation JW k := (MarioTail.JW lp bm bc oc0 SafeB bco pool bcc k).
Definition QBJ PB no so k m0 (m : mem) : Prop := QB PB no so k m0 m /\ JW k m.
Notation gs_clos := (MarioEnd.gs_clos lp bm bc oc0 SafeB pool la fl gol gmo bco bnp).
Notation mario_word := (MarioEnd.mario_word lp pool).
Notation cam_some := (MarioEnd.cam_some lp bm bc oc0 SafeB pool la fl gol gmo bco bnp).
Notation own_own := (MarioEnd.own_own lp pool).
Notation own_cu := (MarioEnd.own_cu lp pool bcc Hcc).
Notation bcc_np := (MarioEnd.bcc_np lp pool bcc Hp Hcc).
Notation vm_32 := (MarioEnd.vm_32 lp pool bcc).
Notation MARIOS := ObjWorld.MARIOS.
Notation Hbm_sym := Hbm.
Notation Hbc_sym := Hbc.
Notation Hema := (MarioLoopJ.Hema lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf SV pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp).
Notation Hemb := (MarioLoopJ.Hemb lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf SV pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp).
Lemma ne_co : bco <> pool.
Proof using Hp Hco. intros N. pose proof Hco as S. rewrite N in S. pose proof (Genv.genv_vars_inj G _ _ Hp S) as E. discriminate E. Qed.

Theorem turn_syms : forall k m m', Xt m -> NonTerWalk.FS lp bm bc oc0 SafeB pool la HoldFrame.Sn0 m -> NonTerWalk.at_turn lp pool la m 0 k bhvM -> NonTerWalk.cou lp m m' ->
  An m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth 0 rs []).
Proof using All.
  intros k m0 m' XT0 (HA & H) T (t & vr & Ev). destruct (MarioEnd.gs_start lp bm bc oc0 SafeB pool la fl gol gmo bco bnp bsp Hp Hl Hf Hgl Hmo Hco Snp Ssp k m0 HA H T) as (PB & no & so & rs & Gl & Hk & Q & D & Vm).
  destruct (gs_clos _ _ _ _ rs m0 Q) as (Vr & N0 & PBv). pose proof Q as [_ _ _ _ Rx _ Gx _ _ _ Bx _ Sx].
  destruct (BhvStep.vm_ok_Vo lp pool (k * ObjWorld.OSZ) m0 k eq_refl Vm) as (st & Hst & HV). destruct (mario_word m0 k Rx) as (bM & o0 & SM & L0).
  assert (Es : BhvVM.v_s st = MARIOS).
  { destruct HV as ((b & Sb & Lb) & _). change (Mem.load Mint32 m0 pool (k * ObjWorld.OSZ + 460) = Some (Vptr b (Ptrofs.repr (4 * Z.of_nat (BhvVM.v_i st))))) in Lb. rewrite L0 in Lb. injection Lb as <- _.
    exact (Genv.genv_vars_inj G _ _ Sb SM). }
  assert (Own : forall (C : Z -> Prop) F a b, CoinHold.ownr lp pool k F -> (forall q, C (q - k * ObjWorld.OSZ) -> ~ F pool q) -> fr F a b -> LidUpd.KDg pool k C a b).
  { intros C F a b _ N R ch d v W L. apply (SurfXf.fr_keep _ _ _ _ _ _ _ R L). intros i Hi. apply N. exact (W (i - k * ObjWorld.OSZ) ltac:(lia)). }
  assert (HIt : forall a b, LidUpd.KDg pool k (fun d => 504 <= d < 512) a b -> HIT k m0 a -> HIT k m0 b).
  { intros a b K [A | (A & B)]; [ left; intros ch d v W L; exact (K ch d v W (A ch d v W L)) | right; split; (apply K; [ cbn [size_chunk]; intros; lia | assumption ]) ]. }
  (* a step of the frame or of the script's words *)
  assert (Aow : forall F a b, CoinHold.ownr lp pool k F -> (forall q, DA (q - k * ObjWorld.OSZ) -> ~ F pool q) -> (still k a -> still k b) -> (HIT k m0 a -> HIT k m0 b) -> (forall b z, F b z -> EN k b z) -> fr F a b -> (GHx k m0 a -> GHx k m0 b) ->
    QA PB no so k rs m0 a -> QA PB no so k rs m0 b).
  { intros F a b O N S Hh FE R Gh (A & B & C & D1 & E1). split; [ | exact (conj (S B) (conj (Hh C) (conj (SurfXf.fr_trans _ _ _ _ D1 (SurfXf.fr_impl _ _ _ _ (fun b1 z _ => FE b1 z) R)) (Gh E1)))) ].
    refine (MarioRel.ls_own lp pool la bco PB no so Hp Hl Hco Gl k rs m0 Vr N0 PBv DA F a b O N _ R A). intros q Hq. apply N. unfold DA. lia. }
  assert (Bow : forall F a b, CoinHold.ownr lp pool k F -> (forall q, MarioRel.DL (q - k * ObjWorld.OSZ) -> ~ F pool q) -> fr F a b -> QB PB no so k m0 a -> QB PB no so k m0 b).
  { intros F a b O N R (rs1 & g & Q1 & C1 & N1 & L1). destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). exists rs1, g. split; [ exact Q1 | split; [ exact C1 | split; [ exact N1 | ] ] ].
    refine (MarioRel.ls_own lp pool la bco PB no so Hp Hl Hco Gl k rs1 g Vr1 N01 PBv1 MarioRel.DL F a b O N _ R L1). intros q Hq. apply N. unfold MarioRel.DL. lia. }
  assert (Off : forall (C D1 : Z -> Prop) q, (forall d, C d -> ~ D1 d) -> C (q - k * ObjWorld.OSZ) -> ~ SlotUpd.Rgs pool k D1 pool q) by (intros C D1 q N Cq (_ & X); exact (N _ Cq X)).
  assert (Ocu : forall (C : Z -> Prop) q, (forall d, C d -> ~ 460 <= d < 502) -> C (q - k * ObjWorld.OSZ) -> ~ SlotUpd.CU pool bcc k pool q)
    by (intros C q N Cq [E | (_ & X)]; [ exact (bcc_np (eq_sym E)) | exact (N _ Cq X) ]).
  assert (Stl : forall F a b, CoinHold.ownr lp pool k F -> (forall q, 140 <= q - k * ObjWorld.OSZ < 144 -> ~ F pool q) -> fr F a b -> still k a -> still k b).
  { intros F a b O N R. eapply LidUpd.bst_kd; [ exact (Own (fun d => 140 <= d < 144) F a b O N R) | intros d X; exact X ]. }
  assert (Oprg : CoinHold.ownr lp pool k (SlotUpd.PRg pool k)) by (apply own_own; intros; lia).
  assert (Oini : CoinHold.ownr lp pool k (MarioCou.INI pool k)) by (apply own_own; intros; lia).
  pose proof (MarioCouV.mario_couv lp H12 Hsq pool bco bcc Hp Hco Hcc k Hk (QA PB no so k rs m0) (QB PB no so k m0) (QBJ PB no so k m0)) as MC.
  nxt MC. { intros a b Uk. pose proof (SlotUpd.pfk_cu lp pool bcc k a b Uk) as Rk. pose proof (SlotUpd.cuk_cu pool bcc k a b Rk) as R.
    assert (Ik : forall b0 z, SlotUpd.CUk pool bcc k b0 z -> SlotUpd.CU pool bcc k b0 z) by (intros b0 z [E | (E & X)]; [ left; exact E | right; split; [ exact E | lia ] ]).
    apply (Aow _ a b (fun b0 q X => own_cu k b0 q (Ik b0 q X))); [ intros q Dq X; refine (Ocu DA q _ Dq (Ik _ _ X)); unfold DA; intros; lia | | | intros b0 z [E | (E & X)]; [ left; exact E | right; split; [ exact E | cbv beta in X |- *; lia ] ] | exact Rk
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_cu lp bm bc oc0 SafeB pool bcc k s0 m0 a b Uk X) ] ] ].
    + apply (Stl _ a b (own_cu k)); [ intros q; apply (Ocu (fun d => 140 <= d < 144)); intros; lia | exact R ].
    + apply HIt. apply (Own _ _ a b (own_cu k)); [ intros q; apply (Ocu (fun d => 504 <= d < 512)); intros; lia | exact R ]. }
  nxt MC. { intros s1 w a b Is1 Es1 W1 Io R S. apply (Aow _ a b Oini); [ intros q; apply Off; unfold DA; intros; lia | exact S | | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_ini lp bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hcc Hk s0 m0 Es0 I0 s1 w a b Is1 Es1 W1 Io X) ] ] ].
    apply HIt. apply (Own _ _ a b Oini); [ intros q; apply (Off (fun d => 504 <= d < 512)); intros; lia | exact R ]. }
  nxt MC. { intros a a1 a2 S1 S2. set (HB := SlotUpd.Rgs pool k (fun d => 504 <= d < 512)).
    assert (R : fr HB a a2).
    { apply (SurfXf.fr_trans _ a a1 a2); [ apply (SurfXf.fr_store _ _ _ _ _ _ _ S1) | apply (SurfXf.fr_store _ _ _ _ _ _ _ S2) ]; cbn [size_chunk]; intros q Hq; (split; [ reflexivity | lia ]). }
    assert (O : CoinHold.ownr lp pool k HB) by (apply own_own; intros; lia).
    apply (Aow HB a a2 O); [ intros q; apply Off; unfold DA; intros; lia | apply (Stl HB a a2 O); [ intros q; apply (Off (fun d => 140 <= d < 144)); intros; lia | exact R ] | | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
      | intros (s0 & I0 & Es0 & X); exists s0; split; [ exact I0 | split; [ exact Es0 | exact (EmaCall.gh_hb lp bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hk s0 m0 Es0 I0 a a1 a2 S1 S2 X) ] ] ].
    intros _. right. split; [ rewrite (Mem.load_store_other _ _ _ _ _ _ S2) by (right; left; cbn [size_chunk]; lia); exact (Mem.load_store_same _ _ _ _ _ _ S1) | exact (Mem.load_store_same _ _ _ _ _ _ S2) ]. }
  nxt MC. { intros a (A & _). exact (proj2 A). }
  assert (Wc : forall a b, fr (SlotUpd.CU pool bcc k) a b -> QB PB no so k m0 a -> QB PB no so k m0 b).
  { intros a b R. apply (Bow _ a b (own_cu k)); [ intros q; apply Ocu; unfold MarioRel.DL; intros; lia | exact R ]. }
  nxt MC. { exact Wc. }
  assert (Wn : forall a b b0, ~ Mem.valid_block a b0 -> fr (fun b' _ => b' = b0) a b -> QB PB no so k m0 a -> QB PB no so k m0 b).
  { intros a b b0 Nv R (rs1 & g & Q1 & C1 & N1 & L1). destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). exists rs1, g. split; [ exact Q1 | split; [ exact C1 | split; [ exact N1 | ] ] ].
    exact (MarioRel.ls_new lp pool la bco PB no so Hp Hl Hco Gl k rs1 g N01 PBv1 MarioRel.DL b0 a b Nv R L1). }
  nxt MC. { exact Wn. }
  nxt MC. { intros a (rs1 & g & _ & _ & _ & L1). exact (proj2 L1). }
  nxt MC. { intros a (rs1 & g & Q1 & _ & _ & L1) id b Sb. destruct (gs_clos _ _ _ _ rs1 g Q1) as (_ & N01 & _).
    exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) (Ple_trans _ _ _ N01 (MarioRel.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)))). }
  nxt MC. { intros a [(A & _) | (rs1 & g & _ & _ & _ & A)]; exact (MarioRel.l_p _ _ _ _ _ _ _ _ _ _ _ (proj1 A)). }
  assert (Up : forall a t1 a1 v1, QA PB no so k rs m0 a -> eval_funcall function_entry2 G a (Internal object_list_processor.f_bhv_mario_update) [] t1 a1 v1 -> QB PB no so k m0 a1 /\ MarioEnd.VMK pool bcc k a a1).
  { intros a t1 a1 v1 A E1. exact (MarioEnd.upd_stage lp H12 Hsq bm bc oc0 SafeB Hbm pool la fl bpg gol gmo bco bcc bnp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Xt Hema Hemb PB no so k rs m0 Gl Hk HA H Q XT0 a A t1 a1 v1 E1). }
  nxt MC. { intros a t1 a1 v1 A E1. exact (match Up a t1 a1 v1 A E1 with conj X Y => conj X (fun s Is V => vm_32 k a a1 s Is Y V) end). }
  nxt MC. { intros a b R (B & J). split; [ exact (Wc a b (SlotUpd.pf_cu lp pool bcc k a b R) B) | exact (MarioTail.jw_pfr lp bm bc oc0 SafeB bco pool bcc k Hco Hp Hcc a b R J) ]. }
  nxt MC. { intros a b b0 Nv R (B & J). split; [ exact (Wn a b b0 Nv R B) | exact (MarioTail.jw_new lp bm bc oc0 SafeB bco pool bcc k Hco Hp Hcc a b b0 Nv R J) ]. }
  nxt MC. { intros a B. exact (proj1 B). }
  nxt MC. { intros a t1 a1 v1 s A Is Es9 Ei9 Vs E1. split; [ exact (proj1 (Up a t1 a1 v1 A E1)) | ].
    assert (K460 : Mem.load Mint32 a pool (k * ObjWorld.OSZ + 460) = Mem.load Mint32 m0 pool (k * ObjWorld.OSZ + 460)).
    { rewrite L0. destruct A as (_ & _ & _ & Fe & _). apply (SurfXf.fr_keep _ _ _ _ _ _ _ Fe L0). cbn [size_chunk]. intros i Hi [E | (_ & X)]; [ exact (bcc_np (eq_sym E)) | cbv beta in X; lia ]. }
    assert (RV : MarioCopyOw.RVK lp bm bc oc0 SafeB pool bcc k m0 a) by exact (MarioCall.rvk_call lp bm bc oc0 SafeB pool bcc k m0 a s st Is Es9 Ei9 Vs Hst Es HV K460).
    assert (CA : MarioEnd.CALL lp bm bc oc0 SafeB pool la fl gol gmo bco bcc bnp Xt PB no so k rs m0 a) by exact (conj HA (conj H (conj Gl (conj Q (conj A XT0))))).
    destruct (MarioLoopJ.upd_js lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hls Hdma Hdma_anim Hsq Hsqf SV pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl Hf Hb Hgl Hmo Hco Hcc Snp Ssp Hpf
      PB no so k rs m0 a s CA (ex_intro _ s (conj eq_refl Is)) Es9 Vs RV t1 a1 v1 E1) as (s0 & nb & (I0 & E0) & (N & C & _ & GJ)).
    exists s0, nb. exact (conj I0 (conj E0 (conj N (conj C GJ)))). }
  specialize (MC m0 t m' vr st Ev Hst Es HV (SlotUpd.bw_o _ _ _ _ _ Bx)).
  nxt MC. { intros id b Sb. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Sb) N0). }
  assert (Xk : EmaCall.XK lp Vundef pool k m0).
  { intros la1 rs1 S1 R1. rewrite Hl in S1. injection S1 as <-. rewrite Vr in R1. injection R1 as <-.
    apply in_concat. exists (nth 0 rs []). split; [ apply nth_In; destruct rs; [ destruct (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) | cbn [List.length]; lia ] | exact (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q) ]. }
  assert (N9 : StepFree.nr9 G m0) by exact (HoldFrame.s1_nr9 lp pool la Hp Hl m0 (proj2 (proj2 (proj1 (MarioRaw.gs_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q))))).
  nxt MC. { intros a R _ Pm. split.
    + apply (Aow _ m0 a Oprg); [ intros q; apply Off; unfold DA; intros; lia | apply (Stl _ m0 a Oprg); [ intros q; apply (Off (fun d => 140 <= d < 144)); intros; lia | exact R ]
        | apply HIt; apply (Own _ _ m0 a Oprg); [ intros q; apply (Off (fun d => 504 <= d < 512)); intros; lia | exact R ] | intros b0 z (E & X); right; split; [ exact E | cbv beta in X |- *; lia ] | exact R
        | intros _; exists st; split; [ exact Hst | split; [ exact Es | exact (EmaCall.gh_pre lp H12 bm bc oc0 SafeB Hbm_sym Hbc_sym pool bcc k Hp Hk st m0 Es Hst a HA HV Xk Pm) ] ] | ].
      split; [ exact (MarioRel.ls_0 lp pool la bco PB no so k rs m0 Vr DA Gx D Bx) | split; [ exact Sx | split; [ left; intros ch d v _ L; exact L | split; [ apply SurfXf.fr_refl | ] ] ] ].
      exists st. split; [ exact Hst | split; [ exact Es | exact (EmaCall.gh_0 lp bm bc oc0 SafeB pool bcc k st m0 HA HV Xk) ] ].
    + split. { apply (Bow _ m0 a Oprg); [ intros q; apply Off; unfold MarioRel.DL; intros; lia | exact R | ].
      exists rs, m0. split; [ exact Q | split; [ intros v E; exact E | split; [ apply Ple_refl | exact (MarioRel.ls_0 lp pool la bco PB no so k rs m0 Vr MarioRel.DL Gx D Bx) ] ] ]. }
      refine (MarioTail.jw_pre lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k Hco Hp Hcc Hk m0 a st Hst Es HA HV (conj Xk N9) (proj1 R) _ Pm).
      apply (SurfXf.fr_keep _ _ _ _ _ _ _ R (SlotUpd.bw_o _ _ _ _ _ Bx)). intros i _ (E & _). exact (ne_co E). }
  destruct MC as (st' & bF & le & m3 & t3 & le3 & m6 & out & Ist' & Es' & ((rs1 & g & Q1 & C1 & N1 & L1) & J3) & HV' & XT & NF & RF & Xe & PV).
    destruct (gs_clos _ _ _ _ rs1 g Q1) as (Vr1 & N01 & PBv1). pose proof Q1 as [_ _ _ _ Rx1 _ _ _ _ _ _ _ Sx1]. pose proof (MarioRel.l_n _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)) as N3.
    assert (V3 : Mem.valid_block m3 pool) by exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) (Ple_trans _ _ _ N01 N3)).
    assert (S3 : still k m3) by (eapply LidUpd.bst_kd; [ exact (MarioRel.l_d _ _ _ _ _ _ _ _ _ _ _ (proj1 L1)) | intros d X; left; exact X | exact Sx1 ]).
    pose proof (SlotMore.tail_cells lp H12 Hsq pool bco bcc Hp Hco Hcc k Hk le m3 t3 le3 m6 out (SlotUpd.bw_o _ _ _ _ _ (proj2 L1)) V3 S3 XT) as R6.
    assert (Oq : CoinHold.ownr lp pool k (SlotMore.TQr lp pool k)).
    { intros b q [(E & X) | (id & I & S)]; [ left; split; [ exact E | unfold SlotMore.Tq in X; lia ] | right; exists id; split; [ right; apply in_or_app; left; exact I | exact S ] ]. }
    assert (Nq : forall q, SlotMore.TQr lp pool k pool q -> SlotMore.Tq (q - k * ObjWorld.OSZ)).
    { intros q [(_ & X) | (id & I & S)]; [ exact X | exfalso ]. pose proof (Genv.genv_vars_inj G _ _ S Hp) as E. subst id. destruct I as [E | [E | []]]; discriminate E. }
    pose proof (MarioRel.lc_own lp pool la PB no so Hp Hl Gl k rs1 g Vr1 N01 PBv1 MarioRel.DL _ m3 m6 Oq ltac:(intros q X Y; apply Nq in Y; unfold MarioRel.DL in X; unfold SlotMore.Tq in Y; lia) R6 (proj1 L1)) as L6.
    pose proof (MarioRel.l_n _ _ _ _ _ _ _ _ _ _ _ L6) as N6.
    assert (NG : forall id b, Genv.find_symbol G id = Some b -> b <> bF) by (intros id b S ->; exact (NF (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0))).
    assert (NC : forall b w, gl G g Mint32 camera._gCamera 0 = Some (Vptr b w) -> b <> bF).
    { intros b w E ->. destruct (cam_some _ _ _ _ rs m0 Q) as (v & E0). pose proof (C1 v E0) as E1. rewrite E in E1. injection E1 as <-.
      exact (NF (MarioRaw.g_cv lp bm bc oc0 SafeB pool la fl gol gmo bco PB bnp no so k rs m0 Q bF w E0)). }
    pose proof (MarioRel.hk_free lp pool la PB no so Hp Hl Gl k rs1 g N01 bF m6 m' NG NC RF N6 (MarioRel.l_k _ _ _ _ _ _ _ _ _ _ _ L6)) as K7.
    pose proof (MarioRel.lc_free lp pool la PB no so Hp Hl k rs1 g MarioRel.DL m0 bF m6 m' N0 PBv N1 NF RF K7 L6) as L7.
  pose proof (MarioTail.jw_tail lp H12 Hsq bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 bco pool bcc k Hco Hp Hcc Hk m3 st' le t3 le3 m6 out J3 Ist' Es' HV' Xe XT) as A6.
  split.
  - pose proof HA as ((_ & _ & HM) & Ph & _). pose proof Ph as (_ & _ & _ & (_ & (d & FWF) & _) & _).
    apply (MarioTail.pobj_free lp bm bc oc0 SafeB Hbm Hbc m6 m' bF A6); [ exact (PV _ (FfWorld.ff_HC _ _ _ _ FWF) (FfWorld.ff_HS _ _ _ _ FWF)) | | exact RF ].
    intros S. exact (NF (mwf_real_safe_valid lp bm bc oc0 SafeB m0 HM _ S)).
  - destruct (proj1 (proj2 (MarioRel.l_r _ _ _ _ _ _ _ _ _ _ _ L7)) pool la rs1 Hp Hl Vr1) as (rs' & R' & I').
    exists rs'. split; [ exact R' | ]. exact (I' 0%nat k ltac:(discriminate) (MarioRaw.gs_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q1)).
Qed.
End SYMS.

(* TurnRow.turn_nt at bhvMario, ring 0; the scan of the symbols is EmaRow.mario_turn_real's *)
Theorem mario_turn_nt : mario_dry -> TurnRow.at_syms lp (fun pool la => forall k m m', NonTerWalk.FS lp bm bc oc0 SafeB pool la (NonTerWalk.si 0) m -> NonTerWalk.at_turn lp pool la m 0 k bhvM -> NonTerWalk.cou lp m m' ->
  An m' /\ exists rs, ObjWorld.rings m' pool la = Some rs /\ In k (nth 0 rs [])).
Proof using All.
  intros Dry pool la Hp Hl k m m' FS0 T C. pose proof (NonTerWalk.an_ow lp bm bc oc0 SafeB m (proj1 FS0)) as (p1 & l1 & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & _ & _ & W).
  assert (X : MarioCopyOw.Xt lp m) by exact (proj1 (proj2 (ObjWorld.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ W))).
  destruct (ObjWorld.ow_spool _ _ _ _ _ _ _ _ _ _ _ _ W) as (PB & no & so & Np & (bsp & Ssp & L1) & (bnp & Snp & L2) & _).
  destruct (BuddyFit.sym_ex lp object_list_processor.prog object_list_processor._gCurrentObject (ObjPhase.LO_olp lp H12) ltac:(vm_compute; reflexivity)) as (bco & Hco).
  destruct (BuddyFit.sym_ex lp behavior_script.prog behavior_script._gCurBhvCommand (linked12_LO_behavior_script lp H12) ltac:(vm_compute; reflexivity)) as (bcc & Hcc).
  destruct (BuddyFit.sym_ex lp UnloadRows.SO.prog area._gObjParentGraphNode (linked12_LO_spawn_object lp H12) ltac:(vm_compute; reflexivity)) as (bpg & Hb).
  exact (turn_syms pool la fl bpg gol gmo bco bcc bnp bsp Hp Hl S3 Hb S4 S5 Hco Hcc Snp Ssp (Dry pool la fl gol gmo bco bcc bnp Hp Hl S3 S4 S5 Hco Hcc Snp) k m m' X FS0 T C).
Qed.

(* turns_nt from mario_dry and the theorems for MarioDryRow.done_turns *)
(* a turn script without a theorem here (box, lid) runs in no non-terrain ring *)
Lemma nt_done : forallb (fun L => forallb (fun id => existsb (Pos.eqb id) MarioDryRow.done_turns || negb (existsb (Pos.eqb id) (NonTerWalk.scripts L))) TurnTab.turn_scripts) ObjLists.nt_rings = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mario_ring : forallb (fun L => implb (existsb (Pos.eqb bhvM) (NonTerWalk.scripts L)) (Nat.eqb L 0)) ObjLists.nt_rings = true.
Proof. vm_compute. reflexivity. Qed.
Theorem turns_nt_of : mario_dry -> TurnRow.turns_nt lp bm bc oc0 SafeB.
Proof using All.
  intros Dry pool la Hp Hl L k id m m' HL Hi F T C. destruct (in_dec Pos.eq_dec id MarioDryRow.done_turns) as [D | N]; [ | exfalso ].
  2: { pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) nt_done L HL) id Hi) as Q. cbv beta in Q. apply orb_prop in Q as [Q | Q].
       - apply existsb_exists in Q as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x. exact (N Ix).
       - assert (E : existsb (Pos.eqb id) (NonTerWalk.scripts L) = true) by (apply existsb_exists; exists id; split; [ exact (proj1 (proj2 (proj2 T))) | apply Pos.eqb_refl ]).
         rewrite E in Q. discriminate Q. }
  destruct D as [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]; [ | exact (SplashTurn.splash_turn_nt lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la Hp Hl L k m m' HL F T C)
    | exact (BuddyRow.buddy_turn_nt lp H12 (SqrtIeee.sqrtf_ieee_value SV) Hsq bm bc oc0 SafeB Hsyms Hbm Hbc pool la Hp Hl L k m m' HL F T C)
    | exact (SpawnerTurn.spawner_turn_nt lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la Hp Hl L k m m' HL F T C)
    | exact (WalkDone.walk_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la Hp Hl L k m m' HL F T C)
    | exact (WalkDone.pole_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la Hp Hl L k m m' HL F T C)
    | exact (WalkDone.cap_turn lp H12 bm bc oc0 SafeB Hsyms Hbm Hbc Hoc0 Hsq pool la Hp Hl L k m m' HL F T C) ].
  pose proof (proj1 (forallb_forall _ _) mario_ring L HL) as Q. cbv beta in Q. destruct T as (T1 & T2 & T3 & T4).
  assert (E : existsb (Pos.eqb bhvM) (NonTerWalk.scripts L) = true) by (apply existsb_exists; exists bhvM; split; [ exact T3 | apply Pos.eqb_refl ]).
  rewrite E in Q. apply Nat.eqb_eq in Q. subst L. exact (mario_turn_nt Dry pool la Hp Hl k m m' F (conj T1 (conj T2 (conj T3 T4))) C).
Qed.
End W.
