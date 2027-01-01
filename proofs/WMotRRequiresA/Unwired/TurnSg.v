(* TurnSg.v (unwired: for the drawing walk, docs/drawing-plan.md section 7) -- one object's whole turn (cur_obj_update) keeps SlotGfx.SG,      *)
(* INFO_OK and gMarioObject's value: ScriptHold's carried predicate, for every script whose natives okn accepts.                                *)
(*   okn       a native is an own-slot body (SlotGfxTab.tab_d) or, in a script that spawns, one of SgWalk's two layers or PartInfo.gdone       *)
(*   sg_left   the calm scripts that do not pass, with the native that stops them                                                            *)
(*   sg_carry .car for CQ, for a script that passes and has no SPAWN_CHILD                                                        *)
From Coq Require Import ZArith List Lia Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Ctypesdefs Clight ClightBigstep.
From SM64.Generated Require object_list_processor area object_helpers behavior_script.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn TabDef LinkWalk SpawnWalk SpawnHold.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ScriptHold ObjLists OtherTab BhvVM FloorList SurfXf OtherKeep BoxLoad BoxHold.
From SM64.Proofs.WMotRRequiresA.Unwired Require ModelIds SlotGfx SlotGfxTab PrevNull SgWalk PartInfo.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Set Default Timeout 60.
Module SCH := ScriptHold.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module SX := SlotGfx.
Module SG := SgWalk.
Module PI := PartInfo.
Module BV := BhvVM.

(* ---- 1. the check ---- *)
Definition opq (S0 : ident) (op : Z) (st : BV.vst) : bool := Pos.eqb (BV.v_s st) S0 && match BV.word_at S0 (BV.v_i st) with Some w => Z.shiftr w 24 =? op | None => false end.
Definition nat_at (S0 : ident) (st : BV.vst) : list ident := if opq S0 12 st then match nth_error (BV.words S0) (BV.v_i st + 1) with Some (Init_addrof f _) => [f] | _ => [] end else [].
Definition nats_t (tab : list BV.vst) (S0 : ident) : list ident := nodup Pos.eq_dec (flat_map (nat_at S0) tab).
Definition nats (S0 : ident) : list ident := nats_t BV.vm_tab S0.
Definition nil_b (A : Type) (l : list A) : bool := match l with [] => true | _ => false end.
Definition in_x2 (f : ident) : bool := existsb (fun c => Pos.eqb (fst (fst c)) f && nil_b _ (snd c)) SG.X2.
Definition in_t1 (f : ident) : bool := match a_find f (SG.tofS [] SG.T1) with Some [] => true | _ => false end.
Definition in_d (f : ident) : bool := existsb (fun c : s_cand => Pos.eqb (fst (fst c)) f && nil_b _ (snd c)) SlotGfxTab.tab_d.
Definition in_g (f : ident) : bool := existsb (fun c : ident * nat => Pos.eqb (fst c) f && Nat.eqb (snd c) 0) PI.gdone.
Definition okn (S0 f : ident) : bool := in_d f || (SCH.need_sp S0 && negb (SCH.spk S0) && (in_x2 f || in_t1 f || in_g f)).
Definition sg_ok_t (tab : list BV.vst) (S0 : ident) : bool := forallb (okn S0) (nats_t tab S0) && negb (existsb (opq S0 28) tab).
Notation sg_ok := (sg_ok_t BV.vm_tab).
Definition scrs : list ident := filter (fun s => SCH.scr_chk s && ObjSelf.mem_i s ObjLists.calm) (nodup Pos.eq_dec (map BV.v_s BV.vm_tab)).
Definition left_ : list (string * list string) := flat_map (fun s => if sg_ok s then [] else [(string_of_ident s, map string_of_ident (filter (fun f => negb (okn s f)) (nats s)))]) scrs.
Lemma sg_left : (List.length scrs, left_) = (61%nat,
  [("bhvHiddenRedCoinStar", ["bhv_hidden_red_coin_star_loop"; "bhv_hidden_red_coin_star_init"]); ("bhvPoleGrabbing", ["bhv_pole_base_loop"]);
   ("bhvFireParticleSpawner", ["bhv_flame_mario_loop"]); ("bhvSparkleSpawn", ["bhv_sparkle_spawn_loop"]); ("bhvSmallParticle", ["bhv_particle_loop"]); ("bhvCannon", ["bhv_cannon_base_loop"]);
   ("bhvWaterSplash", ["bhv_water_splash_spawn_droplets"]); ("bhvMistParticleSpawner", [])]%string).
Proof.
vm_compute. reflexivity. Qed.
Lemma nil_ok : forall A l, nil_b A l = true -> l = [].
Proof. intros A [|]; [ reflexivity | discriminate ]. Qed.
Lemma d_in : forall f, in_d f = true -> exists i, In (f, i, []) SlotGfxTab.tab_d.
Proof. intros f H. apply existsb_exists in H as (((g & i) & ks) & I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. apply nil_ok in E2. subst. exists i. exact I. Qed.
Lemma x_in : forall f, in_x2 f = true -> exists i, In (f, i, []) SG.X2.
Proof. intros f H. apply existsb_exists in H as (((g & i) & ks) & I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. apply nil_ok in E2. subst. exists i. exact I. Qed.
Lemma t_in : forall f, in_t1 f = true -> a_find f (SG.tofS [] SG.T1) = Some [].
Proof. intros f H. unfold in_t1 in H. destruct (a_find f (SG.tofS [] SG.T1)) as [[|]|]; [ reflexivity | discriminate H | discriminate H ]. Qed.
Lemma g_in : forall f, in_g f = true -> In (f, 0%nat) PI.gdone.
Proof. intros f H. apply existsb_exists in H as ((g & n) & I & E). cbn [fst snd] in E. apply andb_prop in E as (E1 & E2). apply Pos.eqb_eq in E1. apply Nat.eqb_eq in E2. subst. exact I. Qed.
Lemma op_at : forall S0 op st w, BV.v_s st = S0 -> BV.word_at S0 (BV.v_i st) = Some w -> Z.shiftr w 24 = op -> opq S0 op st = true.
Proof. intros S0 op st w E W O. unfold opq. rewrite E, W, O, Pos.eqb_refl, Z.eqb_refl. reflexivity. Qed.
Lemma nats_in : forall tab S0 st w f o, In st tab -> BV.v_s st = S0 -> BV.word_at S0 (BV.v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (BV.words S0) (BV.v_i st + 1) = Some (Init_addrof f o) -> In f (nats_t tab S0).
Proof.
  intros tab S0 st w f o I E W O A. unfold nats_t. apply (proj2 (nodup_In Pos.eq_dec _ f)). apply (proj2 (in_flat_map (nat_at S0) tab f)). exists st. split; [ exact I | ].
  assert (X : nat_at S0 st = [f]) by (unfold nat_at; rewrite (op_at S0 12 st w E W O); rewrite A; reflexivity). rewrite X. left. reflexivity.
Qed.

(* ---- 2. what the loop's own writes leave alone ---- *)
Definition KL : list ident := [SX.LGN; SX.LGT; OLP._gMarioObject] ++ map fst PI.infos.
Lemma kl_chk : forallb (fun g => negb (existsb (Pos.eqb g) (OLP._gObjectPool :: SCH.BS._gCurBhvCommand :: SCH.QG)) && negb (mem_i g allow_n)) KL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma kl_ne : forall g x, In g KL -> In x (OLP._gObjectPool :: SCH.BS._gCurBhvCommand :: SCH.QG) -> g <> x.
Proof.
  intros g x I J ->. pose proof (proj1 (forallb_forall _ _) kl_chk x I) as C. cbv beta in C. apply andb_prop in C as (C & _). apply negb_true_iff in C.
  rewrite (proj2 (existsb_exists _ _)) in C; [ discriminate C | ]. exists x. exact (conj J (Pos.eqb_refl x)).
Qed.
Lemma kl_na : forall g, In g KL -> mem_i g allow_n = false.
Proof. intros g I. pose proof (proj1 (forallb_forall _ _) kl_chk g I) as C. cbv beta in C. apply andb_prop in C as (_ & C). apply negb_true_iff. exact C. Qed.
Lemma kl_info : forall g z, In (g, z) PI.infos -> In g KL.
Proof. intros g z I. unfold KL. apply in_or_app. right. exact (in_map fst _ _ I). Qed.

Section T.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol bco gmo ln tb PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Hco : Genv.find_symbol G object_helpers._gCurrentObject = Some bco.
Hypothesis Sn : Genv.find_symbol G SX.LGN = Some ln.
Hypothesis St : Genv.find_symbol G SX.LGT = Some tb.
Variables (km : Z).
Hypothesis Rkm : 0 <= km < OW.NSLOT.
Definition CQ (m : mem) : Prop := Ple (Genv.genv_next G) (Mem.nextblock m) /\ Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool km) /\ PI.INFO_OK lp m /\ SX.SG G m.
Definition kept (m m' : mem) : Prop := (forall g b ch z, In g KL -> Genv.find_symbol G g = Some b -> Mem.load ch m' b z = Mem.load ch m b z)
  /\ forall k d, 0 <= k < OW.NSLOT -> d = 16 \/ d = 20 \/ d = 108 -> SX.same m m' pool (k * OW.OSZ + d).
Lemma cq_kept : forall m m', Ple (Mem.nextblock m) (Mem.nextblock m') -> kept m m' -> CQ m -> CQ m'.
Proof.
  intros m m' N (Kg & Kp) (A & B & C & D). split; [ exact (Ple_trans _ _ _ A N) | split; [ | split ] ].
  - rewrite (Kg OLP._gMarioObject gmo Mint32 0 ltac:(do 2 right; left; reflexivity) Hmo). exact B.
  - intros g z b I S. rewrite (Kg g b Mint8unsigned 2 (kl_info g z I) S). exact (C g z b I S).
  - refine (SX.sg_keep G m m' _ _ _ _ D).
    + intros b S. exact (Kg SX.LGN b Mint32 0 (or_introl eq_refl) S).
    + intros b z S _. exact (Kg SX.LGT b Mint32 _ (or_intror (or_introl eq_refl)) S).
    + intros b S. exact (Kg OLP._gMarioObject b Mint32 0 ltac:(do 2 right; left; reflexivity) S).
    + intros p k d S Hk Hd. change (Genv.find_symbol G OLP._gObjectPool = Some p) in S. rewrite Hp in S. injection S as <-. exact (Kp k d Hk Hd).
Qed.
Lemma vg : forall m g b, CQ m -> Genv.find_symbol G g = Some b -> Mem.valid_block m b.
Proof. intros m g b (A & _) S. exact (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) A). Qed.

Section SLOT.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
Hypothesis Nkm : km <> k0.
Variable m0 : mem.
Hypothesis N0 : Ple (Genv.genv_next G) (Mem.nextblock m0).
Lemma qfr_ok : forall bcc, Genv.find_symbol G SCH.BS._gCurBhvCommand = Some bcc -> forall m m', SurfXf.fr (SCH.QR lp pool bcc k0 m0) m m' -> CQ m -> CQ m'.
Proof.
  intros bcc Scc m m' (N & U) Q. apply (cq_kept m m' N); [ | exact Q ]. split.
  - intros g b ch z I S. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (vg m g b Q S)). intros i _. split; [ exact (vg m g b Q S) | ].
    pose proof (kl_ne g) as Ne. assert (Nb : forall x b', In x (OLP._gObjectPool :: SCH.BS._gCurBhvCommand :: SCH.QG) -> Genv.find_symbol G x = Some b' -> b <> b')
      by (intros x b' Ix Sx; exact (Genv.global_addresses_distinct G (Ne x I Ix) S Sx)).
    intros [(E & _) | [(E & _) | [E | [(x & Ix & Sx) | E]]]].
    + exact (Nb _ _ (or_introl eq_refl) Hp E).
    + exact (Nb _ _ (or_introl eq_refl) Hp E).
    + exact (Nb _ _ (or_intror (or_introl eq_refl)) Scc E).
    + exact (Nb _ _ (or_intror (or_intror Ix)) Sx eq_refl).
    + exact (E (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ S) N0)).
  - intros k d Hk Hd. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (vg m _ _ Q Hp)). intros i Hi. cbn [size_chunk] in Hi. split; [ exact (vg m _ _ Q Hp) | ].
    unfold OW.OSZ, OW.NSLOT in *. intros [(_ & D) | [(_ & j & Hj & D) | [E | [(x & Ix & Sx) | E]]]].
    + unfold SCH.QD, OW.OSZ in D. destruct (Z.eq_dec k k0) as [-> | Nk]; lia.
    + unfold OW.OSZ in D. lia.
    + pose proof (Genv.global_addresses_distinct G (id1 := OLP._gObjectPool) (id2 := SCH.BS._gCurBhvCommand) ltac:(vm_compute; discriminate) Hp Scc) as X. exact (X E).
    + pose proof (Genv.genv_vars_inj G _ _ Sx Hp) as X. subst x. revert Ix. clear. intros Ix. assert (Y : ObjSelf.mem_i OLP._gObjectPool SCH.QG = true) by (apply existsb_exists; exists OLP._gObjectPool; exact (conj Ix (Pos.eqb_refl _))). vm_compute in Y. discriminate Y.
    + exact (E (Plt_Ple_trans _ _ _ (Genv.genv_symb_range _ _ Hp) N0)).
Qed.

(* ---- 3. a native ---- *)
Lemma own_ok : forall f i b fd m t m' vr, In (f, i, []) SlotGfxTab.tab_d -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k0) -> CQ m -> CQ m'.
Proof.
  intros f i b fd m t m' vr Hin Hs Hff Hev Hc Q.
  assert (Ho : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) = k0 * OW.OSZ) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; unfold OW.OSZ, OW.NSLOT in *; lia).
  assert (Hro : Ptrofs.unsigned (Ptrofs.repr (k0 * OW.OSZ)) + ObjFrame.OSZ <= Ptrofs.max_unsigned) by (rewrite Ho; change Ptrofs.max_unsigned with 4294967295; change ObjFrame.OSZ with 608; unfold OW.OSZ, OW.NSLOT in *; lia).
  pose proof (vg m _ _ Q Hp) as Vp.
  assert (GVm : GV (Some allow_n) G (Mem.nextblock m) pool bco m) by (split; [ exact Vp | intros x [-> | (_ & Hlt & _)]; [ exact (vg m _ _ Q Hco) | exact Hlt ] ]).
  pose proof (obj_body_frame_x lp H12 Hsq pool bco (Ptrofs.repr (k0 * OW.OSZ)) Hp Hco Hro (Some allow_n) SlotGfxTab.XBd (Mem.nextblock m) SlotGfxTab.tab_d SlotGfxTab.tab_d_ok
    f i [] b fd m [] t m' vr Hin Hs Hff Hev (Forall2_nil _) Hc GVm) as U.
  apply (cq_kept m m' (Mem.unchanged_on_nextblock _ _ _ U)); [ | exact Q ]. split.
  - intros g x ch z Ig Sx. pose proof (vg m _ _ Q Sx) as Vx. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vx).
    intros j _. right. right. split; [ exact (Genv.global_addresses_distinct G (kl_ne g _ Ig (or_introl eq_refl)) Sx Hp) | split; [ exact Vx | ] ].
    intros (y & Iy & Sy). pose proof (Genv.genv_vars_inj G _ _ Sx Sy) as E. subst y. pose proof (kl_na g Ig) as Na.
    assert (T : mem_i g allow_n = true) by (unfold mem_i; apply existsb_exists; exists g; split; [ exact Iy | apply Pos.eqb_refl ]). congruence.
  - intros k d Hk D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vp). intros j Hj. cbn [size_chunk] in Hj. left. split; [ reflexivity | ].
    unfold own, obad. rewrite Ho. change ObjFrame.OSZ with OW.OSZ. destruct (Z.eq_dec k k0) as [-> | Ne]; [ right | left; unfold OW.OSZ in *; lia ].
    destruct D as [-> | [-> | ->]]; [ exists (4, 20) | exists (20, 24) | exists (108, 112) ]; (split; [ unfold SlotGfxTab.XBd, XBn; cbn [In]; tauto | cbn [fst snd]; lia ]).
Qed.
Variable rs : list (list Z).
Hypothesis Ikm : In km (nth 0 rs []).
Notation TK := (trk k0 rs).
Notation WOFF m := (WInv (SK := None) lp pool bco la fl gol k0 (Mem.nextblock m) TK (nth 9 rs []) (nth 4 rs []) m).
Lemma mar_ok : forall m, CQ m -> SG.mar_in lp pool k0 TK [] m.
Proof.
  intros m (_ & B & _) g k Sg Hk L. rewrite Hmo in Sg. injection Sg as <-. rewrite B in L. left.
  assert (E : km = k) by (apply (BoxLoad.slot_v_inj pool km k Rkm Hk); exact (f_equal (fun o => match o with Some v => v | None => Vundef end) L)). subst k. split; [ exact Nkm | left; exact Ikm ].
Qed.
Lemma walk_end : forall m m', WOFF m -> CQ m -> WInv (SK := None) lp pool bco la fl gol k0 (Mem.nextblock m) TK (nth 9 rs []) (nth 4 rs []) m' ->
  WRel lp pool k0 (Mem.nextblock m) TK [] m m' -> PI.INFO_OK lp m' -> SX.SG G m' -> CQ m'.
Proof.
  intros m m' I (A & B & _) I' R K S. split; [ exact (Ple_trans _ _ _ A (w_nb (SK := None) _ _ _ _ _ _ _ _ _ _ _ m' I')) | split; [ | exact (conj K S) ] ].
  rewrite (x_ld lp pool Hp k0 (Mem.nextblock m) A Mint32 m m' _ gmo 0 (Ple_refl _) (proj1 R) Hmo eq_refl eq_refl). exact B.
Qed.
Lemma walk_ok : forall f b fd m t m' vr, (exists i, In (f, i, []) SG.X2) \/ a_find f (SG.tofS [] SG.T1) = Some [] -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> WOFF m -> CQ m -> CQ m'.
Proof.
  intros f b fd m t m' vr Hin Hs Hff Hev I Q. pose proof Q as (A & _ & K & S). assert (Hin' : exists i, In (f, i, []) SG.X2 \/ a_find f (SG.tofS [] SG.T1) = Some []) by (destruct Hin as [(i & X) | X]; [ exists i; left; exact X | exists O; right; exact X ]).
  destruct Hin' as (i & X).
  destruct (SG.nat_sg lp H12 Hsq pool bco la fl bpg gol ln tb Hp Hco Hl Hf Hb Hgl Sn St k0 Hk0 (Mem.nextblock m) A TK (nth 9 rs []) (nth 4 rs []) (trk0 k0 rs)
    f i [] b fd X Hs Hff m [] t m' vr Hev (Forall2_nil _) I (mar_ok m Q) S) as (I' & R & S').
  refine (walk_end m m' I Q I' R _ S'). refine (PI.info_keep lp pool bco la fl gol Hp k0 (Mem.nextblock m) A TK _ _ m m' (SG.woff_on lp pool bco la fl gol k0 (Mem.nextblock m) TK _ _ m I (SG.sgl_of lp pool ln tb Hp Sn St m S)) R K).
Qed.
Lemma info_ok : forall f b fd m t m' vr, In (f, 0%nat) PI.gdone -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> WOFF m -> CQ m -> CQ m'.
Proof.
  intros f b fd m t m' vr Hin Hs Hff Hev I Q. pose proof Q as (A & _ & K & S).
  destruct (PI.info_sg lp H12 Hsq pool bco la fl bpg gol ln tb Hp Hco Hl Hf Hb Hgl Sn St k0 Hk0 (Mem.nextblock m) A TK (nth 9 rs []) (nth 4 rs []) (trk0 k0 rs)
    f 0%nat Hin b fd Hs Hff m [] t m' vr Hev eq_refl I (mar_ok m Q) K S) as (I' & R & K' & S').
  exact (walk_end m m' I Q I' R K' S').
Qed.
(* ---- 4. the three obligations of the carried predicate ---- *)
Lemma okn_ok : forall {LM : RLim} S0 f b fd m t m' vr, (SCH.spk S0 = false -> LM = 12%nat) -> okn S0 f = true -> Genv.find_symbol G f = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' vr -> Mem.load Mint32 m bco 0 = Some (OW.slot_v pool k0) -> (SCH.need_sp S0 = true -> SpW (LM := LM) lp pool bco la fl gol k0 rs m) -> CQ m -> CQ m'.
Proof.
  intros LM S0 f b fd m t m' vr HL C Hs Hff Hev Hc P Q. unfold okn in C. apply orb_true_iff in C as [C | C].
  - destruct (d_in f C) as (i & I). exact (own_ok f i b fd m t m' vr I Hs Hff Hev Hc Q).
  - apply andb_prop in C as (C & D). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C2. pose proof (winv_lm (HL C2) (proj2 (P C1))) as I.
    apply orb_true_iff in D as [D | D]; [ | exact (info_ok f b fd m t m' vr (g_in f D) Hs Hff Hev I Q) ].
    refine (walk_ok f b fd m t m' vr _ Hs Hff Hev I Q). apply orb_true_iff in D as [D | D]; [ left; exact (x_in f D) | right; exact (t_in f D) ].
Qed.
Lemma ok_nat : forall tab S0 st w f o, sg_ok_t tab S0 = true -> In st tab -> BV.v_s st = S0 -> BV.word_at S0 (BV.v_i st) = Some w -> Z.shiftr w 24 = 12 ->
  nth_error (BV.words S0) (BV.v_i st + 1) = Some (Init_addrof f o) -> okn S0 f = true.
Proof. intros tab S0 st w f o C I E W O A. apply andb_prop in C as (C & _). exact (proj1 (forallb_forall _ _) C f (nats_in tab S0 st w f o I E W O A)). Qed.
Lemma ok_nch : forall tab S0 st w, sg_ok_t tab S0 = true -> In st tab -> BV.v_s st = S0 -> BV.word_at S0 (BV.v_i st) = Some w -> Z.shiftr w 24 = 28 -> False.
Proof.
  intros tab S0 st w C I E W O. apply andb_prop in C as (_ & N). apply negb_true_iff in N. rewrite (proj2 (existsb_exists (opq S0 28) tab)) in N; [ discriminate N | ]. exists st. exact (conj I (op_at S0 28 st w E W O)).
Qed.
Theorem sg_carries : forall {LM : RLim} S0 bcc k2, sg_ok S0 = true -> (SCH.spk S0 = false -> LM = 12%nat) -> Genv.find_symbol G SCH.BS._gCurBhvCommand = Some bcc ->
  SCH.carries (LM := LM) lp pool la fl gol bco bcc PB no so S0 k0 rs m0 k2 CQ.
Proof.
  intros LM S0 bcc k2 C HL Scc. pose proof (fun st w f o => ok_nat BV.vm_tab S0 st w f o C) as On. pose proof (fun st w => ok_nch BV.vm_tab S0 st w C) as Oc. clear C. split; [ exact (qfr_ok bcc Scc) | split ].
  - intros st w m fid o bfn fd t m1 vr I E W O A S F Ev Cs Q. pose proof (On st w fid o I E W O A) as Ok.
    refine (okn_ok S0 fid bfn fd m t m1 vr HL Ok S F Ev _ (proj2 Cs) Q). exact (SlotUpd.bw_o _ _ _ _ _ (SCH.cst_bw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cs)).
  - intros st w m t m' vr I E W O _ _ _ _. destruct (Oc st w I E W O).
Qed.
End SLOT.
End T.
