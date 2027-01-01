(* Copy of DryActLeaf.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActLeaf.v's own mask has the bit. *)
(* FireActLeaf.v -- the leaves of FireAct.disp_dry: the vector functions, sqrtf, load_sequence and dma_read keep FireActSound.Iv. *)
(* dma_read writes bytes, never pointers, into the animation buffer (OsDmaFloor), and the rest into gDmaIoMesg, gDmaMesgQueue, gMainReceivedMesg. *)
From Coq Require Import ZArith Lia List Bool String Classical_Prop.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction math_util audio_external memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs Require OsDmaFloor LptBody MtxfBody MWFReal.
From SM64.Proofs.WMotRRequiresA Require AudioInv LsContract BodyFrame ObjTable FpuFloor.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireActCk FireActSound FireActOne FireAct.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf FireInt.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module DI := FireInt.
Module OS := OsDmaFloor.
Module LB := LptBody.

(* the target of `dest[n] = number' *)
Definition isP (t : type) : option Z := match t with Tpointer _ _ => psz t | _ => None end.
Definition idx (e : expr) : option (ident * type * Z) := match e with
  | Ederef (Ebinop Oadd (Etempvar x t1) (Econst_int n (Tint I32 Signed _)) _) t => match isP t1 with Some s => Some (x, t, s * Int.signed n) | None => None end | _ => None end.
Lemma idx_eq : forall e x t k, idx e = Some (x, t, k) -> exists t1 n a t3 s, e = Ederef (Ebinop Oadd (Etempvar x t1) (Econst_int n (Tint I32 Signed a)) t3) t /\ psz t1 = Some s /\ k = s * Int.signed n.
Proof.
  intros e x t k H. destruct e as [ | | | | | | a t0 | | | | | | | ]; try discriminate H. destruct a as [ | | | | | | | | | o a b t3 | | | | ]; try discriminate H. destruct o; try discriminate H.
  destruct a; try discriminate H. destruct b as [n tn | | | | | | | | | | | | | ]; try discriminate H. destruct tn as [ | [ | | | ] [ | ] a | | | | | | | ]; try discriminate H. cbn [idx] in H.
  destruct (isP _) as [s | ] eqn:E in H; [ | discriminate H ]. injection H as -> -> <-. do 5 eexists. split; [ reflexivity | split; [ | reflexivity ] ]. unfold isP in E. match type of E with match ?t with _ => _ end = _ => destruct t; try discriminate E end. exact E.
Qed.
Section VK.
Variables (d : ident) (P : list ident).
Fixpoint vk (s : statement) : bool := match s with
  | Ssequence a b => vk a && vk b
  | Sset x e => match DI.isV e with Some (y, t) => Pos.eqb y d && DI.isptr t | None => negb (memi x P) end
  | Scall (Some x) (Evar g (Tfunction _ _ _)) _ => Pos.eqb g math_util._sqrtf && negb (memi x P)
  | Sassign l r => match DI.isV l with
      | Some (y, t) => match DI.isT r with Some x => Pos.eqb y d && Pos.eqb x d && DI.isptr t | None => false end
      | None => match idx l with Some (x, t, k) => memi x P && small t && (0 <=? k) && match access_mode t with By_value c => k + size_chunk c <=? 12 | _ => false end | None => false end end
  | Sreturn _ => true
  | _ => false end.
End VK.
Definition vkf (f : function) : bool := match fn_vars f, fn_params f with
  | [(d, t)], (d', t') :: ps => Pos.eqb d d' && DI.isptr t && negb (Pos.eqb math_util._sqrtf d) && let P := d :: DI.ptmps (fn_body f) in forallb (fun p => negb (memi (fst p) P)) ps && vk d P (fn_body f)
  | _, _ => false end.
Definition DMA : ident := memory._dma_read.
Definition LSQ : ident := audio_external._load_sequence.
Definition vfs : list ident := Eval vm_compute in filter (fun f => negb (memi f [DMA; LSQ; SPWN; math_util._sqrtf])) LV.
Lemma vfs_ok : forallb (fun f => match fbody f with Some fn => vkf fn && negb (small (fn_return fn)) && memi f RAT | None => false end) vfs = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dma_body : fbody DMA = Some memory.f_dma_read.
Proof. vm_compute. reflexivity. Qed.
Definition dok (l : list av) : bool := match l with
  | (AS | AO | AX | AH) :: _ => true
  | AP z :: _ => (0 <=? z) && (z + 12 <=? 200) && forallb (fun w => (z + 12 <=? fst w) || (fst w + snd w <=? z)) W0
  | _ => false end.
Lemma leaf_c : forallb (fun c => memi (fst c) [math_util._sqrtf; LSQ] || (if Pos.eqb (fst c) DMA then match snd c with [AF 0; _; _] => true | _ => false end else memi (fst c) vfs && dok (snd c))) LEAF = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lv_ret : forall l, RET DMA l = AT /\ RET LSQ l = AT.
Proof. intros l. split; vm_compute; reflexivity. Qed.
Lemma msg_c : gcls memory._gDmaIoMesg = AH /\ gcls memory._gDmaMesgQueue = AH /\ gcls memory._gMainReceivedMesg = AH.
Proof. repeat split; vm_compute; reflexivity. Qed.
Definition dset (id : ident) (a : expr) : bool := negb (Pos.eqb id memory._dest) || match a with
  | Ebinop Oadd (Etempvar x (Tpointer (Tint I8 _ _) _)) (Etempvar _ (Tint I32 _ _)) _ => Pos.eqb x memory._dest | _ => false end.
Lemma dma_chk : LB.cw_chk dset (fun _ _ => false) LB.dma_call_ok (fn_body memory.f_dma_read) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma n_out : forall b0 o0 n b z, ~ OS.outside b0 o0 n b z -> b = b0 /\ Ptrofs.unsigned o0 <= z < Ptrofs.unsigned o0 + n.
Proof.
  intros b0 o0 n b z H. unfold OS.outside in H. destruct (peq b b0) as [-> | N]; [ | destruct (H (or_introl N)) ]. split; [ reflexivity | ].
  destruct (zlt z (Ptrofs.unsigned o0)); [ destruct (H (or_intror (or_introl l))) | ]. destruct (zle (Ptrofs.unsigned o0 + n) z); [ destruct (H (or_intror (or_intror l))) | lia ].
Qed.
Lemma tmp_v : forall ge e le m x ty v, eval_expr ge e le m (Etempvar x ty) v -> le ! x = Some v.
Proof. intros ge e le m x ty v H. inv H; [ assumption | ]. match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Z end. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol G mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol G mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol G interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol G mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok G SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hdma : OS.os_dma_floor.
Section M.
Variable mk : Z.
Hypothesis Hmk : mk = 6496 \/ mk = 0.
Variable W : list (Z * Z).
Hypothesis HW : W = W0 \/ W = W1.
Variable K : mem -> Prop.
Hypothesis K_st : FireActOne.Kst bm rb W K.
Notation evf := (eval_funcall function_entry2 G).
Notation Iv := (FireActSound.Iv lp bm gb ab tb rb yx SafeB mk K).
Notation vc := (FireActSound.vc lp bm gb ab tb rb yx SafeB mk).
Notation Hb := (FireActSound.Hb lp bm gb ab tb rb).
Notation FG := (FireActSound.FG lp bm gb ab tb rb yx SafeB mk K RET).
Lemma saf : forall b, SafeB b -> b <> rb -> Hb b.
Proof using All. intros b X Y. eapply sf_h; eassumption. Qed.
Lemma gcs : forall b z, gc lp yx b z -> SafeB b.
Proof using All. intros b z X. eapply gc_s; eassumption. Qed.
Lemma oth : forall b z b' o, Hb b -> ~ SafeB b -> pr lp bm gb ab tb rb yx SafeB b z b' o.
Proof using All. intros b z b' o H N. apply pr_oth; [ exact (proj1 H) | intros X; destruct (N X) | intros X; destruct (N (gcs _ _ X)) ]. Qed.
Lemma triv : forall v, vc AT v.
Proof. intros v. split; [ intros; exact I | discriminate ]. Qed.

(* ---- a change that adds no pointer to a block of SafeB ---- *)
Lemma iv_ch : forall m m', (forall b, Mem.valid_block m b -> Mem.valid_block m' b) ->
  (forall ch b z, b = bm \/ b = rb -> Mem.load ch m' b z = Mem.load ch m b z) -> AudioInv.AudioInv G m' ->
  (forall b z b' o, Mem.load Mint32 m' b z = Some (Vptr b' o) -> (Hb b /\ ~ SafeB b) \/ QB lp b \/ Mem.load Mint32 m b z = Some (Vptr b' o)) -> Iv m -> Iv m'.
Proof using All.
  intros m m' V E Au P (Vb & PM & (w & L & D) & Km & _). split; [ exact (vb_mono lp bm gb ab tb rb SafeB m m' V Vb) | split; [ | split; [ | split; [ | exact Au ] ] ] ].
  - intros b z b' o L1. destruct (P _ _ _ _ L1) as [(H & N) | [Q | L0]]; [ exact (oth _ _ _ _ H N) | | exact (PM _ _ _ _ L0) ].
    assert (N : ~ SafeB b) by (intros SB; exact (HQ b SB Q)). apply pr_oth; [ eapply qb_o; eassumption | intros X; destruct (N X) | intros X; destruct (N (gcs _ _ X)) ].
  - exists w. split; [ rewrite E by (left; reflexivity); exact L | exact D ].
  - refine (K_st m m' _ _ Km); intros; apply E; auto.
Qed.
Lemma nqb : ~ QB lp bm /\ ~ QB lp rb.
Proof using All. split; [ eapply qb_nm; [ exact Sbm | vm_compute; reflexivity ] | eapply qb_nm; [ exact Srb | vm_compute; reflexivity ] ]. Qed.

Lemma ls_fg : forall l fd, resolves lp LSQ fd -> FG LSQ l fd.
Proof using All.
  intros l fd R vs m t m' vr Ev _ I0. pose proof I0 as ((V1 & _ & _ & _ & VR & _) & _ & _ & _ & Au). destruct (Hls fd m vs t m' vr Ev R Au) as ((U & Nx & _ & Pn) & Au'). split.
  - assert (E : forall ch b z, ~ QB lp b -> Mem.valid_block m b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z N Vb; exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vb (fun _ _ => N))).
    refine (iv_ch m m' (fun b Vb => Plt_Ple_trans _ _ _ Vb Nx) _ Au' _ I0).
    + intros ch b z [-> | ->]; [ exact (E ch bm z (proj1 nqb) V1) | exact (E ch rb z (proj2 nqb) VR) ].
    + intros b z b' o L1. right. destruct (qb_dec lp b) as [Q | N]; [ left; exact Q | right ].
      assert (Vb : Mem.valid_block m b).
      { destruct (plt b (Mem.nextblock m)) as [Y | Y]; [ exact Y | exfalso ]. pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (RP & _). exact (Pn _ _ _ _ Y (RP z ltac:(cbn [size_chunk]; lia))). }
      rewrite <- (E Mint32 b z N Vb). exact L1.
  - assert (T : small (rty fd) = false).
    { destruct (DI.org lp H12 _ _ R) as (q & Iq & Dq). change LSQ with audio_external._load_sequence in Dq. pose proof (proj1 (forallb_forall _ _) DI.lsq_ty q Iq) as Y. cbv beta in Y. rewrite Dq in Y. unfold rty. unfold DI.nsm in Y. destruct (type_of_fundef fd); try reflexivity. apply negb_true_iff in Y. exact Y. }
    unfold rcl. rewrite T, (proj2 (lv_ret l)). exact (triv vr).
Qed.
Lemma sq_fg : forall l fd, resolves lp math_util._sqrtf fd -> FG math_util._sqrtf l fd.
Proof using All.
  intros l fd R vs m t m' vr Ev _ I0. destruct R as (b & S & F). pose proof (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vs t m' vr S F Ev) as ->. split; [ exact I0 | ].
  assert (N : np vr).
  { destruct (DI.org lp H12 _ _ (ex_intro _ b (conj S F))) as (q & Iq & Dq). pose proof (proj1 (forallb_forall _ _) DI.sq_ty q Iq) as Y. cbv beta in Y. rewrite Dq in Y. destruct fd as [ g | ef ts tr cc ]; [ discriminate Y | ].
    inv Ev. match goal with Z : external_call _ _ _ _ _ _ _ |- _ => pose proof (external_call_well_typed _ _ _ _ _ _ _ Z) as Wt end. destruct (proj_sig_res (ef_sig ef)); try discriminate Y. intros b' o ->. exact Wt. }
  apply np_vc; [ exact N | ]. unfold rcl. destruct (small (rty fd)); [ discriminate | ]. destruct (RET math_util._sqrtf l); discriminate.
Qed.

(* ---- dma_read ---- *)
Lemma iv_os : forall (X : block -> Z -> Prop) m m', Mem.unchanged_on (fun b z => ~ X b z) m m' -> OS.same_perms m m' ->
  (forall b z, X b z -> (SafeB b /\ b <> rb /\ (ZMap.get z (Mem.mem_contents m') !! b = ZMap.get z (Mem.mem_contents m) !! b \/ OS.is_data (ZMap.get z (Mem.mem_contents m') !! b))) \/ (Hb b /\ ~ SafeB b)) ->
  Iv m -> Iv m'.
Proof using All.
  intros X m m' U SP CL I0. pose proof I0 as ((V1 & _ & _ & _ & VR & _ & VQ) & _ & _ & _ & Au).
  assert (HX : forall b z, X b z -> Hb b) by (intros b z Hx; destruct (CL b z Hx) as [(A & B & _) | (A & _)]; [ exact (saf b A B) | exact A ]).
  assert (E : forall ch b z, Mem.valid_block m b -> ~ Hb b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z Vb N; refine (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vb _); intros i _ Hx; exact (N (HX _ _ Hx))).
  refine (iv_ch m m' _ _ _ _ I0).
  - intros b Vb. unfold Mem.valid_block in *. rewrite (proj1 SP). exact Vb.
  - intros ch b z [-> | ->]; apply E; [ exact V1 | intros ((A & _) & _); exact (A eq_refl) | exact VR | intros ((_ & _ & _ & _ & A) & _); exact (A eq_refl) ].
  - refine (MWFReal.maud_w_sub _ _ _ _ Au). intros ch b z b' o Q L1. rewrite <- L1. symmetry. exact (E ch b z (VQ b Q) (fun H => proj2 H Q)).
  - intros b z b' o L1. destruct (classic (Hb b /\ ~ SafeB b)) as [Y | N]; [ left; exact Y | right; right ].
    refine (LB.load_ptr_old m m' Mint32 b z b' o SP _ L1). intros i Hi. destruct (classic (X b i)) as [Hx | Hx]; [ destruct (CL b i Hx) as [(_ & _ & A) | A]; [ exact A | destruct (N A) ] | left ].
    apply (Mem.unchanged_on_contents _ _ _ U b i Hx). apply (proj2 SP). pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (RP & _). exact (RP i Hi).
Qed.
Definition SR (b : block) : Prop := SafeB b /\ b <> rb.
Definition GD (le : temp_env) : Prop := forall b o, le ! memory._dest = Some (Vptr b o) -> SR b.
Lemma dset_ok : forall id a le m v, dset id a = true -> GD le -> Iv m -> eval_expr G empty_env le m a v -> GD (PTree.set id v le).
Proof.
  intros id a le m v D Gd _ Ev b o E. rewrite PTree.gsspec in E. destruct (peq memory._dest id) as [<- | N]; [ | exact (Gd b o E) ]. injection E as ->.
  unfold dset in D. rewrite Pos.eqb_refl in D. cbn [negb orb] in D.
  repeat match type of D with match ?x with _ => _ end = true => destruct x; try discriminate D end. apply Pos.eqb_eq in D. subst.
  inv Ev; [ | match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Z end ].
  match goal with Z1 : eval_expr _ _ _ _ (Etempvar memory._dest _) ?v1, B : sem_binary_operation _ _ ?v1 _ ?v2 _ _ = Some _ |- _ => pose proof (LB.tempvar_val _ _ _ _ _ _ Z1) as T1; clear - T1 B Gd; revert B; destruct v1; destruct v2; cbn; intros B; try discriminate B end.
  match goal with Z : Some _ = Some _ |- _ => injection Z as <- _ end. exact (Gd _ _ T1).
Qed.
Lemma glob_h : forall g b, gcls g = AH -> Genv.find_symbol G g = Some b -> Hb b /\ ~ SafeB b.
Proof using All. intros g b C S. assert (Q : pc lp bm gb ab tb rb yx SafeB (gcls g) b Ptrofs.zero) by (eapply gcls_ok; eassumption). rewrite C in Q. exact Q. Qed.
Lemma ag : forall le m g ty ty0 ty' v b o, gcls g = AH -> eval_expr G empty_env le m (Eaddrof (Evar g ty) ty0) v -> sem_cast v ty0 ty' m = Some (Vptr b o) -> Hb b /\ ~ SafeB b.
Proof using All.
  intros le m g ty ty0 ty' v b o C Hv Hc. destruct (cast_ptr _ _ _ _ _ _ Hc) as (-> & _). destruct (LB.addrof_glob_val _ _ _ _ _ _ _ Hv) as (bg & S & E). injection E as -> _. exact (glob_h g bg C S).
Qed.
Ltac crush_match H :=
  repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end;
  repeat match goal with E : (_ && _)%bool = true |- _ => apply andb_prop in E as [? ?] end;
  repeat match goal with E : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in E; subst end.
Lemma dcall : forall o a al le m t le' m' out, LB.dma_call_ok o a al = true -> GD le -> exec_stmt function_entry2 G empty_env le m (Scall o a al) t le' m' out -> Iv m -> Iv m' /\ GD le'.
Proof using All.
  intros o a al le m t le' m' out Hok Gd H I0. destruct o as [i | ]; [ discriminate Hok | ]. rewrite (LB.scall_none_le _ _ _ _ _ _ _ _ _ _ H). split; [ | exact Gd ].
  unfold LB.dma_call_ok in Hok. apply orb_true_iff in Hok as [Hok | Hok]; [ apply orb_true_iff in Hok as [Hok | Hok] | ].
  - unfold LB.is_inval_call in Hok. crush_match Hok.
    destruct (LB.os_call_ext lp H12 memory._osInvalDCache "osInvalDCache" _ _ _ _ _ _ _ _ eq_refl LB.os_inval_named H eq_refl) as (sg & tyargs & vargs & vres & Hel & Hx).
    destruct Hdma as (Hinv & _). destruct (Hinv _ _ _ _ _ _ _ Hx) as (bp & op & n & -> & UO & SP & DATA & _). inv Hel.
    match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bp op) |- _ => pose proof (LB.arg_ptr_safe lp SR _ _ _ _ _ _ _ _ Gd Hv Hc) as (A & B) end.
    apply (iv_os (fun b z => ~ OS.outside bp op (Int.unsigned n) b z) m m' (LB.unch_nn _ _ _ UO) SP); [ | exact I0 ].
    intros b z Hw. left. destruct (n_out _ _ _ _ _ Hw) as [-> R]. exact (conj A (conj B (DATA z R))).
  - unfold LB.is_pidma_call in Hok. crush_match Hok.
    destruct (LB.os_call_ext lp H12 memory._osPiStartDma "osPiStartDma" _ _ _ _ _ _ _ _ eq_refl LB.os_pidma_named H eq_refl) as (sg & tyargs & vargs & vres & Hel & Hx).
    destruct Hdma as (_ & Hpi & _). destruct (Hpi _ _ _ _ _ _ _ Hx) as (bmb & omb & pri & dir & dev & bd & od & n & bq & oq & -> & UO & SP & DATA & _). inv Hel.
    match goal with Hv : eval_expr _ _ _ _ (Eaddrof (Evar memory._gDmaIoMesg _) _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bmb omb) |- _ => pose proof (ag _ _ _ _ _ _ _ _ _ (proj1 msg_c) Hv Hc) as Gmb end.
    repeat match goal with H : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H end.
    match goal with Hv : eval_expr _ _ _ _ (Etempvar _ _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bd od) |- _ => pose proof (LB.arg_ptr_safe lp SR _ _ _ _ _ _ _ _ Gd Hv Hc) as (A & B) end.
    match goal with Hv : eval_expr _ _ _ _ (Eaddrof (Evar memory._gDmaMesgQueue _) _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bq oq) |- _ => pose proof (ag _ _ _ _ _ _ _ _ _ (proj1 (proj2 msg_c)) Hv Hc) as Gq end.
    apply (iv_os (fun b z => ~ (OS.outside bd od (Int.unsigned n) b z /\ OS.outside bmb omb OS.SZ_IOMESG b z /\ OS.outside bq oq OS.SZ_MESGQ b z)) m m' (LB.unch_nn _ _ _ UO) SP); [ | exact I0 ].
    intros b z Hw. destruct (classic (OS.outside bd od (Int.unsigned n) b z)) as [O1 | O1].
    + right. destruct (classic (OS.outside bmb omb OS.SZ_IOMESG b z)) as [O2 | O2]; [ | destruct (n_out _ _ _ _ _ O2) as [-> _]; exact Gmb ].
      destruct (classic (OS.outside bq oq OS.SZ_MESGQ b z)) as [O3 | O3]; [ destruct (Hw (conj O1 (conj O2 O3))) | destruct (n_out _ _ _ _ _ O3) as [-> _]; exact Gq ].
    + left. destruct (n_out _ _ _ _ _ O1) as [-> R]. exact (conj A (conj B (or_intror (DATA z R)))).
  - unfold LB.is_recv_call in Hok. crush_match Hok.
    destruct (LB.os_call_ext lp H12 memory._osRecvMesg "osRecvMesg" _ _ _ _ _ _ _ _ eq_refl LB.os_recv_named H eq_refl) as (sg & tyargs & vargs & vres & Hel & Hx).
    destruct Hdma as (_ & _ & Hrv & _). destruct (Hrv _ _ _ _ _ _ _ Hx) as (bq & oq & cell & fl & -> & _ & SP & UOq). inv Hel.
    match goal with Hv : eval_expr _ _ _ _ (Eaddrof (Evar memory._gDmaMesgQueue _) _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bq oq) |- _ => destruct (cast_ptr _ _ _ _ _ _ Hc) as (-> & _); destruct (LB.addrof_glob_val _ _ _ _ _ _ _ Hv) as (bq' & Hsq' & Eq); injection Eq as <- _ end.
    pose proof (UOq memory._gDmaMesgQueue [] eq_refl Hsq') as UO. pose proof (glob_h _ _ (proj1 (proj2 msg_c)) Hsq') as Gq.
    repeat match goal with H : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv H end.
    assert (Gm : forall bk ok, cell = Vptr bk ok -> Hb bk /\ ~ SafeB bk).
    { intros bk ok ->. match goal with Hv : eval_expr _ _ _ _ (Eaddrof (Evar memory._gMainReceivedMesg _) _) _, Hc : sem_cast _ _ _ _ = Some (Vptr bk ok) |- _ => exact (ag _ _ _ _ _ _ _ _ _ (proj2 (proj2 msg_c)) Hv Hc) end. }
    apply (iv_os (fun b z => ~ (OS.outside bq oq OS.SZ_MESGQ b z /\ OS.cell_out cell b z /\ OS.not_side (Genv.to_senv G) [] b)) m m' (LB.unch_nn _ _ _ UO) SP); [ | exact I0 ].
    intros b z Hw. right. destruct (classic (OS.outside bq oq OS.SZ_MESGQ b z)) as [O1 | O1]; [ | destruct (n_out _ _ _ _ _ O1) as [-> _]; exact Gq ].
    destruct cell as [ | | | | | bk ok ]; try (exfalso; apply Hw; split; [ exact O1 | split; [ exact I | intros s [] ] ]).
    destruct (classic (OS.outside bk ok 4 b z)) as [O2 | O2]; [ exfalso; apply Hw; split; [ exact O1 | split; [ exact O2 | intros s [] ] ] | ]. destruct (n_out _ _ _ _ _ O2) as [-> _]. exact (Gm _ _ eq_refl).
Qed.
Lemma dma_fg : forall a1 a2 fd, resolves lp DMA fd -> FG DMA [AF 0; a1; a2] fd.
Proof using All.
  intros a1 a2 fd R vs m t m' vr Ev Vs I0. pose proof (fb_res lp H12 DMA memory.f_dma_read dma_body fd R) as ->.
  split; [ | rewrite (proj1 (lv_ret [AF 0; a1; a2])); exact (triv vr) ].
  inv Ev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => change (fn_vars memory.f_dma_read) with (@nil (ident * type)) in Ha; inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some ?L |- _ => rename Hb into Hbind; set (le := L) in * end.
  match goal with Hx : exec_stmt _ _ _ _ _ (fn_body _) _ _ _ _ |- _ => rename Hx into Hbody end.
  match goal with Hfr : Mem.free_list _ _ = Some _ |- _ => rename Hfr into Hfree end.
  assert (Gd : GD le).
  { intros b o Hg. destruct (LB.bind_get _ _ _ _ Hbind _ _ Hg) as [G0 | (n & N1 & N2)]; [ apply LB.undef_temps_get in G0; discriminate G0 | ].
    destruct n as [ | [ | [ | n ] ] ]; cbv [memory.f_dma_read fn_params map fst nth_error] in N1; try (destruct n; discriminate N1); try discriminate N1.
    destruct vs as [ | v0 vl ]; [ discriminate N2 | ]. cbn in N2. injection N2 as ->. inversion Vs as [ | ? ? ? ? V0 _ ]; subst. destruct (proj1 V0 b o eq_refl) as (-> & _). exact (proj1 Hrb). }
  destruct (LB.cw_walk G empty_env Iv GD dset (fun _ _ => false) LB.dma_call_ok dset_ok (fun _ _ _ _ _ _ _ _ Hno => ltac:(discriminate Hno)) dcall _ _ _ _ _ _ _ _ Hbody eq_refl dma_chk Gd I0) as (I1 & _).
  change (blocks_of_env G empty_env) with (@nil (block * Z * Z)) in Hfree. inv Hfree. exact I1.
Qed.

(* ---- the vector functions ---- *)
Definition tgt (b : block) (o : ptrofs) : Prop := b <> rb /\ (b = bm -> 0 <= Ptrofs.unsigned o /\ Ptrofs.unsigned o + 12 <= 200 /\ forall w, In w W -> Ptrofs.unsigned o + 12 <= fst w \/ fst w + snd w <= Ptrofs.unsigned o).
Lemma tgt_h : forall b o, Hb b -> tgt b o.
Proof. intros b o ((A & _ & _ & _ & B) & _). split; [ exact B | intros E; destruct (A E) ]. Qed.
Lemma dok_t : forall a l b o, dok (a :: l) = true -> vc a (Vptr b o) -> tgt b o.
Proof using All.
  intros a l b o D V. pose proof (proj1 V b o eq_refl) as X. destruct a; try discriminate D; cbn [pc] in X.
  - destruct X as (-> & ->). cbn [dok] in D. apply andb_prop in D as (D & F). apply andb_prop in D as (D1 & D2). apply Z.leb_le in D1, D2.
    assert (U : Ptrofs.unsigned (Ptrofs.repr z) = z) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
    split; [ intros E; rewrite E in Sbm; pose proof (Genv.genv_vars_inj G _ _ Sbm Srb) as Y; discriminate Y | intros _ ]. rewrite U. split; [ exact D1 | split; [ exact D2 | ] ].
    intros w I0. assert (I1 : In w W0) by (destruct HW as [E | E]; rewrite E in I0; [ exact I0 | cbn in I0; cbn; tauto ]). pose proof (proj1 (forallb_forall _ _) F w I1) as Q. cbv beta in Q. apply orb_true_iff in Q as [Q | Q]; apply Z.leb_le in Q; auto.
  - exact (tgt_h b o (saf b (proj1 X) (proj2 X))).
  - exact (tgt_h b o (saf b (proj1 X) (proj1 (proj2 X)))).
  - exact (tgt_h b o (proj1 X)).
  - exact (tgt_h b o X).
Qed.
Section VW.
Variables (d : ident) (P : list ident) (lb : block) (td : type) (e : env).
Hypothesis He : e ! d = Some (lb, td).
Hypothesis Hsqe : e ! math_util._sqrtf = None.
Hypothesis Hlb : Hb lb /\ ~ SafeB lb.
Hypothesis Hd : memi d P = true.
Definition pg (v : val) : Prop := forall b o, v = Vptr b o -> tgt b o.
Definition VI (le : temp_env) (m : mem) : Prop := Iv m /\ (forall v, Mem.load Mint32 m lb 0 = Some v -> pg v) /\ forall x v, memi x P = true -> le ! x = Some v -> pg v.
Lemma vi_set : forall le m x v, memi x P = false -> VI le m -> VI (PTree.set x v le) m.
Proof.
  intros le m x v N (I0 & C & T). split; [ exact I0 | split; [ exact C | ] ]. intros y w My Gy. rewrite PTree.gsspec in Gy. destruct (peq y x) as [-> | _]; [ congruence | exact (T y w My Gy) ].
Qed.
Lemma vw_run : forall s le m t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out -> vk d P s = true -> VI le m -> VI le' m'.
Proof using All.
  induction s; intros le m t0 le' m' out X Hk (I0 & C & T); cbn [vk] in Hk; try discriminate Hk.
  - assert (A : exists b o v2 v bf, eval_lvalue G e le m e0 b o bf /\ eval_expr G e le m e1 v2 /\ sem_cast v2 (typeof e1) (typeof e0) m = Some v /\ assign_loc G (typeof e0) m b o bf v m' /\ le' = le) by (inv X; do 5 eexists; repeat split; eassumption).
    clear X. destruct A as (b & o & v2 & v & bf & L1 & E2 & Ca & As & ->).
    destruct (DI.isV e0) as [[y ty] | ] eqn:EV0.
    + apply DI.isV_eq in EV0. subst e0. destruct (DI.isT e1) as [x | ] eqn:ET; [ | discriminate Hk ]. destruct (DI.isT_eq _ _ ET) as (tx & ->). clear ET. apply andb_prop in Hk as (Hk & Pt). apply andb_prop in Hk as (Y & X). apply Pos.eqb_eq in Y, X. subst y x.
      assert (Vg : pg v). { intros b' o' ->. destruct (cast_ptr _ _ _ _ _ _ Ca) as (-> & _). exact (T d _ Hd (tmp_v _ _ _ _ _ _ _ E2) b' o' eq_refl). }
      inv L1; [ | match goal with Z : e ! d = None |- _ => clear - He Z; exfalso; rewrite He in Z; discriminate Z end ]. match goal with Z : e ! d = Some _ |- _ => rewrite He in Z; injection Z as <- <- end. cbn [typeof] in As. destruct td; try discriminate Pt.
      inv As; [ | match goal with Z : access_mode _ = By_copy |- _ => discriminate Z end ]. match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. match goal with Z : Mem.storev _ _ _ _ = _ |- _ => rename Z into St end. cbn [Mem.storev] in St.
      split; [ | split; [ | exact T ] ].
      * eapply iv_store; try eassumption; [ exact (proj1 (tgt_h lb Ptrofs.zero (proj1 Hlb))) | exact (or_introl (proj1 (proj1 (proj1 Hlb)))) | intros b' o' E; exact (oth _ _ _ _ (proj1 Hlb) (proj2 Hlb)) | intros Q; destruct (proj2 (proj1 Hlb) Q) ].
      * intros v0 L0 b' o' ->. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St L0) as [(E & _) | N]; [ exact (Vg b' o' E) | ]. exact (C (Vptr b' o') ltac:(rewrite <- L0; symmetry; exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ N)) b' o' eq_refl).
    + destruct (idx e0) as [[[x ty] k] | ] eqn:ED; [ | discriminate Hk ]. destruct (idx_eq _ _ _ _ ED) as (tx & n & an & tb0 & s & -> & Ps & Ek). clear ED EV0.
      apply andb_prop in Hk as (Hk & Bk). apply andb_prop in Hk as (Hk & K0). apply andb_prop in Hk as (MX & Sm). apply Z.leb_le in K0. cbn [typeof] in *.
      assert (Nv : np v). { intros b' o' ->. destruct (cast_ptr _ _ _ _ _ _ Ca) as (_ & Z). congruence. }
      inv L1. match goal with Z : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (add_k _ _ _ _ _ _ _ _ _ _ Ps Z eq_refl) as (o' & -> & ->) end.
      assert (HB : tgt b o') by exact (T x _ MX ltac:(eassumption) b o' eq_refl).
      inv As; [ | match goal with Z : access_mode _ = By_copy |- _ => destruct (DI.small_bc _ Sm Z) end ].
      match goal with Z : Mem.storev _ _ _ _ = _ |- _ => rename Z into St end. match goal with Z : access_mode _ = By_value _ |- _ => rewrite Z in Bk end. apply Z.leb_le in Bk. cbn [Mem.storev] in St.
      split; [ | split; [ | exact T ] ].
      * eapply iv_store; try eassumption; [ exact (proj1 HB) | | intros b' o1 E; destruct (Nv b' o1 E) | intros _; exact Nv ].
        destruct (peq b bm) as [E | E]; [ right | left; exact E ]. destruct (proj2 HB E) as (B1 & B2 & B3). intros w Iw. specialize (B3 w Iw). pose proof (sz_pos chunk) as SP.
        assert (U : Ptrofs.unsigned (Ptrofs.add o' (Ptrofs.repr (s * Int.signed n))) = Ptrofs.unsigned o' + s * Int.signed n).
        { rewrite Ptrofs.add_unsigned. rewrite (Ptrofs.unsigned_repr (s * Int.signed n)) by (change Ptrofs.max_unsigned with 4294967295; lia). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. }
        rewrite U. destruct B3 as [B3 | B3]; [ left | right ]; lia.
      * intros v0 L0 b' o1 ->. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St L0) as [(E & _) | N]; [ destruct (Nv b' o1 E) | ]. exact (C (Vptr b' o1) ltac:(rewrite <- L0; symmetry; exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ N)) b' o1 eq_refl).
  - assert (A : exists v, eval_expr G e le m e0 v /\ le' = PTree.set i v le /\ m' = m) by (inv X; eexists; repeat split; eassumption). clear X. destruct A as (v & E1 & -> & ->).
    destruct (DI.isV e0) as [[z tz] | ] eqn:EV0; [ | apply negb_true_iff in Hk; exact (vi_set _ _ _ _ Hk (conj I0 (conj C T))) ].
    split; [ exact I0 | split; [ exact C | ] ]. intros y w My Gy. rewrite PTree.gsspec in Gy. destruct (peq y i) as [-> | N]; [ injection Gy as <- | exact (T y w My Gy) ].
    apply DI.isV_eq in EV0. subst e0. apply andb_prop in Hk as (Y & Pt). apply Pos.eqb_eq in Y. subst z.
    inv E1. match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Z; [ | match goal with Z : e ! d = None |- _ => clear - He Z; exfalso; rewrite He in Z; discriminate Z end ] end. match goal with Z : e ! d = Some _ |- _ => rewrite He in Z; injection Z as <- <- end. cbn [typeof] in *. destruct td; try discriminate Pt.
    match goal with Z : deref_loc _ _ _ _ _ _ |- _ => inv Z end; try match goal with Z : access_mode _ = By_reference |- _ => discriminate Z | Z : access_mode _ = By_copy |- _ => discriminate Z end. match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. exact (C v ltac:(eassumption)).
  - destruct o as [x | ]; [ | discriminate Hk ]. destruct e0 as [ | | | | g ty | | | | | | | | | ]; try discriminate Hk. destruct ty; try discriminate Hk. apply andb_prop in Hk as (Eg & Nx). apply Pos.eqb_eq in Eg. subst g. apply negb_true_iff in Nx.
    destruct (LB.scall_evar_inv_opt _ _ _ _ _ _ _ _ _ _ _ _ X Hsqe eq_refl) as (b & fd & tya & tyr & cc & va & vres & S & F & _ & _ & Ev & -> & _).
    pose proof (MtxfBody.sqrtf_memid lp H12 Hsq b fd m va t0 m' vres S F Ev) as ->. exact (vi_set _ _ _ _ Nx (conj I0 (conj C T))).
  - apply andb_prop in Hk as (W2 & W3). inv X; [ | eapply IHs1; [ eassumption | exact W2 | exact (conj I0 (conj C T)) ] ].
    eapply IHs2; [ eassumption | exact W3 | ]. eapply IHs1; [ eassumption | exact W2 | exact (conj I0 (conj C T)) ].
  - inv X; exact (conj I0 (conj C T)).
Qed.
End VW.
Lemma vec_fg : forall f l fd, In f vfs -> dok l = true -> resolves lp f fd -> FG f l fd.
Proof using All.
  intros f l fd If Dl R vs m t m' vr Ev Vs I0. pose proof (proj1 (forallb_forall _ _) vfs_ok f If) as Q. cbv beta in Q.
  destruct (fbody f) as [fn | ] eqn:Fb; [ | discriminate Q ]. pose proof (fb_res lp H12 f fn Fb fd R) as ->.
  apply andb_prop in Q as (Q & Qa). apply andb_prop in Q as (Qv & Qr). apply negb_true_iff in Qr.
  assert (RA : RET f l = AT) by (unfold RET; rewrite Qa; reflexivity).
  split; [ | unfold rcl, rty; cbn [type_of_fundef]; unfold type_of_function; rewrite Qr, RA; exact (triv vr) ].
  unfold vkf in Qv. destruct (fn_vars fn) as [ | [d t0] [ | ] ] eqn:EV; try discriminate Qv. destruct (fn_params fn) as [ | [d' t'] ps ] eqn:EP; try discriminate Qv.
  cbv zeta in Qv. apply andb_prop in Qv as (Qv & Q3). apply andb_prop in Qv as (Qv & Qs). apply andb_prop in Qv as (Qd & Qp). apply andb_prop in Q3 as (Q3 & Q4). apply Pos.eqb_eq in Qd. subst d'. apply negb_true_iff in Qs. apply Pos.eqb_neq in Qs. set (P := d :: DI.ptmps (fn_body fn)) in *.
  assert (Hd : memi d P = true) by (unfold P; cbn; rewrite Pos.eqb_refl; reflexivity).
  inv Ev. match goal with Z : function_entry2 _ _ _ _ _ _ _ |- _ => inv Z end. rewrite EV in *. rewrite EP in *.
  match goal with Z : alloc_variables _ _ _ _ _ _ |- _ => inv Z end. match goal with Z : alloc_variables _ _ _ [] _ _ |- _ => inv Z end.
  match goal with Z : Mem.alloc _ _ _ = _ |- _ => rename Z into Al end. destruct (iv_alloc lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W HW K K_st HQ _ _ _ _ _ Al I0) as (I1 & Hlb).
  match goal with Z : bind_parameter_temps _ _ _ = _ |- _ => rename Z into B end. destruct vs as [ | v0 vs ]; [ discriminate B | ]. cbn [bind_parameter_temps] in B.
  destruct l as [ | a0 l ]; [ discriminate Dl | ]. inversion Vs as [ | ? ? ? ? V0 _ ]; subst.
  assert (G0 : pg v0) by (intros b o ->; exact (dok_t a0 l b o Dl V0)).
  match goal with Z : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (vw_run d P _ t0 _ (PTree.gss _ _ _) ltac:(rewrite PTree.gso by exact Qs; apply PTree.gempty) Hlb Hd _ _ _ _ _ _ _ Z Q4) as Wk end.
  match type of B with _ = Some ?L => match type of Al with _ = (?M, ?bb) => assert (V1 : VI P bb L M) end end.
  { split; [ exact I1 | split ].
    - intros v L0 b o ->. pose proof (Mem.load_alloc_same _ _ _ _ _ Al _ _ _ L0) as X. discriminate X.
    - intros x v Mx Gx. rewrite (DI.bind_n P ps vs _ _ Q3 B x Mx) in Gx. rewrite PTree.gsspec in Gx. destruct (peq x d); [ injection Gx as <-; exact G0 | ]. rewrite (DI.undef_n _ _ _ Gx). intros b o; discriminate. }
  destruct (Wk V1) as (I2 & _). match goal with Z : Mem.free_list _ _ = Some _ |- _ => refine (iv_free_list lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms mk Hmk W HW K K_st HQ _ _ _ Z _ I2) end.
  intros b lo hi X. unfold blocks_of_env in X. apply in_map_iff in X as ([x [b0 t2]] & E & X). unfold block_of_binding in E. injection E as -> _ _. apply PTree.elements_complete in X.
  rewrite PTree.gsspec in X. destruct (peq x d); [ injection X as <- _; destruct Hlb as (((A & _ & _ & _ & A') & _) & _); exact (conj A A') | rewrite PTree.gempty in X; discriminate X ].
Qed.
End M.
Theorem leaves_ok : forall mk W K, mk = 6496 \/ mk = 0 -> W = W0 \/ W = W1 -> FireActOne.Kst bm rb W K -> forall f l, In (f, l) LEAF -> forall fd, resolves lp f fd -> FireActSound.FG lp bm gb ab tb rb yx SafeB mk K RET f l fd.
Proof using All.
  intros mk W K A B C f l I0 fd R. pose proof (proj1 (forallb_forall _ _) leaf_c _ I0) as Q. cbn [fst snd] in Q. apply orb_true_iff in Q as [Q | Q].
  - cbn [DryProbe.memi] in Q. destruct (Pos.eqb_spec f math_util._sqrtf) as [-> | _]; [ exact (sq_fg mk A W B K C l fd R) | ]. destruct (Pos.eqb_spec f LSQ) as [-> | _]; [ exact (ls_fg mk A W B K C l fd R) | discriminate Q ].
  - destruct (Pos.eqb_spec f DMA) as [-> | _].
    + destruct l as [ | a0 l ]; [ discriminate Q | ]. destruct a0; try discriminate Q. destruct z; try discriminate Q. destruct l as [ | a1 [ | a2 [ | ] ] ]; try discriminate Q. exact (dma_fg mk A W B K C a1 a2 fd R).
    + apply andb_prop in Q as (Q1 & Q2). exact (vec_fg mk A W B K C f l fd (FireActSound.memi_in f vfs Q1) Q2 R).
Qed.
End S.
