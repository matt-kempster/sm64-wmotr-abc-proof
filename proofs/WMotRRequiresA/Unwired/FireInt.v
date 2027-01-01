(* Copy of DryInt.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryInt.v's own mask has the bit. *)
(* FireInt.v -- FireRow.r_int: mario_process_interactions keeps FireRow.nd.  FireSound.run_ok on the closed list FireCk.CMPI, whose leaves are the contracts of ext_ok. *)
(* Iv at the entry (iv_in) needs MWF_real only: gMarioAnimsBuf's pointers, bufTarget among them, are SafeB by its row R12. *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction math_util audio_external.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame RealFrameLinked LinkedTwelve SpawnInit MWFReal FrameSplit.
From SM64.Proofs Require CensusV2 MtxfBody CameraModeBody.
From SM64.Proofs.WMotRRequiresA Require AudioInv LsContract BodyFrame ObjTable ObjKit FpuFloor FfWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import FireCk FireSound.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.

(* ---- the list ---- *)
Lemma aveq_t : forall a b, aveq a b = true -> a = b.
Proof. intros a b H; destruct a, b; try discriminate H; try reflexivity; first [ apply Z.eqb_eq in H | apply Pos.eqb_eq in H ]; subst; reflexivity. Qed.
Lemma ceq_t : forall c d, ceq c d = true -> c = d.
Proof.
  intros [f l] [g k] H. unfold ceq in H. cbn [fst snd] in H. apply andb_prop in H as (H1 & H2). apply Pos.eqb_eq in H1. subst g. f_equal.
  revert k H2. induction l as [ | a l IH ]; intros [ | b k ] H; try discriminate H; [ reflexivity | ]. cbn in H. apply andb_prop in H as (H1 & H2). rewrite (aveq_t _ _ H1), (IH _ H2). reflexivity.
Qed.
Lemma ex_in : forall c l, existsb (ceq c) l = true -> In c l.
Proof. intros c l H. apply existsb_exists in H as (d & I0 & E). rewrite (ceq_t _ _ E). exact I0. Qed.

Lemma closed_in : forall L, closed L = true -> forall f l, In (f, l) L -> memi f EXT = true \/
  exists fn, fbody f = Some fn /\ pb (ckf RET fn l (RET f l)) = [] /\ forall c, In c (cl (ckf RET fn l (RET f l))) -> In c L.
Proof.
  intros L H f l I0. unfold closed in H. rewrite forallb_forall in H. specialize (H _ I0). unfold ck1 in H. cbn [fst snd] in H. destruct (memi f EXT); [ left; reflexivity | right ]. cbn [orb] in H.
  destruct (fbody f) as [fn | ]; [ | discriminate H ]. exists fn. split; [ reflexivity | ]. destruct (pb (ckf RET fn l (RET f l))); [ | discriminate H ]. split; [ reflexivity | ].
  intros c Ic. rewrite forallb_forall in H. exact (ex_in c L (H c Ic)).
Qed.

(* ---- the vector leaves: `dest' lives in a stack cell; the other stores are numbers through it ---- *)
Definition isptr (t : type) : bool := match t with Tpointer _ _ => true | _ => false end.
Definition isV (e : expr) : option (ident * type) := match e with Evar y t => Some (y, t) | _ => None end.
Definition isT (e : expr) : option ident := match e with Etempvar x _ => Some x | _ => None end.
Definition isC (e : expr) : bool := match e with Econst_int _ _ => true | _ => false end.
Definition isA (e : expr) : option (expr * expr) := match e with Ebinop o a b _ => match o with Oadd => Some (a, b) | _ => None end | _ => None end.
Definition dst (e : expr) : option (ident * type) := match e with Ederef a t => match isA a with Some (a, b) => match isT a with Some x => if isC b then Some (x, t) else None | None => None end | None => None end | _ => None end.
Lemma isV_eq : forall e y t, isV e = Some (y, t) -> e = Evar y t.
Proof. intros e y t H. destruct e; try discriminate H. injection H as -> ->. reflexivity. Qed.
Lemma isT_eq : forall e x, isT e = Some x -> exists t, e = Etempvar x t.
Proof. intros e x H. destruct e; try discriminate H. injection H as ->. eexists. reflexivity. Qed.
Lemma dst_eq : forall e x t, dst e = Some (x, t) -> exists t1 n t2 t3, e = Ederef (Ebinop Oadd (Etempvar x t1) (Econst_int n t2) t3) t.
Proof.
  intros e x t H. destruct e as [ | | | | | | a t0 | | | | | | | ]; try discriminate H. cbn [dst] in H. destruct a as [ | | | | | | | | | o a b t3 | | | | ]; try discriminate H. cbn [isA] in H. destruct o; try discriminate H.
  destruct (isT a) as [y | ] eqn:E; [ | discriminate H ]. destruct (isT_eq _ _ E) as (t1 & ->). destruct b; try discriminate H. injection H as -> ->. do 4 eexists. reflexivity.
Qed.
Lemma small_bc : forall t, small t = true -> access_mode t = By_copy -> False.
Proof. intros [ | [ | | | ] [ | ] ? | ? ? | [ | ] ? | ? ? | ? ? ? | ? ? ? | ? ? | ? ? ] H E; try discriminate H; discriminate E. Qed.
Section VK.
Variables (d : ident) (P : list ident).
Fixpoint vk (s : statement) : bool := match s with
  | Ssequence a b => vk a && vk b
  | Sset x e => match isV e with Some (y, t) => Pos.eqb y d && isptr t | None => negb (memi x P) end
  | Sassign l r => match isV l with
      | Some (y, t) => match isT r with Some x => Pos.eqb y d && Pos.eqb x d && isptr t | None => false end
      | None => match dst l with Some (x, t) => memi x P && small t | None => false end end
  | Sreturn _ => true
  | _ => false end.
End VK.
Fixpoint ptmps (s : statement) : list ident := match s with Ssequence a b => ptmps a ++ ptmps b | Sset x e => match isV e with Some _ => [x] | None => [] end | _ => [] end.
Definition vkf (f : function) : bool := match fn_vars f, fn_params f with
  | [(d, t)], (d', t') :: ps => Pos.eqb d d' && isptr t && let P := d :: ptmps (fn_body f) in forallb (fun p => negb (memi (fst p) P)) ps && vk d P (fn_body f)
  | _, _ => false end.
Definition nsm (t : type) : bool := match t with Tfunction _ r _ => negb (small r) | _ => true end.
Definition vfs : list ident := vecs.
Lemma vfs_ok : forallb (fun f => forallb (fun p : Clight.program => match (prog_defmap p) ! f with Some (Gfun (Internal fn)) => vkf fn && negb (small (fn_return fn)) | _ => true end) ObjTable.lprogs
  && match fbody f with Some _ => true | None => false end) vfs = true.
Proof. vm_compute. reflexivity. Qed.
Lemma vfs_rat : forallb (fun f => memi f RAT) vfs = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lsq_ty : forallb (fun p : Clight.program => match (prog_defmap p) ! audio_external._load_sequence with Some (Gfun fd) => nsm (type_of_fundef fd) | _ => true end) ObjTable.lprogs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sroots_fo : forallb (fun z => existsb (fun fld => match field_offset (prog_comp_env mario.prog) fld mario_state_members with
  | Errors.OK (dl, Full) => Z.eqb dl z && Z.eqb (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr dl))) dl | _ => false end) CensusV2.chase_root_fields) SROOTS = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sq_ty : forallb (fun p : Clight.program => match (prog_defmap p) ! math_util._sqrtf with Some (Gfun (External ef _ _ _)) => match proj_sig_res (ef_sig ef) with AST.Tsingle => true | _ => false end
  | Some _ => false | None => true end) ObjTable.lprogs = true.
Proof. vm_compute. reflexivity. Qed.

Definition sym_in (x : ident) : bool := existsb (fun p : Clight.program => match (prog_defmap p) ! x with Some _ => true | None => false end) ObjTable.lprogs.
Lemma sy1 : sym_in mario._gMarioState = true. Proof. vm_compute. reflexivity. Qed.
Lemma sy2 : sym_in mario._gMarioAnimsBuf = true. Proof. vm_compute. reflexivity. Qed.
Lemma sy3 : sym_in interaction._gGlobalTimer = true. Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Notation G := (lp_ge lp).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hls : AudioInv.ls_frame_ai lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation MWF := (MWF_real lp bm bc oc0 SafeB).
Notation evf := (eval_funcall function_entry2 G).

Lemma fb_res : forall f fn, fbody f = Some fn -> forall fd, resolves lp f fd -> fd = Internal fn.
Proof using All.
  intros f fn F fd (b & S & Ff). unfold fbody in F.
  assert (Q : exists p, In p ObjTable.lprogs /\ (prog_defmap p) ! f = Some (Gfun (Internal fn))).
  { unfold maps in F. revert F. generalize ObjTable.lprogs. induction l as [ | p l IH ]; cbn [map ffd]; intros F; [ discriminate F | ].
    change (match (prog_defmap p) ! f with Some (Gfun (Internal fn0)) => Some fn0 | _ => ffd (map (fun p0 : Clight.program => prog_defmap p0) l) f end = Some fn) in F.
    destruct ((prog_defmap p) ! f) as [[[g | ? ? ? ?] | ?] | ] eqn:E; try (destruct (IH F) as (q & I0 & Q); exists q; split; [ right; exact I0 | exact Q ]).
    injection F as ->. exists p. split; [ left; reflexivity | exact E ]. }
  destruct Q as (p & I0 & Q). apply In_nth_error in I0 as (i & I0).
  destruct (linkorder_resolves_funct lp _ _ _ (ObjKit.oLO lp H12 i p I0) Q) as (b' & S' & F'). unfold lp_ge in S, Ff. rewrite S in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->. reflexivity.
Qed.

Lemma org : forall f fd, resolves lp f fd -> exists q, In q ObjTable.lprogs /\ (prog_defmap q) ! f = Some (Gfun fd).
Proof using H12.
  intros f fd (b & S & F). rewrite Genv.find_funct_find_funct_ptr in F. apply Genv.find_funct_ptr_iff in F.
  assert (Hdm : (prog_defmap lp) ! f = Some (Gfun fd)) by (apply (Genv.find_def_symbol lp); exists b; split; assumption).
  destruct (CameraModeBody.link_chain_def_origin _ _ _ _ _ H12 Hdm) as [Hq | (q & Hq & Hqd)]; [ exists mario.prog; split; [ left; reflexivity | exact Hq ] | exists q; split; [ right; exact Hq | exact Hqd ] ].
Qed.
Definition K0 (m : mem) : Prop := FfWorld.floor_null bm m \/ exists i, Mem.load Mint32 m bm 20 = Some (Vint i) /\ i <> FirePf.WSND.
Lemma K0_st : forall m m', (forall ch z, In (ch, z) CELLS -> Mem.load ch m' bm z = Mem.load ch m bm z) -> K0 m -> K0 m'.
Proof.
  intros m m' E [N | (i & L & D)].
  - left. unfold FfWorld.floor_null in *. change FfWorld.FFW_FLOOR with 104 in *. rewrite (E Mint32 104 ltac:(unfold CELLS; cbn [In]; auto 10)). exact N.
  - right. exists i. rewrite (E Mint32 20 ltac:(unfold CELLS; cbn [In]; auto 10)). auto.
Qed.
Section I.
Variables gb ab tb : block.
Hypothesis Sbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol G mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol G mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol G interaction._gGlobalTimer = Some tb.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Variable K : mem -> Prop.
Hypothesis K_st : forall m m', (forall ch z, In (ch, z) CELLS -> Mem.load ch m' bm z = Mem.load ch m bm z) -> K m -> K m'.
Variable LL : list (ident * list av).
Hypothesis L_cl : closed LL = true.
Hypothesis L_ext : forallb (fun c => negb (memi (fst c) vecs) || dst_ok (snd c)) LL = true.
Notation Iv := (Iv lp bm gb ab tb SafeB K).
Notation vc := (vc lp bm gb ab tb SafeB).
Notation Hb := (Hb lp bm gb ab tb).
Notation FG := (FG lp bm gb ab tb SafeB K RET).

Lemma iv_in : forall m, MWF m -> dry8 bm m -> K m -> Iv m.
Proof using All.
  intros m HM D8 Km. pose proof (mwf_real_aud lp bm bc oc0 SafeB m HM) as Au. pose proof (mwf_real_aud_blk lp bm bc oc0 SafeB m) as Ab.
  pose proof HM as ((V1 & _ & V3 & V4 & V5 & _) & _ & _ & _ & _ & R5 & R6 & R7 & R8 & _ & _ & R11 & R12 & _ & R14 & _).
  split; [ | split; [ | split; [ exact D8 | split; [ exact Km | exact Au ] ] ] ].
  - split; [ exact V1 | split; [ exact (V3 _ Sgb) | split; [ exact (proj2 (proj2 (proj2 (R14 _ Sab)))) | split; [ exact (V5 _ Stb) | split; [ exact V4 | ] ] ] ] ].
    intros b Q. exact (proj2 (proj2 (proj2 (Ab b HM Q)))).
  - intros b z b' o L. split; [ intros -> E; rewrite E in L; exact (R5 gb b' o Sgb L) | ]. split.
    { intros -> I0. pose proof sroots_fo as SF. rewrite forallb_forall in SF. specialize (SF _ I0). apply existsb_exists in SF as (fld & I1 & E).
      destruct (field_offset (prog_comp_env mario.prog) fld mario_state_members) as [[dl [ | ]] | ] eqn:F; try discriminate E. apply andb_prop in E as (E1 & E2). apply Z.eqb_eq in E1, E2.
      refine (R6 fld dl b' o _ F _). - unfold CensusV2.mem_id. apply existsb_exists. exists fld. split; [ exact I1 | apply Pos.eqb_refl ]. - cbn [Mem.loadv]. rewrite E2, E1. exact L. }
    split; [ intros SB; exact (R7 b z b' o SB L) | ].
    split; [ intros -> E; rewrite E in L; exact (R11 ab b' o Sab L) | split; [ intros -> _; exact (R12 ab _ b' o Sab L) | intros -> E; rewrite E in L; exact (R8 tb _ Stb L b' o eq_refl) ] ].
Qed.

(* a change of the audio blocks only *)
Lemma iv_q2 : forall m m', BodyFrame.Q2 (fun b _ => ~ LsContract.gblk G LsContract.ls_ids b) m m' -> AudioInv.AudioInv G m' -> Iv m -> Iv m'.
Proof using All.
  intros m m' (U & Nx & _ & Pn) Au (V & PM & (w & L & D) & Km & _). pose proof V as (V1 & _).
  assert (NB : ~ QB lp bm) by exact (qb_bm lp bm Sbm).
  assert (E : forall ch b z, ~ QB lp b -> Mem.valid_block m b -> Mem.load ch m' b z = Mem.load ch m b z) by (intros ch b z N Vb; exact (Mem.load_unchanged_on_1 _ _ _ _ _ _ U Vb (fun _ _ => N))).
  split; [ | split; [ | split; [ | split; [ | exact Au ] ] ] ].
  - refine (vb_mono lp bm gb ab tb SafeB m m' _ V). intros b Vb. exact (Plt_Ple_trans _ _ _ Vb Nx).
  - intros b z b' o L1. destruct (qb_dec lp b) as [Q | N].
    + apply (pr_oth bm gb ab tb SafeB); [ exact (qb_o lp bm gb ab tb Sbm Sgb Sab Stb b Q) | intros SB; destruct (HQ b SB Q) ].
    + assert (Vb : Mem.valid_block m b).
      { destruct (plt b (Mem.nextblock m)) as [Y | Y]; [ exact Y | exfalso ]. pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (RP & _). exact (Pn _ _ _ _ Y (RP (Ptrofs.unsigned z) ltac:(cbn [size_chunk]; lia))). }
      apply PM. rewrite <- (E Mint32 b _ N Vb). exact L1.
  - exists w. split; [ rewrite (E Mint32 bm 8 NB V1); exact L | exact D ].
  - refine (K_st m m' _ Km). intros ch z _. exact (E ch bm z NB V1).
Qed.
Lemma triv_vc : forall v, vc AT v.
Proof. intros v. split; [ intros; exact I | discriminate ]. Qed.
Lemma ls_fg : forall l fd, resolves lp audio_external._load_sequence fd -> FG audio_external._load_sequence l fd.
Proof using All.
  intros l fd R vs m t m' vr Ev _ I0. pose proof I0 as (_ & _ & _ & _ & Au). destruct (Hls fd m vs t m' vr Ev R Au) as (Q & Au'). split; [ exact (iv_q2 m m' Q Au' I0) | ].
  assert (T : small (rty fd) = false).
  { pose proof (org _ _ R) as X.
    destruct X as (q & Iq & Dq). pose proof (proj1 (forallb_forall _ _) lsq_ty q Iq) as Y. cbv beta in Y. rewrite Dq in Y. unfold rty. unfold nsm in Y. destruct (type_of_fundef fd); try reflexivity. apply negb_true_iff in Y. exact Y. }
  unfold rcl. rewrite T. change (RET audio_external._load_sequence l) with AT. exact (triv_vc vr).
Qed.
Lemma sq_fg : forall l fd, resolves lp math_util._sqrtf fd -> FG math_util._sqrtf l fd.
Proof using All.
  intros l fd R vs m t m' vr Ev _ I0. destruct R as (b & S & F). pose proof (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vs t m' vr S F Ev) as ->. split; [ exact I0 | ].
  assert (N : np vr).
  { destruct (org _ _ (ex_intro _ b (conj S F))) as (q & Iq & Dq). pose proof (proj1 (forallb_forall _ _) sq_ty q Iq) as Y. cbv beta in Y. rewrite Dq in Y. destruct fd as [ g | ef ts tr cc ]; [ discriminate Y | ].
    inv Ev. match goal with Z : external_call _ _ _ _ _ _ _ |- _ => pose proof (external_call_well_typed _ _ _ _ _ _ _ Z) as W end. destruct (proj_sig_res (ef_sig ef)); try discriminate Y. intros b' o ->. exact W. }
  apply np_vc; [ exact N | ]. unfold rcl. destruct (small (rty fd)); [ discriminate | ]. destruct (RET math_util._sqrtf l); discriminate.
Qed.

(* ---- the walk of a vector leaf ---- *)
Section VW.
Variables (d : ident) (P : list ident) (lb : block) (td : type) (e : env).
Hypothesis He : e ! d = Some (lb, td).
Hypothesis Hlb : Hb lb /\ ~ SafeB lb.
Hypothesis Hd : memi d P = true.
Definition pg (v : val) : Prop := forall b o, v = Vptr b o -> Hb b.
Definition VI (le : temp_env) (m : mem) : Prop := Iv m /\ (forall v, Mem.load Mint32 m lb 0 = Some v -> pg v) /\ forall x v, memi x P = true -> le ! x = Some v -> pg v.
Lemma vw_run : forall s le m t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out -> vk d P s = true -> VI le m -> VI le' m'.
Proof using All.
  induction s; intros le m t0 le' m' out X W (I0 & C & T); cbn [vk] in W; try discriminate W.
  - assert (A : exists b o v2 v bf, eval_lvalue G e le m e0 b o bf /\ eval_expr G e le m e1 v2 /\ sem_cast v2 (typeof e1) (typeof e0) m = Some v /\ assign_loc G (typeof e0) m b o bf v m' /\ le' = le) by (inv X; do 5 eexists; repeat split; eassumption).
    clear X. destruct A as (b & o & v2 & v & bf & L1 & E2 & Ca & As & ->).
    destruct (isV e0) as [[y ty] | ] eqn:EV0.
    + apply isV_eq in EV0. subst e0. destruct (isT e1) as [x | ] eqn:ET; [ | discriminate W ]. destruct (isT_eq _ _ ET) as (tx & ->). clear ET. apply andb_prop in W as (W & Pt). apply andb_prop in W as (Y & X). apply Pos.eqb_eq in Y, X. subst y x.
      assert (Vg : pg v). { intros b' o' ->. destruct (cast_ptr _ _ _ _ _ _ Ca) as (-> & _). inv E2; [ exact (T d _ Hd ltac:(eassumption) b' o' eq_refl) | match goal with Z : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Z end ]. }
      inv L1; [ | match goal with Z : e ! d = None |- _ => clear - He Z; exfalso; rewrite He in Z; discriminate Z end ]. match goal with Z : e ! d = Some _ |- _ => rewrite He in Z; injection Z as <- <- end. cbn [typeof] in As. destruct td; try discriminate Pt.
      inv As; [ | match goal with Z : access_mode _ = By_copy |- _ => discriminate Z end ]. match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. match goal with Z : Mem.storev _ _ _ _ = _ |- _ => rename Z into St end. cbn [Mem.storev] in St.
      split; [ | split; [ | exact T ] ].
      * refine (iv_store lp H12 bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms K K_st HQ _ _ _ _ _ _ St (or_introl (proj1 (proj1 (proj1 Hlb)))) _ _ I0); [ intros b' o' E; apply (pr_oth bm gb ab tb SafeB); [ exact (proj1 (proj1 Hlb)) | intros SB; destruct (proj2 Hlb SB) ] | intros Q; destruct (proj2 (proj1 Hlb) Q) ].
      * intros v0 L0 b' o' ->. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St L0) as [(E & _) | N]; [ exact (Vg b' o' E) | ]. exact (C (Vptr b' o') ltac:(rewrite <- L0; symmetry; exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ N)) b' o' eq_refl).
    + destruct (dst e0) as [[x ty] | ] eqn:ED; [ | discriminate W ]. destruct (dst_eq _ _ _ ED) as (tx & n & tn & tb0 & ->). clear ED EV0.
      apply andb_prop in W as (MX & Sm). cbn [typeof] in *.
      assert (Nv : np v). { intros b' o' ->. destruct (cast_ptr _ _ _ _ _ _ Ca) as (_ & Z). congruence. }
      inv L1. match goal with Z : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv Z; [ | match goal with Z' : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Z' end ] end.
      match goal with Z : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => destruct (add_ptr _ _ _ _ _ _ _ _ Z) as [(o' & ->) | (o' & Z')]; [ | exfalso; clear - Z'; discriminate Z' ] end.
      assert (HB : Hb b) by exact (T x _ MX ltac:(eassumption) b o' eq_refl).
      inv As; [ | match goal with Z : access_mode _ = By_copy |- _ => destruct (small_bc _ Sm Z) end ].
      match goal with Z : Mem.storev _ _ _ _ = _ |- _ => rename Z into St end. cbn [Mem.storev] in St.
      split; [ | split; [ | exact T ] ].
      * refine (iv_store lp H12 bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms K K_st HQ _ _ _ _ _ _ St (or_introl (proj1 (proj1 HB))) _ (fun _ => Nv) I0). intros b' o1 E. destruct (Nv b' o1 E).
      * intros v0 L0 b' o1 ->. destruct (Mem.load_pointer_store _ _ _ _ _ _ _ _ _ _ _ St L0) as [(E & _) | N]; [ destruct (Nv b' o1 E) | ]. exact (C (Vptr b' o1) ltac:(rewrite <- L0; symmetry; exact (Mem.load_store_other _ _ _ _ _ _ St _ _ _ N)) b' o1 eq_refl).
  - assert (A : exists v, eval_expr G e le m e0 v /\ le' = PTree.set i v le /\ m' = m) by (inv X; eexists; repeat split; eassumption). clear X. destruct A as (v & E1 & -> & ->).
    split; [ exact I0 | split; [ exact C | ] ]. intros y w My Gy. rewrite PTree.gsspec in Gy. destruct (peq y i) as [-> | N]; [ injection Gy as <- | exact (T y w My Gy) ].
    destruct (isV e0) as [[z tz] | ] eqn:EV0; [ | rewrite My in W; discriminate W ]. apply isV_eq in EV0. subst e0. apply andb_prop in W as (Y & Pt). apply Pos.eqb_eq in Y. subst z.
    inv E1. match goal with Z : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Z; [ | match goal with Z : e ! d = None |- _ => clear - He Z; exfalso; rewrite He in Z; discriminate Z end ] end. match goal with Z : e ! d = Some _ |- _ => rewrite He in Z; injection Z as <- <- end. cbn [typeof] in *. destruct td; try discriminate Pt.
    match goal with Z : deref_loc _ _ _ _ _ _ |- _ => inv Z end; try match goal with Z : access_mode _ = By_reference |- _ => discriminate Z | Z : access_mode _ = By_copy |- _ => discriminate Z end. match goal with Z : access_mode _ = _ |- _ => injection Z as <- end. exact (C v ltac:(eassumption)).
  - apply andb_prop in W as (W1 & W2). inv X; [ | eapply IHs1; [ eassumption | exact W1 | exact (conj I0 (conj C T)) ] ].
    eapply IHs2; [ eassumption | exact W2 | ]. eapply IHs1; [ eassumption | exact W1 | exact (conj I0 (conj C T)) ].
  - inv X; exact (conj I0 (conj C T)).
Qed.
End VW.
Lemma bind_n : forall P ps vs le0 le, forallb (fun p : ident * type => negb (memi (fst p) P)) ps = true -> bind_parameter_temps ps vs le0 = Some le -> forall x, memi x P = true -> le ! x = le0 ! x.
Proof.
  intros P. induction ps as [ | [y t] ps IH ]; intros [ | v vs ] le0 le H B x M; cbn [bind_parameter_temps] in B; try discriminate B; [ injection B as <-; reflexivity | ].
  cbn [forallb fst] in H. apply andb_prop in H as (H1 & H2). rewrite (IH _ _ _ H2 B x M). apply PTree.gso. intros ->. rewrite M in H1. discriminate H1.
Qed.
Lemma undef_n : forall l x v, (create_undef_temps l) ! x = Some v -> v = Vundef.
Proof. exact FirePf.undef_le. Qed.
Lemma vec_fg : forall f l fd, In f vfs -> dst_ok l = true -> resolves lp f fd -> FG f l fd.
Proof using All.
  intros f l fd If Dl R vs m t m' vr Ev Vs I0. pose proof (proj1 (forallb_forall _ _) vfs_ok f If) as Q. cbv beta in Q. apply andb_prop in Q as (Q & Qb).
  destruct (fbody f) as [fn | ] eqn:Fb; [ | discriminate Qb ]. pose proof (fb_res f fn Fb fd R) as ->.
  assert (Q' : vkf fn && negb (small (fn_return fn)) = true).
  { unfold fbody, maps in Fb. clear - Fb Q. revert Fb Q. generalize ObjTable.lprogs. induction l as [ | p l IH ]; cbn [map ffd forallb]; intros F Q; [ discriminate F | ]. apply andb_prop in Q as (Q1 & Q2).
    change (match (prog_defmap p) ! f with Some (Gfun (Internal fn0)) => Some fn0 | _ => ffd (map (fun p0 : Clight.program => prog_defmap p0) l) f end = Some fn) in F.
    destruct ((prog_defmap p) ! f) as [[[g | ? ? ? ?] | ?] | ]; try exact (IH F Q2). injection F as ->. exact Q1. }
  apply andb_prop in Q' as (Qv & Qr). apply negb_true_iff in Qr.
  assert (RA : RET f l = AT) by (unfold RET; rewrite (proj1 (forallb_forall _ _) vfs_rat f If); reflexivity).
  split; [ | unfold rcl, rty; cbn [type_of_fundef]; unfold type_of_function; rewrite Qr, RA; exact (triv_vc vr) ].
  unfold vkf in Qv. destruct (fn_vars fn) as [ | [d t0] [ | ] ] eqn:EV; try discriminate Qv. destruct (fn_params fn) as [ | [d' t'] ps ] eqn:EP; try discriminate Qv.
  cbv zeta in Qv. apply andb_prop in Qv as (Qv & Q3). apply andb_prop in Qv as (Qd & Qp). apply andb_prop in Q3 as (Q3 & Q4). apply Pos.eqb_eq in Qd. subst d'. set (P := d :: ptmps (fn_body fn)) in *.
  assert (Hd : memi d P = true) by (unfold P; cbn; rewrite Pos.eqb_refl; reflexivity).
  inv Ev. match goal with Z : function_entry2 _ _ _ _ _ _ _ |- _ => inv Z end. rewrite EV in *. rewrite EP in *.
  match goal with Z : alloc_variables _ _ _ _ _ _ |- _ => inv Z end. match goal with Z : alloc_variables _ _ _ [] _ _ |- _ => inv Z end.
  match goal with Z : Mem.alloc _ _ _ = _ |- _ => rename Z into Al end. destruct (iv_alloc lp H12 bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms K K_st HQ _ _ _ _ _ Al I0) as (I1 & Hlb).
  match goal with Z : bind_parameter_temps _ _ _ = _ |- _ => rename Z into B end. destruct vs as [ | v0 vs ]; [ discriminate B | ]. cbn [bind_parameter_temps] in B.
  destruct l as [ | a0 l ]; [ discriminate Dl | ]. inversion Vs as [ | ? ? ? ? V0 _ ]; subst.
  assert (G0 : pg v0) by (intros b o ->; pose proof (proj1 V0 b o eq_refl) as X; destruct a0; try discriminate Dl; [ exact (sf_h lp bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms HQ _ X) | exact (proj1 X) | exact X ]).
  match goal with Z : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (vw_run d P _ t0 _ (PTree.gss _ _ _) Hlb Hd _ _ _ _ _ _ _ Z Q4) as W end.
  match type of B with _ = Some ?L => match type of Al with _ = (?M, ?bb) => assert (V1 : VI P bb L M) end end.
  { split; [ exact I1 | split ].
    - intros v L0 b o ->. pose proof (Mem.load_alloc_same _ _ _ _ _ Al _ _ _ L0) as X. discriminate X.
    - intros x v Mx Gx. rewrite (bind_n P ps vs _ _ Q3 B x Mx) in Gx. rewrite PTree.gsspec in Gx. destruct (peq x d); [ injection Gx as <-; exact G0 | ]. rewrite (undef_n _ _ _ Gx). intros b o; discriminate. }
  destruct (W V1) as (I2 & _). match goal with Z : Mem.free_list _ _ = Some _ |- _ => refine (iv_free_list lp H12 bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms K K_st HQ _ _ _ Z _ I2) end.
  intros b lo hi X. unfold blocks_of_env in X. apply in_map_iff in X as ([x [b0 t2]] & E & X). unfold block_of_binding in E. injection E as -> _ _. apply PTree.elements_complete in X.
  rewrite PTree.gsspec in X. destruct (peq x d); [ injection X as <- _; exact (proj1 (proj1 (proj1 Hlb))) | rewrite PTree.gempty in X; discriminate X ].
Qed.

(* ---- the walk ---- *)
Lemma res_eq : forall f fd, resolves lp f fd -> forall f0, f = f0 -> resolves lp f0 fd.
Proof. intros f fd R f0 <-. exact R. Qed.
Lemma ext_ok : forall f l fd, memi f EXT = true -> In (f, l) LL -> resolves lp f fd -> FG f l fd.
Proof using All.
  intros f l fd M I0 R. destruct (memi f vecs) eqn:V.
  - apply (vec_fg f l fd); [ exact (memi_in _ _ V) | | exact R ]. pose proof (proj1 (forallb_forall _ _) L_ext _ I0) as Q. cbn [fst snd] in Q. rewrite V in Q. exact Q.
  - assert (E : f = math_util._sqrtf \/ f = audio_external._load_sequence).
    { apply memi_in in M. unfold EXT, vecs in *. cbn [map memi In D.memi] in *. repeat (destruct M as [<- | M]; [ first [ left; reflexivity | right; reflexivity | vm_compute in V; discriminate V ] | ]). destruct M. }
    destruct E as [-> | ->]; [ exact (sq_fg l fd R) | exact (ls_fg l fd R) ].
Qed.
Lemma cmpi_ok : forall f l, In (f, l) LL -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf RET fn l (RET f l)) = [] /\ forall c, In c (cl (ckf RET fn l (RET f l))) -> In c LL) \/ FG f l fd.
Proof using All.
  intros f l I0 fd R. destruct (closed_in LL L_cl f l I0) as [M | (fn & Fb & A & B)]; [ right; exact (ext_ok f l fd M I0 R) | left ].
  exists fn. split; [ exact (fb_res f fn Fb fd R) | exact (conj A B) ].
Qed.
Theorem cmpi_run : forall f l, In (f, l) LL -> forall fd vs m t m' vr, resolves lp f fd -> evf m fd vs t m' vr -> Forall2 vc l vs -> Iv m -> Iv m'.
Proof using All.
  intros f l I0 fd vs m t m' vr R Ev Vs I1.
  refine (proj1 (proj2 (run_ok lp H12 bm gb ab tb SafeB Sbm Sgb Sab Stb Hsyms K K_st HQ RET (fun c => In c LL) cmpi_ok) m fd vs t m' vr Ev f l I0 R Vs I1)).
Qed.
End I.

Lemma sym_ex : forall x, sym_in x = true -> exists b, Genv.find_symbol G x = Some b.
Proof using H12.
  intros x H. unfold sym_in in H. apply existsb_exists in H as (q & I0 & E). apply In_nth_error in I0 as (i & I0). pose proof (ObjKit.oLO lp H12 i q I0) as LO.
  destruct ((prog_defmap q) ! x) as [gd | ] eqn:D; [ | discriminate E ]. destruct (prog_defmap_linkorder _ _ _ _ (proj1 LO) D) as (gd' & D' & _).
  destruct (proj1 (Genv.find_def_symbol lp _ _) D') as (b & S & _). exists b. exact S.
Qed.
(* a function of a closed list, called with Mario's state, from MWF_real; K is any fact about the cells CELLS *)
Theorem list_dry : forall (K : mem -> Prop) LL, (forall m m', (forall ch z, In (ch, z) CELLS -> Mem.load ch m' bm z = Mem.load ch m bm z) -> K m -> K m') ->
  closed LL = true -> forallb (fun c => negb (memi (fst c) vecs) || dst_ok (snd c)) LL = true -> forall f, In (f, [AP 0]) LL ->
  forall fd v m t m' vr, (forall b o, v = Vptr b o -> b = bm /\ o = Ptrofs.zero) -> Genv.find_symbol G level_update._gMarioStates = Some bm -> resolves lp f fd ->
  MWF m -> evf m fd [v] t m' vr -> dry8 bm m -> K m -> dry8 bm m' /\ K m'.
Proof using All.
  intros K LL K_st LC LE f IL fd v m t m' vr Hv Sbm R HM Ev D8 Km.
  destruct (sym_ex mario._gMarioState sy1) as (gb & Sgb). destruct (sym_ex mario._gMarioAnimsBuf sy2) as (ab & Sab). destruct (sym_ex interaction._gGlobalTimer sy3) as (tb & Stb).
  pose proof (cmpi_run gb ab tb Sbm Sgb Sab Stb (fun b => mwf_real_aud_safe lp bm bc oc0 SafeB m b HM) K K_st LL LC LE _ _ IL fd _ m t m' vr R Ev) as Q.
  destruct Q as (_ & _ & D & Km' & _); [ | exact (iv_in gb ab tb Sbm Sgb Sab Stb (fun b => mwf_real_aud_safe lp bm bc oc0 SafeB m b HM) K K_st LL LC LE m HM D8 Km) | exact (conj D Km') ].
  constructor; [ | constructor ]. split; [ exact Hv | discriminate ].
Qed.
Theorem mpi_dry : forall fd v m t m' vr, (forall b o, v = Vptr b o -> b = bm /\ o = Ptrofs.zero) -> Genv.find_symbol G level_update._gMarioStates = Some bm -> resolves lp interaction._mario_process_interactions fd ->
  MWF m -> evf m fd [v] t m' vr -> dry8 bm m -> K0 m -> dry8 bm m' /\ K0 m'.
Proof using All. exact (list_dry K0 CMPI K0_st (proj1 mpi_closed) mpi_ext _ (ex_in _ _ (proj2 mpi_closed))). Qed.
End S.
