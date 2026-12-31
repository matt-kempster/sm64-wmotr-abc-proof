(* DryAct.v -- the 72 handlers of R_noA (DryProbe.HS): a run that ends with a good floorHeight keeps DryActSound.Iv in mode KA, *)
(* i.e. particleFlags without the bits WAT and a sound word that is not the water sound; from contracts for the leaves only (leaves, spawns). *)
(* The good floorHeight at the end: HeightInvariant.InRange of the end's cells (FrameSplit.chain_step). *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Ctypesdefs Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjKit.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound Unwired.DryActOne Unwired.DryActStep Unwired.DryActRed.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Definition PAS : ident := mario_step._perform_air_step.
Definition PGS : ident := mario_step._perform_ground_step.
Definition STEPS : list ident := [PAS; PGS].
Definition SPWN : ident := mario._play_sound_and_spawn_particles.
Definition LV : list ident := SP ++ map ident_of_string ["dma_read"; "sqrtf"]%string.
Notation calls := (list (ident * list av)).
Definition cls (W : list (Z * Z)) (roots : calls) : calls := let '(_, done, _, _) := go W RET (LV ++ STEPS) 3000 roots [] [] [] in done.
(* the handlers and what the dispatchers call beside them, the steps being leaves *)
Definition ACL : calls := Eval vm_compute in cls W0 (cHS ++ cDS).
(* inside a step *)
Definition BCL : calls := Eval vm_compute in cls W1 (cl (ckf W1 RET mario_step.f_perform_air_step [AP 0; AN] AN) ++ cl (ckf W1 RET mario_step.f_perform_ground_step [AP 0] AN)).
(* after a step's sound store *)
Fixpoint peel (n : nat) (s : statement) : statement := match n, s with S k, Ssequence _ q => peel k q | _, _ => s end.
Definition RA : statement := peel 5 (fn_body mario_step.f_perform_air_step).
Definition RG : statement := peel 2 (fn_body mario_step.f_perform_ground_step).
Lemma sh_a : shape (fn_body mario_step.f_perform_air_step) RA.
Proof. unfold RA. cbn [fn_body mario_step.f_perform_air_step peel]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Qed.
Lemma sh_g : shape (fn_body mario_step.f_perform_ground_step) RG.
Proof. unfold RG. cbn [fn_body mario_step.f_perform_ground_step peel]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Qed.
Definition ckR (f : function) (l : list av) (R : statement) : res := ck W0 RET AN (map fst (fn_vars f)) (infer RET f l) R.
Definition RCL : calls := Eval vm_compute in cls W0 (cl (ckR mario_step.f_perform_air_step [AP 0; AN] RA) ++ cl (ckR mario_step.f_perform_ground_step [AP 0] RG)).

Definition inl (l : calls) (c : ident * list av) : bool := existsb (ceq c) l.
Definition good_c (W : list (Z * Z)) (l : calls) (c : ident * list av) : bool :=
  memi (fst c) LV || match ck1 W RET c with Some x => match pb x with [] => forallb (inl l) (cl x) | _ => false end | None => false end.
Lemma bcl_ok : forallb (good_c W1 BCL) BCL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rcl_ok : forallb (good_c W0 RCL) RCL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma acl_ok : forallb (fun c => memi (fst c) STEPS || good_c W0 ACL c) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sp_out : forallb (fun c => negb (Pos.eqb (fst c) SPWN)) (BCL ++ RCL) = true /\ forallb (fun c => negb (Pos.eqb (fst c) SPWN) || match snd c with [AP 0; AN; AN] => true | _ => false end) ACL = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma st_args : forallb (fun c => negb (memi (fst c) STEPS) || if Pos.eqb (fst c) PAS then alb (snd c) [AP 0; AN] else alb (snd c) [AP 0]) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Definition stepc (f : function) (l : list av) (R : statement) : bool :=
  match pb (ckf W1 RET f l AN) with [] => true | _ => false end && forallb (inl BCL) (cl (ckf W1 RET f l AN)) && aveq (gt (infer RET f l) mario._m) (AP 0)
  && match pb (ckR f l R) with [] => true | _ => false end && forallb (inl RCL) (cl (ckR f l R)).
Lemma step_c : stepc mario_step.f_perform_air_step [AP 0; AN] RA = true /\ stepc mario_step.f_perform_ground_step [AP 0] RG = true.
Proof. split; vm_compute; reflexivity. Qed.

(* the functions that may reach a step; each makes at most one step per run *)
Definition fs : list ident := Eval vm_compute in nodup Pos.eq_dec (map fst ACL).
Definition cntf (O : list ident) (f : ident) : nat := match fbody f with Some fn => cnt O (fn_body fn) | None => 0 end.
Fixpoint ones (n : nat) (O : list ident) := match n with O => O | S k => ones k (STEPS ++ filter (fun f => negb (memi f STEPS) && negb (memi f LV) && negb (Nat.eqb (cntf O f) 0)) fs) end.
Definition ONES : list ident := Eval vm_compute in ones 6 STEPS.
Lemma one_cnt : forallb (fun f => memi f STEPS || (Nat.leb (cntf ONES f) 1 && negb (memi f LV))) ONES = true.
Proof. vm_compute. reflexivity. Qed.
Lemma one_free : forallb (fun c => memi (fst c) ONES || memi (fst c) LV || match ck1 W0 RET c with Some x => forallb (fun d => negb (memi (fst d) ONES)) (cl x) | None => false end) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma one_ind : forallb (fun g => negb (memi g ONES)) (CAMF ++ INTF ++ ACTF) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma st_ones : forallb (fun f => memi f ONES) STEPS = true /\ forallb (fun c => inl ACL c) cHS = true.
Proof. split; vm_compute; reflexivity. Qed.

(* the dispatchers, their switch cut to one arm *)
Definition dsp_c (d : ident) (n : Z) : bool := match fbody d with
  | Some f => match fn_vars f, pb (ckD d n) with [], [] => forallb (inl ACL) (cl (ckD d n)) && Nat.leb (cnt ONES (red n (fn_body f))) 1 && les (infer RET f [AP 0]) (fn_params f) [AP 0] | _, _ => false end
  | None => false end.
Lemma dsp_ok : forallb (fun d => forallb (dsp_c d) NoAActions.R_noA_list) DISP5 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma aveq_t : forall a b, aveq a b = true -> a = b.
Proof. intros a b H; destruct a, b; try discriminate H; try reflexivity; first [ apply Z.eqb_eq in H | apply Pos.eqb_eq in H ]; subst; reflexivity. Qed.
Lemma alb_t : forall l k, alb l k = true -> l = k.
Proof. induction l as [ | a l IH ]; intros [ | b k ] H; try discriminate H; [ reflexivity | ]. cbn in H. apply andb_prop in H as (H1 & H2). rewrite (aveq_t _ _ H1), (IH _ H2). reflexivity. Qed.
Lemma ceq_t : forall c d, ceq c d = true -> c = d.
Proof. intros [f l] [g k] H. unfold ceq in H. cbn [fst snd] in H. apply andb_prop in H as (H1 & H2). apply Pos.eqb_eq in H1. subst g. rewrite (alb_t _ _ H2). reflexivity. Qed.
Lemma inl_t : forall l c, inl l c = true -> In c l.
Proof. intros l c H. apply existsb_exists in H as (d & I0 & E). rewrite (ceq_t _ _ E). exact I0. Qed.
Lemma fa : forall (A : Type) (p : A -> bool) l x, forallb p l = true -> In x l -> p x = true.
Proof. intros A p l x H I0. exact (proj1 (forallb_forall _ _) H x I0). Qed.
Lemma good_t : forall W l f a, good_c W l (f, a) = true -> memi f LV = false -> exists fn, fbody f = Some fn /\ pb (ckf W RET fn a (RET f a)) = [] /\ forall c, In c (cl (ckf W RET fn a (RET f a))) -> In c l.
Proof.
  intros W l f a H N. unfold good_c in H. cbn [fst] in H. rewrite N in H. unfold ck1 in H. cbn [fst snd] in H. destruct (fbody f) as [fn | ]; [ | discriminate H ]. exists fn. split; [ reflexivity | ].
  cbn [orb] in H. destruct (pb (ckf W RET fn a (RET f a))); [ | discriminate H ]. split; [ reflexivity | ]. intros c I0. exact (inl_t _ _ (fa _ _ _ _ H I0)).
Qed.
Lemma ffd_in : forall l f fn, ffd l f = Some fn -> exists M, In M l /\ M ! f = Some (Gfun (Internal fn)).
Proof.
  induction l as [ | M l IH ]; intros f fn F; cbn [ffd] in F; [ discriminate F | ].
  destruct (M ! f) as [[[g | ? ? ? ?] | ?] | ] eqn:E; try (destruct (IH f fn F) as (q & I0 & Q); exists q; split; [ right; exact I0 | exact Q ]). injection F as ->. exists M. split; [ left; reflexivity | exact E ].
Qed.
Lemma ind_free : forall t, forallb (fun g => negb (memi g ONES)) (IND t) = true.
Proof.
  intros t. pose proof one_ind as H. rewrite !forallb_app in H. apply andb_prop in H as (A & H). apply andb_prop in H as (B & C).
  unfold IND. destruct (type_eq t CAMTY); [ exact A | ]. destruct (type_eq t INTTY); [ exact B | ]. destruct (type_eq t ACTTY); [ exact C | reflexivity ].
Qed.

(* the leaves write their first argument: where it is in Mario's state (12 bytes from there), it is off the protected cells and the root pointers *)
Lemma leaf_dst : forallb (fun c => negb (memi (fst c) LV) || Pos.eqb (fst c) SPWN || match snd c with
  | AP z :: _ => (0 <=? z) && (z + 12 <=? 200) && forallb (fun w => (z + 12 <=? fst w) || (fst w + snd w <=? z)) W0 && forallb (fun r => (z + 12 <=? r) || (r + 4 <=? z)) SROOTS
  | (AT | AG | AB _) :: _ => false | _ => true end) (ACL ++ BCL ++ RCL) = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation ge := (lp_ge lp).
Variables bm gb ab tb rb : block.
Variable yx : xblk.
Variable SafeB : block -> Prop.
Hypothesis Sbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.
Hypothesis Sgb : Genv.find_symbol ge mario._gMarioState = Some gb.
Hypothesis Sab : Genv.find_symbol ge mario._gMarioAnimsBuf = Some ab.
Hypothesis Stb : Genv.find_symbol ge interaction._gGlobalTimer = Some tb.
Hypothesis Srb : Genv.find_symbol ge mario._sTerrainSounds = Some rb.
Hypothesis Hrb : Xok ge SafeB rb yx.
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis HQ : forall b, SafeB b -> ~ QB lp b.
Notation evf := (eval_funcall function_entry2 ge).
Notation Iv := (DryActSound.Iv lp bm gb ab tb rb yx SafeB).
Notation vc := (DryActSound.vc lp bm gb ab tb rb yx SafeB).
Notation FG := (DryActSound.FG lp bm gb ab tb rb yx SafeB).
Notation KA := (DryActOne.KA bm rb).
Notation KB := (DryActOne.KB bm rb).
Notation KX := (DryActOne.KX bm).
Notation KR := (DryActStep.KR bm rb).
Notation Good := (DryActOne.Good bm).
Notation Kst := (DryActOne.Kst bm rb).

(* the contracts still to be proved: the leaf calls that occur, for any mode; and the one function that sets the bits *)
Definition LEAF : calls := filter (fun c => memi (fst c) LV && negb (Pos.eqb (fst c) SPWN)) (ACL ++ BCL ++ RCL).
Hypothesis leaves : forall mk W K, mk = 4448 \/ mk = 0 -> W = W0 \/ W = W1 -> Kst W K -> forall f l, In (f, l) LEAF -> forall fd, resolves lp f fd -> FG mk K RET f l fd.
Hypothesis spawns : forall mk K, (mk = 4448 /\ K = KA) \/ (mk = 0 /\ exists x, K = KX x) -> forall fd, resolves lp SPWN fd -> FG mk K RET SPWN [AP 0; AN; AN] fd.

Lemma fb_res : forall f fn, fbody f = Some fn -> forall fd, resolves lp f fd -> fd = Internal fn.
Proof using H12.
  intros f fn F fd (b & S & Ff). unfold fbody in F.
  assert (Q : exists p, In p ObjTable.lprogs /\ (prog_defmap p) ! f = Some (Gfun (Internal fn))).
  { destruct (ffd_in _ _ _ F) as (M & I0 & Q). unfold maps in I0. apply in_map_iff in I0 as (p & <- & I0). exists p. split; [ exact I0 | exact Q ]. }
  destruct Q as (p & I0 & Q). apply In_nth_error in I0 as (i & I0).
  destruct (linkorder_resolves_funct lp _ _ _ (ObjKit.oLO lp H12 i p I0) Q) as (b' & S' & F'). unfold lp_ge in S, Ff. rewrite S in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->. reflexivity.
Qed.
Lemma leaf_fg : forall mk W K L f l, mk = 4448 \/ mk = 0 -> W = W0 \/ W = W1 -> Kst W K -> incl L (ACL ++ BCL ++ RCL) -> In (f, l) L -> memi f LV = true -> f <> SPWN -> forall fd, resolves lp f fd -> FG mk K RET f l fd.
Proof using All.
  intros mk W K L f l A B C D E M N fd R. refine (leaves mk W K A B C f l _ fd R). apply filter_In. split; [ exact (D _ E) | ]. cbn [fst]. rewrite M. destruct (Pos.eqb_spec f SPWN); [ contradiction | reflexivity ].
Qed.
Lemma hok_g : forall W K L, W = W0 \/ W = W1 -> Kst W K -> forallb (good_c W L) L = true -> incl L (BCL ++ RCL) -> DryActStep.HoksW lp bm gb ab tb rb yx SafeB RET W K (fun c => In c L).
Proof using All.
  intros W K L A B C D f l I0 fd R. pose proof (fa _ _ _ _ C I0) as G. destruct (memi f LV) eqn:M.
  - right. refine (leaf_fg 4448 W K L f l (or_introl eq_refl) A B (fun x Hx => in_or_app _ _ _ (or_intror (D x Hx))) I0 M _ fd R).
    pose proof (fa _ _ _ _ (proj1 sp_out) (D _ I0)) as Z. cbn [fst] in Z. intros ->. rewrite Pos.eqb_refl in Z. discriminate Z.
  - left. destruct (good_t W L f l G M) as (fn & Fb & P & Q). exists fn. split; [ exact (fb_res f fn Fb fd R) | split; [ exact P | exact Q ] ].
Qed.
Definition hokB := hok_g W1 KB BCL (or_intror eq_refl) (DryActOne.kb1 bm rb) bcl_ok (fun x H => in_or_app _ _ _ (or_introl H)).
Definition hokR v x := hok_g W0 (KR v x) RCL (or_introl eq_refl) (DryActStep.kr0 bm rb v x) rcl_ok (fun x H => in_or_app _ _ _ (or_intror H)).

(* the two steps; inside them the quarter steps and check_ledge_grab are covered by the check of mode B *)
Lemma step_fg : forall f l, In (f, l) ACL -> memi f STEPS = true -> forall fd, resolves lp f fd -> DryActOne.FG1 lp bm gb ab tb rb yx SafeB RET f l fd.
Proof using All.
  intros f l I0 M fd R. pose proof (fa _ _ _ _ st_args I0) as A. cbn [fst snd] in A. rewrite M in A. cbn [negb orb] in A.
  assert (G : forall fn a Rs, shape (fn_body fn) Rs -> stepc fn a Rs = true -> RET f a = AN -> DryActOne.FG1 lp bm gb ab tb rb yx SafeB RET f a (Internal fn)).
  { intros fn a Rs Sh C E. unfold stepc in C. apply andb_prop in C as (C & C5). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
    refine (step_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms HQ RET (fun c => In c BCL) (fun c => In c RCL) hokB hokR f fn Rs Sh a _ _ _); rewrite E.
    - destruct (pb (ckf W1 RET fn a AN)); [ reflexivity | discriminate C1 ].
    - intros c Hc. exact (inl_t _ _ (fa _ _ _ _ C2 Hc)).
    - split; [ exact (aveq_t _ _ C3) | ]. split; [ unfold ckR in C4; destruct (pb (ck W0 RET AN (map fst (fn_vars fn)) (infer RET fn a) Rs)); [ reflexivity | discriminate C4 ] | intros c Hc; exact (inl_t _ _ (fa _ _ _ _ C5 Hc)) ]. }
  destruct (Pos.eqb_spec f PAS) as [-> | N].
  - apply alb_t in A. subst l. rewrite (fb_res PAS mario_step.f_perform_air_step ltac:(vm_compute; reflexivity) fd R). exact (G _ _ _ sh_a (proj1 step_c) ltac:(vm_compute; reflexivity)).
  - apply alb_t in A. subst l. assert (f = PGS) as -> by (unfold STEPS in M; cbn [DryProbe.memi] in M; destruct (Pos.eqb_spec f PAS); [ contradiction | ]; destruct (Pos.eqb_spec f PGS); [ assumption | discriminate M ]).
    rewrite (fb_res PGS mario_step.f_perform_ground_step ltac:(vm_compute; reflexivity) fd R). exact (G _ _ _ sh_g (proj2 step_c) ltac:(vm_compute; reflexivity)).
Qed.
Lemma one_stp : forall f, memi f STEPS = true -> memi f ONES = true.
Proof. intros f M. exact (fa _ _ _ _ (proj1 st_ones) (DryActSound.memi_in f STEPS M)). Qed.
Lemma hok0 : forall mk K, (mk = 4448 /\ K = KA) \/ (mk = 0 /\ exists x, K = KX x) -> DryActOne.Hoks lp bm gb ab tb rb yx SafeB RET (fun c => In c ACL) ONES mk K.
Proof using All.
  intros mk K Mo f l (I0 & N1) fd R. cbn [fst] in N1. pose proof (fa _ _ _ _ acl_ok I0) as G. cbn [fst] in G.
  destruct (memi f STEPS) eqn:MS; [ rewrite (one_stp f MS) in N1; discriminate N1 | ]. cbn [orb] in G. destruct (memi f LV) eqn:M.
  - right. destruct (Pos.eq_dec f SPWN) as [-> | N].
    + pose proof (fa _ _ _ _ (proj2 sp_out) I0) as Z. cbn [fst snd] in Z. rewrite Pos.eqb_refl in Z. cbn [negb orb] in Z.
      repeat match type of Z with match ?x with _ => _ end = true => destruct x; try discriminate Z end. exact (spawns mk K Mo fd R).
    + refine (leaf_fg mk W0 K ACL f l _ (or_introl eq_refl) _ (fun x Hx => in_or_app _ _ _ (or_introl Hx)) I0 M N fd R);
        [ destruct Mo as [(-> & _) | (-> & _)]; auto | destruct Mo as [(_ & ->) | (_ & x & ->)]; [ exact (DryActOne.ka0 bm rb) | exact (DryActOne.kx0 bm rb x) ] ].
  - left. destruct (good_t W0 ACL f l G M) as (fn & Fb & P & Q). exists fn. split; [ exact (fb_res f fn Fb fd R) | split; [ exact P | ] ]. intros c Hc. split; [ exact (Q c Hc) | ].
    pose proof (fa _ _ _ _ one_free I0) as Z. unfold ck1 in Z. cbn [fst snd] in Z. rewrite N1, M, Fb in Z. cbn [orb] in Z. apply negb_true_iff. exact (fa _ _ _ _ Z Hc).
Qed.
Lemma hok1 : forall f l, In (f, l) ACL -> memi f ONES = true -> forall fd, resolves lp f fd ->
  (exists fn, fd = Internal fn /\ pb (ckf W0 RET fn l (RET f l)) = [] /\ (cnt ONES (fn_body fn) <= 1)%nat /\ forall c, In c (cl (ckf W0 RET fn l (RET f l))) -> In c ACL) \/ DryActOne.FG1 lp bm gb ab tb rb yx SafeB RET f l fd.
Proof using All.
  intros f l I0 M1 fd R. destruct (memi f STEPS) eqn:MS; [ right; exact (step_fg f l I0 MS fd R) | left ].
  pose proof (fa _ _ _ _ one_cnt (DryActSound.memi_in f ONES M1)) as Z. cbv beta in Z. rewrite MS in Z. cbn [orb] in Z. apply andb_prop in Z as (Z & M). apply negb_true_iff in M. apply Nat.leb_le in Z.
  pose proof (fa _ _ _ _ acl_ok I0) as G. cbn [fst] in G. rewrite MS in G. destruct (good_t W0 ACL f l G M) as (fn & Fb & P & Q). exists fn.
  unfold cntf in Z. rewrite Fb in Z. split; [ exact (fb_res f fn Fb fd R) | auto ].
Qed.
Theorem handler_dry : forall h, In h DryProbe.HS -> forall fd v m t m' vr, resolves lp h fd -> evf m fd [v] t m' vr -> v = Vptr bm Ptrofs.zero -> Iv 4448 KA m -> Good m' -> Iv 4448 KA m'.
Proof using All.
  intros h Hh fd v m t m' vr R Ev -> I0 Gm.
  assert (IA : In (h, [AP 0]) ACL) by exact (inl_t _ _ (fa _ _ _ _ (proj2 st_ones) (in_map (fun h => (h, [AP 0])) _ _ Hh))).
  assert (F : forall mk, Forall2 (vc mk) [AP 0] [Vptr bm Ptrofs.zero]) by (intros mk; constructor; [ apply ptr_vc; split; reflexivity | constructor ]).
  destruct (memi h ONES) eqn:M.
  - destruct (proj2 (run1 lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms HQ RET (fun c => In c ACL) ONES (hok0 4448 KA (or_introl (conj eq_refl eq_refl)))
      (fun x => hok0 0 (KX x) (or_intror (conj eq_refl (ex_intro _ x eq_refl)))) ind_free hok1) _ _ _ _ _ _ Ev h [AP 0] IA M R (F 4448) I0) as (_ & G). exact (proj1 (G Gm)).
  - exact (proj1 (proj2 (runA lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms HQ RET (fun c => In c ACL) ONES (hok0 4448 KA (or_introl (conj eq_refl eq_refl)))) _ _ _ _ _ _ Ev h [AP 0] (conj IA M) R (F 4448) I0)).
Qed.
Theorem disp_dry : forall d n f, In d DISP5 -> In n NoAActions.R_noA_list -> fbody d = Some f -> forall le0 m t le' m' out, bind_parameter_temps (fn_params f) [Vptr bm Ptrofs.zero] (create_undef_temps (fn_temps f)) = Some le0 ->
  exec_stmt function_entry2 ge empty_env le0 m (red n (fn_body f)) t le' m' out -> Iv 4448 KA m -> Good m' -> Iv 4448 KA m'.
Proof using All.
  intros d n f Hd Hn F le0 m t le' m' out B X I0 Gm. pose proof (fa _ _ _ _ (fa _ _ _ _ dsp_ok Hd) Hn) as C. unfold dsp_c in C. rewrite F in C.
  destruct (fn_vars f); [ | discriminate C ]. destruct (pb (ckD d n)) eqn:P; [ | discriminate C ]. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply Nat.leb_le in C2.
  assert (F1 : Forall2 (vc 4448) [AP 0] [Vptr bm Ptrofs.zero]) by (constructor; [ apply ptr_vc; split; reflexivity | constructor ]).
  pose proof (hok0 4448 KA (or_introl (conj eq_refl eq_refl))) as HA.
  pose proof (bind_ok lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms 4448 (or_introl eq_refl) W0 (or_introl eq_refl) KA (DryActOne.ka0 bm rb) HQ RET _ HA (infer RET f [AP 0]) _ _ _ _ _ C3 F1 B (undef_ok lp bm gb ab tb rb yx SafeB 4448 _ _)) as T1.
  unfold ckD in P, C1. rewrite F in P, C1.
  refine (proj1 (proj2 (proj1 (run1 lp H12 bm gb ab tb rb yx SafeB Sbm Sgb Sab Stb Srb Hrb Hsyms HQ RET (fun c => In c ACL) ONES HA
      (fun x => hok0 0 (KX x) (or_intror (conj eq_refl (ex_intro _ x eq_refl)))) ind_free hok1) _ _ _ _ _ _ _ _ X [] _ AN _ T1 I0 (conj P _) C2) Gm)).
  - intros x. apply PTree.gempty.
  - intros c Hc. exact (inl_t _ _ (fa _ _ _ _ C1 Hc)).
Qed.
End S.
