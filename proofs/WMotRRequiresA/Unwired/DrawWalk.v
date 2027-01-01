(* ======================================================================= *)
(* DrawWalk.v (unwired: the drawing calls are not in the frame yet,          *)
(* docs/drawing-plan.md) -- one checked walk for a whole table of drawing    *)
(* functions, on any program that resolves their names to these bodies.      *)
(*   WG  globals that pointers may name (gGfxPools) or that are stored        *)
(*       directly (the HUD's statics)                                        *)
(*   PG  pointer globals whose value names a WP block (gDisplayListHead; WP is *)
(*       in WG):                                                              *)
(*       only assigned by name, always with such a pointer                   *)
(*   NG  globals that hold 0, so a branch on them is dead                     *)
(*   SP  callees taken by contract, with a class for each argument            *)
(*   SR  bytes only the SP callees may write (the text labels' pool)          *)
(* A tracked temp (not in fl) names a WG block or a block born since m0.      *)
(* run_ok: any call of a table function keeps Inv and changes nothing that    *)
(* was valid in m0 outside WG, PG and SR.                                     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs Require MtxfBody LocalVarsSurface LptBody SaveDoSaveBody.
From SM64.Proofs.WMotRRequiresA Require FootWalk PollFlank.
Import ListNotations.
Local Open Scope Z_scope.
Module FW := FootWalk.
Set Default Timeout 60.

(* Is z: the literal z, passed to an s32 parameter *)
Inductive acls := Any | Good | At (gs : list ident) | Is (z : int).
(* a table row: the body, its pointer parameters, whether its result is a tracked pointer, temps read from NG *)
Record row := { r_f : Clight.function; r_gp : list ident; r_rg : bool; r_nl : list ident }.
Definition tab := list (ident * row).
Fixpoint find_row (x : ident) (T : tab) : option row :=
  match T with [] => None | (y, r) :: T' => if Pos.eqb x y then Some r else find_row x T' end.
Fixpoint find_sp (x : ident) (S : list (ident * list acls)) : option (list acls) :=
  match S with [] => None | (y, r) :: S' => if Pos.eqb x y then Some r else find_sp x S' end.
Lemma find_row_in : forall x T r, find_row x T = Some r -> In (x, r) T.
Proof.
  intros x T r. induction T as [ | (y, s) T IH ]; cbn; intros H; [ discriminate H | ].
  destruct (Pos.eqb_spec x y) as [ -> | N ]; [ injection H as ->; left; reflexivity | right; exact (IH H) ].
Qed.

Section CHK.
  Variables WG PG NG : list ident.
  Variable SP : list (ident * list acls).
  Variable T : tab.
  Section BODY.
    Variables (lv fl nl sl : list ident) (rg : bool).
    Definition is32 (ty : type) : bool := match access_mode ty with By_value Mint32 => true | _ => false end.
    Definition isp (ty : type) : bool := match ty with Tpointer _ _ => true | _ => false end.
    Definition isi (ty : type) : bool := match ty with Tint I32 _ _ => true | _ => false end.
    Definition gx (a : expr) : bool := FW.hx WG lv fl a.
    Definition from (gs : list ident) (a : expr) : bool :=
      match a with Evar g ty => mem_id g gs && negb (mem_id g lv) && is32 ty | _ => false end.
    Definition set_chk (id : ident) (a : expr) : bool :=
      (mem_id id fl || gx a || from PG a) && (negb (mem_id id nl) || from NG a) && (negb (mem_id id sl) || from PG a).
    (* a step from a pointer read out of PG *)
    Fixpoint px (a : expr) : bool :=
      match a with
      | Etempvar t _ => mem_id t sl
      | Ecast a1 ty => isp ty && isp (typeof a1) && px a1
      | Ebinop Osub a1 a2 _ | Ebinop Oadd a1 a2 _ => isp (typeof a1) && isi (typeof a2) && px a1
      | _ => false
      end.
    Definition at_chk (gs : list ident) (a : expr) : bool :=
      match a with
      | Eaddrof (Evar g _) _ => mem_id g gs && negb (mem_id g lv)
      | Evar g (Tarray _ _ _) => mem_id g gs && negb (mem_id g lv)
      | _ => false
      end.
    Definition arg_chk (c : acls) (a : expr) : bool :=
      match c with
      | Any => true
      | Good => gx a
      | At gs => at_chk gs a
      | Is z => match a with Econst_int y (Tint I32 Signed _) => Int.eq y z | _ => false end
      end.
    Fixpoint is_s32 (cs : list acls) (tys : list type) : bool :=
      match cs, tys with
      | Is _ :: cs', Tint I32 Signed _ :: tys' => is_s32 cs' tys'
      | Is _ :: _, _ => false
      | _ :: cs', _ :: tys' => is_s32 cs' tys'
      | _, _ => true
      end.
    Fixpoint args_chk (cs : list acls) (al : list expr) : bool :=
      match cs, al with [], [] => true | c :: cs', a :: al' => arg_chk c a && args_chk cs' al' | _, _ => false end.
    Definition row_cls (r : row) : list acls :=
      map (fun p => if mem_id (fst p) (r_gp r) then Good else Any) (fn_params (r_f r)).
    Definition res_chk (o : option ident) (g : bool) : bool :=
      match o with None => true | Some id => (mem_id id fl || g) && negb (mem_id id nl) && negb (mem_id id sl) end.
    Definition call_chk (o : option ident) (fid : ident) (tys : list type) (al : list expr) : bool :=
      negb (mem_id fid lv) &&
      match find_row fid T with
      | Some r => args_chk (row_cls r) al && res_chk o (r_rg r)
      | None => match find_sp fid SP with Some cs => is_s32 cs tys && args_chk cs al && res_chk o false | None => false end
      end.
    Definition dead (a : expr) : bool :=
      match a with
      | Ebinop One (Etempvar t (Tpointer _ _)) (Ecast (Econst_int z (Tint I32 Signed _)) (Tpointer _ _)) _ => mem_id t nl && Int.eq z Int.zero
      | _ => false
      end.
    Fixpoint chk (s : statement) : bool :=
      match s with
      | Sskip | Sbreak | Scontinue | Sgoto _ => true
      | Sassign l r => FW.hlv WG lv fl l || (from PG l && isp (typeof l) && isp (typeof r) && px r)
      | Sset id a => set_chk id a
      | Scall o (Evar fid (Tfunction tys _ _)) al => call_chk o fid tys al
      | Scall _ _ _ | Sbuiltin _ _ _ _ => false
      | Ssequence a b | Sloop a b => chk a && chk b
      | Sifthenelse c a b => (dead c || chk a) && chk b
      | Sswitch _ ls => lchk ls
      | Slabel _ a => chk a
      | Sreturn None => true
      | Sreturn (Some a) => negb rg || gx a
      end
    with lchk (ls : labeled_statements) : bool :=
      match ls with LSnil => true | LScons _ s r => chk s && lchk r end.
  End BODY.

  (* the untracked temps: least set closed under the body's assignments *)
  Section INF.
    Variable lv nl : list ident.
    Fixpoint bad (fl : list ident) (s : statement) : list ident :=
      match s with
      | Sset id a => if mem_id id fl || gx lv fl a || from lv PG a then [] else [id]
      | Scall (Some id) (Evar fid _) _ =>
          if mem_id id fl then [] else match find_row fid T with Some r => if r_rg r then [] else [id] | None => [id] end
      | Ssequence a b | Sloop a b | Sifthenelse _ a b => bad fl a ++ bad fl b
      | Sswitch _ sl => lbad fl sl
      | Slabel _ a => bad fl a
      | _ => []
      end
    with lbad (fl : list ident) (sl : labeled_statements) : list ident :=
      match sl with LSnil => [] | LScons _ s r => bad fl s ++ lbad fl r end.
    Fixpoint inf (n : nat) (fl : list ident) (s : statement) : list ident :=
      match n with O => fl | S k => match bad fl s with [] => fl | l => inf k (l ++ fl) s end end.
  End INF.
  (* the temps set from PG and nowhere else *)
  Fixpoint sets (lv : list ident) (pg : bool) (s : statement) : list ident :=
    match s with
    | Sset id a => if Bool.eqb pg (from lv PG a) then [id] else []
    | Scall (Some id) _ _ => if pg then [] else [id]
    | Ssequence a b | Sloop a b | Sifthenelse _ a b => sets lv pg a ++ sets lv pg b
    | Sswitch _ ls => lsets lv pg ls
    | Slabel _ a => sets lv pg a
    | _ => []
    end
  with lsets (lv : list ident) (pg : bool) (ls : labeled_statements) : list ident :=
    match ls with LSnil => [] | LScons _ s r => sets lv pg s ++ lsets lv pg r end.
  Definition lvsF (f : Clight.function) : list ident := map fst (fn_vars f).
  Definition fl_of (r : row) : list ident :=
    inf (lvsF (r_f r)) 30 (filter (fun x => negb (mem_id x (r_gp r))) (map fst (fn_params (r_f r)))) (fn_body (r_f r)).
  Definition sl_of (r : row) : list ident :=
    let no := map fst (fn_params (r_f r)) ++ sets (lvsF (r_f r)) false (fn_body (r_f r)) in
    filter (fun x => negb (mem_id x no)) (sets (lvsF (r_f r)) true (fn_body (r_f r))).
  Definition par_chk (r : row) (fl sl : list ident) : bool :=
    forallb (fun p => (mem_id (fst p) (r_gp r) || mem_id (fst p) fl) && negb (mem_id (fst p) (r_nl r)) && negb (mem_id (fst p) sl)) (fn_params (r_f r)).
  Definition row_chk (r : row) : bool :=
    let fl := fl_of r in let sl := sl_of r in par_chk r fl sl
    && chk (lvsF (r_f r)) fl (r_nl r) sl (r_rg r) (fn_body (r_f r)).
  Definition tab_chk : bool := forallb (fun p => row_chk (snd p)) T.
  Definition tab_bad : list ident := map fst (filter (fun p => negb (row_chk (snd p))) T).
  Definition disj (l1 l2 : list ident) : bool := forallb (fun x => negb (mem_id x l2)) l1.
End CHK.

Section RUN.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables WP WG PG NG : list ident.
  Variable SP : list (ident * list acls).
  Variable T : tab.
  Variable m0 : mem.
  Variable SR : block -> Z -> Prop.
  Variable JX : mem -> Prop.

  Definition HB := FW.HB lp WG m0.
  Definition HPv := FW.HPv lp WG m0.
  Definition SPv (v : val) : Prop := exists g b o, In g WP /\ Genv.find_symbol ge g = Some b /\ v = Vptr b o.
  Definition PB (b : block) : Prop := exists g, In g PG /\ Genv.find_symbol ge g = Some b.
  (* what a table body's own stores leave alone *)
  Definition R (b : block) (z : Z) : Prop := ~ HB b /\ ~ PB b.
  Definition Q (b : block) (z : Z) : Prop := Mem.valid_block m0 b /\ R b z /\ ~ SR b z.
  Record Inv (m : mem) : Prop := {
    i_nb : Ple (Mem.nextblock m0) (Mem.nextblock m);
    i_pg : forall g b, In g PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv v;
    i_ng : forall g b v, In g NG -> Genv.find_symbol ge g = Some b -> Mem.load Mint32 m b 0 = Some v -> v = Vint Int.zero;
    i_jx : JX m }.
  Definition Rel (m m' : mem) : Prop := Inv m' /\ Mem.unchanged_on Q m m'.

  Definition acl (c : acls) (v : val) : Prop :=
    match c with
    | Any => True
    | Good => HPv v
    | At gs => forall b o, v = Vptr b o -> o = Ptrofs.zero /\ exists g, In g gs /\ Genv.find_symbol ge g = Some b
    | Is z => v = Vint z
    end.

  Hypothesis Hglob : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b.
  Hypothesis Hwp : forallb (fun g => mem_id g WG) WP = true.
  Hypothesis Dwp : disj PG WG = true.
  Hypothesis Dwn : disj NG WG = true.
  Hypothesis Dpn : disj NG PG = true.
  Hypothesis Hjx : forall m m', Mem.unchanged_on R m m' -> JX m -> JX m'.
  Hypothesis Htab : tab_chk WG PG NG SP T = true.
  Hypothesis Hres : forall id r, In (id, r) T ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal (r_f r)).
  Hypothesis Hsp : forall fid cs b fd m vs t m' v, In (fid, cs) SP -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> Inv m -> Forall2 acl cs vs ->
    eval_funcall function_entry2 ge m fd vs t m' v -> Rel m m'.

  Lemma mem_in : forall x l, mem_id x l = true -> In x l.
  Proof. exact MtxfBody.mem_id_In. Qed.
  Lemma in_mem : forall x l, In x l -> mem_id x l = true.
  Proof. intros x l H. unfold mem_id. apply existsb_exists. exists x. split; [ exact H | apply Pos.eqb_refl ]. Qed.
  Lemma disj_ne : forall l1 l2 x y b, disj l1 l2 = true -> In x l1 -> In y l2 -> Genv.find_symbol ge x = Some b ->
    Genv.find_symbol ge y = Some b -> False.
  Proof.
    intros l1 l2 x y b D Ix Iy Sx Sy. pose proof (Genv.genv_vars_inj _ _ _ Sx Sy) as E. subst y.
    unfold disj in D. rewrite forallb_forall in D. specialize (D x Ix). rewrite (in_mem _ _ Iy) in D. discriminate D.
  Qed.
  Lemma glob_nHB : forall l g b, disj l WG = true -> In g l -> Genv.find_symbol ge g = Some b -> ~ HB b.
  Proof. intros l g b D I S [ (w & Iw & Sw) | F ]; [ exact (disj_ne _ _ _ _ _ D I Iw S Sw) | exact (F (Hglob _ _ S)) ]. Qed.

  Lemma SP_HP : forall v, SPv v -> HPv v.
  Proof. intros v (g & b' & o' & G & S & ->) b o E. injection E as -> ->. left. exists g. split; [ | exact S ]. rewrite forallb_forall in Hwp. exact (mem_in _ _ (Hwp g G)). Qed.
  Lemma Rel_refl : forall m, Inv m -> Rel m m.
  Proof. intros m I. split; [ exact I | apply Mem.unchanged_on_refl ]. Qed.
  Lemma Rel_trans : forall a b c, Rel a b -> Rel b c -> Rel a c.
  Proof. intros a b c (_ & U1) (I & U2). split; [ exact I | exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) ]. Qed.
  Lemma unch_RQ : forall m m', Mem.unchanged_on R m m' -> Mem.unchanged_on Q m m'.
  Proof. intros m m' U. eapply Mem.unchanged_on_implies; [ exact U | ]. intros b z (_ & H & _) _. exact H. Qed.

  (* a change off R's cells and off PG keeps the invariant *)
  Lemma Inv_hb : forall m m', Inv m -> Mem.unchanged_on (fun b _ => ~ HB b) m m' -> Rel m m'.
  Proof.
    intros m m' I U.
    assert (UR : Mem.unchanged_on R m m') by (eapply Mem.unchanged_on_implies; [ exact U | intros b z (H & _) _; exact H ]).
    split; [ | exact (unch_RQ _ _ UR) ].
    assert (L : forall b v, Mem.valid_block m0 b -> ~ HB b -> Mem.load Mint32 m' b 0 = Some v -> Mem.load Mint32 m b 0 = Some v).
    { intros b v V N L. rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ V (i_nb _ I)).
      - intros i _. exact N. }
    constructor.
    - exact (Ple_trans _ _ _ (i_nb _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros g b G S. destruct (i_pg _ I g b G S) as (v & Lv & Sv). exists v. split; [ | exact Sv ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lv ]. intros i _. exact (glob_nHB _ _ _ Dwp G S).
    - intros g b v G S Lv. exact (i_ng _ I g b v G S (L b v (Hglob _ _ S) (glob_nHB _ _ _ Dwn G S) Lv)).
    - exact (Hjx _ _ UR (i_jx _ I)).
  Qed.

  Lemma assign_off : forall ty m loc ofs bf v m', assign_loc ge ty m loc ofs bf v m' -> Mem.unchanged_on (fun b _ => b <> loc) m m'.
  Proof.
    intros ty m loc ofs bf v m' Ha. inv Ha.
    - match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn in Hs;
        eapply Mem.store_unchanged_on; [ exact Hs | ]; intros i _ N; exact (N eq_refl) end.
    - match goal with Hs : Mem.storebytes _ _ _ _ = Some _ |- _ =>
        eapply Mem.storebytes_unchanged_on; [ exact Hs | ]; intros i _ N; exact (N eq_refl) end.
    - match goal with Hb : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hb end.
      match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => cbn in Hs;
        eapply Mem.store_unchanged_on; [ exact Hs | ]; intros i _ N; exact (N eq_refl) end.
  Qed.
  Lemma hb_store : forall ty m loc ofs bf v m', Inv m -> HB loc -> assign_loc ge ty m loc ofs bf v m' -> Rel m m'.
  Proof.
    intros ty m loc ofs bf v m' I H A. apply (Inv_hb _ _ I). eapply Mem.unchanged_on_implies; [ exact (assign_off _ _ _ _ _ _ _ A) | ].
    intros b z N _ ->. exact (N H).
  Qed.

  Lemma is32_am : forall ty, is32 ty = true -> access_mode ty = By_value Mint32.
  Proof. intros ty H. unfold is32 in H. destruct (access_mode ty) as [ [] | | | ]; try discriminate H. reflexivity. Qed.
  Lemma from_inv : forall lv gs a, from lv gs a = true -> exists g ty, a = Evar g ty /\ In g gs /\ mem_id g lv = false /\ access_mode ty = By_value Mint32.
  Proof.
    intros lv gs a H. destruct a as [ | | | | g ty | | | | | | | | | ]; try discriminate H. cbn [from] in H.
    apply andb_prop in H as (H & A). apply andb_prop in H as (H & N). apply negb_true_iff in N.
    exists g, ty. split; [ reflexivity | ]. split; [ exact (mem_in _ _ H) | ]. split; [ exact N | exact (is32_am _ A) ].
  Qed.

  Lemma pg_store : forall g b ty m v m', Inv m -> In g PG -> Genv.find_symbol ge g = Some b -> access_mode ty = By_value Mint32 -> SPv v ->
    assign_loc ge ty m b Ptrofs.zero Full v m' -> Rel m m'.
  Proof.
    intros g b ty m v m' I G S Am Hv A.
    pose proof (assign_off _ _ _ _ _ _ _ A) as U.
    assert (Pb : PB b) by (exists g; split; assumption).
    assert (UR : Mem.unchanged_on R m m') by (eapply Mem.unchanged_on_implies; [ exact U | intros b' z (_ & N) _ ->; exact (N Pb) ]).
    split; [ | exact (unch_RQ _ _ UR) ].
    assert (L : forall b' w, b' <> b -> Mem.valid_block m0 b' -> Mem.load Mint32 m' b' 0 = Some w -> Mem.load Mint32 m b' 0 = Some w).
    { intros b' w N V L. rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U).
      - unfold Mem.valid_block in *. exact (Plt_Ple_trans _ _ _ V (i_nb _ I)).
      - intros i _. exact N. }
    constructor.
    - exact (Ple_trans _ _ _ (i_nb _ I) (Mem.unchanged_on_nextblock _ _ _ U)).
    - intros g' b' G' S'. destruct (eq_block b' b) as [ -> | N ].
      2: { destruct (i_pg _ I g' b' G' S') as (w & Lw & Sw). exists w. split; [ | exact Sw ].
           apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact Lw ]. intros i _. exact N. }
      inv A; try congruence. match goal with X : access_mode ty = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end.
      match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rewrite Ptrofs.unsigned_zero in X;
        exists v; split; [ rewrite (Mem.load_store_same _ _ _ _ _ _ X); destruct Hv as (g1 & b1 & o1 & _ & _ & ->); reflexivity | exact Hv ] end.
    - intros g' b' w G' S' Lw. apply (i_ng _ I g' b' w G' S'). apply L; [ | exact (Hglob _ _ S') | exact Lw ].
      intros ->. exact (disj_ne _ _ _ _ _ Dpn G' G S' S).
    - exact (Hjx _ _ UR (i_jx _ I)).
  Qed.

  (* temps *)
  Definition Pt (fl nl sl : list ident) (le : temp_env) : Prop :=
    FW.Pt lp WG m0 fl [] le /\ (forall t v, mem_id t nl = true -> le ! t = Some v -> v = Vundef \/ v = Vint Int.zero)
    /\ (forall t v, mem_id t sl = true -> le ! t = Some v -> v = Vundef \/ SPv v).
  Lemma Pt_set : forall fl nl sl le id v, Pt fl nl sl le -> (mem_id id fl = false -> HPv v) -> (mem_id id nl = true -> v = Vundef \/ v = Vint Int.zero) ->
    (mem_id id sl = true -> v = Vundef \/ SPv v) -> Pt fl nl sl (PTree.set id v le).
  Proof.
    intros fl nl sl le id v (H1 & H2 & H3) A B C. split; [ | split ].
    - intros t w Ht. destruct (peq t id) as [ -> | N ].
      + rewrite PTree.gss in Ht. injection Ht as <-. split; [ exact A | intros X; discriminate X ].
      + rewrite PTree.gso in Ht by exact N. exact (H1 _ _ Ht).
    - intros t w Hn Ht. destruct (peq t id) as [ -> | N ]; [ rewrite PTree.gss in Ht; injection Ht as <-; exact (B Hn) | ].
      rewrite PTree.gso in Ht by exact N. exact (H2 _ _ Hn Ht).
    - intros t w Hn Ht. destruct (peq t id) as [ -> | N ]; [ rewrite PTree.gss in Ht; injection Ht as <-; exact (C Hn) | ].
      rewrite PTree.gso in Ht by exact N. exact (H3 _ _ Hn Ht).
  Qed.

  Section EX.
    Variables (lv fl nl sl : list ident) (e : env).
    Hypothesis HE : FW.Env lp WG m0 lv e.
    Lemma gx_ok : forall le m a v, Pt fl nl sl le -> gx WG lv fl a = true -> eval_expr ge e le m a v -> HPv v.
    Proof. intros le m a v (P & _) G E. exact (proj1 (FW.hx_sound lp WG m0 lv fl [] e le m HE P a) v E G). Qed.
    Lemma glv_ok : forall le m a loc ofs bf, Pt fl nl sl le -> FW.hlv WG lv fl a = true -> eval_lvalue ge e le m a loc ofs bf -> HB loc.
    Proof. intros le m a loc ofs bf (P & _) G E. exact (proj2 (FW.hx_sound lp WG m0 lv fl [] e le m HE P a) loc ofs bf E G). Qed.
    Lemma glob_lv : forall le m g ty loc ofs bf, mem_id g lv = false -> eval_lvalue ge e le m (Evar g ty) loc ofs bf ->
      Genv.find_symbol ge g = Some loc /\ ofs = Ptrofs.zero /\ bf = Full.
    Proof.
      intros le m g ty loc ofs bf N E. destruct HE as (_ & En & _). inv E.
      - match goal with H : e ! g = Some _ |- _ => rewrite (En g N) in H; discriminate H end.
      - split; [ assumption | split; reflexivity ].
    Qed.
    Lemma from_ld : forall gs le m a v, from lv gs a = true -> eval_expr ge e le m a v ->
      exists g b, In g gs /\ Genv.find_symbol ge g = Some b /\ Mem.load Mint32 m b 0 = Some v.
    Proof.
      intros gs le m a v H E. destruct (from_inv _ _ _ H) as (g & ty & -> & G & N & Am). inv E.
      match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (glob_lv _ _ _ _ _ _ _ N L) as (S & -> & ->) end.
      exists g, loc. split; [ exact G | split; [ exact S | ] ].
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof] in *; try congruence end.
      match goal with X : access_mode ty = By_value ?c |- _ => assert (c = Mint32) by congruence; subst c end. assumption.
    Qed.
    Lemma set_ok : forall le m id a v, Inv m -> Pt fl nl sl le -> set_chk WG PG NG lv fl nl sl id a = true -> eval_expr ge e le m a v ->
      Pt fl nl sl (PTree.set id v le).
    Proof.
      intros le m id a v I P H E. unfold set_chk in H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply (Pt_set _ _ _ _ _ _ P).
      - intros N. rewrite N in H1. cbn [orb] in H1. apply orb_true_iff in H1 as [ H1 | H1 ]; [ exact (gx_ok _ _ _ _ P H1 E) | ].
        destruct (from_ld _ _ _ _ _ H1 E) as (g & b & G & S & L). destruct (i_pg _ I g b G S) as (w & L' & Sw).
        rewrite L in L'. injection L' as <-. exact (SP_HP _ Sw).
      - intros N. rewrite N in H2. cbn [negb orb] in H2. right.
        destruct (from_ld _ _ _ _ _ H2 E) as (g & b & G & S & L). exact (i_ng _ I g b v G S L).
      - intros N. rewrite N in H3. cbn [negb orb] in H3.
        destruct (from_ld _ _ _ _ _ H3 E) as (g & b & G & S & L). destruct (i_pg _ I g b G S) as (w & L' & Sw).
        rewrite L in L'. injection L' as <-. right. exact Sw.
    Qed.
    Lemma px_ok : forall le m a v, Pt fl nl sl le -> px sl a = true -> eval_expr ge e le m a v -> v = Vundef \/ SPv v.
    Proof.
      intros le m a v (_ & _ & P). revert v. induction a; intros v H E; try discriminate H; cbn [px] in H.
      - inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. exact (P _ _ H ltac:(eassumption)).
      - assert (H' : isp (typeof a1) && isi (typeof a2) && px sl a1 = true) by (destruct b; try discriminate H; exact H).
        apply andb_prop in H' as (H' & H3). apply andb_prop in H' as (H1 & H2).
        inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        destruct (typeof a1); try discriminate H1. destruct (typeof a2) as [ | [] ? ? | | | | | | | ]; try discriminate H2.
        match goal with X : eval_expr _ _ _ _ a1 _ |- _ => destruct (IHa1 _ H3 X) as [ -> | (g & b1 & o1 & G & S & ->) ] end;
          destruct b; try discriminate H;
          match goal with X : sem_binary_operation _ _ _ _ ?w _ _ = Some _ |- _ => cbn in X; destruct w; try discriminate X;
            try (match type of X with (if ?c then _ else _) = _ => destruct c end); try discriminate X; injection X as <- end.
        all: right; eexists g, b1, _; split; [ exact G | split; [ exact S | reflexivity ] ].
      - apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
        inv E; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ].
        destruct (typeof a); try discriminate H2. destruct t; try discriminate H1.
        match goal with X : eval_expr _ _ _ _ a _ |- _ => destruct (IHa _ H3 X) as [ -> | (g & b1 & o1 & G & S & ->) ] end;
          match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; try discriminate X; injection X as <- end.
        right. exists g, b1, o1. split; [ exact G | split; [ exact S | reflexivity ] ].
    Qed.
    Lemma at_ok : forall gs le m a v, at_chk lv gs a = true -> eval_expr ge e le m a v -> acl (At gs) v.
    Proof.
      intros gs le m a v H E b o ->.
      assert (X : exists g ty, mem_id g gs && negb (mem_id g lv) = true /\ eval_lvalue ge e le m (Evar g ty) b o Full).
      { destruct a as [ | | | | g ty | | | a1 ty1 | | | | | | ]; try discriminate H.
        - destruct ty as [ | | | | | ty n at0 | | | ]; try discriminate H. exists g, (Tarray ty n at0). split; [ exact H | ]. inv E.
          match goal with L : eval_lvalue _ _ _ _ _ _ _ ?bf, D : deref_loc _ _ _ _ _ _ |- _ =>
            assert (bf = Full) by (inv L; reflexivity); subst bf; inv D; cbn [typeof access_mode] in *; try discriminate; exact L end.
        - destruct a1 as [ | | | | g ty | | | | | | | | | ]; try discriminate H. exists g, ty. split; [ exact H | ]. inv E; [ assumption | ].
          match goal with L : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv L end. }
      destruct X as (g & ty & C & L). apply andb_prop in C as (C1 & C2). apply negb_true_iff in C2.
      destruct (glob_lv _ _ _ _ _ _ _ C2 L) as (S & -> & _). split; [ reflexivity | ]. exists g. split; [ exact (mem_in _ _ C1) | exact S ].
    Qed.
    Lemma acl_cast : forall c v1 v ty1 ty m, (forall z, c <> Is z) -> sem_cast v1 ty1 ty m = Some v -> acl c v1 -> acl c v.
    Proof.
      intros c v1 v ty1 ty m N C H. destruct c as [ | | gs | z ]; [ exact I | | | destruct (N z eq_refl) ]; intros b o ->;
        apply (sem_cast_vptr_inv _ _ _ _ _ _) in C; subst v1; exact (H b o eq_refl).
    Qed.
    Lemma args_ok : forall le m cs al tyl vl, Pt fl nl sl le -> is_s32 cs tyl = true -> args_chk WG lv fl cs al = true -> eval_exprlist ge e le m al tyl vl -> Forall2 acl cs vl.
    Proof.
      intros le m cs al tyl vl P S H E. revert cs S H. induction E as [ | a al ty tyl v1 v vl Ea C El IH ]; intros [ | c cs ] S H; try discriminate H; [ constructor | ].
      cbn [args_chk] in H. apply andb_prop in H as (H1 & H2).
      assert (S2 : is_s32 cs tyl = true) by (destruct c; try exact S; destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate S; exact S).
      constructor; [ | exact (IH _ S2 H2) ].
      destruct c as [ | | gs | z ]; cbn [arg_chk] in H1; [ exact I | | | ].
      - exact (acl_cast Good _ _ _ _ _ ltac:(discriminate) C (gx_ok _ _ _ _ P H1 Ea)).
      - exact (acl_cast (At gs) _ _ _ _ _ ltac:(discriminate) C (at_ok _ _ _ _ _ H1 Ea)).
      - destruct a as [ y yt | | | | | | | | | | | | | ]; try discriminate H1. destruct yt as [ | [] [] ? | | | | | | | ]; try discriminate H1. apply Int.same_if_eq in H1 as ->.
        destruct ty as [ | [] [] ? | | | | | | | ]; try discriminate S.
        inv Ea; [ | match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end ]. cbn in C. injection C as <-. reflexivity.
    Qed.
    Lemma dead_ok : forall le m a v b, Pt fl nl sl le -> dead nl a = true -> eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b -> b = false.
    Proof.
      intros le m a v b (_ & N & _) D E B.
      destruct a as [ | | | | | | | | | op a1 a2 ty | | | | ]; try discriminate D. destruct op; try discriminate D.
      destruct a1 as [ | | | | | t tt | | | | | | | | ]; try discriminate D. destruct tt as [ | | | | tt ta | | | | ]; try discriminate D.
      destruct a2 as [ | | | | | | | | | | a3 ty3 | | | ]; try discriminate D. destruct a3 as [ z tz | | | | | | | | | | | | | ]; try discriminate D.
      destruct tz as [ | [] [] tza | | | | | | | ]; try discriminate D. destruct ty3 as [ | | | | t3 ta3 | | | | ]; try discriminate D.
      cbn [dead] in D. apply andb_prop in D as (D1 & D2). apply Int.same_if_eq in D2. subst z.
      inv E; [ | match goal with L : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv L end ].
      match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv L end ] end.
      match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | match goal with L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L end ] end.
      match goal with X : le ! t = Some _ |- _ => destruct (N _ _ D1 X) as [ -> | -> ] end;
        match goal with X : sem_cast _ _ _ _ = Some _ |- _ => vm_compute in X; injection X as <- end;
        match goal with X : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ => cbn in X end; [ discriminate | ].
      match goal with X : _ = Some v |- _ => vm_compute in X; injection X as <- end.
      cbn [typeof] in B. destruct ty as [ | [] [] ? | | [] ? | | | | | ]; vm_compute in B; congruence.
    Qed.
  End EX.

  Lemma lchk_seq : forall lv fl nl sl rg ls, lchk WG PG NG SP T lv fl nl sl rg ls = true -> chk WG PG NG SP T lv fl nl sl rg (seq_of_labeled_statement ls) = true.
  Proof.
    intros lv fl nl sl rg. induction ls as [ | c s r IH ]; intros H; [ reflexivity | ]. apply andb_prop in H as (A & B).
    apply andb_true_intro. split; [ exact A | exact (IH B) ].
  Qed.
  Lemma lchk_sel : forall lv fl nl sl rg n ls, lchk WG PG NG SP T lv fl nl sl rg ls = true -> lchk WG PG NG SP T lv fl nl sl rg (select_switch n ls) = true.
  Proof.
    intros lv fl nl sl rg n ls H. unfold select_switch.
    assert (D : lchk WG PG NG SP T lv fl nl sl rg (select_switch_default ls) = true).
    { revert H. induction ls as [ | c s r IH ]; cbn; intros H; [ reflexivity | ]. destruct c; [ | exact H ]. apply andb_prop in H as (_ & B). exact (IH B). }
    assert (C : forall sl', select_switch_case n ls = Some sl' -> lchk WG PG NG SP T lv fl nl sl rg sl' = true).
    { clear D. revert H. induction ls as [ | c s r IH ]; cbn; intros H sl' E; [ discriminate E | ]. pose proof H as H0. apply andb_prop in H as (_ & B).
      destruct c as [ c | ]; [ destruct (zeq c n); [ injection E as <-; exact H0 | ] | ]; exact (IH B _ E). }
    destruct (select_switch_case n ls); [ exact (C _ eq_refl) | exact D ].
  Qed.

  Definition row_cl (r : row) : list acls := row_cls r.
  Lemma row_s32 : forall r tys, is_s32 (row_cl r) tys = true.
  Proof.
    intros r. unfold row_cl, row_cls. induction (fn_params (r_f r)) as [ | p ps IH ]; intros [ | ty tys ]; try reflexivity; cbn [map]; [ | ];
      destruct (mem_id (fst p) (r_gp r)); try reflexivity; exact (IH tys).
  Qed.
  Definition Ro (rg : bool) (out : outcome) : Prop := rg = true -> forall v ty, out = Out_return (Some (v, ty)) -> HPv v.

  Lemma entry_gen : forall r fl sl m vs e le m1, par_chk r fl sl = true -> Inv m -> Forall2 acl (row_cl r) vs ->
    function_entry2 ge (r_f r) vs m e le m1 ->
    FW.Env lp WG m0 (lvsF (r_f r)) e /\ Pt fl (r_nl r) sl le /\ Rel m m1.
  Proof.
    intros r fl sl m vs e le m1 C I A E. inv E. unfold par_chk in C.
    split; [ exact (FW.entry_env lp WG m0 _ _ _ _ ltac:(eassumption) (i_nb _ I)) | ]. split.
    - assert (B0 : Pt fl (r_nl r) sl (create_undef_temps (fn_temps (r_f r)))).
      { split; [ apply FW.undef_Pt | ]. split; intros t v _ Ht; apply MtxfBody.create_undef_temps_get in Ht; [ left; exact Ht | left; exact Ht ]. }
      revert B0. match goal with B : bind_parameter_temps _ _ ?te = Some le |- _ => revert B; generalize te end.
      unfold row_cl, row_cls in A. revert A C. generalize (fn_params (r_f r)) as ps. intros ps. revert vs.
      induction ps as [ | (id, ty) ps IH ]; intros vs A C te B P; destruct vs as [ | v vs ]; cbn in B; try discriminate B; [ injection B as <-; exact P | ].
      cbn [map forallb fst] in A, C. apply andb_prop in C as (C1 & C2). apply andb_prop in C1 as (C1 & C4). apply andb_prop in C1 as (C1 & C3). apply negb_true_iff in C3, C4. inv A.
      refine (IH vs ltac:(assumption) C2 _ B _). apply (Pt_set _ _ _ _ _ _ P); [ | intros X; congruence | intros X; congruence ].
      intros N. rewrite N, orb_false_r in C1. rewrite C1 in *. assumption.
    - apply (Inv_hb _ _ I).
      match goal with X : alloc_variables _ _ _ _ _ _ |- _ => rename X into Av end. clear - Av. revert Av.
      generalize empty_env as e0. generalize (fn_vars (r_f r)) as vars. intros vars e0 Av. induction Av as [ | e0 m id ty vars m1 b1 m2 e2 Ha Hr IH ]; [ apply Mem.unchanged_on_refl | ].
      exact (Mem.unchanged_on_trans _ _ _ _ (Mem.alloc_unchanged_on _ _ _ _ _ _ Ha) IH).
  Qed.
  Lemma entry_ok : forall r m vs e le m1, row_chk WG PG NG SP T r = true -> Inv m -> Forall2 acl (row_cl r) vs ->
    function_entry2 ge (r_f r) vs m e le m1 ->
    FW.Env lp WG m0 (lvsF (r_f r)) e /\ Pt (fl_of WG PG T r) (r_nl r) (sl_of PG r) le /\ Rel m m1.
  Proof. intros r m vs e le m1 C. apply entry_gen. unfold row_chk in C. exact (proj1 (andb_prop _ _ C)). Qed.

  Lemma res_ok : forall fl nl sl o g v le, res_chk fl nl sl o g = true -> (g = true -> HPv v) -> Pt fl nl sl le -> Pt fl nl sl (set_opttemp o v le).
  Proof.
    intros fl nl sl [ id | ] g v le H G P; [ | exact P ]. cbn [res_chk set_opttemp] in *. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2). apply negb_true_iff in H2, H3.
    apply (Pt_set _ _ _ _ _ _ P); [ | congruence | congruence ]. intros N. rewrite N in H1. exact (G H1).
  Qed.

  Definition callable (fd : fundef) (vs : list val) (rg : bool) : Prop :=
    exists id r, In (id, r) T /\ fd = Internal (r_f r) /\ Forall2 acl (row_cl r) vs /\ rg = r_rg r.

  Theorem run_ok :
    (forall e le m s t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
       forall lv fl nl sl rg, FW.Env lp WG m0 lv e -> Pt fl nl sl le -> chk WG PG NG SP T lv fl nl sl rg s = true -> Inv m ->
       Rel m m' /\ Pt fl nl sl le' /\ Ro rg out)
    /\ (forall m fd vs t m' v, eval_funcall function_entry2 ge m fd vs t m' v ->
       forall rg, callable fd vs rg -> Inv m -> Rel m m' /\ (rg = true -> HPv v)).
  Proof.
    assert (RN : forall rg out, (forall v ty, out <> Out_return (Some (v, ty))) -> Ro rg out) by (intros rg out N _ v ty E; destruct (N v ty E)).
    apply exec_stmt_funcall_ind.
    - intros e le m lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ exact P | apply RN; discriminate ] ].
    - (* assign *)
      intros e le m a1 a2 loc ofs bf v2 v m' El Er Ca As lv fl nl sl rg HE P C I. cbn [chk] in C.
      split; [ | split; [ exact P | apply RN; discriminate ] ].
      apply orb_true_iff in C as [ C | C ]; [ exact (hb_store _ _ _ _ _ _ _ I (glv_ok _ _ _ _ _ HE _ _ _ _ _ _ P C El) As) | ].
      apply andb_prop in C as (C & C2). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C4).
      destruct (from_inv _ _ _ C1) as (g & ty & -> & G & N & Am). cbn [typeof] in *.
      destruct (glob_lv _ _ HE _ _ _ _ _ _ _ N El) as (S & -> & ->).
      apply (pg_store _ _ _ _ _ _ I G S Am) with (2 := As). destruct (typeof a2); try discriminate C3. destruct ty; try discriminate C4.
      destruct (px_ok _ _ _ _ _ _ _ _ P C2 Er) as [ -> | (g1 & b1 & o1 & G1 & S1 & ->) ]; cbn in Ca; try discriminate Ca. injection Ca as <-.
      exists g1, b1, o1. split; [ exact G1 | split; [ exact S1 | reflexivity ] ].
    - (* set *)
      intros e le m id a v Ev lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ | apply RN; discriminate ] ].
      exact (set_ok _ _ _ _ _ HE _ _ _ _ _ I P C Ev).
    - (* call *)
      intros e le m o a al tyargs tyres cc vf vargs f t m' vres Cf Ea El Ff Ty Ev IH lv fl nl sl rg HE P C I.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate C. destruct fty as [ | | | | | | ta tr tc | | ]; try discriminate C.
      cbn [chk] in C. unfold call_chk in C. apply andb_prop in C as (N & C). apply negb_true_iff in N.
      assert (S : exists b, vf = Vptr b Ptrofs.zero /\ Genv.find_symbol ge fid = Some b).
      { inv Ea. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (glob_lv _ _ HE _ _ _ _ _ _ _ N L) as (S & -> & ->) end.
        exists loc. split; [ | exact S ]. match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn in *; try discriminate end. reflexivity. }
      destruct S as (b & -> & S).
      assert (X : exists g, res_chk fl nl sl o g = true /\ Rel m m' /\ (g = true -> HPv vres)).
      { destruct (find_row fid T) as [ r | ] eqn:Fr.
        - apply andb_prop in C as (C1 & C2). exists (r_rg r). split; [ exact C2 | ]. apply find_row_in in Fr.
          destruct (Hres _ _ Fr) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite Ff in F'. injection F' as ->.
          apply IH; [ | exact I ]. exists fid, r. split; [ exact Fr | split; [ reflexivity | split; [ | reflexivity ] ] ].
          injection Cf as -> -> ->. exact (args_ok _ _ _ _ _ HE _ _ _ _ _ _ P (row_s32 _ _) C1 El).
        - destruct (find_sp fid SP) as [ cs | ] eqn:Fs; [ | discriminate C ]. apply andb_prop in C as (C1 & C2). apply andb_prop in C1 as (C0 & C1). injection Cf as -> -> ->. exists false. split; [ exact C2 | ].
          split; [ | intros X; discriminate X ].
          assert (Is : In (fid, cs) SP).
          { clear - Fs. induction SP as [ | (y, s) S' IH ]; cbn in Fs; [ discriminate Fs | ].
            destruct (Pos.eqb_spec fid y) as [ -> | N ]; [ injection Fs as ->; left; reflexivity | right; exact (IH Fs) ]. }
          exact (Hsp _ _ _ _ _ _ _ _ _ Is S Ff I (args_ok _ _ _ _ _ HE _ _ _ _ _ _ P C0 C1 El) Ev). }
      destruct X as (g & X1 & X2 & X3). split; [ exact X2 | split; [ exact (res_ok _ _ _ _ _ _ _ X1 X3 P) | apply RN; discriminate ] ].
    - (* builtin *) intros. discriminate.
    - (* seq *)
      intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out _ IH1 _ IH2 lv fl nl sl rg HE P C I. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & O2).
      split; [ exact (Rel_trans _ _ _ R1 R2) | split; assumption ].
    - (* seq, stopped *)
      intros e le m s1 s2 t1 le1 m1 out _ IH1 _ lv fl nl sl rg HE P C I. apply andb_prop in C as (C1 & _). exact (IH1 _ _ _ _ _ HE P C1 I).
    - (* if *)
      intros e le m a s1 s2 v1 b t le' m' out Ev B _ IH lv fl nl sl rg HE P C I. apply andb_prop in C as (C1 & C2). apply (IH _ _ _ _ _ HE P); [ | exact I ].
      destruct b; [ | exact C2 ]. apply orb_true_iff in C1 as [ D | C1 ]; [ | exact C1 ]. pose proof (dead_ok _ _ _ _ _ _ _ _ _ P D Ev B) as X. discriminate X.
    - intros e le m lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ exact P | apply RN; discriminate ] ].
    - (* return a *)
      intros e le m a v Ev lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ exact P | ] ].
      intros -> v' ty' X. injection X as <- _. exact (gx_ok _ _ _ _ _ HE _ _ _ _ P C Ev).
    - intros e le m lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ exact P | apply RN; discriminate ] ].
    - intros e le m lv fl nl sl rg HE P C I. split; [ exact (Rel_refl _ I) | split; [ exact P | apply RN; discriminate ] ].
    - (* loop, stopped in 1 *)
      intros e le m s1 s2 t le' m' out' out _ IH1 Ob lv fl nl sl rg HE P C I. apply andb_prop in C as (C1 & _).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & O1). split; [ exact R1 | split; [ exact P1 | ] ].
      inv Ob; [ apply RN; discriminate | exact O1 ].
    - (* loop, stopped in 2 *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out _ IH1 _ _ IH2 Ob lv fl nl sl rg HE P C I. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & O2).
      split; [ exact (Rel_trans _ _ _ R1 R2) | split; [ exact P2 | ] ]. inv Ob; [ apply RN; discriminate | exact O2 ].
    - (* loop again *)
      intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out _ IH1 _ _ IH2 _ IH3 lv fl nl sl rg HE P C I. pose proof C as C0. apply andb_prop in C as (C1 & C2).
      destruct (IH1 _ _ _ _ _ HE P C1 I) as (R1 & P1 & _). destruct (IH2 _ _ _ _ _ HE P1 C2 (proj1 R1)) as (R2 & P2 & _).
      destruct (IH3 _ _ _ _ _ HE P2 C0 (proj1 R2)) as (R3 & P3 & O3).
      split; [ exact (Rel_trans _ _ _ R1 (Rel_trans _ _ _ R2 R3)) | split; assumption ].
    - (* switch *)
      intros e le m a t v n ls le1 m1 out Ev Sw _ IH lv fl nl sl rg HE P C I.
      destruct (IH _ _ _ _ _ HE P (lchk_seq _ _ _ _ _ _ (lchk_sel _ _ _ _ _ n _ C)) I) as (R1 & P1 & O1). split; [ exact R1 | split; [ exact P1 | ] ].
      destruct out; try exact O1; apply RN; discriminate.
    - (* internal *)
      intros m f vs t e le1 le2 m1 m2 out v m3 En _ IH Ov Fr rg (id & r & It & Fd & A & ->) I. injection Fd as ->.
      pose proof Htab as Ht. unfold tab_chk in Ht. rewrite forallb_forall in Ht. specialize (Ht _ It). cbn [snd] in Ht.
      destruct (entry_ok _ _ _ _ _ _ Ht I A En) as (HE & P & R1).
      unfold row_chk in Ht. apply andb_prop in Ht as (_ & C). destruct (IH _ _ _ _ _ HE P C (proj1 R1)) as (R2 & _ & O2).
      split.
      + apply (Rel_trans _ _ _ (Rel_trans _ _ _ R1 R2)). apply (Inv_hb _ _ (proj1 R2)).
        apply (PollFlank.free_env_unch ge e m2 _ _ Fr). intros x b ty Hx z N. exact (N (proj1 HE x b ty Hx)).
      + intros G b o ->. destruct out as [ | | | [ (v', ty') | ] ]; cbn [outcome_result_value] in Ov.
        3: { destruct (fn_return (r_f r)); discriminate Ov || contradiction. }
        3: { destruct Ov as (_ & Ov). apply (sem_cast_vptr_inv _ _ _ _ _ _) in Ov. subst v'. exact (O2 G _ _ eq_refl b o eq_refl). }
        all: destruct (fn_return (r_f r)); discriminate Ov || contradiction.
    - (* external: no table body is one *)
      intros m ef ta tr cc vs t v m' _ rg (id & r & _ & Fd & _) _. discriminate Fd.
  Qed.

  Theorem call_ok : forall id r b fd m vs t m' v, In (id, r) T -> Genv.find_symbol ge id = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    Forall2 acl (row_cl r) vs -> Inv m -> eval_funcall function_entry2 ge m fd vs t m' v -> Rel m m' /\ (r_rg r = true -> HPv v).
  Proof.
    intros id r b fd m vs t m' v It S F A I E. destruct (Hres _ _ It) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
    apply (proj2 run_ok _ _ _ _ _ _ E); [ | exact I ]. exists id, r. auto.
  Qed.
End RUN.
