(* ====================================================================== *)
(* NvTab.v -- ONE TABLE for the pointer values the natives store           *)
(* (GOAL 2 objects, 2026-12-24).                                           *)
(*                                                                         *)
(* SpawnNv.nv_body checks one body at a time, over a hand-ordered callee   *)
(* list and the spawn tree's globals.  Here the callee lists are one       *)
(* table, checked by one vm sweep (tab_ok), and a temp may be DIRTY: a     *)
(* value of unknown provenance (a word loaded from a global that is not    *)
(* known SafeB, e.g. gMarioState or gGlobalTimer; what find_floor put in   *)
(* a local).  A dirty temp may be tested, computed with, stored THROUGH    *)
(* (a float / small-int store), but never stored as a word, passed or, in  *)
(* a table entry with flag true, returned.                                 *)
(* tab_sound: every entry's calls change old blocks only by non-pointers   *)
(* and pointers into S (SpawnNv.NI), for every load-closed S that holds    *)
(* the gsv globals.  The bodies are the linked programs' own.              *)
(* ====================================================================== *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require mario math_util surface_collision spawn_object.
From SM64.Proofs Require Import SymbolicLinking ActionValueFrame Taint
  RealFrameLinked AGates CensusV2 RestSurface MWFReal SpawnInit MathGeomBodies
  MathGeomGated OutParamSurface MathBodies LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk RetSurface FpuFloor ActWriterSurface SaveDoSaveBody.
From SM64.Proofs.WMotRRequiresA Require BhvStep PollKeep ObjFrame ObjTable ObjKit SpawnNv.
Import ListNotations.
Local Open Scope Z_scope.

Module PW := SM64.Proofs.Generic.PermWalk.
Module SC := SM64.Generated.surface_collision.

(* the globals the capstone's SafeB_syms_ok puts in SafeB *)
Definition gsv : list ident := safe_ptr_syms ++ bhv_data_syms.

(* 2026-12-25: THE VALUES A BULK NATIVE STORES, for every set at once.
   FOUND: "every stored pointer aims at a SafeB block" does not keep the
   game's own closed injection (PhiW): SafeB may hold blocks it does not
   map.  REPAIRED: LC m S = S is load-closed on m and holds the scripts and
   the gsv globals; PVr m b = b is in every such S.  tab_sound is generic in
   S, so the natives give nvB (PVr m) (NativeVals.vals_k) *)
Definition LC (lp : Clight.program) (m : mem) (S : block -> Prop) : Prop :=
  (forall x b, mem_id x gsv = true -> Genv.find_symbol (lp_ge lp) x = Some b -> S b)
  /\ (forall b, BhvStep.scr_b lp b -> S b)
  /\ (forall b, S b -> Plt b (Mem.nextblock m))
  /\ (forall b ofs b' o', S b -> Mem.loadv Mptr m (Vptr b ofs) = Some (Vptr b' o') -> S b').
Definition PVr (lp : Clight.program) (m : mem) (b : block) : Prop := forall S, LC lp m S -> S b.

Lemma nvB_mono : forall (P Q : block -> Prop) m m1, (forall b, P b -> Q b) ->
  BhvStep.nvB P m m1 -> BhvStep.nvB Q m m1.
Proof.
  intros P Q m m1 H (PB & NC). split; [ exact PB | ]. intros b o Hb Hr Hne. pose proof (NC b o Hb Hr Hne) as K.
  destruct (ZMap.get o (Mem.mem_contents m1) !! b) as [ | | v q n ]; try exact I.
  destruct v; try exact I. exact (H _ K).
Qed.

Lemma nvB_all : forall lp m m1 S0, LC lp m S0 -> (forall S, LC lp m S -> BhvStep.nvB S m m1) ->
  BhvStep.nvB (PVr lp m) m m1.
Proof.
  intros lp m m1 S0 H0 H. split; [ exact (proj1 (H S0 H0)) | ]. intros b o Hb Hr Hne.
  pose proof (fun S HS => proj2 (H S HS) b o Hb Hr Hne) as K.
  destruct (ZMap.get o (Mem.mem_contents m1) !! b) as [ | | v q n ]; try exact I.
  destruct v; try exact I. exact K.
Qed.

(* a step that stores script pointers only keeps LC *)
Lemma lc_step : forall lp g m S, Ple (Mem.nextblock g) (Mem.nextblock m) ->
  BhvStep.nvB (BhvStep.scr_b lp) g m -> LC lp g S -> LC lp m S.
Proof.
  intros lp g m S Hn NV (H1 & H2 & H3 & H4).
  split; [ exact H1 | split; [ exact H2 | split ] ].
  - intros b Hb. exact (Plt_Ple_trans _ _ _ (H3 b Hb) Hn).
  - exact (BhvStep.closed_nvB S (BhvStep.scr_b lp) g m NV H2 H3 H4).
Qed.

Theorem gsv_safe : forall lp SafeB, SafeB_syms_ok lp SafeB ->
  forall x b, mem_id x gsv = true -> Genv.find_symbol (lp_ge lp) x = Some b -> SafeB b.
Proof.
  intros lp SafeB H x b Hx Hs. unfold gsv, mem_id in Hx. rewrite existsb_app in Hx.
  apply orb_true_iff in Hx as [Hx | Hx]; [ exact (sbs_ptr _ _ H x b Hx Hs) | exact (sbs_bhv _ _ H x b Hx Hs) ].
Qed.

Lemma gsv_ptr : forall x, mem_id x safe_ptr_syms = true -> mem_id x gsv = true.
Proof. intros x H. exact (mem_id_app_l _ _ _ H). Qed.

(* ---------------------------------------------------------------------- *)
(* 1. The recognizer.                                                       *)
(* ---------------------------------------------------------------------- *)
(* the cells: gMarioObject holds a slot of the pool (obj_w) *)
Definition cs : list ident := [mario._gMarioObject].

(* a table entry: function, "its result is no foreign pointer", "its
   arguments may be dirty" (a function may have several) *)
Definition vent : Type := (ident * bool * bool)%type.

Section CHK.
  Variables gs lv dt : list ident.

  (* SpawnBodies.sx, with dirty temps *)
  Fixpoint sy (a : expr) : bool :=
    match a with
    | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ => true
    | Esizeof _ _ | Ealignof _ _ => true
    | Etempvar t _ => negb (mem_id t dt)
    | Eunop _ _ _ => true
    | Ecast a1 _ => sy a1
    | Ebinop Oadd a1 a2 _ => sy a1 && sy a2
    | Ebinop Osub a1 _ _ => sy a1
    | Ebinop op _ _ _ => RetSurface.vint_binop op
    | Evar x ty => rvok ty (gsym_ok lv gs x)
    | Ederef a1 ty => rvok ty (sy a1)
    | Efield a1 _ ty => rvok ty (sy a1)
    | Eaddrof a1 _ =>
        match a1 with
        | Evar x _ => gsym_ok lv gs x
        | Ederef a2 _ | Efield a2 _ _ => sy a2
        | _ => false
        end
    end.
  Definition syl (a : expr) : bool :=
    match a with
    | Evar x _ => gsym_ok lv gs x
    | Ederef a1 _ | Efield a1 _ _ => sy a1
    | _ => false
    end.
  (* a global that is not SafeB itself, but whose cell holds an S pointer
     at entry (cs): its value *)
  Definition csv (a : expr) : bool :=
    match a with Evar x (Tpointer _ _) => mem_id x cs && negb (PW.inl_id x lv) | _ => false end.
  Definition ny (a : expr) : bool := sy a || SpawnNv.np_rhs a || csv a.

  Variable vt : list vent.

  Definition y_set (id : ident) (a : expr) : bool := mem_id id dt || ny a.
  Definition y_store (l r : expr) : bool :=
    MtxfBody.is_byval (typeof l) && (SpawnNv.np_ch (typeof l) || ny r).
  Definition y_call (optid : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar fid (Tfunction targs _ _) =>
        negb (mem_id fid lv) &&
        ((let c := forallb ny al in
          existsb (fun en => let '(f, r, p) := en in Pos.eqb f fid && (p || c)
                   && (r || match optid with None => true | Some t => mem_id t dt end)) vt)
         || (mem_id fid vec_ids && match optid with None => true | _ => false end)
         || (Pos.eqb fid SC._find_floor && ff_ok lv targs al))
    | _ => false
    end.

  (* the dirty temps, collected *)
  Fixpoint cdt (s : statement) (acc : list ident) : list ident :=
    match s with
    | Sset id a => if ny a then acc else if mem_id id acc then acc else id :: acc
    | Scall (Some t) (Evar f _) al =>
        let c := forallb ny al in
        if existsb (fun en => let '(f', r, p) := en in Pos.eqb f' f && r && (p || c)) vt
           || Pos.eqb f SC._find_floor || mem_id t acc then acc else t :: acc
    | Ssequence a b | Sifthenelse _ a b | Sloop a b => cdt b (cdt a acc)
    | Sswitch _ sl => cdtl sl acc
    | _ => acc
    end
  with cdtl (sl : labeled_statements) (acc : list ident) : list ident :=
    match sl with LSnil => acc | LScons _ s sl' => cdtl sl' (cdt s acc) end.
End CHK.

Fixpoint dirt (n : nat) (gs lv : list ident) (vt : list vent) (s : statement) (dt : list ident) : list ident :=
  match n with O => dt | S k => dirt k gs lv vt s (cdt gs lv dt vt s dt) end.

Definition nyc (gs : list ident) (vt : list vent) (r p : bool) (f : Clight.function) : bool :=
  let lv := map fst (fn_vars f) in
  let dt := dirt 6 gs lv vt (fn_body f) (if p then map fst (fn_params f) else []) in
  (negb p || forallb (fun x => mem_id (fst x) dt) (fn_params f))
  && sw_chk (y_set gs lv dt) (y_store gs lv dt) (y_call gs lv dt vt) (fun a => negb r || ny gs lv dt a) (fn_body f).

(* (function, index of its unit in ObjTable.lprogs, the two flags), callees first *)
Definition nent : Type := (ident * nat * bool * bool)%type.
Fixpoint tab_ok (gs : list ident) (vt : list vent) (T : list nent) : bool :=
  match T with
  | [] => true
  | (f, i, r, p) :: T' =>
      match ObjFrame.s_body f i with Some (_, fn) => nyc gs vt r p fn | None => false end
      && tab_ok gs ((f, r, p) :: vt) T'
  end.
Definition vt_of (vt : list vent) (T : list nent) : list vent :=
  fold_left (fun a e => let '(f, _, r, p) := e in (f, r, p) :: a) T vt.

(* ---------------------------------------------------------------------- *)
(* 2. Soundness.                                                            *)
(* ---------------------------------------------------------------------- *)
Section SY.
  Variables (ge : genv) (e : env) (le : temp_env) (m : mem) (S : block -> Prop) (gs lv dt : list ident).
  Hypothesis Hle : forall t v, le ! t = Some v -> mem_id t dt = false -> safev S v.
  Hypothesis He : forall x b ty, e ! x = Some (b, ty) -> mem_id x lv = true.
  Hypothesis Hgs : forall x b, mem_id x gs = true -> Genv.find_symbol ge x = Some b -> S b.
  Hypothesis R7 : forall b ofs b' o', S b -> Mem.loadv Mint32 m (Vptr b ofs) = Some (Vptr b' o') -> S b'.

  Lemma sy_sound_mut :
    (forall a v, eval_expr ge e le m a v -> sy gs lv dt a = true -> safev S v) /\
    (forall a b o bf, eval_lvalue ge e le m a b o bf -> syl gs lv dt a = true -> S b).
  Proof.
    apply (eval_expr_lvalue_ind ge e le m
             (fun a v => sy gs lv dt a = true -> safev S v)
             (fun a b o bf => syl gs lv dt a = true -> S b));
      intros; cbn [sy syl] in *.
    - intros bb oo E; discriminate E.
    - intros bb oo E; discriminate E.
    - intros bb oo E; discriminate E.
    - intros bb oo E; discriminate E.
    - eapply Hle; [ eassumption | apply negb_true_iff; assumption ].
    - intros bb oo E. injection E as <- <-. apply H0.
      destruct a; try exact H1; discriminate H1.
    - intros bb oo E. subst. exfalso.
      eapply ActWriterSurface.sem_unop_nonptr; [ eassumption | reflexivity ].
    - intros bb oo E. subst.
      destruct op;
        try (exfalso; eapply vint_binop_sound; [ eassumption | eassumption | reflexivity ]).
      + apply andb_prop in H4 as [Ha1 Ha2].
        cbn [sem_binary_operation] in H3.
        destruct (SaveDoSaveBody.sem_add_vptr_src _ _ _ _ _ _ _ _ H3) as [(o1 & E1) | (o2 & E2)].
        * exact (H0 Ha1 _ _ E1).
        * exact (H2 Ha2 _ _ E2).
      + cbn [sem_binary_operation] in H3.
        destruct (SaveDoSaveBody.sem_sub_vptr_src _ _ _ _ _ _ _ _ H3) as (o1 & E1).
        exact (H0 H4 _ _ E1).
    - intros bb oo E. subst.
      pose proof (sem_cast_vptr_inv _ _ _ _ _ _ H1) as E1. exact (H0 H2 _ _ E1).
    - intros bb oo E. unfold Vptrofs in E. destruct Archi.ptr64; discriminate E.
    - intros bb oo E. unfold Vptrofs in E. destruct Archi.ptr64; discriminate E.
    - destruct a;
        try (match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end; fail).
      + cbn [sy typeof] in H2.
        eapply (deref_safe m S R7); [ exact H1 | exact H2 | ]. intro Hg. apply H0. exact Hg.
      + cbn [sy typeof] in H2.
        eapply (deref_safe m S R7); [ exact H1 | exact H2 | ]. intro Hg. apply H0. exact Hg.
      + cbn [sy typeof] in H2.
        eapply (deref_safe m S R7); [ exact H1 | exact H2 | ]. intro Hg. apply H0. exact Hg.
    - exfalso. unfold gsym_ok in H0. rewrite (He _ _ _ H) in H0. discriminate H0.
    - unfold gsym_ok in H1. apply andb_prop in H1 as [_ Hg]. exact (Hgs _ _ Hg H0).
    - exact (H0 H1 _ _ eq_refl).
    - exact (H0 H4 _ _ eq_refl).
    - exact (H0 H4 _ _ eq_refl).
  Qed.

End SY.

Section TAB.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable S : block -> Prop.
  Variable gs : list ident.
  Hypothesis HS : forall x b, mem_id x gs = true -> Genv.find_symbol G x = Some b -> S b.
  (* the entry: S closed, the cs cells S-if-pointer *)
  Definition RC3 (m : mem) : Prop :=
    SpawnNv.R7 S m /\ forall x b, mem_id x cs = true -> Genv.find_symbol G x = Some b ->
      Plt b (Mem.nextblock m) /\ forall v, Mem.load Mint32 m b 0 = Some v -> safev S v.
  Notation NI := (SpawnNv.NI S).

  Definition sfun3 (r p : bool) (fd : Clight.fundef) : Prop :=
    forall m0 m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres ->
      (p = false -> Forall (safev S) vargs) -> RC3 m0 -> NI m0 m -> NI m0 m' /\ (r = true -> safev S vres).
  Definition sres3 (fid : ident) (r p : bool) : Prop :=
    forall b fd, Genv.find_symbol G fid = Some b ->
      Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> sfun3 r p fd.
  Definition vt_good (vt : list vent) : Prop :=
    forall fid r p, In (fid, r, p) vt -> sres3 fid r p.

  Definition TPd (dt : list ident) (le : temp_env) : Prop :=
    forall t v, le ! t = Some v -> mem_id t dt = false -> safev S v.

  Lemma tpd_undef : forall dt l, TPd dt (create_undef_temps l).
  Proof.
    intros dt l t v Hg _ b o ->. induction l as [| [i ty] l IH]; cbn [create_undef_temps] in Hg.
    - rewrite PTree.gempty in Hg. discriminate Hg.
    - rewrite PTree.gsspec in Hg. destruct (peq t i); [ discriminate Hg | exact (IH Hg) ].
  Qed.
  Lemma bind_tpd : forall dt ps vs le le', forallb (fun x : ident * type => mem_id (fst x) dt) ps = true ->
    bind_parameter_temps ps vs le = Some le' -> TPd dt le -> TPd dt le'.
  Proof.
    intros dt ps. induction ps as [| [i ty] ps IH]; intros vs le le' Hd Hb HP; destruct vs as [| v vs]; try discriminate Hb.
    - injection Hb as <-. exact HP.
    - cbn [forallb fst bind_parameter_temps] in Hd, Hb. apply andb_prop in Hd as [H1 H2].
      apply (IH _ _ _ H2 Hb). intros t v' Hg Ht. destruct (peq t i) as [-> | Hne]; [ rewrite H1 in Ht; discriminate Ht | ].
      rewrite PTree.gso in Hg by exact Hne. exact (HP _ _ Hg Ht).
  Qed.

  Section FN.
    Variables lv dt : list ident.
    Variable vt : list vent.
    Variable e : env.
    Variable m0 : mem.
    Hypothesis HLV : SpawnNv.LV lv (Mem.nextblock m0) e.
    Hypothesis Hvt : vt_good vt.
    Hypothesis R0 : RC3 m0.

    Lemma tpd_set : forall le id v, TPd dt le -> (mem_id id dt = false -> safev S v) -> TPd dt (PTree.set id v le).
    Proof.
      intros le id v HP Hv t v' Hg Ht. destruct (peq t id) as [-> | Hne].
      - rewrite PTree.gss in Hg. injection Hg as <-. exact (Hv Ht).
      - rewrite PTree.gso in Hg by exact Hne. exact (HP _ _ Hg Ht).
    Qed.

    Lemma nyv : forall a le m v, ny gs lv dt a = true -> TPd dt le -> NI m0 m -> eval_expr G e le m a v -> safev S v.
    Proof.
      intros a le m v Hok HP N Hev. unfold ny in Hok. apply orb_true_iff in Hok as [Hok | Hok];
        [ apply orb_true_iff in Hok as [Hok | Hok] | ].
      - exact (proj1 (sy_sound_mut G e le m S gs lv dt HP (SpawnNv.He lv e m0 HLV) HS
                        (proj2 (SpawnNv.NI_R7 _ _ _ N (proj1 R0)))) a v Hev Hok).
      - intros b o ->. exfalso. exact (SpawnNv.np_rhs_ok _ _ _ _ _ _ Hev Hok _ _ eq_refl).
      - unfold csv in Hok. destruct a as [ | | | | x ty | | | | | | | | | ]; try discriminate Hok.
        destruct ty; try discriminate Hok. apply andb_prop in Hok as [Hx Hl]. apply negb_true_iff in Hl.
        inv Hev. match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end.
        + match goal with He0 : e ! _ = Some _ |- _ => rewrite (proj1 HLV _ Hl) in He0; discriminate He0 end.
        + match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
            try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
          match goal with Ha : access_mode _ = By_value _, Hs : Genv.find_symbol _ _ = Some ?b, Hl1 : Mem.loadv _ _ _ = Some _ |- _ =>
            cbn in Ha; injection Ha as <-; destruct (proj2 R0 _ b Hx Hs) as (Pb & Hc);
            exact (SpawnNv.NI_cell _ _ _ _ _ _ N Pb Hc Hl1) end.
    Qed.
    Lemma nyv_list : forall al tyl vl le m, eval_exprlist G e le m al tyl vl -> TPd dt le -> NI m0 m ->
      forallb (ny gs lv dt) al = true -> Forall (safev S) vl.
    Proof.
      intros al tyl vl le m Hel HP N. induction Hel; intros Hok; [ constructor | ].
      cbn [forallb] in Hok. apply andb_prop in Hok as [H1 H2]. constructor; [ | exact (IHHel H2) ].
      intros bb oo ->.
      match goal with Hc : sem_cast ?v1 _ _ _ = Some (Vptr bb oo), Hx : eval_expr _ _ _ _ ?a ?v1 |- _ =>
        exact (nyv _ _ _ _ H1 HP N Hx _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)) end.
    Qed.

    Lemma y_store_ok : forall l r le m t le' m' out,
      y_store gs lv dt l r = true -> TPd dt le ->
      exec_stmt function_entry2 G e le m (Sassign l r) t le' m' out -> NI m0 m -> NI m0 m'.
    Proof.
      intros l r le m t le' m' out Hok HP Hx N.
      unfold y_store in Hok. apply andb_prop in Hok as [Hbv Hr].
      refine (SpawnNv.NI_PK _ _ _ _ N (SpawnNv.assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx Hbv _ (proj1 N)) _).
      - intros loc ofs bf v2 v ch _ Hre Hc Ha. right. apply orb_true_iff in Hr as [Hr | Hr].
        { unfold SpawnNv.np_ch in Hr. rewrite Ha in Hr. destruct ch; try discriminate Hr; exact I. }
        assert (V : BhvStep.pvok S v).
        { destruct v as [ | | | | | b o ]; try exact I.
          exact (nyv _ _ _ _ Hr HP N Hre _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)). }
        destruct ch; cbn [BhvStep.cvok]; try exact I; exact V.
      - inv Hx. eapply PW.PK_assign; eassumption.
    Qed.

    Lemma y_call_ok : forall optid a al le m t le' m' out,
      y_call gs lv dt vt optid a al = true -> TPd dt le ->
      exec_stmt function_entry2 G e le m (Scall optid a al) t le' m' out ->
      NI m0 m -> NI m0 m' /\ TPd dt le'.
    Proof.
      intros optid a al le m t le' m' out Hok HP Hx N. pose proof (proj1 N) as C.
      destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hok.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hok.
      cbn [y_call] in Hok. apply andb_prop in Hok as [Hnl Hok]. apply negb_true_iff in Hnl.
      destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HLV Hnl Hx) as (b & fd & va & vr & S1 & S2 & Hel & S3 & ->).
      apply orb_true_iff in Hok as [Hok | Hffc].
      apply orb_true_iff in Hok as [Hvtc | Hvec].
      - apply existsb_exists in Hvtc as ([[f r] p] & Hin & Hf).
        apply andb_prop in Hf as [Hf Hr]. apply andb_prop in Hf as [Hf Hal]. apply Pos.eqb_eq in Hf. subst f.
        assert (Hva : p = false -> Forall (safev S) va)
          by (intros ->; exact (nyv_list _ _ _ _ _ Hel HP N Hal)).
        destruct (Hvt fid r p Hin b fd S1 S2 _ _ _ _ _ _ S3 Hva R0 N) as (J1 & J2).
        split; [ exact J1 | ]. destruct optid as [i |]; [ | exact HP ]. cbn [set_opttemp].
        apply tpd_set; [ exact HP | ]. intros Hi. apply J2.
        rewrite Hi, orb_false_r in Hr. exact Hr.
      - apply andb_prop in Hvec as [Hm Hv].
        destruct optid as [i |]; [ discriminate Hv | ]. split; [ | exact HP ].
        assert (J : SpawnNv.nps G fid /\ PollKeep.ps_id lp fid).
        { unfold vec_ids in Hm. cbn [mem_id existsb] in Hm.
          repeat (apply orb_true_iff in Hm as [Hm | Hm]; [ apply Pos.eqb_eq in Hm; subst fid | ]);
          [ exact (conj (SpawnNv.np_v3fset lp H12) (SpawnNv.ps_v3fset lp H12))
          | exact (conj (SpawnNv.np_v3fcopy lp H12) (SpawnNv.ps_v3fcopy lp H12))
          | exact (conj (SpawnNv.np_v3scopy lp H12) (SpawnNv.ps_v3scopy lp H12)) | discriminate Hm ]. }
        destruct J as (J1 & J2).
        exact (SpawnNv.NI_PK _ _ _ _ N (J1 b fd S1 S2 _ _ _ _ _ _ _ S3 C) (J2 b fd S1 S2 _ _ _ _ _ S3)).
      - apply andb_prop in Hffc as [Hfid Hfo]. apply Pos.eqb_eq in Hfid. subst fid.
        unfold ff_ok in Hfo.
        destruct (nth_error al 3) as [a3|] eqn:Ha3; [ | discriminate Hfo ].
        destruct a3 as [ | | | | | | | a3' aty | | | | | | ]; try discriminate Hfo.
        destruct a3' as [ | | | | x xty | | | | | | | | | ]; try discriminate Hfo.
        destruct (nth_error targs 3) as [t3|] eqn:Ht3; [ | discriminate Hfo ].
        apply andb_prop in Hfo as [Hxl Hpt].
        destruct (e ! x) as [[bx tx] |] eqn:Hex; [ | exfalso; exact (proj2 (proj2 HLV) x Hxl Hex) ].
        destruct (exprlist_nth _ _ _ _ _ _ _ Hel 3%nat _ _ Ha3 Ht3) as (v1 & v2 & Hx1 & Hc1 & Hn3).
        assert (Ev1 : v1 = Vptr bx Ptrofs.zero).
        { inv Hx1;
            [ | match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end ].
          match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; congruence. }
        subst v1. rewrite (cast_vptr_ptr _ _ _ _ _ _ Hc1 Hpt) in Hn3.
        pose proof (SpawnNv.ps_ff lp H12 b fd S1 S2 _ _ _ _ _ S3) as K.
        rewrite (SpawnNv.pin lp _ _ _ _ _ (linked12_LO_surf lp H12) MtxfBody.surf_dm_ff2 S1 S2) in S3.
        pose proof (SpawnNv.ff_CV G (SpawnNv.np_ffl lp H12) S m0 _ _ _ _ _ _ _ S3 Hn3 (proj1 (proj2 HLV) _ _ _ Hex) C) as C'.
        split; [ exact (SpawnNv.NI_PK _ _ _ _ N C' K) | ].
        destruct optid as [i |]; [ | exact HP ]. cbn [set_opttemp]. apply tpd_set; [ exact HP | ]. intros _ bb oo E.
        exfalso. exact (funcall_float_ret _ _ _ _ _ _ _ S3 eq_refl bb oo E).
    Qed.
  End FN.

  Theorem nyc_body : forall f vt r p, nyc gs vt r p f = true -> vt_good vt -> sfun3 r p (Internal f).
  Proof.
    intros f vt r p Hchk Hvt m0 m vargs t m' vres Hevf Hva R0 N. unfold nyc in Hchk. cbv zeta in Hchk.
    apply andb_prop in Hchk as [Hpd Hchk].
    revert Hpd Hchk. generalize (dirt 6 gs (map fst (fn_vars f)) vt (fn_body f) (if p then map fst (fn_params f) else [])).
    intros dt Hpd Hchk. inv Hevf.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => rename Hfl into Hfree end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hor end.
    pose proof (SpawnNv.LV_av _ _ _ _ _ _ _ Hav (proj1 N)) as HL.
    pose proof (SpawnNv.NI_av _ _ _ _ _ _ _ Hav N) as N1.
    match type of Hbp with bind_parameter_temps _ _ _ = Some ?L => assert (HP1 : TPd dt L) end.
    { destruct p.
      - exact (bind_tpd _ _ _ _ _ Hpd Hbp (tpd_undef _ _)).
      - intros t0 v0 Hg _. exact (bind_tp S _ _ _ _ Hbp (Hva eq_refl) t0 v0 Hg). }
    match goal with Hb : exec_stmt _ _ ?E ?LE ?M1 _ _ ?LE2 ?M2 ?O |- _ =>
      assert (W : NI m0 M2 /\ TPd dt LE2 /\ out_ok (fun v => r = true -> safev S v) O);
      [ refine (sw_walk G E (NI m0) (TPd dt) (fun v => r = true -> safev S v)
                (y_set gs (var_names (fn_vars f)) dt) (y_store gs (var_names (fn_vars f)) dt)
                (y_call gs (var_names (fn_vars f)) dt vt) (fun a => negb r || ny gs (var_names (fn_vars f)) dt a)
                _ _ _ _ _ _ _ _ _ _ _ _ Hb eq_refl Hchk HP1 N1) | ] end.
    - intros id a leA mA v Y1 Y2 Y3 Y4. apply tpd_set; [ exact Y2 | ]. intros Hi.
      unfold y_set in Y1. rewrite Hi in Y1. cbn [orb] in Y1. eapply nyv; eassumption.
    - intros l rr leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply y_store_ok; eassumption.
    - intros optid a al leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply y_call_ok; eassumption.
    - intros a leA mA v Y1 Y2 Y3 Y4 Er. rewrite Er in Y1. cbn [negb orb] in Y1. eapply nyv; eassumption.
    - destruct W as (N2 & _ & Hout). split; [ exact (SpawnNv.NI_free _ _ _ _ _ _ _ HL Hfree N2) | ].
      intros Er bb oo Ev. subst vres.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor.
      + contradiction Hor.
      + contradiction Hor.
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
      + destruct Hor as (_ & Hc). exact (Hout Er _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)).
      + destruct (fn_return f); try contradiction Hor; discriminate Hor.
  Qed.

  Lemma body_res : forall fid i ce f r p, ObjFrame.s_body fid i = Some (ce, f) -> sfun3 r p (Internal f) -> sres3 fid r p.
  Proof.
    intros fid i ce f r p Hb H b fd Hs Hff. unfold ObjFrame.s_body in Hb.
    destruct (nth_error ObjTable.lprogs i) as [q|] eqn:Hn; [ | discriminate Hb ].
    destruct ((prog_defmap q) ! fid) as [[[fn|ef]|v]|] eqn:Edm; try discriminate Hb. injection Hb as _ <-.
    rewrite (SpawnNv.pin lp _ _ _ _ _ (ObjKit.oLO lp H12 i q Hn) Edm Hs Hff). exact H.
  Qed.

  Lemma vt_cons : forall fid r p vt, sres3 fid r p -> vt_good vt -> vt_good ((fid, r, p) :: vt).
  Proof.
    intros fid r p vt H1 H2 f' r' p' [E | H]; [ injection E as <- <- <-; exact H1 | exact (H2 f' r' p' H) ].
  Qed.

  Theorem tab_sound : forall T vt, vt_good vt -> tab_ok gs vt T = true -> vt_good (vt_of vt T).
  Proof.
    induction T as [| [[[f i] r] p] T IH]; intros vt Hv Hc; [ exact Hv | ].
    cbn [tab_ok] in Hc. apply andb_prop in Hc as [H1 H2].
    destruct (ObjFrame.s_body f i) as [[ce fn] |] eqn:Eb; [ | discriminate H1 ].
    unfold vt_of. cbn [fold_left]. apply (IH ((f, r, p) :: vt)); [ | exact H2 ].
    exact (vt_cons f r p vt (body_res f i ce fn r p Eb (nyc_body fn vt r p H1 Hv)) Hv).
  Qed.

  (* sqrtf: the one leaf (its memory fact is TRUST 4.1) *)
  Definition vt0 : list vent := [(math_util._sqrtf, false, true)].
  Lemma vt0_good : vt_good vt0.
  Proof.
    apply vt_cons; [ | intros f r p [] ].
    intros b fd Hs Hff m0 m vargs t m' vres Hev _ _ N.
    rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev). split; [ exact N | discriminate ].
  Qed.
End TAB.
