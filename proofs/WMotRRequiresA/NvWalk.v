(* NvWalk.v -- NvTab's walk ("every pointer stored into an old block aims into S") with three more rules:                  *)
(*   a grade for every argument: 0 aims into S, 1 any value, 2 is gMarioState's value;                                     *)
(*   any value may be stored into the function's own variables (they are no old block);                                    *)
(*   for a statement run from any temps (fs), a temp set to a clean value is clean from there on;                           *)
(*   gMarioState->action is a number, though Mario's block need not be in S.                                               *)
(* The global cells whose content aims into S are the parameter cs.                                                        *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory Globalenvs Ctypes Cop Clight ClightBigstep Clightdefs Errors Linking.
From SM64.Generated Require mario math_util level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameValue ActionValueFrame Taint RealFrameLinked AGates CensusV2 RestSurface MWFReal SpawnInit MathGeomBodies
  MathGeomGated OutParamSurface MathBodies LinkedTwelve LocalVarsSurface SurfaceBodies SpawnBodies.
From SM64.Proofs Require MtxfBody Generic.PermWalk FpuFloor.
From SM64.Proofs.WMotRRequiresA Require BhvStep SpawnNv NvTab TailFoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Set Default Timeout 120.
Local Transparent Archi.ptr64.
Module PW := Generic.PermWalk.

Definition went : Type := (ident * bool * list nat)%type.
Section CHK.
  Variables gs cs lv dt mt : list ident.
  Definition act_rd (a : expr) : bool :=
    match a with
    | Efield (Ederef (Etempvar t pt) st) f fty => mem_id t mt && Pos.eqb f mario._action && proj_sumbool (type_eq pt (tptr tyMS))
        && proj_sumbool (type_eq st tyMS) && match access_mode fty with By_value Mint32 => true | _ => false end
    | _ => false
    end.
  Definition cell_rd (a : expr) : bool := match a with Evar x (Tpointer _ _) => mem_id x cs && negb (PW.inl_id x lv) | _ => false end.
  Definition gms_rd (a : expr) : bool := match a with Evar x (Tpointer _ _) => Pos.eqb x mario._gMarioState && negb (PW.inl_id x lv) | _ => false end.
  Definition ny (a : expr) : bool := NvTab.sy gs lv dt a || SpawnNv.np_rhs a || cell_rd a || act_rd a.
  Definition mtv (a : expr) : bool := match a with Etempvar t _ => mem_id t mt | _ => gms_rd a end.
  Definition g_ok (g : nat) (a : expr) : bool := match g with O => ny a | S O => true | _ => ny a || mtv a end.
  Fixpoint args (al : list expr) (gl : list nat) : bool := match al with [] => true | a :: al' => g_ok (hd O gl) a && args al' (tl gl) end.
  Variable vt : list went.
  Definition y_set (id : ident) (a : expr) : bool := if mem_id id mt then gms_rd a && mem_id id dt else mem_id id dt || ny a.
  Definition y_store (l r : expr) : bool :=
    MtxfBody.is_byval (typeof l) && (SpawnNv.np_ch (typeof l) || ny r || match l with Evar x _ => PW.inl_id x lv | _ => false end).
  Definition y_call (o : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar fid (Tfunction _ _ _) => negb (PW.inl_id fid lv) && existsb (fun en : went => let '(f, r, gl) := en in
        Pos.eqb f fid && args al gl && match o with None => true | Some t => negb (mem_id t mt) && (r || mem_id t dt) end) vt
    | _ => false
    end.
  Fixpoint cdt (s : statement) (acc : list ident) : list ident :=
    match s with
    | Sset id a => if ny a || mem_id id dt || mem_id id acc then acc else id :: acc
    | Scall (Some t) a al => if y_call (Some t) a al || mem_id t acc then acc else t :: acc
    | Ssequence a b | Sifthenelse _ a b | Sloop a b => cdt b (cdt a acc)
    | Sswitch _ sl => cdtl sl acc
    | _ => acc
    end
  with cdtl (sl : labeled_statements) (acc : list ident) : list ident :=
    match sl with LSnil => acc | LScons _ s sl' => cdtl sl' (cdt s acc) end.
  Fixpoint pchk (ps : list (ident * type)) (gl : list nat) : bool :=
    match ps with
    | [] => true
    | x :: ps' => (Nat.eqb (hd O gl) 0 || mem_id (fst x) dt) && (negb (mem_id (fst x) mt) || Nat.eqb (hd O gl) 2) && pchk ps' (tl gl)
    end.
End CHK.
(* the temps read from gMarioState *)
Fixpoint cmt (lv : list ident) (s : statement) (acc : list ident) : list ident :=
  match s with
  | Sset id a => if gms_rd lv a then id :: acc else acc
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => cmt lv b (cmt lv a acc)
  | Sswitch _ sl => cmtl lv sl acc
  | _ => acc
  end
with cmtl (lv : list ident) (sl : labeled_statements) (acc : list ident) : list ident :=
  match sl with LSnil => acc | LScons _ s sl' => cmtl lv sl' (cmt lv s acc) end.
Fixpoint seeds (k : nat -> bool) (ps : list (ident * type)) (gl : list nat) : list ident :=
  match ps with [] => [] | x :: ps' => if k (hd O gl) then fst x :: seeds k ps' (tl gl) else seeds k ps' (tl gl) end.
Fixpoint dirt (n : nat) (gs cs lv mt : list ident) (vt : list went) (s : statement) (dt : list ident) : list ident :=
  match n with O => dt | S k => dirt k gs cs lv mt vt s (cdt gs cs lv dt mt vt s dt) end.
Definition st_chk (gs cs lv dt mt : list ident) (vt : list went) (r : bool) (s : statement) : bool :=
  sw_chk (y_set gs cs lv dt mt) (y_store gs cs lv dt mt) (y_call gs cs lv dt mt vt) (fun a => negb r || ny gs cs lv dt mt a) s.
(* flow-sensitive in straight code: the dirty temps after s *)
Fixpoint fs (gs cs lv : list ident) (vt : list went) (s : statement) (dt : list ident) : option (list ident) :=
  match s with
  | Sset i a => Some (if ny gs cs lv dt [] a then filter (fun t => negb (Pos.eqb t i)) dt else i :: dt)
  | Ssequence a b => match fs gs cs lv vt a dt with Some d => fs gs cs lv vt b d | None => None end
  | Sifthenelse _ a b => match fs gs cs lv vt a dt, fs gs cs lv vt b dt with Some d1, Some d2 => Some (d1 ++ d2) | _, _ => None end
  | _ => if st_chk gs cs lv dt [] vt false s then Some dt else None
  end.
Definition mts (f : function) (gl : list nat) : list ident := cmt (var_names (fn_vars f)) (fn_body f) (seeds (Nat.eqb 2) (fn_params f) gl).
Definition dts (gs cs : list ident) (vt : list went) (f : function) (gl : list nat) : list ident :=
  dirt 6 gs cs (var_names (fn_vars f)) (mts f gl) vt (fn_body f) (mts f gl ++ seeds (fun g => negb (Nat.eqb g 0)) (fn_params f) gl).
Definition nyc (gs cs : list ident) (vt : list went) (r : bool) (gl : list nat) (f : function) : bool :=
  let mt := mts f gl in let dt := dts gs cs vt f gl in
  pchk dt mt (fn_params f) gl && st_chk gs cs (var_names (fn_vars f)) dt mt vt r (fn_body f).
(* (unit, function, result flag, grades), callees first *)
Definition nent : Type := (Clight.program * ident * bool * list nat)%type.
Fixpoint tab_ok (gs cs : list ident) (vt : list went) (T : list nent) : bool :=
  match T with
  | [] => true
  | (p, i, r, gl) :: T' =>
      match (prog_defmap p) ! i with Some (Gfun (Internal f)) => nyc gs cs vt r gl f | _ => false end && tab_ok gs cs ((i, r, gl) :: vt) T'
  end.
Definition vt_of (vt : list went) (T : list nent) : list went := fold_left (fun a e => let '(_, i, r, gl) := e in (i, r, gl) :: a) T vt.

Lemma NI_cell2 : forall S m0 m b z v, SpawnNv.NI S m0 m -> Plt b (Mem.nextblock m0) ->
  Mem.load Mint32 m b z = Some v -> Mem.load Mint32 m0 b z = Some v \/ safev S v.
Proof.
  intros S m0 m b z v N Hb L. pose proof (Mem.load_result _ _ _ _ _ L) as D. pose proof (Mem.load_valid_access _ _ _ _ _ L) as (Rp & Al).
  destruct (BhvStep.range_eq_or ((Mem.mem_contents m) !! b) ((Mem.mem_contents m0) !! b) (size_chunk_nat Mint32) z) as [A | (i & Hi & Ne)].
  - left. assert (Vg : Mem.valid_access m0 Mint32 b z Readable).
    { split; [ | exact Al ]. intros j Hj. exact (proj1 (proj2 N b j Cur Readable Hb) (Rp j Hj)). }
    destruct (Mem.valid_access_load _ _ _ _ Vg) as (v0 & Lg). rewrite Lg. pose proof (Mem.load_result _ _ _ _ _ Lg) as Dg.
    rewrite (Mem.getN_exten _ _ _ _ A) in D. congruence.
  - right. intros b1 o1 ->. assert (Hr : Mem.perm m b i Cur Readable) by (apply Rp; rewrite size_chunk_conv; lia).
    pose proof (proj2 (proj1 N) b i Hb Hr Ne) as Ok.
    assert (Hin : In (ZMap.get i ((Mem.mem_contents m) !! b)) (Mem.getN (size_chunk_nat Mint32) z ((Mem.mem_contents m) !! b))) by (apply Mem.getN_in; exact Hi).
    destruct (BhvStep.decode_ptr_frag _ _ _ _ _ (eq_sym D) Hin) as (q' & n' & E). rewrite E in Ok. exact Ok.
Qed.

Lemma act_off : field_offset (prog_comp_env mario.prog) mario._action mario_state_members = OK (12, Full).
Proof. vm_compute. reflexivity. Qed.

Section TAB.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Variable S : block -> Prop.
  Variables gs cs : list ident.
  Hypothesis HS : forall x b, mem_id x gs = true -> Genv.find_symbol G x = Some b -> S b.
  Variables bmp bms : block.
  Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
  Notation NI := (SpawnNv.NI S).
  Definition mg (v : val) : Prop := v = Vptr bms Ptrofs.zero \/ safev S v.
  Definition RC (m : mem) : Prop :=
    SpawnNv.R7 S m
    /\ (forall x b, mem_id x cs = true -> Genv.find_symbol G x = Some b -> Plt b (Mem.nextblock m) /\ forall v, Mem.load Mint32 m b 0 = Some v -> safev S v)
    /\ (Plt bmp (Mem.nextblock m) /\ Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero))
    /\ (Plt bms (Mem.nextblock m) /\ forall v, Mem.load Mint32 m bms 12 = Some v -> safev S v).
  Definition gv (g : nat) (v : val) : Prop := match g with O => safev S v | 1%nat => True | _ => mg v end.
  Fixpoint GA (gl : list nat) (vs : list val) : Prop := match vs with [] => True | v :: vs' => gv (hd O gl) v /\ GA (tl gl) vs' end.
  Definition sfun (r : bool) (gl : list nat) (fd : Clight.fundef) : Prop :=
    forall m0 m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> GA gl vargs -> RC m0 -> NI m0 m -> NI m0 m' /\ (r = true -> safev S vres).
  Definition sres (fid : ident) (r : bool) (gl : list nat) : Prop :=
    forall b fd, Genv.find_symbol G fid = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> sfun r gl fd.
  Definition vt_good (vt : list went) : Prop := forall fid r gl, In (fid, r, gl) vt -> sres fid r gl.
  Definition TP (dt mt : list ident) (le : temp_env) : Prop :=
    forall t v, le ! t = Some v -> (mem_id t dt = false -> safev S v) /\ (mem_id t mt = true -> mg v).

  Lemma sv_undef : safev S Vundef. Proof. intros b o E. discriminate E. Qed.
  Lemma tp_undef : forall dt mt l, TP dt mt (create_undef_temps l).
  Proof.
    intros dt mt l t v Hg. assert (E : v = Vundef).
    { induction l as [| [i ty] l IH]; cbn [create_undef_temps] in Hg; [ rewrite PTree.gempty in Hg; discriminate Hg | ].
      rewrite PTree.gsspec in Hg. destruct (peq t i); [ injection Hg as <-; reflexivity | exact (IH Hg) ]. }
    subst v. split; intros _; [ exact sv_undef | right; exact sv_undef ].
  Qed.
  Lemma tp_set : forall dt mt le id v, TP dt mt le -> (mem_id id dt = false -> safev S v) -> (mem_id id mt = true -> mg v) -> TP dt mt (PTree.set id v le).
  Proof.
    intros dt mt le id v HP H1 H2 t v' Hg. destruct (peq t id) as [-> | Hne].
    - rewrite PTree.gss in Hg. injection Hg as <-. exact (conj H1 H2).
    - rewrite PTree.gso in Hg by exact Hne. exact (HP _ _ Hg).
  Qed.
  Lemma bind_tp : forall dt mt ps gl vs le le', pchk dt mt ps gl = true -> GA gl vs -> bind_parameter_temps ps vs le = Some le' -> TP dt mt le -> TP dt mt le'.
  Proof.
    intros dt mt ps. induction ps as [| [i ty] ps IH]; intros gl vs le le' Hc Ha Hb HP; destruct vs as [| v vs]; try discriminate Hb.
    - injection Hb as <-. exact HP.
    - cbn [pchk fst] in Hc. apply andb_prop in Hc as [Hc H3]. apply andb_prop in Hc as [H1 H2]. destruct Ha as (A1 & A2).
      refine (IH _ _ _ _ H3 A2 Hb (tp_set _ _ _ _ _ HP _ _)).
      + intros D. rewrite D, orb_false_r in H1. apply Nat.eqb_eq in H1. rewrite H1 in A1. exact A1.
      + intros D. rewrite D in H2. apply Nat.eqb_eq in H2. rewrite H2 in A1. exact A1.
  Qed.

  Section FN.
    Variables lv dt mt : list ident.
    Variable vt : list went.
    Variable e : env.
    Variable m0 : mem.
    Hypothesis HLV : SpawnNv.LV lv (Mem.nextblock m0) e.
    Hypothesis Hvt : vt_good vt.
    Hypothesis R0 : RC m0.

    Lemma gvar_load : forall x a n le m v, eval_expr G e le m (Evar x (Tpointer a n)) v -> PW.inl_id x lv = false ->
      exists b, Genv.find_symbol G x = Some b /\ Mem.load Mint32 m b 0 = Some v.
    Proof.
      intros x a n le m v Hev Hl. inv Hev. match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl0 end.
      - match goal with He0 : e ! _ = Some _ |- _ => rewrite (proj1 HLV _ Hl) in He0; discriminate He0 end.
      - match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end; try (match goal with Ha : access_mode _ = _ |- _ => cbn in Ha; discriminate Ha end).
        match goal with Ha : access_mode _ = By_value _, Hs : Genv.find_symbol _ _ = Some ?b, Hl1 : Mem.loadv _ _ _ = Some _ |- _ =>
          cbn in Ha; injection Ha as <-; exists b; exact (conj Hs Hl1) end.
    Qed.
    Lemma gms_ok : forall a le m v, gms_rd lv a = true -> NI m0 m -> eval_expr G e le m a v -> mg v.
    Proof.
      intros a le m v Hok N Hev. destruct a as [ | | | | x ty | | | | | | | | | ]; try discriminate Hok. destruct ty; try discriminate Hok.
      cbn [gms_rd] in Hok. apply andb_prop in Hok as [Hx Hl]. apply negb_true_iff in Hl. apply Pos.eqb_eq in Hx. subst x.
      destruct (gvar_load _ _ _ _ _ _ Hev Hl) as (b & Hs & L). rewrite Hmp in Hs. injection Hs as <-.
      destruct R0 as (_ & _ & (Pb & L0) & _). destruct (NI_cell2 _ _ _ _ _ _ N Pb L) as [E | E]; [ left; congruence | right; exact E ].
    Qed.
    Lemma nyv : forall a le m v, ny gs cs lv dt mt a = true -> TP dt mt le -> NI m0 m -> eval_expr G e le m a v -> safev S v.
    Proof.
      intros a le m v Hok HP N Hev. pose proof (SpawnNv.NI_R7 _ _ _ N (proj1 R0)) as R1. unfold ny in Hok. apply orb_true_iff in Hok as [Hok | Hok];
        [ apply orb_true_iff in Hok as [Hok | Hok]; [ apply orb_true_iff in Hok as [Hok | Hok] | ] | ].
      - exact (proj1 (NvTab.sy_sound_mut G e le m S gs lv dt (fun t v0 H1 H2 => proj1 (HP t v0 H1) H2) (SpawnNv.He lv e m0 HLV) HS (proj2 R1)) a v Hev Hok).
      - intros b o ->. exfalso. exact (SpawnNv.np_rhs_ok _ _ _ _ _ _ Hev Hok _ _ eq_refl).
      - destruct a as [ | | | | x ty | | | | | | | | | ]; try discriminate Hok. destruct ty; try discriminate Hok.
        cbn [cell_rd] in Hok. apply andb_prop in Hok as [Hx Hl]. apply negb_true_iff in Hl.
        destruct (gvar_load _ _ _ _ _ _ Hev Hl) as (b & Hs & L). destruct (proj1 (proj2 R0) _ b Hx Hs) as (Pb & Hc).
        exact (SpawnNv.NI_cell _ _ _ _ _ _ N Pb Hc L).
      - unfold act_rd in Hok. destruct a as [ | | | | | | | | | | | a1 f fty | | ]; try discriminate Hok. destruct a1 as [ | | | | | | a2 st | | | | | | | ]; try discriminate Hok.
        destruct a2 as [ | | | | | t pt | | | | | | | | ]; try discriminate Hok.
        apply andb_prop in Hok as [Hok A5]. apply andb_prop in Hok as [Hok A4]. apply andb_prop in Hok as [Hok A3]. apply andb_prop in Hok as [A1 A2].
        apply Pos.eqb_eq in A2. subst f. destruct (type_eq pt (tptr tyMS)) as [-> | ]; [ | discriminate A3 ]. destruct (type_eq st tyMS) as [-> | ]; [ | discriminate A4 ].
        inv Hev. match goal with Hl0 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hl0 into Hlv end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => rename Hd into Hdr end. cbn [typeof] in Hdr.
        assert (T : exists b o, le ! t = Some (Vptr b o)).
        { pose proof Hlv as K. apply eval_lvalue_Efield_inv in K as (o0 & id & att & co & delta' & Hbase & _).
          apply eval_expr_Ederef_load in Hbase as (lb & ob & bfb & Hlvb & _). apply eval_lvalue_Ederef_base in Hlvb. apply eval_expr_Etempvar_val in Hlvb. eexists; eexists; exact Hlvb. }
        destruct T as (b & o & T). destruct (mfield_lvalue_geom_lp lp (linked12_LO_mario lp H12) _ _ _ _ _ _ _ _ _ 12 _ _ T act_off Hlv) as (-> & -> & ->).
        inv Hdr; try (match goal with Ha : access_mode fty = _ |- _ => rewrite Ha in A5; discriminate A5 end).
        match goal with Ha : access_mode fty = By_value ?ch |- _ => rewrite Ha in A5; destruct ch; try discriminate A5 end.
        match goal with Hl1 : Mem.loadv _ _ _ = Some _ |- _ => rename Hl1 into L end.
        destruct (proj2 (HP _ _ T) A1) as [E | Sb].
        + injection E as -> ->. cbn [Mem.loadv] in L. change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 12))) with 12 in L.
          destruct R0 as (_ & _ & _ & (Pb & Hc)). exact (SpawnNv.NI_cell _ _ _ _ _ _ N Pb Hc L).
        + intros b' o' ->. exact (proj2 R1 _ _ _ _ (Sb _ _ eq_refl) L).
    Qed.
    Lemma mtv_ok : forall a le m v, mtv lv mt a = true -> TP dt mt le -> NI m0 m -> eval_expr G e le m a v -> mg v.
    Proof.
      intros a le m v Hok HP N Hev. destruct a; try discriminate Hok; [ exact (gms_ok _ _ _ _ Hok N Hev) | ].
      apply eval_expr_Etempvar_val in Hev. exact (proj2 (HP _ _ Hev) Hok).
    Qed.
    Lemma args_ok : forall al tyl vl le m, eval_exprlist G e le m al tyl vl -> TP dt mt le -> NI m0 m -> forall gl, args gs cs lv dt mt al gl = true -> GA gl vl.
    Proof.
      intros al tyl vl le m Hel HP N. induction Hel; intros gl Hok; [ exact I | ]. cbn [args] in Hok. apply andb_prop in Hok as [H1 H2].
      split; [ | exact (IHHel _ H2) ].
      match goal with Hc : sem_cast ?v1 _ _ _ = Some ?v2, Hx : eval_expr _ _ _ _ ?a ?v1 |- _ => rename Hc into C, Hx into X end.
      assert (Q : ny gs cs lv dt mt a = true -> safev S v2) by (intros Y bb oo ->; exact (nyv _ _ _ _ Y HP N X _ _ (sem_cast_vptr_inv _ _ _ _ _ _ C))).
      destruct (hd O gl) as [| [| g]]; [ exact (Q H1) | exact I | ]. cbn [g_ok] in H1. cbn [gv]. apply orb_true_iff in H1 as [H1 | H1]; [ right; exact (Q H1) | ].
      destruct v2 as [ | | | | | bb oo ]; try (right; intros ? ? E; discriminate E). pose proof (sem_cast_vptr_inv _ _ _ _ _ _ C) as ->. exact (mtv_ok _ _ _ _ H1 HP N X).
    Qed.
    Lemma y_store_ok : forall l r le m t le' m' out, y_store gs cs lv dt mt l r = true -> TP dt mt le ->
      exec_stmt function_entry2 G e le m (Sassign l r) t le' m' out -> NI m0 m -> NI m0 m'.
    Proof.
      intros l r le m t le' m' out Hok HP Hx N. unfold y_store in Hok. apply andb_prop in Hok as [Hbv Hr].
      refine (SpawnNv.NI_PK _ _ _ _ N (SpawnNv.assign_CV _ _ _ _ _ _ _ _ _ _ _ _ Hx Hbv _ (proj1 N)) _).
      - intros loc ofs bf v2 v ch Hlo Hre Hc Ha. apply orb_true_iff in Hr as [Hr | Hr].
        + right. apply orb_true_iff in Hr as [Hr | Hr].
          { unfold SpawnNv.np_ch in Hr. rewrite Ha in Hr. destruct ch; try discriminate Hr; exact I. }
          assert (V : BhvStep.pvok S v).
          { destruct v as [ | | | | | b o ]; try exact I. exact (nyv _ _ _ _ Hr HP N Hre _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)). }
          destruct ch; cbn [BhvStep.cvok]; try exact I; exact V.
        + left. destruct l as [ | | | | x xty | | | | | | | | | ]; try discriminate Hr. inv Hlo.
          * match goal with He : e ! x = Some _ |- _ => exact (proj1 (proj2 HLV) _ _ _ He) end.
          * match goal with He : e ! x = None |- _ => destruct (proj2 (proj2 HLV) _ Hr He) end.
      - inv Hx. eapply PW.PK_assign; eassumption.
    Qed.
    Lemma y_call_ok : forall optid a al le m t le' m' out, y_call gs cs lv dt mt vt optid a al = true -> TP dt mt le ->
      exec_stmt function_entry2 G e le m (Scall optid a al) t le' m' out -> NI m0 m -> NI m0 m' /\ TP dt mt le'.
    Proof.
      intros optid a al le m t le' m' out Hok HP Hx N. destruct a as [ | | | | fid fty | | | | | | | | | ]; try discriminate Hok.
      destruct fty as [ | | | | | | targs tres tcc | | ]; try discriminate Hok. cbn [y_call] in Hok. apply andb_prop in Hok as [Hnl Hok]. apply negb_true_iff in Hnl.
      destruct (SpawnNv.call_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HLV Hnl Hx) as (b & fd & va & vr & S1 & S2 & Hel & S3 & ->).
      apply existsb_exists in Hok as ([[f r] gl] & Hin & Hf). apply andb_prop in Hf as [Hf Hr]. apply andb_prop in Hf as [Hf Hal]. apply Pos.eqb_eq in Hf. subst f.
      destruct (Hvt fid r gl Hin b fd S1 S2 _ _ _ _ _ _ S3 (args_ok _ _ _ _ _ Hel HP N _ Hal) R0 N) as (J1 & J2).
      split; [ exact J1 | ]. destruct optid as [i |]; [ | exact HP ]. cbn [set_opttemp]. apply andb_prop in Hr as [K1 K2]. apply negb_true_iff in K1.
      apply tp_set; [ exact HP | | intros K; congruence ]. intros Hi. apply J2. rewrite Hi, orb_false_r in K2. exact K2.
    Qed.
    Lemma st_ok : forall r s le m t le' m' out, st_chk gs cs lv dt mt vt r s = true -> TP dt mt le ->
      exec_stmt function_entry2 G e le m s t le' m' out -> NI m0 m -> NI m0 m' /\ TP dt mt le' /\ out_ok (fun v => r = true -> safev S v) out.
    Proof.
      intros r s le m t le' m' out Hchk HP Hx N.
      refine (sw_walk G e (NI m0) (TP dt mt) (fun v => r = true -> safev S v) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx eq_refl Hchk HP N).
      - intros id a leA mA v Y1 Y2 Y3 Y4. unfold y_set in Y1. destruct (mem_id id mt) eqn:M.
        + apply andb_prop in Y1 as [Y1 D]. apply tp_set; [ exact Y2 | intros D'; congruence | intros _; exact (gms_ok _ _ _ _ Y1 Y3 Y4) ].
        + apply tp_set; [ exact Y2 | | intros K; congruence ]. intros D. rewrite D in Y1. exact (nyv _ _ _ _ Y1 Y2 Y3 Y4).
      - intros l rr leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply y_store_ok; eassumption.
      - intros optid a al leA mA tA leB mB outA Y1 Y2 Y3 Y4. eapply y_call_ok; eassumption.
      - intros a leA mA v Y1 Y2 Y3 Y4 Er. rewrite Er in Y1. exact (nyv _ _ _ _ Y1 Y2 Y3 Y4).
    Qed.
  End FN.
  Lemma mem_app : forall t l1 l2, mem_id t (l1 ++ l2) = false -> mem_id t l1 = false /\ mem_id t l2 = false.
  Proof. intros t l1 l2 H. unfold mem_id in *. rewrite existsb_app in H. exact (proj1 (orb_false_iff _ _) H). Qed.
  Theorem fs_ok : forall lv vt e m0, SpawnNv.LV lv (Mem.nextblock m0) e -> vt_good vt -> RC m0 -> forall s dt dt' le m t le' m' out, fs gs cs lv vt s dt = Some dt' ->
    TP dt [] le -> exec_stmt function_entry2 G e le m s t le' m' out -> NI m0 m -> NI m0 m' /\ (out = Out_normal -> TP dt' [] le').
  Proof.
    intros lv vt e m0 HLV Hvt R0.
    assert (D : forall s dt dt' le m t le' m' out, (if st_chk gs cs lv dt [] vt false s then Some dt else None) = Some dt' ->
      TP dt [] le -> exec_stmt function_entry2 G e le m s t le' m' out -> NI m0 m -> NI m0 m' /\ (out = Out_normal -> TP dt' [] le')).
    { intros s dt dt' le m t le' m' out Hc HP Hx N. destruct (st_chk gs cs lv dt [] vt false s) eqn:C; [ | discriminate Hc ]. injection Hc as <-.
      destruct (st_ok lv dt [] vt e m0 HLV Hvt R0 false s _ _ _ _ _ _ C HP Hx N) as (A & B & _). exact (conj A (fun _ => B)). }
    induction s as [ | | i a | | | s1 IHs1 s2 IHs2 | c s1 IHs1 s2 IHs2 | | | | | | | ]; intros dt dt' le m t le' m' out Hc HP Hx N; cbn [fs] in Hc; try (match type of Hx with exec_stmt _ _ _ _ _ ?s0 _ _ _ _ => exact (D s0 dt dt' le m t le' m' out Hc HP Hx N) end).
    - injection Hc as <-. inv Hx. split; [ exact N | intros _ ]. match goal with Hv : eval_expr _ _ _ _ _ ?v |- _ => rename Hv into Ev end.
      destruct (ny gs cs lv dt [] a) eqn:Y; intros x w Hw; (split; [ | intros K; discriminate K ]); intros Dx; (destruct (peq x i) as [-> | Ne]; [ rewrite PTree.gss in Hw; injection Hw as <- | rewrite PTree.gso in Hw by exact Ne ]).
      + exact (nyv lv dt [] e m0 HLV R0 _ _ _ _ Y HP N Ev).
      + refine (proj1 (HP x w Hw) _). destruct (mem_id x dt) eqn:M; [ | reflexivity ]. exfalso. unfold mem_id in M, Dx. apply existsb_exists in M as (y & I & Q). apply Pos.eqb_eq in Q. subst y.
        assert (T : existsb (Pos.eqb x) (filter (fun t => negb (Pos.eqb t i)) dt) = true); [ | congruence ].
        apply existsb_exists. exists x. split; [ apply filter_In; split; [ exact I | apply negb_true_iff, Pos.eqb_neq; exact Ne ] | apply Pos.eqb_refl ].
      + exfalso. unfold mem_id in Dx. cbn [existsb] in Dx. rewrite Pos.eqb_refl in Dx. discriminate Dx.
      + refine (proj1 (HP x w Hw) _). unfold mem_id in Dx |- *. cbn [existsb] in Dx. apply orb_false_iff in Dx. exact (proj2 Dx).
    - destruct (fs gs cs lv vt s1 dt) as [d |] eqn:F1; [ | discriminate Hc ]. inv Hx.
      + match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _, X2 : exec_stmt _ _ _ _ _ s2 _ _ _ _ |- _ =>
          destruct (IHs1 _ _ _ _ _ _ _ _ F1 HP X1 N) as (N1 & P1); exact (IHs2 _ _ _ _ _ _ _ _ Hc (P1 eq_refl) X2 N1) end.
      + match goal with X1 : exec_stmt _ _ _ _ _ s1 _ _ _ _ |- _ => destruct (IHs1 _ _ _ _ _ _ _ _ F1 HP X1 N) as (N1 & _) end. split; [ exact N1 | contradiction ].
    - destruct (fs gs cs lv vt s1 dt) as [d1 |] eqn:F1; [ | discriminate Hc ]. destruct (fs gs cs lv vt s2 dt) as [d2 |] eqn:F2; [ | discriminate Hc ]. injection Hc as <-. inv Hx.
      match goal with X1 : exec_stmt _ _ _ _ _ (if ?b then _ else _) _ _ _ _ |- _ => rename X1 into X; destruct b end;
        [ destruct (IHs1 _ _ _ _ _ _ _ _ F1 HP X N) as (N1 & P1) | destruct (IHs2 _ _ _ _ _ _ _ _ F2 HP X N) as (N1 & P1) ]; (split; [ exact N1 | ]);
        intros O x w Hw; (split; [ | intros K; discriminate K ]); intros Dx; apply mem_app in Dx as (Da & Db); [ exact (proj1 (P1 O x w Hw) Da) | exact (proj1 (P1 O x w Hw) Db) ].
  Qed.

  Theorem nyc_body : forall f vt r gl, nyc gs cs vt r gl f = true -> vt_good vt -> sfun r gl (Internal f).
  Proof.
    intros f vt r gl Hchk Hvt m0 m vargs t m' vres Hevf Hva R0 N. unfold nyc in Hchk. cbv zeta in Hchk. apply andb_prop in Hchk as [Hpd Hchk].
    revert Hpd Hchk. generalize (dts gs cs vt f gl) (mts f gl). intros dt mt Hpd Hchk. inv Hevf.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
    match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
    match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => rename Hfl into Hfree end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hor end.
    match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
    pose proof (SpawnNv.LV_av _ _ _ _ _ _ _ Hav (proj1 N)) as HL. pose proof (SpawnNv.NI_av _ _ _ _ _ _ _ Hav N) as N1.
    destruct (st_ok _ _ _ _ _ _ HL Hvt R0 r _ _ _ _ _ _ _ Hchk (bind_tp _ _ _ _ _ _ _ Hpd Hva Hbp (tp_undef _ _ _)) Hb0 N1) as (N2 & _ & Hout).
    split; [ exact (SpawnNv.NI_free _ _ _ _ _ _ _ HL Hfree N2) | ]. intros Er bb oo Ev. subst vres.
    destruct out as [ | | | [[v' t']|] ]; cbn in Hor; try contradiction Hor; try (destruct (fn_return f); try contradiction Hor; discriminate Hor).
    destruct Hor as (_ & Hc). exact (Hout Er _ _ (sem_cast_vptr_inv _ _ _ _ _ _ Hc)).
  Qed.
  Lemma vt_cons : forall fid r gl vt, sres fid r gl -> vt_good vt -> vt_good ((fid, r, gl) :: vt).
  Proof. intros fid r gl vt H1 H2 f' r' g' [E | H]; [ injection E as <- <- <-; exact H1 | exact (H2 f' r' g' H) ]. Qed.
  Theorem tab_sound : forall T vt, Forall (fun e => linkorder (fst (fst (fst e))) lp) T -> vt_good vt -> tab_ok gs cs vt T = true -> vt_good (vt_of vt T).
  Proof.
    induction T as [| [[[p i] r] gl] T IH]; intros vt Hl Hv Hc; [ exact Hv | ]. pose proof (Forall_inv Hl) as L1. pose proof (Forall_inv_tail Hl) as L2. cbn [tab_ok] in Hc. apply andb_prop in Hc as [H1 H2].
    destruct ((prog_defmap p) ! i) as [ [ [ f | ] | ] | ] eqn:D; try discriminate H1. unfold vt_of. cbn [fold_left]. refine (IH ((i, r, gl) :: vt) L2 (vt_cons _ _ _ _ _ Hv) H2).
    intros b fd Hs Hff. rewrite (SpawnNv.pin lp p i f b fd L1 D Hs Hff). exact (nyc_body f vt r gl H1 Hv).
  Qed.
  (* the leaves: sqrtf (its memory fact is TRUST 4.1) and mtxf_mul (it copies floats out of a local matrix) *)
  Definition vt0 : list went := [(math_util._sqrtf, false, [1%nat]); (math_util._mtxf_mul, false, [1%nat; 1%nat; 1%nat])].
  Lemma vt0_good : vt_good vt0.
  Proof.
    apply vt_cons; [ | apply vt_cons; [ | intros f r p [] ] ]; intros b fd Hs Hff m0 m vargs t m' vres Hev _ _ N; (split; [ | intros K; discriminate K ]).
    - rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev). exact N.
    - rewrite (SpawnNv.pin lp _ _ _ _ _ (linked12_LO_math lp H12) TailFoot.dm_mul Hs Hff) in Hev.
      assert (A : exists va vb vc, vargs = [va; vb; vc]).
      { inv Hev. match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end. match goal with Hb : bind_parameter_temps _ ?l _ = Some _ |- _ => rename Hb into B end.
        destruct vargs as [| va [| vb [| vc [| vd l]]]]; try discriminate B. eauto. }
      destruct A as (va & vb & vc & ->). destruct (TailFoot.mul_spec lp H12 _ _ _ _ _ _ _ Hev) as (Pl & NV & _).
      pose proof (BhvStep.nvB_trans S m0 m m' (SpawnNv.NI_nvB _ _ _ N) (NvTab.nvB_mono _ _ _ _ (fun b' (H : False) => match H with end) NV) (proj1 (proj1 N))) as (PB & NC).
      split; [ split; [ exact (Ple_trans _ _ _ (proj1 (proj1 N)) Pl) | exact NC ] | exact PB ].
  Qed.
End TAB.
