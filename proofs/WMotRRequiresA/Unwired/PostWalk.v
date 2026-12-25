(* ====================================================================== *)
(* PostWalk.v -- UNWIRED: what the code of cur_obj_update after the       *)
(* script loop (BhvStep.COU_POST) does to memory, from any temps.         *)
(*   P0   the action timer counts, and resets when the action changed      *)
(*        (fields 51, 50, 65; no pointer stored);                          *)
(*   MID  the flag-gated copies, moves and matrix calls;                   *)
(*   L    the render flags and activeFlags (bit 0 kept), then at most one  *)
(*        room counter.                                                    *)
(* ====================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require object_list_processor behavior_script math_util object_helpers.
From SM64.Proofs Require Import RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep ObjSelf ObjFrame ObjLoop SlotHole PreKeep ObjPhase ObjRows
  EnvSwap FpuFloor RenderAnim NvTab SpawnNv.
From SM64.Proofs Require SymbolicLinking.
From SM64.Proofs.WMotRRequiresA.Unwired Require TailFoot TailPe.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module RA := RenderAnim.
Module PR := PreKeep.
Notation NoP := (fun _ : block => False).
Notation pOBJ := (tptr (Tstruct BS._Object noattr)).
Notation CURe := (Evar BS._gCurrentObject pOBJ).
Notation rwS := (PR.RW BS._asS32 tint).
Notation stS := (PR.STO BS._asS32 tint).

(* ---------------------------------------------------------------------- *)
(* 1. The shape.                                                           *)
(* ---------------------------------------------------------------------- *)
Definition TIM : statement :=
  Ssequence (Sset BS._t'43 CURe) (Ssequence (Sset BS._t'44 (rwS BS._t'43 51))
    (Sifthenelse (Ebinop Olt (Etempvar BS._t'44 tint) (Econst_int (Int.repr 1073741823) tint) tint)
      (Ssequence (Sset BS._t'45 CURe) (Ssequence (Sset BS._t'46 CURe) (Ssequence (Sset BS._t'47 (rwS BS._t'46 51))
        (Sassign (rwS BS._t'45 51) (Ebinop Oadd (Etempvar BS._t'47 tint) (Econst_int (Int.repr 1) tint) tint))))) Sskip)).
Definition RST2 : statement :=
  Ssequence (Ssequence (stS BS._t'42 51 (Econst_int (Int.repr 0) tint)) (stS BS._t'41 50 (Econst_int (Int.repr 0) tint)))
    (Ssequence (Sset BS._t'38 CURe) (Ssequence (Sset BS._t'39 CURe)
      (Ssequence (Sset BS._t'40 (rwS BS._t'39 49)) (Sassign (rwS BS._t'38 65) (Etempvar BS._t'40 tint))))).
Definition ACT2 : statement :=
  Ssequence (Sset BS._t'34 CURe) (Ssequence (Sset BS._t'35 (rwS BS._t'34 49))
    (Ssequence (Sset BS._t'36 CURe) (Ssequence (Sset BS._t'37 (rwS BS._t'36 65))
      (Sifthenelse (Ebinop One (Etempvar BS._t'35 tint) (Etempvar BS._t'37 tint) tint) RST2 Sskip)))).
Definition SETF : statement :=
  Ssequence (Sset BS._t'32 CURe) (Ssequence (Sset BS._t'33 (PR.RW BS._asU32 tuint BS._t'32 1))
    (Sset BS._objFlags (Ecast (Ecast (Etempvar BS._t'33 tuint) tshort) tshort))).

Fixpoint items (s : statement) : list statement := match s with Ssequence a b => a :: items b | _ => [s] end.
Definition sqs (l : list statement) (z : statement) : statement := fold_right Ssequence z l.
Definition ITS : list statement := Eval vm_compute in items BhvStep.COU_POST.
Definition MIDs : list statement := firstn 7 (skipn 3 ITS).
Definition LL : statement := Eval vm_compute in Ssequence (nth 10 ITS Sskip) (Ssequence (nth 11 ITS Sskip) (nth 12 ITS Sskip)).
Lemma post_shape : BhvStep.COU_POST = Ssequence TIM (Ssequence ACT2 (Ssequence SETF (sqs MIDs LL))).
Proof. vm_compute. reflexivity. Qed.
Lemma post_nofv : EnvSwap.s_nofv BS._filler BhvStep.COU_POST = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mids_plain : forallb ObjLoop.plain MIDs = true.
Proof. vm_compute. reflexivity. Qed.

Ltac tne := let E := fresh "E" in intro E; vm_compute in E; discriminate E.

Lemma ld_same : forall ch ch1 m b z v m1 z1, Mem.store ch m b z v = Some m1 -> z1 + size_chunk ch1 <= z \/ z + size_chunk ch <= z1 ->
  Mem.load ch1 m1 b z1 = Mem.load ch1 m b z1.
Proof. intros. eapply Mem.load_store_other; [ eassumption | right; assumption ]. Qed.

(* ---- the last piece's shapes: read-modify-write of a flag word, the one
   counter store, everything else pure ---- *)
Definition CTRS : list ident := [OH._gNumRoomedObjectsInMarioRoom; OH._gNumRoomedObjectsNotInMarioRoom].
Notation sh1 k := (Ebinop Oshl (Econst_int (Int.repr 1) tint) (Econst_int (Int.repr k) tint) tint).
Definition orR (r : ident) (k : Z) : expr := Ebinop Oor (Etempvar r tshort) (sh1 k) tint.
Definition anR (r : ident) (k : Z) : expr := Ebinop Oand (Etempvar r tshort) (Eunop Onotint (sh1 k) tint) tint.
Definition RMW (p q r : ident) (l rv rhs : expr) : statement :=
  Ssequence (Sset p CURe) (Ssequence (Sset q CURe) (Ssequence (Sset r rv) (Sassign l rhs))).
Definition rmw_ok (ce : composite_env) (p q r : ident) (l rv rhs : expr) : Prop :=
  typeof l = tshort /\ p <> r /\
  (ObjSelf.lad ce [p] l = Some 2
   \/ ObjSelf.lad ce [p] l = Some 116 /\ ObjSelf.lad ce [q] rv = Some 116 /\ typeof rv = tshort
      /\ exists k, (k = 1 \/ k = 3) /\ (rhs = orR r k \/ rhs = anR r k)).

(* PERF TRAP: the callee unit's composites ceO and its functions RES are
   parameters.  With OH.prog named in a constructor the kernel unfolds the
   program while checking the Inductive (18 GB) *)
Section SHAPE.
Variable ceO : composite_env.
Variable RES : ident -> Clight.function -> Prop.
Inductive LOK : composite_env -> statement -> Prop :=
| LOK_rmw : forall ce p q r l rv rhs, rmw_ok ce p q r l rv rhs -> LOK ce (RMW p q r l rv rhs)
| LOK_skip : forall ce, LOK ce Sskip
| LOK_set : forall ce t a, LOK ce (Sset t a)
| LOK_seq : forall ce a b, LOK ce a -> LOK ce b -> LOK ce (Ssequence a b)
| LOK_if : forall ce c a b, LOK ce a -> LOK ce b -> LOK ce (Sifthenelse c a b)
| LOK_call : forall ce f ty al fn, access_mode ty = By_reference -> RES f fn -> fn_vars fn = [] ->
    LOK ceO (fn_body fn) -> LOK ce (Scall None (Evar f ty) al).
Inductive LF : composite_env -> statement -> Prop :=
| LF_ok : forall ce s, LOK ce s -> LF ce s
| LF_seq : forall ce a b, LOK ce a -> LF ce b -> LF ce (Ssequence a b)
| LF_if : forall ce c a b, LF ce a -> LF ce b -> LF ce (Sifthenelse c a b)
| LF_ctr : forall ce t id rhs, In id CTRS -> LF ce (Ssequence (Sset t (Evar id tshort)) (Sassign (Evar id tshort) rhs))
| LF_call : forall ce f ty al fn, access_mode ty = By_reference -> RES f fn -> fn_vars fn = [] ->
    LF ceO (fn_body fn) -> LF ce (Scall None (Evar f ty) al).
End SHAPE.
Definition resO (f : ident) (fn : Clight.function) : Prop := (prog_defmap OH.prog) ! f = Some (Gfun (Internal fn)).
Definition ceO : composite_env := prog_comp_env OH.prog.
Definition ceB : composite_env := prog_comp_env BS.prog.
Notation lok := (LOK ceO resO).
Notation lfin := (LF ceO resO).

Ltac rmw1 := refine (LOK_rmw _ _ _ _ _ _ _ _ _ _); split; [ reflexivity | split; [ tne | ] ];
  first [ left; vm_compute; reflexivity
        | right; split; [ vm_compute; reflexivity | split; [ vm_compute; reflexivity | split; [ reflexivity | ] ] ];
          first [ exists 1; split; [ left; reflexivity | first [ left; reflexivity | right; reflexivity ] ]
                | exists 3; split; [ right; reflexivity | first [ left; reflexivity | right; reflexivity ] ] ] ].
Lemma dm_en : (prog_defmap OH.prog) ! OH._cur_obj_enable_rendering = Some (Gfun (Internal OH.f_cur_obj_enable_rendering)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_di : (prog_defmap OH.prog) ! OH._cur_obj_disable_rendering = Some (Gfun (Internal OH.f_cur_obj_disable_rendering)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_room : (prog_defmap OH.prog) ! OH._cur_obj_enable_rendering_if_mario_in_room
  = Some (Gfun (Internal OH.f_cur_obj_enable_rendering_if_mario_in_room)).
Proof. vm_compute. reflexivity. Qed.
Ltac lk := lazymatch goal with
  | |- LOK _ _ _ (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ _) (Sassign _ _)))) => rmw1
  | |- LOK _ _ _ (Ssequence _ _) => apply LOK_seq; lk
  | |- LOK _ _ _ (Sifthenelse _ _ _) => apply LOK_if; lk
  | |- LOK _ _ _ (Sset _ _) => apply LOK_set
  | |- LOK _ _ _ Sskip => apply LOK_skip
  end.
Lemma en_LOK : lok ceO (fn_body OH.f_cur_obj_enable_rendering).
Proof. unfold OH.f_cur_obj_enable_rendering; cbn [fn_body]. lk. Qed.
Lemma di_LOK : lok ceO (fn_body OH.f_cur_obj_disable_rendering).
Proof. unfold OH.f_cur_obj_disable_rendering; cbn [fn_body]. lk. Qed.
Ltac lokc := lazymatch goal with
  | |- LOK _ _ _ (Scall None (Evar OH._cur_obj_enable_rendering _) _) => (eapply LOK_call; [ reflexivity | exact dm_en | reflexivity | exact en_LOK ])
  | |- LOK _ _ _ (Scall None (Evar _ _) _) => (eapply LOK_call; [ reflexivity | exact dm_di | reflexivity | exact di_LOK ])
  | _ => lk end.
Ltac lf := lazymatch goal with
  | |- LF _ _ _ (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ _) (Sassign _ _)))) => apply LF_ok; rmw1
  | |- LF _ _ _ (Ssequence (Sset _ (Evar _ _)) (Sassign (Evar _ _) _)) => apply LF_ctr; unfold CTRS; cbn [In]; tauto
  | |- LF _ _ _ (Ssequence _ _) => apply LF_seq; [ lokc | lf ]
  | |- LF _ _ _ (Sifthenelse _ _ _) => apply LF_if; lf
  | |- LF _ _ _ _ => apply LF_ok; lk
  end.
Lemma room_LF : lfin ceO (fn_body OH.f_cur_obj_enable_rendering_if_mario_in_room).
Proof. unfold OH.f_cur_obj_enable_rendering_if_mario_in_room; cbn [fn_body]. lf. Qed.
Ltac lfr := lazymatch goal with
  | |- LF _ _ _ (Scall _ _ _) => (eapply LF_call; [ reflexivity | exact dm_room | reflexivity | exact room_LF ])
  | |- LF _ _ _ (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ (Evar _ _)) (Ssequence (Sset _ _) (Sassign _ _)))) => apply LF_ok; rmw1
  | |- LF _ _ _ (Ssequence _ _) => apply LF_seq; [ lk | lfr ]
  | |- LF _ _ _ (Sifthenelse _ _ _) => apply LF_if; lfr
  | |- LF _ _ _ _ => apply LF_ok; lk
  end.
Lemma LL_LF : lfin ceB LL.
Proof. unfold LL. lfr. Qed.

(* bit 0 across the four flag updates *)
Lemma bit0_se : forall w, Int.and (Int.sign_ext 16 w) Int.one = Int.and w Int.one.
Proof.
  intros w. apply Int.same_bits_eq. intros i Hi. rewrite !Int.bits_and by exact Hi.
  destruct (zeq i 0) as [-> | N].
  - rewrite Int.bits_sign_ext by lia. destruct (zlt 0 16); [ reflexivity | lia ].
  - rewrite Int.bits_one. destruct (zeq i 0); [ contradiction | rewrite !andb_false_r; reflexivity ].
Qed.
Lemma bit0_or : forall f c, Int.and c Int.one = Int.zero -> Int.and (Int.or f c) Int.one = Int.and f Int.one.
Proof. intros f c H. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut Int.one c), H, Int.or_zero. apply Int.and_commut. Qed.
Lemma bit0_an : forall f c, Int.and c Int.one = Int.one -> Int.and (Int.and f c) Int.one = Int.and f Int.one.
Proof. intros f c H. rewrite Int.and_assoc, H. reflexivity. Qed.

Section WALK.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : FpuFloor.sqrtf_spec.
  Notation G := (lp_ge lp).
  Notation xs := (exec_stmt function_entry2 G empty_env).
  Variables (go pool bcc : block) (k0 : Z).
  Notation oc := (k0 * OW.OSZ).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Hypothesis Hpg : pool <> go.
  Hypothesis Hbp : bcc <> pool.
  Notation cur := (BhvStep.cur go pool oc).
  Notation CURv := (Vptr pool (Ptrofs.repr oc)).

  Lemma sqs_split : forall l z le m t le' m' out, forallb ObjLoop.plain l = true -> xs le m (sqs l z) t le' m' out ->
    exists t1 le1 m1 t2, xs le m (sqs l Sskip) t1 le1 m1 Out_normal /\ xs le1 m1 z t2 le' m' out.
  Proof using Type.
    induction l as [| a l IH]; intros z le m t le' m' out Hp H; cbn [sqs fold_right] in *.
    - exists E0, le, m, t. split; [ constructor | exact H ].
    - cbn [forallb] in Hp. apply andb_prop in Hp as [P1 P2].
      apply PR.sq in H as (t1 & le1 & m1 & t2 & X1 & X2); [ | exact P1 ].
      destruct (IH _ _ _ _ _ _ _ P2 X2) as (t3 & le2 & m2 & t4 & X3 & X4).
      exists (t1 ** t3), le2, m2, t4. split; [ eapply exec_Sseq_1; eassumption | exact X4 ].
  Qed.

  (* ---- 2. the timer ---- *)
  Definition TH (i : Z) : Prop := 336 <= i < 344 \/ 396 <= i < 400.
  Definition RUN (m m1 : mem) : Prop := PR.CH pool k0 TH NoP m m1 /\ cur m1 /\ Mem.valid_block m1 pool.
  Definition R0 (m : mem) : Prop := cur m /\ Mem.valid_block m pool.

  Lemma run0 : forall m, R0 m -> RUN m m.
  Proof using Type. intros m (A & B). exact (conj (PR.ch_refl _ _ _ _ m) (conj A B)). Qed.
  Lemma run_t : forall a b c, RUN a b -> RUN b c -> RUN a c.
  Proof using Type. intros a b c (A & _) (B & C). exact (conj (PR.ch_trans _ _ _ _ _ _ _ A B) C). Qed.
  Lemma run_st : forall m off v m1, R0 m -> Mem.store Mint32 m pool (oc + off) v = Some m1 ->
    (forall i, off <= i < off + 4 -> TH i) -> (exists i, v = Vint i) -> RUN m m1.
  Proof using Hpg.
    intros m off v m1 (C & V) S Hh (i & ->). split; [ | split ].
    - apply (PR.ch_store pool k0 TH NoP Mint32 m off (Vint i) m1 S); [ exact Hh | exact I ].
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (fun E => Hpg (eq_sym E)) ].
    - exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V).
  Qed.

  Notation LDC := (BhvStep.ld_cur lp go pool oc Hgo).
  Notation LDRW := (PR.ld_rw lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp).
  Notation STRW := (PR.st_rw lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp).

  Notation t1of t := (if Int.lt t (Int.repr OW.TCAP) then Int.add t Int.one else t).

  Lemma tim_step : forall le m t le' m' out, R0 m -> xs le m TIM t le' m' out ->
    RUN m m' /\ forall a p t0, OW.can_apt m pool oc a p t0 -> OW.can_apt m' pool oc a p (t1of t0).
  Proof using All.
    intros le m t le' m' out HR H. unfold TIM in H. pose proof (proj1 HR) as Hc.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vt & Lt & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 51)) with (oc + OW.O_TIMER) in Lt.
    apply RA.if_inv in H as (v & b & Hv & Bv & H).
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    apply RA.ev_temp in E1. rewrite PTree.gss in E1. injection E1 as <-.
    apply RA.ev_const in E2. subst v2. cbn [typeof] in E3, Bv.
    assert (Bt : forall t0, vt = Vint t0 -> b = Int.lt t0 (Int.repr OW.TCAP)).
    { intros t0 ->. cbn in E3. injection E3 as <-. change (Int.repr OW.TCAP) with (Int.repr 1073741823).
      destruct (Int.lt t0 (Int.repr 1073741823)); cbn in Bv; injection Bv as <-; reflexivity. }
    destruct b.
    2: { apply RA.skip_inv in H as (-> & _). split; [ exact (run0 _ HR) | ].
         intros a p t0 (A1 & A2 & A3). rewrite A3 in Lt. injection Lt as <-. rewrite <- (Bt t0 eq_refl). exact (conj A1 (conj A2 A3)). }
    match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ => generalize dependent L end. intros le0 H.
    clear E3 Bv.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vt' & Lt' & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 51)) with (oc + OW.O_TIMER) in Lt'. rewrite Lt in Lt'. injection Lt' as <-.
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | lia | rewrite !PTree.gso, PTree.gss by tne; reflexivity ].
    apply RA.ev_binop in He as (v1 & v2 & F1 & F2 & F3).
    apply RA.ev_temp in F1. rewrite PTree.gss in F1. injection F1 as <-.
    apply RA.ev_const in F2. subst v2. cbn [typeof] in F3, Hcw.
    assert (Vt : exists t0, vt = Vint t0) by (destruct vt; cbn in F3; try discriminate F3; eexists; reflexivity).
    destruct Vt as (t0 & ->). cbn in F3. injection F3 as <-. cbn in Hcw. injection Hcw as <-.
    split; [ apply (run_st m _ _ m' HR S); [ unfold TH; intros; lia | eexists; reflexivity ] | ].
    intros a p t2 (A1 & A2 & A3). rewrite A3 in Lt. injection Lt as ->. rewrite <- (Bt t0 eq_refl).
    split; [ | split ].
    - rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact A1 | unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia ].
    - rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact A2 | unfold OW.O_PREVACT, RAW_OFF; cbn [size_chunk]; lia ].
    - exact (Mem.load_store_same _ _ _ _ _ _ S).
  Qed.

  Lemma sto_i : forall p k i le m t le' m' out, 0 <= k < 80 -> (forall j, 136 + 4 * k <= j < 136 + 4 * k + 4 -> TH j) ->
    R0 m -> xs le m (stS p k (Econst_int i tint)) t le' m' out ->
    Mem.store Mint32 m pool (oc + (136 + 4 * k)) (Vint i) = Some m' /\ RUN m m' /\ le' = PTree.set p CURv le.
  Proof using All.
    intros p k i le m t le' m' out Hk Hh HR H. unfold PR.STO in H.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | exact Hk | apply PTree.gss ].
    apply RA.ev_const in He. subst w0. cbn in Hcw. injection Hcw as <-.
    split; [ exact S | split; [ | reflexivity ] ]. apply (run_st m _ _ m' HR S); [ intros j Hj; apply Hh; lia | eexists; reflexivity ].
  Qed.

  Lemma act_step : forall le m t le' m' out, R0 m -> xs le m ACT2 t le' m' out ->
    RUN m m' /\ forall a p t0, OW.can_apt m pool oc a p t0 ->
      OW.can_apt m' pool oc a (if Int.eq a p then p else a) (if Int.eq a p then t0 else Int.zero).
  Proof using All.
    intros le m t le' m' out HR H. unfold ACT2 in H. pose proof (proj1 HR) as Hc.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (va & La & -> & ->); [ | lia | apply PTree.gss ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (vp & Lp & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 49)) with (oc + OW.O_ACTION) in La. change (oc + (136 + 4 * 65)) with (oc + OW.O_PREVACT) in Lp.
    apply RA.if_inv in H as (v & b & Hv & Bv & H).
    apply RA.ev_binop in Hv as (v1 & v2 & E1 & E2 & E3).
    apply RA.ev_temp in E1. rewrite !PTree.gso, PTree.gss in E1 by tne. injection E1 as <-.
    apply RA.ev_temp in E2. rewrite PTree.gss in E2. injection E2 as <-. cbn [typeof] in E3, Bv.
    assert (Bt : forall a p, va = Vint a -> vp = Vint p -> b = negb (Int.eq a p)).
    { intros a p -> ->. cbn in E3. injection E3 as <-.
      destruct (Int.eq a p); cbn in Bv; injection Bv as <-; reflexivity. }
    destruct b.
    2: { apply RA.skip_inv in H as (-> & _). split; [ exact (run0 _ HR) | ].
         intros a p t0 (A1 & A2 & A3). rewrite A1 in La. rewrite A2 in Lp. injection La as <-. injection Lp as <-.
         pose proof (Bt a p eq_refl eq_refl) as B. symmetry in B. apply negb_false_iff in B. rewrite B. exact (conj A1 (conj A2 A3)). }
    destruct (PR.one_int lp H12 Hsq go pool k0 bcc xH Hgo Hk0 Hpg Hbp _ _ _ _ E3 Bv) as (a & p & -> & -> & Nap). clear E3 Bv.
    match type of H with exec_stmt _ _ _ ?L _ _ _ _ _ _ => generalize dependent L end. intros le0 H.
    unfold RST2 in H.
    apply PR.sq in H as (? & ? & m1 & ? & Y1 & H); [ | reflexivity ].
    apply PR.sq in Y1 as (? & ? & m2 & ? & Y1 & Y2); [ | reflexivity ].
    apply sto_i in Y1 as (S1 & R1 & ->); [ | lia | unfold TH; intros; lia | exact HR ].
    apply sto_i in Y2 as (S2 & R2 & ->); [ | lia | unfold TH; intros; lia | exact (proj2 R1) ].
    pose proof (proj1 (proj2 R2)) as Hc'.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc' ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact Hc' ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDRW in X1 as (va' & La' & -> & ->); [ | lia | apply PTree.gss ].
    change (oc + (136 + 4 * 49)) with (oc + OW.O_ACTION) in La'.
    assert (LA2 : Mem.load Mint32 m1 pool (oc + OW.O_ACTION) = Some (Vint a)).
    { rewrite (ld_same _ _ _ _ _ _ _ _ S2), (ld_same _ _ _ _ _ _ _ _ S1) by (unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia). exact La. }
    rewrite LA2 in La'. injection La' as <-.
    apply (STRW BS._asS32 tint Mint32) in H as (w0 & w & He & Hcw & S & -> & _);
      [ | left; split; reflexivity | lia | rewrite !PTree.gso, PTree.gss by tne; reflexivity ].
    apply RA.ev_temp in He. rewrite PTree.gss in He. injection He as <-. cbn in Hcw. injection Hcw as <-.
    split.
    - apply (run_t _ m1); [ exact (run_t _ _ _ R1 R2) | ].
      apply (run_st m1 _ _ m' (proj2 R2) S); [ unfold TH; intros; lia | eexists; reflexivity ].
    - intros a1 p1 t0 (A1 & A2 & A3). rewrite A1 in La. rewrite A2 in Lp. injection La as ->. injection Lp as ->.
      rewrite (Int.eq_false _ _ Nap). split; [ | split ].
      + rewrite (ld_same _ _ _ _ _ _ _ _ S); [ exact LA2 | unfold OW.O_ACTION, RAW_OFF; cbn [size_chunk]; lia ].
      + exact (Mem.load_store_same _ _ _ _ _ _ S).
      + rewrite (ld_same _ _ _ _ _ _ _ _ S), (ld_same _ _ _ _ _ _ _ _ S2) by (unfold OW.O_TIMER, RAW_OFF; cbn [size_chunk]; lia).
        exact (Mem.load_store_same _ _ _ _ _ _ S1).
  Qed.

  (* ---- 3. loads and stores at a constant offset of the running slot ---- *)
  Hypothesis Hpool : Genv.find_symbol G ObjSelf.POOL = Some pool.

  Lemma own_lv : forall ce p l d le m b o bf, ObjSelf.cext G ce -> le ! p = Some CURv -> ObjSelf.lad ce [p] l = Some d ->
    0 <= d <= OW.OSZ -> eval_lvalue G empty_env le m l b o bf -> b = pool /\ Ptrofs.unsigned o = oc + d /\ bf = Full.
  Proof using Hgo Hk0 Hpool.
    intros ce p l d le m b o bf Hce Hp Hl Hd HL.
    assert (TI0 : ObjSelf.TI None G xH pool go (Ptrofs.repr oc) [p] [] le).
    { intros x v Hx. split; [ | intros Hm; discriminate Hm ].
      intros Hm. cbn [ObjSelf.mem_i existsb] in Hm. rewrite orb_false_r in Hm. apply Pos.eqb_eq in Hm. subst x.
      rewrite Hp in Hx. injection Hx as <-. intros b1 o1 E1. injection E1 as <- <-. split; reflexivity. }
    assert (EI0 : ObjSelf.EI None G xH pool go [] empty_env).
    { split; [ intros x b1 ty Hy; unfold empty_env in Hy; rewrite PTree.gempty in Hy; discriminate Hy | intros x Hy; discriminate Hy ]. }
    destruct (proj1 (proj2 (proj2 (ObjSelf.s_eval None G xH pool go (Ptrofs.repr oc) Hpool Hgo ce Hce _ _ _ _ m TI0 [] EI0) _ _ _ _ HL)) d Hl)
      as (-> & -> & ->).
    split; [ reflexivity | split; [ | reflexivity ] ].
    assert (Ho : Ptrofs.unsigned (Ptrofs.repr oc) = oc) by (apply PR.Uj; exact Hk0).
    rewrite (ObjSelf.ptr_off OW.OSZ); rewrite ?Ho; [ reflexivity | | exact Hd ].
    clear - Hk0. unfold OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.

  Lemma own_ld : forall ce p a d ch le m v, ObjSelf.cext G ce -> le ! p = Some CURv -> ObjSelf.lad ce [p] a = Some d ->
    0 <= d <= OW.OSZ -> access_mode (typeof a) = By_value ch -> eval_expr G empty_env le m a v ->
    Mem.load ch m pool (oc + d) = Some v.
  Proof using Hgo Hk0 Hpool.
    intros ce p a d ch le m v Hce Hp Hl Hd Ha He.
    destruct a; try discriminate Hl; inv He;
      match goal with HL : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (own_lv _ _ _ _ _ _ _ _ _ Hce Hp Hl Hd HL) as (-> & Eo & ->) end;
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end; try congruence;
      match goal with H : access_mode _ = By_value ?c, L : Mem.loadv ?c _ _ = _ |- _ => rewrite Ha in H; injection H as <-; rewrite <- Eo; exact L end.
  Qed.

  Lemma own_st : forall ce p l d ch rhs le m t le' m' out, ObjSelf.cext G ce -> le ! p = Some CURv -> ObjSelf.lad ce [p] l = Some d ->
    0 <= d <= OW.OSZ -> access_mode (typeof l) = By_value ch -> xs le m (Sassign l rhs) t le' m' out ->
    exists v0 v, eval_expr G empty_env le m rhs v0 /\ sem_cast v0 (typeof rhs) (typeof l) m = Some v
      /\ Mem.store ch m pool (oc + d) v = Some m'.
  Proof using Hgo Hk0 Hpool.
    intros ce p l d ch rhs le m t le' m' out Hce Hp Hl Hd Ha H.
    apply RA.assign_inv in H as (b & o & bf & v0 & v & HL & He & Hc & Hs & _ & _).
    destruct (own_lv _ _ _ _ _ _ _ _ _ Hce Hp Hl Hd HL) as (-> & Eo & ->).
    exists v0, v. split; [ exact He | split; [ exact Hc | ] ]. rewrite <- Eo.
    exact (RA.store_by_value _ _ _ _ _ _ _ _ ch Ha eq_refl Hs).
  Qed.

  (* ---- 4. the last piece ---- *)
  Definition LH (i : Z) : Prop := 2 <= i < 4 \/ 116 <= i < 118.
  Definition RL (m m1 : mem) : Prop :=
    PR.CH pool k0 LH NoP m m1 /\ R0 m1 /\ SlotHole.fb0 m1 pool oc = SlotHole.fb0 m pool oc.
  Lemma rl0 : forall m, R0 m -> RL m m.
  Proof using Type. intros m H. exact (conj (PR.ch_refl _ _ _ _ m) (conj H eq_refl)). Qed.
  Lemma rl_t : forall a b c, RL a b -> RL b c -> RL a c.
  Proof using Type.
    intros a b c (A & _ & E1) (B & C & E2). exact (conj (PR.ch_trans _ _ _ _ _ _ _ A B) (conj C (eq_trans E2 E1))).
  Qed.
  Lemma rl_st : forall m d v m1, R0 m -> d = 2 \/ d = 116 -> Mem.store Mint16signed m pool (oc + d) v = Some m1 ->
    SlotHole.fb0 m1 pool oc = SlotHole.fb0 m pool oc -> RL m m1.
  Proof using Hpg.
    intros m d v m1 (C & V) Hd S F. split; [ | split; [ split | exact F ] ].
    - apply (PR.ch_store pool k0 LH NoP Mint16signed m d v m1 S); [ | exact I ].
      unfold LH. cbn [size_chunk]. intros i Hi. clear - Hd Hi. lia.
    - unfold BhvStep.cur in *. rewrite (Mem.load_store_other _ _ _ _ _ _ S); [ exact C | left; exact (fun E => Hpg (eq_sym E)) ].
    - exact (Mem.store_valid_block_1 _ _ _ _ _ _ S _ V).
  Qed.

  (* activeFlags' bit 0 across  r op c *)
  Lemma upd_bit0 : forall r k rhs le m vr v0 v, le ! r = Some vr -> (k = 1 \/ k = 3) -> (rhs = orR r k \/ rhs = anR r k) ->
    eval_expr G empty_env le m rhs v0 -> sem_cast v0 (typeof rhs) tshort m = Some v ->
    exists f w, vr = Vint f /\ v = Vint w /\ Int.and w Int.one = Int.and f Int.one.
  Proof using Type.
    intros r k rhs le m vr v0 v Hr Hk Hrhs He Hc. destruct Hrhs as [-> | ->]; unfold orR, anR in *; cbn [typeof] in Hc.
    - apply RA.ev_binop in He as (v1 & v2 & E1 & E2 & E3). apply RA.ev_temp in E1. rewrite Hr in E1. injection E1 as <-.
      apply RA.ev_binop in E2 as (v3 & v4 & F1 & F2 & F3). apply RA.ev_const in F1, F2. subst v3 v4. cbn [typeof] in *.
      destruct Hk as [-> | ->]; cbn in F3; injection F3 as <-;
        (destruct vr as [ | f | | | | ]; cbn in E3; try discriminate E3; injection E3 as <-; cbn in Hc; injection Hc as <-;
         exists f; eexists; split; [ reflexivity | split; [ reflexivity | ] ]; rewrite bit0_se; apply bit0_or; vm_compute; reflexivity).
    - apply RA.ev_binop in He as (v1 & v2 & E1 & E2 & E3). apply RA.ev_temp in E1. rewrite Hr in E1. injection E1 as <-.
      inv E2; [ | match goal with HL : eval_lvalue _ _ _ _ (Eunop _ _ _) _ _ _ |- _ => inv HL end ].
      match goal with F : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => apply RA.ev_binop in F as (v3 & v4 & F1 & F2 & F3) end.
      apply RA.ev_const in F1, F2. subst v3 v4. cbn [typeof] in *.
      destruct Hk as [-> | ->]; cbn in F3; injection F3 as <-;
        match goal with U : sem_unary_operation _ _ _ _ = Some _ |- _ => cbn in U; injection U as <- end;
        (destruct vr as [ | f | | | | ]; cbn in E3; try discriminate E3; injection E3 as <-; cbn in Hc; injection Hc as <-;
         exists f; eexists; split; [ reflexivity | split; [ reflexivity | ] ]; rewrite bit0_se; apply bit0_an; vm_compute; reflexivity).
  Qed.

  Lemma w_rmw : forall ce p q r l rv rhs le m t le' m' out, ObjSelf.cext G ce -> rmw_ok ce p q r l rv rhs ->
    R0 m -> xs le m (RMW p q r l rv rhs) t le' m' out -> RL m m'.
  Proof using All.
    intros ce p q r l rv rhs le m t le' m' out Hce (Tl & Npr & Hc) HR H. unfold RMW in H.
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply LDC in X1 as (-> & -> & _); [ | exact (proj1 HR) ].
    apply PR.sq in H as (? & ? & ? & ? & X1 & H); [ | reflexivity ].
    apply RA.set_inv in X1 as (vr & Er & -> & -> & _).
    set (le2 := PTree.set q CURv (PTree.set p CURv le)) in *.
    assert (Hp : (PTree.set r vr le2) ! p = Some CURv).
    { rewrite PTree.gso by exact Npr. unfold le2. destruct (peq p q) as [-> | N]; [ apply PTree.gss | rewrite PTree.gso by exact N; apply PTree.gss ]. }
    assert (Ta : access_mode (typeof l) = By_value Mint16signed) by (rewrite Tl; reflexivity).
    destruct Hc as [Hl | (Hl & Hv & Tv & k & Hk & Hrhs)].
    - destruct (own_st _ _ _ _ _ _ _ _ _ _ _ _ Hce Hp Hl ltac:(unfold OW.OSZ; lia) Ta H) as (v0 & v & _ & _ & S).
      apply (rl_st m 2 v m' HR (or_introl eq_refl) S). unfold SlotHole.fb0.
      rewrite (ld_same _ _ _ _ _ _ _ _ S); [ reflexivity | unfold OW.O_FLAGS; cbn [size_chunk]; clear; lia ].
    - destruct (own_st _ _ _ _ _ _ _ _ _ _ _ _ Hce Hp Hl ltac:(unfold OW.OSZ; lia) Ta H) as (v0 & v & He & Hcst & S).
      apply (rl_st m 116 v m' HR (or_intror eq_refl) S). rewrite Tl in Hcst.
      assert (Lr : Mem.load Mint16signed m pool (oc + 116) = Some vr)
        by (refine (own_ld ce q rv 116 _ le2 m vr Hce _ Hv _ _ Er); [ apply PTree.gss | unfold OW.OSZ; lia | rewrite Tv; reflexivity ]).
      destruct (upd_bit0 r k rhs _ m vr v0 v (PTree.gss _ _ _) Hk Hrhs He Hcst) as (f & w & -> & -> & B).
      unfold SlotHole.fb0. change (oc + OW.O_FLAGS) with (oc + 116). rewrite Lr, (Mem.load_store_same _ _ _ _ _ _ S).
      cbn [Val.load_result]. rewrite bit0_se, B. reflexivity.
  Qed.

  Lemma ceO_cext : ObjSelf.cext G ceO.
  Proof using H12. unfold ceO, ceB. intros id co Hc. exact (SymbolicLinking.linkorder_comp_env_extends lp OH.prog id co (linked12_LO_object_helpers lp H12) Hc). Qed.
  Lemma ceB_cext : ObjSelf.cext G ceB.
  Proof using H12. unfold ceO, ceB. intros id co Hc. exact (SymbolicLinking.linkorder_comp_env_extends lp BS.prog id co (linked12_LO_behavior_script lp H12) Hc). Qed.

  (* a nullary call of a unit function without locals: its body *)
  Lemma call_body : forall f ty al fn le m t le' m' out, access_mode ty = By_reference -> resO f fn -> fn_vars fn = [] ->
    xs le m (Scall None (Evar f ty) al) t le' m' out -> exists le0 le1 out1, xs le0 m (fn_body fn) t le1 m' out1.
  Proof using H12.
    intros f ty al fn le m t le' m' out Ht Hr Hv H.
    apply RA.call_inv in H as (tyargs & tyres & cconv & vf & vargs & fd & vres & _ & Hvf & _ & Hff & _ & Hev & _).
    apply RA.ev_fun in Hvf as (b & Hb & ->); [ | apply PTree.gempty | exact Ht ].
    rewrite (BhvStep.fun_oh lp H12 _ _ Hr b fd Hb Hff) in Hev. inv Hev.
    match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
    match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rewrite Hv in Ha; inv Ha end.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ => cbn in Hf; injection Hf as <- end.
    do 3 eexists. eassumption.
  Qed.

  Lemma w_lok : forall ce s, lok ce s -> ObjSelf.cext G ce -> forall le m t le' m' out, R0 m -> xs le m s t le' m' out -> RL m m'.
  Proof using All.
    intros ce s HL. induction HL; intros Hce le m tr le' m' out HR HX.
    - exact (w_rmw _ _ _ _ _ _ _ _ _ _ _ _ _ Hce H HR HX).
    - apply RA.skip_inv in HX as (-> & _). exact (rl0 _ HR).
    - apply RA.set_inv in HX as (v & _ & _ & -> & _). exact (rl0 _ HR).
    - apply RA.seq_inv in HX as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)]; [ | exact (IHHL1 Hce _ _ _ _ _ _ HR X1) ].
      pose proof (IHHL1 Hce _ _ _ _ _ _ HR X1) as R1. exact (rl_t _ _ _ R1 (IHHL2 Hce _ _ _ _ _ _ (proj1 (proj2 R1)) X2)).
    - apply RA.if_inv in HX as (v & [|] & _ & _ & X); [ exact (IHHL1 Hce _ _ _ _ _ _ HR X) | exact (IHHL2 Hce _ _ _ _ _ _ HR X) ].
    - destruct (call_body _ _ _ _ _ _ _ _ _ _ H H0 H1 HX) as (? & ? & ? & X). exact (IHHL ceO_cext _ _ _ _ _ _ HR X).
  Qed.

  (* then at most one room counter *)
  Definition CTR (m m1 : mem) : Prop :=
    m1 = m \/ exists id b i, In id CTRS /\ Genv.find_symbol G id = Some b /\ Mem.store Mint16signed m b 0 (Vint i) = Some m1.
  Lemma w_lf : forall ce s, lfin ce s -> ObjSelf.cext G ce -> forall le m t le' m' out, R0 m -> xs le m s t le' m' out ->
    exists m1, RL m m1 /\ CTR m1 m'.
  Proof using All.
    intros ce s HL. induction HL; intros Hce le m tr le' m' out HR HX.
    - exists m'. exact (conj (w_lok _ _ H Hce _ _ _ _ _ _ HR HX) (or_introl eq_refl)).
    - apply RA.seq_inv in HX as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & _)];
        [ | exists m'; exact (conj (w_lok _ _ H Hce _ _ _ _ _ _ HR X1) (or_introl eq_refl)) ].
      pose proof (w_lok _ _ H Hce _ _ _ _ _ _ HR X1) as R1.
      destruct (IHHL Hce _ _ _ _ _ _ (proj1 (proj2 R1)) X2) as (m2 & R2 & C). exists m2. exact (conj (rl_t _ _ _ R1 R2) C).
    - apply RA.if_inv in HX as (v & [|] & _ & _ & X); [ exact (IHHL1 Hce _ _ _ _ _ _ HR X) | exact (IHHL2 Hce _ _ _ _ _ _ HR X) ].
    - exists m. split; [ exact (rl0 _ HR) | ].
      apply PR.sq in HX as (? & ? & ? & ? & X1 & X2); [ | reflexivity ].
      apply RA.set_inv in X1 as (v & _ & -> & -> & _).
      apply RA.assign_inv in X2 as (b & o & bf & v0 & v1 & HL & _ & Hcv & Hs & _ & _).
      destruct (PR.cast_s16 _ _ _ _ Hcv) as (i & ->).
      inv HL; [ match goal with E : empty_env ! _ = Some _ |- _ => unfold empty_env in E; rewrite PTree.gempty in E; discriminate E end | ].
      right. exists id, b, i. split; [ exact H | split; [ assumption | ] ].
      exact (RA.store_by_value _ tshort _ _ _ _ _ _ Mint16signed eq_refl eq_refl Hs).
    - destruct (call_body _ _ _ _ _ _ _ _ _ _ H H0 H1 HX) as (? & ? & ? & X). exact (IHHL ceO_cext _ _ _ _ _ _ HR X).
  Qed.
  Theorem last_step : forall le m t le' m' out, R0 m -> xs le m LL t le' m' out -> exists m1, RL m m1 /\ CTR m1 m'.
  Proof using All. exact (w_lf _ _ LL_LF ceB_cext). Qed.
End WALK.

(* ---------------------------------------------------------------------- *)
(* 5. The middle piece as a function of objFlags: its footprint, by what   *)
(*    is known of the flags (TailPe.pe_call turns a run of MID into a call  *)
(*    of MF; TailFoot's m_leaf_ok / m_in_good with ObjSelf.s_fun_frame give *)
(*    the frame).  XBg: any flags.  XBp: a pinned slot (bits 1, 2, 9, 11    *)
(*    clear) writes only the gfx copies [26, 44) and the face angles        *)
(*    [208, 220).  XBf: bit 0 clear as well, only the face angles.          *)
(* ---------------------------------------------------------------------- *)
Module TF := TailFoot.
Definition MID : statement := sqs MIDs Sskip.
Definition mTs : list (ident * type) := filter (fun x => negb (Pos.eqb (fst x) BS._objFlags)) (fn_temps BS.f_cur_obj_update).
Definition kb_any (_ : Z) : option bool := None.
Definition kb_pin (k : Z) : option bool := if existsb (Z.eqb k) [1; 2; 9; 11] then Some false else None.
Definition kb_pin0 (k : Z) : option bool := if existsb (Z.eqb k) [0; 1; 2; 9; 11] then Some false else None.
Definition mid_ck (kb : Z -> option bool) (XB : list (Z * Z)) (T : list ObjFrame.s_cand) : bool :=
  match TailPe.pe BS._objFlags kb [BS._objFlags] MID with
  | Some (s, _) => ObjSelf.s_fun (Some []) XB (prog_comp_env BS.prog) 608 (TF.m_tab T) [ObjSelf.KAny] (TailPe.FS BS._objFlags mTs s)
  | None => false
  end && forallb (ObjFrame.s_ent_ok (Some []) XB (TF.m_tab T)) T.
Definition XBp : list (Z * Z) := [(0, 26); (44, 208); (220, 608)].
Lemma mid_any : mid_ck kb_any TF.XBg (TF.T_gen ++ TF.T_face ++ TF.T_gfx) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mid_pin : mid_ck kb_pin XBp (TF.T_face ++ TF.T_gfx) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mid_pin0 : mid_ck kb_pin0 TF.XBf TF.T_face = true.
Proof. vm_compute. reflexivity. Qed.
