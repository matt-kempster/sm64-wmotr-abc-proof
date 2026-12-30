(* CouNv.v -- a whole cur_obj_update stores into old blocks only pointers that aim into every load-closed set (cou_nv).    *)
(* CouPerm's walk with NvWalk's table over CouPerm.TB in place of the permission table.                                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs ClightBigstep Memory Maps Globalenvs Events Linking.
From SM64.Generated Require memory object_helpers obj_behaviors behavior_script mario level_update object_list_processor.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked CensusV2 SpawnBodies Generic.PermTab.
From SM64.Proofs Require Generic.UnusedParam Generic.PermWalk.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM ObjWorld.
From SM64.Proofs.WMotRRequiresA Require BhvStep PreKeep FpuFloor SurfXf SlotUpd SlotMore MarioCouV ObjCensus NvTab SpawnNv NvWalk CouPerm.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Local Transparent Archi.ptr64.
Module BX := BhvStep.
Module BS := behavior_script.
Module UP := Generic.UnusedParam.
Notation fr := SurfXf.fr.

(* ---- 1. the table: for each function the weakest grades the checker accepts, callees first ---- *)
Definition CSL : list ident := [mario._gMarioObject; BS._gCurBhvCommand].
Definition ent : Type := (nat * ident * bool * list nat)%type.
Definition prg (n : nat) : Clight.program := match nth_error CouPerm.TB n with Some p => fst p | None => memory.prog end.
Definition ok (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : bool := NvWalk.nyc NvTab.gsv CSL vt r gl f.
Definition raise (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : list nat :=
  fold_left (fun g k => let q := firstn k g ++ 1%nat :: skipn (S k) g in if ok vt f r q then q else g) (seq 0 (List.length gl)) gl.
Definition best (vt : list NvWalk.went) (f : function) (r : bool) : option (list nat) :=
  let z := map (fun _ => 0%nat) (fn_params f) in let z2 := 2%nat :: tl z in
  if negb (Nat.eqb (List.length z) 0) && ok vt f r z2 then Some (raise vt f r z2) else if ok vt f r z then Some (raise vt f r z) else None.
Definition add (r : bool) (a : list NvWalk.went * list ent) (x : nat * ident) : list NvWalk.went * list ent :=
  let '(n, i) := x in
  if existsb (fun e : NvWalk.went => Pos.eqb (fst (fst e)) i && Bool.eqb (snd (fst e)) r) (fst a) then a else
  match (prog_defmap (prg n)) ! i with
  | Some (Gfun (Internal f)) => match best (fst a) f r with Some gl => ((i, r, gl) :: fst a, (n, i, r, gl) :: snd a) | None => a end
  | _ => a
  end.
Definition fids : list (nat * ident) := flat_map (fun n => map (pair n) (match nth_error CouPerm.TB n with Some p => snd p | None => [] end)) (seq 0 (List.length CouPerm.TB)).
Definition ENTS : list ent := Eval vm_compute in
  rev (snd (Nat.iter 10 (fun a => fold_left (fun a x => add false (add true a x) x) fids a) (NvWalk.vt0, []))).
Definition T : list NvWalk.nent := map (fun e : ent => let '(n, i, r, gl) := e in (prg n, i, r, gl)) ENTS.
Definition VT : list NvWalk.went := Eval vm_compute in fold_left (fun a (e : ent) => let '(_, i, r, gl) := e in (i, r, gl) :: a) ENTS NvWalk.vt0.
Lemma vt_eq : NvWalk.vt_of NvWalk.vt0 T = VT.
Proof. vm_compute. reflexivity. Qed.
Lemma t_ok : NvWalk.tab_ok NvTab.gsv CSL NvWalk.vt0 T = true.
Proof. vm_compute. reflexivity. Qed.
Lemma all_in : forallb (fun id => existsb (fun e : NvWalk.went => Pos.eqb (fst (fst e)) id) VT) CouPerm.IDS = true.
Proof. vm_compute. reflexivity. Qed.
(* the tail runs from any temps: the ones it reads start dirty *)
Definition PDT : list ident := map fst (fn_temps BS.f_cur_obj_update).
Lemma post_ok : match NvWalk.fs NvTab.gsv CSL [] VT BX.COU_POST PDT with Some _ => true | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Lemma post_reads : forall x, UP.s_reads x BX.COU_POST = true -> mem_id x PDT = true.
Proof.
  intros x H. let s := eval vm_compute in BX.COU_POST in change BX.COU_POST with s in H.
  cbn [UP.s_reads UP.ls_reads UP.e_reads existsb] in H.
  repeat match type of H with (_ || _)%bool = true => apply orb_prop in H as [H | H] end;
    first [ discriminate H | apply Pos.eqb_eq in H; subst x; vm_compute; reflexivity ].
Qed.
(* temps a statement does not read can be dropped *)
Lemma drop : forall ge e s l le m t le' m' out, exec_stmt function_entry2 ge e le m s t le' m' out ->
  exists l2 l2', exec_stmt function_entry2 ge e l2 m s t l2' m' out /\ (forall x, In x l -> UP.s_reads x s = false -> l2 ! x = None) /\ (forall x, le ! x = None -> l2 ! x = None).
Proof.
  intros ge e s l. induction l as [| x l IH]; intros le m t le' m' out H.
  - exists le, le'. split; [ exact H | split; [ intros x [] | auto ] ].
  - destruct (IH _ _ _ _ _ _ H) as (l2 & l2' & H2 & A & B). destruct (UP.s_reads x s) eqn:R.
    + exists l2, l2'. split; [ exact H2 | split; [ | exact B ] ]. intros y [<- | I] Ry; [ congruence | exact (A y I Ry) ].
    + destruct (UP.exec_agree x ge _ _ _ _ _ _ _ _ H2 R (PTree.remove x l2)) as (l3 & _ & H3).
      { intros i Hi. rewrite PTree.gro by exact Hi. reflexivity. }
      exists (PTree.remove x l2), l3. split; [ exact H3 | split ].
      * intros y Iy Ry. destruct (peq y x) as [-> | N]; [ apply PTree.grs | rewrite PTree.gro by exact N ]. destruct Iy as [E | Iy]; [ congruence | exact (A y Iy Ry) ].
      * intros y Hy. destruct (peq y x) as [-> | N]; [ apply PTree.grs | rewrite PTree.gro by exact N; exact (B y Hy) ].
Qed.

Section WALK.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Variables pool bco bcc gmo bms bmp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Variable k0 : Z.
Hypothesis Hk0 : 0 <= k0 < NSLOT.
Notation oo := (k0 * OSZ).
Notation VM := (BX.vmc G bcc pool oo).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (slot_v pool k0)).
Variable m0 : mem.
Variable SB : block -> Prop.
Hypothesis L0 : NvTab.LC lp m0 SB.
Hypothesis Cur0 : cur m0.
Hypothesis gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Notation P0 := (NvTab.PVr lp m0).
Definition NK (m : mem) : Prop := Ple (Mem.nextblock m0) (Mem.nextblock m) /\ BX.nvB P0 m0 m.
(* what the calls find in the three cells beside the script cursor *)
Definition env (m : mem) : Prop := Mem.load Mint32 m bmp 0 = Some (Vptr bms Ptrofs.zero) /\ (exists o, Mem.load Mint32 m gmo 0 = Some (Vptr pool o))
  /\ exists n, Mem.load Mint32 m bms 12 = Some (Vint n).
Definition cell (m : mem) : Prop := forall S v, NvTab.LC lp m0 S -> Mem.load Mint32 m bcc 0 = Some v -> safev S v.

Lemma lc_at : forall m S, NK m -> NvTab.LC lp m0 S -> NvTab.LC lp m S.
Proof.
  intros m S (Le & N) L. pose proof L as (H1 & H2 & H3 & H4). split; [ exact H1 | split; [ exact H2 | split ] ].
  - intros b Hb. exact (Plt_Ple_trans _ _ _ (H3 b Hb) Le).
  - exact (BX.closed_nvB S S m0 m (NvTab.nvB_mono _ _ _ _ (fun b H => H S L) N) (fun b H => H) H3 H4).
Qed.
Lemma rc_at : forall m S, NK m -> env m -> cell m -> NvTab.LC lp m0 S -> NvWalk.RC lp S CSL bmp bms m.
Proof.
  intros m S K (E1 & (o & E2) & (n & E3)) C L. pose proof (lc_at m S K L) as (H1 & H2 & H3 & H4).
  assert (V : forall id b, Genv.find_symbol G id = Some b -> Plt b (Mem.nextblock m)) by (intros id b Hs; exact (Plt_Ple_trans _ _ _ (gv id b Hs) (proj1 K))).
  assert (Sp : S pool).
  { destruct L as (I1 & _ & _ & I4). apply (I4 bco Ptrofs.zero pool (Ptrofs.repr oo)); [ exact (I1 obj_behaviors._gCurrentObject bco ltac:(vm_compute; reflexivity) Hco) | exact Cur0 ]. }
  split; [ exact (conj H3 H4) | split; [ | split; [ exact (conj (V _ _ Hmp) E1) | split; [ exact (V _ _ Hms) | intros v Lv b' o' ->; congruence ] ] ] ].
  intros x b Hx Hs. split; [ exact (V _ _ Hs) | ]. unfold mem_id, CSL in Hx. cbn [existsb] in Hx. rewrite orb_false_r in Hx. apply orb_prop in Hx as [Hx | Hx]; apply Pos.eqb_eq in Hx; subst x.
  - change mario._gMarioObject with object_list_processor._gMarioObject in Hs. rewrite Hmo in Hs. injection Hs as <-. intros v Lv b' o' ->. rewrite E2 in Lv. injection Lv as <- _. exact Sp.
  - rewrite Hcc in Hs. injection Hs as <-. intros v Lv. exact (C S v L Lv).
Qed.
Lemma good : forall S, NvTab.LC lp m0 S -> NvWalk.vt_good lp S CSL bmp bms VT.
Proof.
  intros S L. rewrite <- vt_eq. refine (NvWalk.tab_sound lp H12 S NvTab.gsv CSL (proj1 L) bmp bms Hmp T NvWalk.vt0 _ (NvWalk.vt0_good lp H12 Hsq S CSL bmp bms) t_ok).
  apply Forall_forall. intros e He. unfold T in He. apply in_map_iff in He as ([[[n i] r] gl] & <- & _). cbn [fst]. unfold prg.
  destruct (nth_error CouPerm.TB n) as [p |] eqn:E; [ exact (proj1 (Forall_forall _ _) (CouPerm.tb_lo lp H12) p (nth_error_In _ _ E)) | exact (linked12_LO_memory lp H12) ].
Qed.
Lemma ni_of : forall S m m', Ple (Mem.nextblock m) (Mem.nextblock m') -> BX.nvB S m m' -> SpawnNv.NI S m m'.
Proof. intros S m m' Le (PB & NC). exact (conj (conj Le NC) PB). Qed.
(* one step that is NI for every closed set *)
Lemma nk_step : forall m m', NK m -> cell m -> (forall S, NvTab.LC lp m0 S -> SpawnNv.NI S m m') -> NK m' /\ cell m'.
Proof.
  intros m m' K C H. pose proof (proj1 (proj1 (H SB L0))) as Le. split.
  - split; [ exact (Ple_trans _ _ _ (proj1 K) Le) | ]. refine (BX.nvB_trans _ _ _ _ (proj2 K) _ (proj1 K)).
    split; [ exact (proj2 (H SB L0)) | ]. intros b o Hb Hr Hne. pose proof (fun S HS => proj2 (proj1 (H S HS)) b o Hb Hr Hne) as Q.
    destruct (ZMap.get o (Mem.mem_contents m') !! b) as [ | | v q n ]; try exact I. destruct v; try exact I. exact Q.
  - intros S v L Lv. exact (SpawnNv.NI_cell _ _ _ _ _ _ (H S L) (Plt_Ple_trans _ _ _ (gv _ _ Hcc) (proj1 K)) (fun v1 L1 => C S v1 L L1) Lv).
Qed.
Lemma call_nv : forall id b fd m t m' v, PermWalk.inl_id id CouPerm.IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
  eval_funcall function_entry2 G m fd [] t m' v -> NK m -> env m -> cell m -> NK m' /\ cell m'.
Proof.
  intros id b fd m t m' v I S F H K E C. refine (nk_step m m' K C _). intros Q L. apply PermWalk.inl_id_In in I.
  pose proof (proj1 (forallb_forall _ _) all_in id I) as X. cbv beta in X. apply existsb_exists in X as ([[f r] gl] & Hin & X). apply Pos.eqb_eq in X. cbn [fst] in X. subst f.
  exact (proj1 (good Q L id r gl Hin b fd S F m m [] t m' v H Logic.I (rc_at m Q K E C L) (SpawnNv.NI_refl Q m))).
Qed.
Lemma scr_nv : forall m m', NK m -> Ple (Mem.nextblock m) (Mem.nextblock m') -> BX.nvB (BX.scr_b lp) m m' -> NK m'.
Proof.
  intros m m' (Le & N) Le' N'. split; [ exact (Ple_trans _ _ _ Le Le') | ].
  exact (BX.nvB_trans _ _ _ _ N (NvTab.nvB_mono _ _ _ _ (fun b H S L => proj1 (proj2 L) b H) N') Le).
Qed.
Lemma scr_cell : forall m m', NK m -> cell m -> Ple (Mem.nextblock m) (Mem.nextblock m') -> BX.nvB (BX.scr_b lp) m m' -> cell m'.
Proof.
  intros m m' K C Le' N' S v L Lv.
  exact (SpawnNv.NI_cell S m m' bcc 0 v (ni_of S m m' Le' (NvTab.nvB_mono _ _ _ _ (fun b H => proj1 (proj2 L) b H) N')) (Plt_Ple_trans _ _ _ (gv _ _ Hcc) (proj1 K)) (fun v1 L1 => C S v1 L L1) Lv).
Qed.
Lemma vm_cell : forall m st, In st vm_tab -> VM m st -> cell m.
Proof.
  intros m st I ((b & Sb & Lb) & _) S v L Lv b' o' ->. rewrite Lb in Lv. injection Lv as <- _. apply (proj1 (proj2 L)). exists (v_s st). split; [ apply in_map; exact I | exact Sb ].
Qed.

Variable S0 : ident.
Variables IST ISTx : nat -> mem -> Prop.
Hypothesis Icu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IST i m -> IST i m'.
Hypothesis Xpf : forall i m m', BX.PfrN lp pool oo bcc m m' -> ISTx i m -> ISTx i m'.
Hypothesis Xcur : forall i m, ISTx i m -> cur m.
Hypothesis Ibw : forall i m, IST i m -> SlotUpd.BW lp pool bco k0 m.
Hypothesis Ienv : forall i m, IST i m -> env m.
Hypothesis Xenv : forall i m, ISTx i m -> env m.
Hypothesis Tab : forallb (fun st => negb (Pos.eqb (v_s st) S0) || SlotMore.op_b2 S0 st) vm_tab = true.
Notation row P Q := (BX.cmd_row_op lp pool oo bcc (fun st m => P (v_i st) m) (fun st m => Q (v_i st) m) (fun st => v_s st = S0)).
Hypothesis Rows : forall op, row IST ISTx op.
Hypothesis Istep : forall st w m m1 l st', In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> succs st = Some l -> In st' l ->
  SlotUpd.EFF lp pool k0 S0 (v_i st) w m m1 -> IST (v_i st) m -> if Z.shiftr w 24 =? 9 then ISTx (v_i st') m1 else IST (v_i st') m1.
Hypothesis Inat : forall s0 w m fid bfn fd t m1 vr, In s0 vm_tab -> v_s s0 = S0 -> word_at S0 (v_i s0) = Some w -> Z.shiftr w 24 = 12 -> IST (v_i s0) m -> nth_error (words S0) (v_i s0 + 1) = Some (Init_addrof fid Ptrofs.zero) -> Genv.find_symbol G fid = Some bfn ->
  Genv.find_funct G (Vptr bfn Ptrofs.zero) = Some fd -> eval_funcall function_entry2 G m fd [] t m1 vr -> forall st, In st vm_tab -> VM m st -> VM m1 st.
Hypothesis Nids : forall st w fid, In st vm_tab -> v_s st = S0 -> word_at S0 (v_i st) = Some w -> Z.shiftr w 24 = 12 -> nth_error (words S0) (v_i st + 1) = Some (Init_addrof fid Ptrofs.zero) -> PermWalk.inl_id fid CouPerm.IDS = true.
Definition IK (i : nat) (m : mem) : Prop := IST i m /\ NK m.
Definition XK (i : nat) (m : mem) : Prop := ISTx i m /\ NK m /\ cell m.
Lemma ik_cu : forall i m m', BX.PfkN lp pool oo bcc m m' -> IK i m -> IK i m'.
Proof. intros i m m' R (A & B). split; [ exact (Icu i m m' R A) | exact (scr_nv m m' B (Mem.unchanged_on_nextblock _ _ _ (proj1 R)) (proj2 R)) ]. Qed.
Lemma xk_pf : forall i m m', BX.PfrN lp pool oo bcc m m' -> XK i m -> XK i m'.
Proof.
  intros i m m' R (A & B & C). pose proof (Mem.unchanged_on_nextblock _ _ _ (proj1 R)) as Le.
  exact (conj (Xpf i m m' R A) (conj (scr_nv m m' B Le (proj2 R)) (scr_cell m m' B C Le (proj2 R)))).
Qed.
Lemma ik_rows : forall op, row IK XK op.
Proof.
  intros op. destruct (Z.eq_dec op 12) as [-> | N12].
  - assert (Nb : forall x y b1 b2, Genv.find_symbol G x = Some b1 -> Genv.find_symbol G y = Some b2 -> Pos.eqb x y = false -> b1 <> b2).
    { intros x y b1 b2 S1 S2 N ->. rewrite (Genv.genv_vars_inj _ _ _ S1 S2), Pos.eqb_refl in N. discriminate N. }
    assert (Hoc : 0 <= oo <= 145312) by (unfold OSZ, NSLOT in *; lia).
    apply (BX.row_call_native lp H12 bco pool oo Hoc (Nb _ _ _ _ Hp Hco eq_refl) bcc Hcc (Nb _ _ _ _ Hcc Hp eq_refl) (Nb _ _ _ _ Hcc Hco eq_refl) bco (Nb _ _ _ _ Hp Hco eq_refl)
      (fun st m => IK (v_i st) m) (fun st m => XK (v_i st) m) (fun st => v_s st = S0)
      (fun s m HI => conj (SlotUpd.bw_s _ _ _ _ _ (Ibw _ _ (proj1 HI))) (SlotUpd.bw_c _ _ _ _ _ (Ibw _ _ (proj1 HI)))) (fun s m m' H U => ik_cu _ m m' U H)).
    intros m st w fid bfn fd t m1 vr (HI & HK) HV Hst HQ Hw Ho Ha Hfs Hff Hev. cbv beta in *. rewrite HQ in Ha, Hw.
    split; [ | exact (Inat st w m fid bfn fd t m1 vr Hst HQ Hw Ho HI Ha Hfs Hff Hev st Hst HV) ].
    intros l1 st' Hs Hin.
    assert (EF : SlotUpd.EFF lp pool k0 S0 (v_i st) w m m1) by (do 5 right; split; [ exact Ho | exists fid, bfn, fd, t, vr; exact (conj Ha (conj Hfs (conj Hff Hev))) ]).
    pose proof (Istep st w m m1 l1 st' Hst HQ Hw Hs Hin EF HI) as Q. rewrite Ho in Q.
    exact (conj Q (proj1 (call_nv fid bfn fd m t m1 vr (Nids st w fid Hst HQ Hw Ho Ha) Hfs Hff Hev HK (Ienv _ _ HI) (vm_cell m st Hst HV)))).
  - intros m st w id hb fd t m' vr Hst HQ HV (A & B) Hw Ho Hid Hhb Hfd Hev.
    destruct (Rows op m st w id hb fd t m' vr Hst HQ HV A Hw Ho Hid Hhb Hfd Hev) as (l & st' & Hs & Hin & HV' & HI & Hvr).
    assert (Io : In op SlotMore.ops2).
    { pose proof (SlotMore.tab_at2 S0 Tab st Hst HQ) as Q. unfold SlotMore.op_b2 in Q. rewrite Hw, Ho in Q. apply andb_prop in Q as (Q & _). apply existsb_exists in Q as (x & I & E). apply Z.eqb_eq in E. subst x. exact I. }
    pose proof (proj1 (forallb_forall _ _) CouPerm.hnd_ok op Io) as Q. cbv beta in Q. rewrite Hid, (proj2 (Z.eqb_neq op 12) N12) in Q. change (PermWalk.inl_id id CouPerm.IDS = true) in Q.
    destruct (call_nv id hb fd m t m' vr Q Hhb Hfd Hev B (Ienv _ _ A) (vm_cell m st Hst HV)) as (K & C).
    exists l, st'. split; [ exact Hs | split; [ exact Hin | split; [ exact HV' | split; [ | exact Hvr ] ] ] ].
    unfold BX.INVv in HI |- *. destruct vr as [ | i | | | | ]; try exact (conj HI K). destruct (Int.eq i Int.one); [ exact (conj HI (conj K C)) | exact (conj HI K) ].
Qed.
Theorem cou_nv : forall t m' vr st, eval_funcall function_entry2 G m0 (Internal BS.f_cur_obj_update) [] t m' vr ->
  In st vm_tab -> v_s st = S0 -> BX.Vo lp pool oo m0 st ->
  (forall m, fr (SlotUpd.PRg pool k0) m0 m -> SlotUpd.act_kept pool k0 m0 m -> IST (v_i st) m) -> BX.nvB P0 m0 m'.
Proof.
  intros t m' vr st H Hst HQ HV I0.
  destruct (MarioCouV.slot_run_n lp H12 Hsq pool bco bcc Hp Hco Hcc k0 Hk0 S0 IK XK ik_cu xk_pf (fun i m P => Xcur i m (proj1 P)) (fun i m P => Ibw i m (proj1 P))
    (SlotMore.tab_s2 S0 Tab) ik_rows m0 t m' vr st H Hst HQ HV Cur0 gv) as (st' & bF & le & m3 & t3 & le3 & m6 & out & _ & _ & (X3 & K3 & C3) & _ & XT & NF & RF & _).
  - intros m R Ak (g1 & (_ & U1 & N1) & (U2 & N2 & _)). split; [ exact (I0 m R Ak) | ].
    assert (K0 : NK m0) by exact (conj (Ple_refl _) (BX.nvB_refl _ _)).
    exact (scr_nv g1 m (scr_nv m0 g1 K0 (Mem.unchanged_on_nextblock _ _ _ U2) (NvTab.nvB_mono _ _ _ _ (fun b F => False_ind _ F) N2)) (Mem.unchanged_on_nextblock _ _ _ U1) N1).
  - destruct (drop _ _ _ (map fst (PTree.elements le)) _ _ _ _ _ _ XT) as (l2 & l2' & XT2 & A & B).
    assert (TP : forall S, NvWalk.TP S bms PDT [] l2).
    { intros S x v Lx. split; [ intros D; exfalso | intros D; discriminate D ].
      assert (Rx : UP.s_reads x BX.COU_POST = false) by (destruct (UP.s_reads x BX.COU_POST) eqn:Rx; [ rewrite (post_reads x Rx) in D; discriminate D | reflexivity ]).
      destruct (le ! x) as [w |] eqn:Lw; [ | rewrite (B x Lw) in Lx; discriminate Lx ].
      rewrite (A x (in_map fst _ _ (PTree.elements_correct _ _ Lw)) Rx) in Lx. discriminate Lx. }
    destruct (nk_step m3 m6 K3 C3) as (K6 & _).
    { intros S L. pose proof post_ok as PO. destruct (NvWalk.fs NvTab.gsv CSL [] VT BX.COU_POST PDT) as [d |] eqn:F; [ | discriminate PO ].
      refine (proj1 (NvWalk.fs_ok lp H12 S NvTab.gsv CSL (proj1 L) bmp bms Hmp [] VT empty_env m3 _ (good S L) (rc_at m3 S K3 (Xenv _ _ X3) C3 L) _ _ _ _ _ _ _ _ _ F (TP S) XT2 (SpawnNv.NI_refl S m3))).
      split; [ intros x _; apply PTree.gempty | split; [ intros x b ty E; rewrite PTree.gempty in E; discriminate E | intros x E; discriminate E ] ]. }
    destruct RF as (N7 & U7). destruct K6 as (Le6 & (PB6 & NC6)).
    assert (V6 : forall b, Plt b (Mem.nextblock m0) -> Mem.valid_block m6 b /\ b <> bF) by (intros b V; split; [ exact (Plt_Ple_trans _ _ _ V Le6) | intros ->; exact (NF V) ]).
    assert (PM : forall b o k p, Plt b (Mem.nextblock m0) -> Mem.perm m' b o k p <-> Mem.perm m6 b o k p).
    { intros b o k p V. destruct (V6 b V) as (Vb & Nb). symmetry. exact (Mem.unchanged_on_perm _ _ _ U7 b o k p (conj Vb Nb) Vb). }
    split; [ intros b o k p V; exact (iff_trans (PM b o k p V) (PB6 b o k p V)) | ].
    intros b o V Hr Hne. destruct (V6 b V) as (Vb & Nb). apply (PM b o _ _ V) in Hr.
    rewrite (Mem.unchanged_on_contents _ _ _ U7 b o (conj Vb Nb) Hr) in Hne |- *. exact (NC6 b o V Hr Hne).
Qed.
End WALK.
