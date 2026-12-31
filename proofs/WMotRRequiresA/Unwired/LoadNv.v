(* LoadNv.v -- load_object_collision_model keeps every permission of an old block (load_pb) and stores into old blocks only       *)
(* pointers that aim into every load-closed set (load_nv): LidPerm's and CouNv's tables over the loader's call graph.             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight Clightdefs ClightBigstep Memory Maps Globalenvs Events Linking.
From SM64.Generated Require surface_load object_helpers math_util memory mario level_update object_list_processor.
From SM64.Proofs Require Import CensusV2 LinkedTwelve RealFrameLinked Generic.PermWalk Generic.PermTab.
From SM64.Proofs.WMotRRequiresA Require ObjPhase FpuFloor FpuValue BuddyCalls BhvStep NvTab SpawnNv NvWalk.
From SM64.Proofs.WMotRRequiresA.Unwired Require LoadWalk.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
Module SL := surface_load.
Module OH := object_helpers.
Definition TB : list (Clight.program * list ident) :=
  [(math_util.prog, [math_util._mtxf_rotate_zxy_and_translate]);
   (memory.prog, [memory._segmented_to_virtual]);
   (OH.prog, [OH._dist_between_objects; OH._obj_apply_scale_to_matrix; OH._obj_build_transform_from_pos_and_angle]);
   (SL.prog, [SL._min_3; SL._max_3; SL._lower_cell_index; SL._upper_cell_index; SL._surface_has_force; SL._surf_has_no_cam_collision; SL._alloc_surface_node; SL._alloc_surface;
      SL._add_surface_to_cell; SL._add_surface; SL._read_surface_data; SL._load_object_surfaces; SL._transform_object_vertices; SL._load_object_collision_model])].
Definition IDS : list ident := OH._sqrtf :: flat_map snd TB.
Definition t_ok (p : Clight.program * list ident) : bool :=
  let d := prog_defmap (fst p) in
  forallb (fun id => match d ! id with Some (Gfun (Internal f)) => s_chk IDS (var_names (fn_vars f)) (fn_body f) | _ => false end) (snd p).
Lemma tb_ok : forallb t_ok TB = true.
Proof. vm_compute. reflexivity. Qed.

Definition ent : Type := (nat * ident * bool * list nat)%type.
Definition prg (n : nat) : Clight.program := match nth_error TB n with Some p => fst p | None => memory.prog end.
(* the pools' pointers and counters: their own blocks need not be in S, only what word 0 of each holds *)
Definition CS : list ident := [SL._sSurfaceNodePool; SL._sSurfacePool; SL._gSurfaceNodesAllocated; SL._gSurfacesAllocated].
Definition GS : list ident := NvTab.gsv.
Definition ok (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : bool := LoadWalk.nyc SL._collisionData GS CS vt r gl f.
Definition raise (vt : list NvWalk.went) (f : function) (r : bool) (gl : list nat) : list nat :=
  fold_left (fun g k => let q := firstn k g ++ 1%nat :: skipn (S k) g in if ok vt f r q then q else g) (seq 0 (List.length gl)) gl.
Definition add (r : bool) (a : list NvWalk.went * list ent) (x : nat * ident) : list NvWalk.went * list ent :=
  let '(n, i) := x in
  match (prog_defmap (prg n)) ! i with
  | Some (Gfun (Internal f)) => let z := map (fun _ => 0%nat) (fn_params f) in if ok (fst a) f r z then let gl := let q := 2%nat :: tl z in if ok (fst a) f r q then raise (fst a) f r q else raise (fst a) f r z in ((i, r, gl) :: fst a, (n, i, r, gl) :: snd a) else a
  | _ => a
  end.
Definition fids : list (nat * ident) := flat_map (fun n => map (pair n) (match nth_error TB n with Some p => snd p | None => [] end)) (seq 0 (List.length TB)).
Definition ENTS : list ent := Eval vm_compute in rev (snd (fold_left (fun a x => add false (add true a x) x) fids (NvWalk.vt0, []))).
Definition T : list NvWalk.nent := map (fun e : ent => let '(n, i, r, gl) := e in (prg n, i, r, gl)) ENTS.
Definition VT : list NvWalk.went := Eval vm_compute in fold_left (fun a (e : ent) => let '(_, i, r, gl) := e in (i, r, gl) :: a) ENTS NvWalk.vt0.
Lemma vt_eq : NvWalk.vt_of NvWalk.vt0 T = VT.
Proof. vm_compute. reflexivity. Qed.
Lemma tab_ok : LoadWalk.tab_ok SL._collisionData GS CS NvWalk.vt0 T = true.
Proof. vm_compute. reflexivity. Qed.
(* the function itself: its body, collisionData being its own *)
Definition LV : list ident := var_names (fn_vars SL.f_load_object_collision_model).
Definition DT : list ident := LoadWalk.dirt 6 SL._collisionData GS CS LV (LoadWalk.cmt SL._collisionData LV (fn_body SL.f_load_object_collision_model) []) VT (fn_body SL.f_load_object_collision_model)
  (LoadWalk.cmt SL._collisionData LV (fn_body SL.f_load_object_collision_model) []).
Lemma top_ok : LoadWalk.st_chk SL._collisionData GS CS LV DT (LoadWalk.cmt SL._collisionData LV (fn_body SL.f_load_object_collision_model) []) VT false (fn_body SL.f_load_object_collision_model) = true.
Proof. vm_compute. reflexivity. Qed.

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Notation G := (lp_ge lp).
Definition OK (fd : fundef) : Prop :=
  (exists p id f, In p TB /\ In id (snd p) /\ (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ fd = Internal f)
  \/ fd = External (EF_external "sqrtf" FpuValue.sqrtf_sig) (tfloat :: nil) tfloat cc_default.
Lemma tb_lo : Forall (fun p => linkorder (fst p) lp) TB.
Proof.
  repeat (apply Forall_cons; [ first [ exact (linked12_LO_math lp H12) | exact (linked12_LO_memory lp H12) | exact (linked12_LO_object_helpers lp H12) | exact (linked12_LO_surface_load lp H12) ] | ]). apply Forall_nil.
Qed.
Lemma ent_ok : forall p id, In p TB -> In id (snd p) -> exists f, (prog_defmap (fst p)) ! id = Some (Gfun (Internal f)) /\ s_chk IDS (var_names (fn_vars f)) (fn_body f) = true.
Proof.
  intros p id Ip Ii. pose proof (proj1 (forallb_forall _ _) tb_ok p Ip) as Q. unfold t_ok in Q. cbv zeta in Q.
  pose proof (proj1 (forallb_forall _ _) Q id Ii) as R. cbv beta in R.
  destruct ((prog_defmap (fst p)) ! id) as [ [ [ f | ] | ] | ]; try discriminate R. exists f. exact (conj eq_refl R).
Qed.
Lemma ok_sym : forall id b fd, inl_id id IDS = true -> Genv.find_symbol G id = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> OK fd.
Proof.
  intros id b fd I S F. apply inl_id_In in I. unfold IDS in I. destruct I as [<- | I].
  - right. exact (BuddyCalls.sqrtf_res lp b fd H12 S F).
  - left. apply in_flat_map in I as (p & Ip & Ii). destruct (ent_ok p id Ip Ii) as (f & D & _). exists p, id, f.
    split; [ exact Ip | split; [ exact Ii | split; [ exact D | ] ] ].
    exact (ObjPhase.fun_of lp _ _ _ (proj1 (Forall_forall _ _) tb_lo p Ip) D b fd S F).
Qed.
Variables (bf : block) (fd : fundef) (m m' : mem) (t : trace) (vr : val).
Hypothesis Sf : Genv.find_symbol G SL._load_object_collision_model = Some bf.
Hypothesis Ff : Genv.find_funct G (Vptr bf Ptrofs.zero) = Some fd.
Hypothesis Ev : eval_funcall function_entry2 G m fd [] t m' vr.
Lemma fd_eq : fd = Internal SL.f_load_object_collision_model.
Proof using All. exact (ObjPhase.fun_of lp SL.prog SL._load_object_collision_model _ (linked12_LO_surface_load lp H12) eq_refl bf fd Sf Ff). Qed.
Theorem load_pb : BhvStep.pback m m'.
Proof using All.
  assert (K : KP m m').
  { refine (proj2 (run_kp G IDS OK _ _ ok_sym) _ _ _ _ _ _ Ev (ok_sym SL._load_object_collision_model bf fd ltac:(vm_compute; reflexivity) Sf Ff)).
    - intros f [(p & i & f' & Ip & Ii & D & E) | E]; [ | discriminate E ]. injection E as ->. destruct (ent_ok p i Ip Ii) as (f & D' & C). rewrite D in D'. injection D' as <-. exact C.
    - intros ef ta tr cc [(p & i & f' & _ & _ & _ & E) | E]; [ discriminate E | ]. injection E as -> _ _ _. intros vs0 m1 t0 v0 m2 X. rewrite (Hsq _ _ _ _ _ _ _ X). apply KP_refl. }
  intros b0 o k p V. symmetry. exact (proj2 K b0 o k p V).
Qed.
(* S: any set of old blocks, closed under loads, that holds the loader's globals *)
Variable S : block -> Prop.
Hypothesis HS : forall x b, mem_id x GS = true -> Genv.find_symbol G x = Some b -> S b.
Hypothesis R7 : SpawnNv.R7 S m.
Hypothesis HC : forall x b, mem_id x CS = true -> Genv.find_symbol G x = Some b -> Plt b (Mem.nextblock m) /\ forall v, Mem.load Mint32 m b 0 = Some v -> SpawnBodies.safev S v.
Lemma good : forall CB, LoadWalk.vt_good lp S CS CB VT.
Proof using H12 Hsq HS.
  intros CB. rewrite <- vt_eq. refine (LoadWalk.tab_sound lp S SL._collisionData GS CS HS CB T NvWalk.vt0 _ (LoadWalk.vt0_good lp H12 Hsq S CS CB) tab_ok).
  apply Forall_forall. intros e He. unfold T in He. apply in_map_iff in He as ([[[n i] r] gl] & <- & _). cbn [fst]. unfold prg.
  destruct (nth_error TB n) as [p |] eqn:E; [ exact (proj1 (Forall_forall _ _) tb_lo p (nth_error_In _ _ E)) | exact (linked12_LO_memory lp H12) ].
Qed.
Theorem load_nv : SpawnNv.NI S m m'.
Proof using All.
  pose proof Ev as H. rewrite fd_eq in H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => rename Ha into Hav end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ => rename Hb into Hbp end.
  match goal with Hfl : Mem.free_list _ _ = Some _ |- _ => rename Hfl into Hfree end.
  match goal with Hb : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hb into Hb0 end.
  pose proof (SpawnNv.LV_av _ _ _ _ _ _ _ Hav (proj1 (SpawnNv.NI_refl S m))) as HL. pose proof (SpawnNv.NI_av _ _ _ _ _ _ _ Hav (SpawnNv.NI_refl S m)) as N1.
  match type of Hav with alloc_variables _ _ _ _ _ ?mm => rename mm into me end.
  assert (C : exists CB, e ! SL._collisionData = Some (CB, tptr tshort) /\ Plt CB (Mem.nextblock me) /\ forall v, Mem.load Mint32 me CB 0 = Some v -> v = Vundef).
  { clear - Hav. inv Hav. match goal with H1 : alloc_variables _ _ _ _ _ _ |- _ => inv H1 end. match goal with H1 : alloc_variables _ _ _ _ _ _ |- _ => inv H1 end. match goal with H1 : alloc_variables _ _ _ _ _ _ |- _ => inv H1 end.
    match goal with A : Mem.alloc _ _ (sizeof _ (tptr tshort)) = (_, ?b) |- _ => exists b; split; [ apply PTree.gss | split; [ exact (Mem.valid_new_block _ _ _ _ _ A) | intros v L; exact (Mem.load_alloc_same _ _ _ _ _ A _ _ _ L) ] ] end. }
  destruct C as (CB & Ec & Vc & Lc).
  assert (RC : LoadWalk.RC lp S CS CB me).
  { split; [ exact (SpawnNv.NI_R7 _ _ _ N1 R7) | split; [ | split; [ exact Vc | ] ] ].
    { intros x b Q Sx. destruct (HC x b Q Sx) as (V & C). split; [ exact (Plt_Ple_trans _ _ _ V (proj1 (proj1 N1))) | intros w Lw; exact (SpawnNv.NI_cell _ _ _ _ _ _ N1 V C Lw) ]. } intros v L b o ->. discriminate (Lc _ L). }
  match type of Hb0 with exec_stmt _ _ _ ?le _ _ _ _ _ _ =>
    assert (HT : LoadWalk.TP S CB DT (LoadWalk.cmt SL._collisionData LV (fn_body SL.f_load_object_collision_model) []) le) by (cbn [fn_params SL.f_load_object_collision_model bind_parameter_temps] in Hbp; injection Hbp as <-; exact (LoadWalk.tp_undef S CB _ _ (fn_temps SL.f_load_object_collision_model))) end.
  destruct (LoadWalk.st_ok lp S SL._collisionData GS CS HS CB LV DT (LoadWalk.cmt SL._collisionData LV (fn_body SL.f_load_object_collision_model) []) VT e me (LoadWalk.lv_one _ _ _ HL)
    ltac:(intros b ty E; congruence) (good CB) RC false _ _ _ _ _ _ _ top_ok HT Hb0 (SpawnNv.NI_refl S me)) as (N2 & _).
  pose proof (BhvStep.nvB_trans S _ _ _ (SpawnNv.NI_nvB _ _ _ N1) (SpawnNv.NI_nvB _ _ _ N2) (proj1 (proj1 N1))) as (PB & NC).
  refine (SpawnNv.NI_free _ _ _ _ _ _ _ HL Hfree _). exact (conj (conj (Ple_trans _ _ _ (proj1 (proj1 N1)) (proj1 (proj1 N2))) NC) PB).
Qed.
End S.
