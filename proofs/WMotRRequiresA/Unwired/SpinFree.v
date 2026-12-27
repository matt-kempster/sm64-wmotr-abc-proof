(* ======================================================================= *)
(* SpinFree.v -- who can give a freed cannon lid's slot a spin (for sc_free *)
(* and docs/spawn-pool-plan.md sections 3-4; not used by a capstone yet).   *)
(*                                                                          *)
(* A freed lid's slot stays named by its loaded surfaces while time is      *)
(* stopped.  ObjWorld.surf_obj_ok only asks that a named slot has zero      *)
(* angle velocities (raw data 35..37), so a new object in that slot does    *)
(* no harm unless it, or its spawner, writes them.  From generated/:        *)
(*   - bulk_angv (PROVED about real runs): every bulk native a script       *)
(*     calls, except the falling snow / leaf one, leaves the running        *)
(*     slot's angle velocities alone;                                       *)
(*   - vm_no_spin: no reachable script command writes those fields;         *)
(*   - spin_writers_value: the live scripts whose code stores them;         *)
(*   - spin_sites_value: the only natives that can spawn a spinner are the  *)
(*     box's, the pole 1-up spawner's and the leaf spawner's, on lists 9,   *)
(*     6 and 8 (not 12, so time stop freezes them);                         *)
(*   - vm_children_value: no SPAWN_CHILD command spawns a spinner;          *)
(*   - lid_clock_value: the constants of the T1 timing argument.            *)
(* The censuses are syntactic, with AngleVelCensus's limits (no stores      *)
(* through casts; variable slots listed in var_value).                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Ctypes Cop Clight ClightBigstep Maps Ctypesdefs.
From SM64.Generated Require behavior_data behavior_actions behavior_script obj_behaviors camera.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs Require FpuFloor.
From SM64.Proofs.WMotRRequiresA Require Import BehaviorScripts AngleVelCensus CollisionCensus.
From SM64.Proofs.WMotRRequiresA Require BhvVM ObjWorld ObjSelf ObjFrame BhvStep NativeSweep FieldWinCensus.
Import ListNotations.
Local Open Scope Z_scope.

Definition nm (l : list ident) : list string := map string_of_ident l.

(* ---- 1. the bulk natives, walked with bytes 276..288 protected too ---- *)
Definition XBa : list (Z * Z) := (276, 288) :: ObjFrame.XBn.
Definition tab_av : list ObjFrame.s_cand := ObjFrame.s_rounds (Some ObjFrame.allow_n) XBa 40 ObjFrame.self_tab_n.
Definition TREE : ident := behavior_actions._bhv_tree_snow_or_leaf_loop.

(* one lemma, so that the table is computed once *)
Lemma tab_av_all :
  (let T := tab_av in
   forallb (ObjFrame.s_ent_ok (Some ObjFrame.allow_n) XBa (ObjFrame.s_tab_of T)) T
   && forallb (fun x => Pos.eqb x TREE || BhvStep.has_null x T) BhvStep.nat_bulk) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tab_av_ok : forallb (ObjFrame.s_ent_ok (Some ObjFrame.allow_n) XBa (ObjFrame.s_tab_of tab_av)) tab_av = true.
Proof. exact (proj1 (andb_prop _ _ tab_av_all)). Qed.

Lemma tab_av_null : forall f, In f BhvStep.nat_bulk -> f <> TREE -> BhvStep.has_null f tab_av = true.
Proof.
  intros f Hin Ne. pose proof (proj1 (forallb_forall _ _) (proj2 (andb_prop _ _ tab_av_all)) f Hin) as E.
  cbv beta in E. apply orb_prop in E as [E | E]; [ apply Pos.eqb_eq in E; contradiction | exact E ].
Qed.

(* the excluded one is a bulk native: the exception is real *)
Lemma tree_bulk : existsb (Pos.eqb TREE) BhvStep.nat_bulk = true.
Proof. vm_compute. reflexivity. Qed.

Theorem bulk_angv : forall lp, linked12 lp -> FpuFloor.sqrtf_spec ->
  forall pool go oc fid bfn fd m t m1 vres,
    Genv.find_symbol (lp_ge lp) ObjSelf.POOL = Some pool ->
    Genv.find_symbol (lp_ge lp) ObjSelf.GCO = Some go ->
    Ptrofs.unsigned oc + ObjFrame.OSZ <= Ptrofs.max_unsigned ->
    In fid BhvStep.nat_bulk -> fid <> TREE ->
    Genv.find_symbol (lp_ge lp) fid = Some bfn ->
    Genv.find_funct (lp_ge lp) (Vptr bfn Ptrofs.zero) = Some fd ->
    ObjSelf.SI pool go oc m ->
    ObjSelf.GV (Some ObjFrame.allow_n) (lp_ge lp) (Mem.nextblock m) pool go m ->
    eval_funcall function_entry2 (lp_ge lp) m fd [] t m1 vres ->
    Mem.unchanged_on (BhvStep.AVP pool (Ptrofs.unsigned oc)) m m1.
Proof.
  intros lp H12 Hsq pool go oc fid bfn fd m t m1 vres Hp Hg Ho Hin Ne Hs Hf Hsi Hgv Hev.
  destruct (BhvStep.has_null_in _ _ (tab_av_null fid Hin Ne)) as (i & Hi).
  pose proof (ObjFrame.obj_body_frame_x lp H12 Hsq pool go oc Hp Hg Ho (Some ObjFrame.allow_n) XBa
                (Mem.nextblock m) tab_av tab_av_ok fid i [] bfn fd m [] t m1 vres Hi Hs Hf Hev
                (Forall2_nil _) Hsi Hgv) as U.
  refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b z (-> & Hz) _.
  left. split; [ reflexivity | right ]. exists (276, 288). split; [ left; reflexivity | ].
  cbn [fst snd]. lia.
Qed.

(* ---- 2. the script commands ---- *)
Lemma vm_no_spin : forallb (fun j => negb (existsb (Z.eqb j) (FieldWinCensus.vm_written ++ FieldWinCensus.fixed_written)))
                     ObjWorld.ANGV = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 3. the spinners ---- *)
Definition av_const (f : ident) : list ev :=
  filter (fun e => match e with VarStore _ => false | _ => true end) (scan_fn f).
Definition spin_code (b : ident) : list string :=
  flat_map (fun f => match av_const f with nil => [] | _ => [string_of_ident f] end) (code_of b).

Lemma spin_writers_value :
  flat_map (fun b => match spin_code b with nil => [] | l => [(string_of_ident b, l)] end) ObjWorld.live_bhvs
  = [("bhvMario", ["copy_mario_state_to_object"]);
     ("bhvExclamationBox", ["spawn_triangle_break_particles"]);
     ("bhv1UpWalking", ["one_up_loop_in_air"]);
     ("bhvHidden1UpInPole", ["one_up_loop_in_air"]);
     ("bhvTreeSnow", ["bhv_tree_snow_or_leaf_loop"]);
     ("bhvTreeLeaf", ["bhv_tree_snow_or_leaf_loop"])]%string.
Proof. vm_compute. reflexivity. Qed.

(* stores to a slot the census cannot read, in natives' code *)
Lemma var_value :
  nm (filter (fun f => existsb (fun e => match e with VarStore _ => true | _ => false end) (scan_fn f)
                       && negb (String.prefix "bhv_cmd_" (string_of_ident f))) all_code)
  = ["obj_turn_toward_object"; "obj_translate_local"; "allocate_object"]%string.
Proof. vm_compute. reflexivity. Qed.

(* the box writes only its triangles' (AngleVelCensus.plat_av_not_self), so
   the triangle is a spinner and the box is not *)
Definition SPIN : list ident :=
  [behavior_data._bhvMario; behavior_data._bhvTreeSnow; behavior_data._bhvTreeLeaf; behavior_data._bhv1UpWalking;
   behavior_data._bhvHidden1UpInPole; behavior_data._bhvBreakBoxTriangle].
Definition is_spin (x : ident) : bool := existsb (Pos.eqb x) SPIN.

(* ---- 4. who can spawn a spinner ---- *)
Definition names_spin (g : ident) : list ident := filter is_spin (refs_of g).
Lemma spin_sites_value :
  flat_map (fun b => flat_map (fun f =>
      match nodup Pos.eq_dec (flat_map names_spin (map fst (PTree.elements (close2 1000000 [f] (PTree.empty _))))) with
      | nil => [] | l => [(string_of_ident b, begin_list b, string_of_ident f, nm l)] end) (natives b)) ObjWorld.live_bhvs
  = [("bhvExclamationBox", 9, "bhv_exclamation_box_loop", ["bhv1UpWalking"; "bhvBreakBoxTriangle"]);
     ("bhvHidden1UpInPoleSpawner", 6, "bhv_1up_hidden_in_pole_spawner_loop", ["bhvHidden1UpInPole"]);
     ("bhvLeafParticleSpawner", 8, "bhv_snow_leaf_particle_spawn_init", ["bhvTreeSnow"; "bhvTreeLeaf"])]%string.
Proof. vm_compute. reflexivity. Qed.

(* SPAWN_CHILD (0x1C) at live scripts: sc_free's whole domain *)
Definition kids28 : list (ident * ident) :=
  flat_map (fun st => if (BhvVM.opc st =? 28) && existsb (Pos.eqb (BhvVM.v_s st)) ObjWorld.live_bhvs
                      then match nth_error (BhvVM.words (BhvVM.v_s st)) (BhvVM.v_i st + 2) with
                           | Some (Init_addrof c _) => [(BhvVM.v_s st, c)] | _ => [(BhvVM.v_s st, BhvVM.v_s st)] end
                      else []) BhvVM.vm_tab.
Lemma vm_children_value :
  map (fun p => (string_of_ident (fst p), string_of_ident (snd p))) kids28
    = [("bhvCannon", "bhvCannonBarrel"); ("bhvMistParticleSpawner", "bhvWhitePuff2");
       ("bhvMistParticleSpawner", "bhvWhitePuff1")]%string
  /\ forallb (fun p => negb (is_spin (snd p))) kids28 = true.
Proof. vm_compute. split; reflexivity. Qed.

(* ---- 5. the clock of the T1 argument ---- *)
Fixpoint eq_consts (s : statement) : list Z :=
  match s with
  | Sifthenelse (Ebinop Oeq _ (Econst_int n _) _) a b => Int.signed n :: eq_consts a ++ eq_consts b
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => eq_consts a ++ eq_consts b
  | Sswitch _ ls => eq_consts_ls ls
  | _ => []
  end
with eq_consts_ls (ls : labeled_statements) : list Z :=
  match ls with LSnil => [] | LScons _ a r => eq_consts a ++ eq_consts_ls r end.

(* the lid waits for timer 60, then 80; the cannon camera shot lasts 170 *)
Lemma lid_clock_value :
  (eq_consts (fn_body obj_behaviors.f_bhv_cannon_closed_loop), eq_consts (fn_body obj_behaviors.f_cannon_door_act_opening))
    = ([1; 60], [0; 80])
  /\ firstn 2 (gvar_init camera.v_sCutscenePrepareCannon)
     = [Init_addrof camera._cutscene_prepare_cannon Ptrofs.zero; Init_int16 (Int.repr 170)].
Proof. vm_compute. split; reflexivity. Qed.
