(* ======================================================================= *)
(* CamUpdTab.v -- update_camera's body, cut by computation (upd_eq):        *)
(*   gCamera = c;  U1;  init_camera's `if';  U2;  camera_course_processing; *)
(*   U3;  the cutscene's `if' (play_cutscene, or the recent one cleared);    *)
(*   U4 (the camera modes);  start_cutscene(c, get_cutscene_..(c));  U5      *)
(* U1 .. U5 are lists of statements CamEffTab's walk accepts whole (no       *)
(* shared cell written), none of which leaves the body (upd_good).           *)
(* Soundness: CamUpd.v.                                                     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Values Memory Ctypes Cop Clight Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamEffTab CamKnowTab.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint spine (s : statement) : list statement := match s with Ssequence a b => a :: spine b | _ => [s] end.
(* a statement that ends normally (nrm), or normally or by a break (brk) *)
Fixpoint brk (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ | Sbreak => true
  | Ssequence a b | Sifthenelse _ a b => brk a && brk b
  | Sswitch _ l => brk_ls l
  | _ => false end
with brk_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => brk s && brk_ls r end.
Fixpoint nrm (s : statement) : bool :=
  match s with
  | Sskip | Sset _ _ | Sassign _ _ | Scall _ _ _ => true
  | Ssequence a b | Sifthenelse _ a b => nrm a && nrm b
  | Sswitch _ l => brk_ls l
  | _ => false end.
Notation ce := (prog_comp_env camera.prog).
Notation CAMP := (tptr (Tstruct camera._Camera noattr)).
Definition ulv : list ident := [camera._filler].
Definition utc : ident -> fcls := ftc_of ce ch_FP ch_pins (ch_tab ++ et_sig ef_tab)%list ch_it [fC cf_SZ] camera.f_update_camera.
Definition ugood (s : statement) : bool := good ce ulv utc fN s && nrm s && negb (mem_idf camera._c (asgd s)).
Definition sp : list statement := spine (fn_body camera.f_update_camera).
Definition seg (a n : nat) : list statement := firstn n (skipn a sp).
Definition U1 := seg 1 3. Definition U2 := seg 5 14. Definition U3 := seg 20 2. Definition U4 := seg 23 1. Definition U5 := seg 25 6.
Definition Ulast : statement := nth 31 sp Sskip.
Fixpoint sq (l : list statement) (t : statement) : statement := match l with [] => t | a :: r => Ssequence a (sq r t) end.

Notation cutE := (Efield (Ederef (Etempvar camera._c CAMP) (Tstruct camera._Camera noattr)) camera._cutscene tuchar).
Notation FLG := (Evar FLGID tshort).
Notation IC n := (Econst_int (Int.repr n) tint).
Definition callc (r : type) (g : ident) : statement := Scall None (Evar g (Tfunction [CAMP] r cc_default)) [Etempvar camera._c CAMP].
Definition s_gc : statement := Sassign (Evar GCID CAMP) (Etempvar camera._c CAMP).
Definition s_rdf : statement := Sset camera._t'60 FLG.
Definition s_clf : statement := Ssequence (Sset camera._t'62 FLG) (Sassign FLG (Ebinop Oand (Etempvar camera._t'62 tshort) (Eunop Onotint (IC 2048) tint) tint)).
Definition s_stf : statement := match nth 4 sp Sskip with Ssequence _ (Sifthenelse _ (Ssequence _ (Ssequence _ z)) _) => z | _ => Sskip end.
Definition s_ini : statement := Ssequence s_rdf (Sifthenelse (Ebinop Oand (Etempvar camera._t'60 tshort) (IC 2048) tint)
  (Ssequence (callc tvoid camera._init_camera) (Ssequence s_clf s_stf)) Sskip).
Definition s_rdc : statement := Sset camera._t'40 cutE.
Definition s_yaw : statement := Sassign (Evar camera._sYawSpeed tshort) (IC 0).
Definition s_frm : statement := Sassign (Evar camera._sFramesSinceCutsceneEnded tuchar) (IC 0).
Definition s_rec : statement := match nth 22 sp Sskip with Ssequence _ (Sifthenelse _ _ z) => z | _ => Sskip end.
Definition s_cut : statement := Ssequence s_rdc (Sifthenelse (Ebinop One (Etempvar camera._t'40 tuchar) (IC 0) tint)
  (Ssequence s_yaw (Ssequence (callc tvoid camera._play_cutscene) s_frm)) s_rec).
Definition s_get : statement := Scall (Some camera._t'5) (Evar camera._get_cutscene_from_mario_status (Tfunction [CAMP] tuchar cc_default)) [Etempvar camera._c CAMP].
Definition s_sta : statement := Scall None (Evar camera._start_cutscene (Tfunction [CAMP; tuchar] tvoid cc_default)) [Etempvar camera._c CAMP; Etempvar camera._t'5 tuchar].
Definition s_crs : statement := callc tshort camera._camera_course_processing.
Lemma upd_eq : fn_body camera.f_update_camera =
  Ssequence s_gc (sq U1 (Ssequence s_ini (sq U2 (Ssequence s_crs (sq U3 (Ssequence s_cut (sq U4 (Ssequence (Ssequence s_get s_sta) (sq U5 Ulast))))))))).
Proof. vm_compute. reflexivity. Qed.
Lemma upd_good : forallb (forallb ugood) [U1; U2; U3; U4; U5; [Ulast; s_rdf; s_clf; s_stf; s_rdc; s_yaw; s_frm]] = true.
Proof. vm_compute. reflexivity. Qed.
(* the two statements that may zero sObjectCutscene or gRecentCutscene, and nothing else *)
Definition zo (o r : bool) (x : eff) : bool := negb (e_cut x) && match e_tim x, e_ts x with None, None => true | _, _ => false end && implb (e_obj x) o && implb (e_rec x) r.
Definition es_zo (o r : bool) (s : statement) : bool := match es ce ulv utc fN ef_tab s with Some x => forallb (zo o r) (r_n x) | None => false end.
Lemma upd_zo : es_zo true false s_get = true /\ es_zo false true s_rec = true /\ nrm s_get = true /\ nrm s_rec = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma upd_tc : utc camera._c = fC cf_SZ /\ utc camera._t'5 = fN /\ fpar_ok utc (map fst (fn_params camera.f_update_camera)) [fC cf_SZ] = true /\ map fst (fn_vars camera.f_update_camera) = ulv.
Proof. repeat split; vm_compute; reflexivity. Qed.
