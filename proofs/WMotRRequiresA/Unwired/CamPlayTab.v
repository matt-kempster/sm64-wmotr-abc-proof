(* ======================================================================= *)
(* CamPlayTab.v -- play_cutscene, cut into its head, the switch and the      *)
(* tail; every case of the switch is ONE statement (shot_stm) at an array    *)
(* and four temporaries, and every shot is a row (k, s, f, dur, effects):    *)
(* cutscene k, shot number s, the function, its duration, what it may do.    *)
(*   play_eq   the body is play_stm (play_cases)                            *)
(*   rows_ok   each row's array holds (f, dur) at s, and the row meets       *)
(*             row_ok: what the camera's relation CamStep.CAM needs of it    *)
(* Left out (NO_CUT): 144 and 168 (FfWorld.cut_w), 161 (SavePin.cut_no).     *)
(* CAMERA UB (for tools/ub_sites.py): play_cutscene reads an uninitialized   *)
(* cutsceneDuration when Camera.cutscene is not a case of its switch.        *)
(* Clight is stuck there; no fact is needed for the proof.                   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Maps AST Integers Ctypes Cop Clight Clightdefs.
From SM64.Generated Require camera.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA Require TabDef Tabs.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamEffTab.
Import ListNotations.
Local Open Scope Z_scope.

Notation CAMP := (tptr (Tstruct camera._Camera noattr)).
Notation SHTY := (Tfunction [CAMP] tvoid cc_default).
Notation CUTT := (Tstruct camera._Cutscene noattr).
Definition acell (A : ident) (n : Z) (t fld : ident) (ty : type) : expr :=
  Efield (Ederef (Ebinop Oadd (Evar A (tarray CUTT n)) (Etempvar t tshort) (tptr CUTT)) CUTT) fld ty.
Record pcase : Type := PC { pc_k : Z; pc_A : ident; pc_n : Z; pc_1 : ident; pc_2 : ident; pc_3 : ident; pc_4 : ident }.
Definition shot_stm (p : pcase) : statement :=
  Ssequence (Ssequence (Sset (pc_1 p) (Evar SHOT tshort)) (Ssequence (Sset (pc_2 p) (acell (pc_A p) (pc_n p) (pc_1 p) camera._duration tshort))
      (Sset camera._cutsceneDuration (Ecast (Etempvar (pc_2 p) tshort) tshort))))
    (Ssequence (Ssequence (Sset (pc_3 p) (Evar SHOT tshort)) (Ssequence (Sset (pc_4 p) (acell (pc_A p) (pc_n p) (pc_3 p) camera._shot (tptr SHTY)))
      (Scall None (Etempvar (pc_4 p) (tptr SHTY)) [Etempvar camera._c CAMP]))) Sbreak).
Definition mk_cases (l : list pcase) : labeled_statements := fold_right (fun p r => LScons (Some (pc_k p)) (shot_stm p) r) LSnil l.
Fixpoint rd_cases (l : labeled_statements) : list pcase :=
  match l with
  | LScons (Some k) (Ssequence (Ssequence (Sset a _) (Ssequence (Sset b (Efield (Ederef (Ebinop _ (Evar A (Tarray _ n _)) _ _) _) _ _)) _)) (Ssequence (Ssequence (Sset c _) (Ssequence (Sset d _) _)) _)) r =>
      PC k A n a b c d :: rd_cases r
  | _ => [] end.
(* head; read of the cutscene; switch; tail *)
Definition p_parts : option (statement * labeled_statements * statement) :=
  match fn_body camera.f_play_cutscene with
  | Ssequence a (Ssequence b (Ssequence c (Ssequence d (Ssequence (Ssequence _ (Sswitch _ l)) t)))) => Some (Ssequence c d, l, t)
  | _ => None end.
Definition play_flags : statement := match p_parts with Some (s, _, _) => s | None => Sskip end.
Definition play_tail : statement := match p_parts with Some (_, _, t) => t | None => Sskip end.
Definition play_cases : list pcase := Eval vm_compute in match p_parts with Some (_, l, _) => rd_cases l | None => [] end.
Notation cutE := (Efield (Ederef (Etempvar camera._c CAMP) (Tstruct camera._Camera noattr)) camera._cutscene tuchar).
Lemma play_eq : exists c d, play_flags = Ssequence c d /\ fn_body camera.f_play_cutscene =
  Ssequence (Ssequence (Sset camera._t'194 (Evar camera._sAreaYaw tshort)) (Sset camera._unusedYawFocToMario (Ecast (Etempvar camera._t'194 tshort) tshort)))
    (Ssequence (Ssequence (Sset camera._t'193 cutE) (Sset camera._oldCutscene (Ecast (Etempvar camera._t'193 tuchar) tuchar)))
      (Ssequence c (Ssequence d (Ssequence (Ssequence (Sset camera._t'10 cutE) (Sswitch (Etempvar camera._t'10 tuchar) (mk_cases play_cases))) play_tail)))).
Proof. eexists; eexists; split; vm_compute; reflexivity. Qed.

(* ---- the rows ---- *)
Definition NO_CUT : list Z := [144; 161; 168].
Record prow : Type := PR { pr_k : Z; pr_A : ident; pr_n : Z; pr_s : Z; pr_f : ident; pr_d : Z; pr_l : list eff }.
(* the effects of a shot called on the Camera; cutscene_door_mode is CamKnow.door_fun *)
Definition c1_ok (s : fsig) : bool := match fst s with [c] => fle (fC cf_SZ) c | _ => false end.
Definition sh_eff (f : ident) : option (list eff) :=
  if Pos.eqb f camera._cutscene_door_mode then Some [E true (Some (-32768)) None; e_id] else
  match ft_find f ch_tab with
  | Some s => if c1_ok s then Some [e_id] else None
  | None => match et_find f ef_tab with Some (s, l) => if c1_ok s then Some l else None | None => None end end.
Fixpoint rd_rows (k : Z) (A : ident) (n s : Z) (l : list init_data) : list prow :=
  match l with
  | Init_addrof f _ :: Init_int16 d :: Init_space _ :: r => PR k A n s f (Int.signed (Int.sign_ext 16 d)) (match sh_eff f with Some e => e | None => [] end) :: rd_rows k A n (s + 1) r
  | _ => [] end.
Definition play_rows : list prow := Eval vm_compute in
  flat_map (fun p => if existsb (Z.eqb (pc_k p)) NO_CUT then [] else rd_rows (pc_k p) (pc_A p) (pc_n p) 0 (TabDef.tini (pc_A p))) play_cases.
(* what CamStep.CAM needs of a row; 150 PREPARE_CANNON, 162 and 163 the
   dialogs, 171 READ_MESSAGE *)
Definition ts_is (x : eff) (b : bool) : bool := match e_ts x with Some c => Bool.eqb c b | None => false end.
Definition no_ts (x : eff) : bool := match e_ts x with None => true | _ => false end.
Definition x_ok (k s d : Z) (x : eff) : bool :=
  stops d x && negb (e_obj x) && negb (e_rec x)
  && match e_tim x with Some t => Z.eqb t (-32768) || Z.eqb t 32767 | None => true end
  && (negb (ts_is x true) || existsb (Z.eqb k) [162; 163; 171])
  && (negb (e_cut x) || negb (existsb (Z.eqb k) [162; 163]) || ts_is x false)
  && (negb (Z.eqb k 150 && Z.eqb s 0) || proj_sumbool (eff_eq x e_id) && Z.eqb d 170)
  && (negb (Z.eqb k 171) || if Z.eqb s 0 then Z.eqb d 32767 && negb (e_cut x) && match e_tim x with Some t => Z.eqb t 32767 && ts_is x false | None => true end else no_ts x).
Definition rcells (r : prow) : bool :=
  let cs := Tabs.cells 0 (TabDef.tini (pr_A r)) in
  existsb (fun c => Z.eqb (fst c) (8 * pr_s r) && match snd c with Init_addrof f o => Pos.eqb f (pr_f r) && Ptrofs.eq o Ptrofs.zero | _ => false end) cs
  && existsb (fun c => Z.eqb (fst c) (8 * pr_s r + 4) && match snd c with Init_int16 d => Z.eqb (Int.signed (Int.sign_ext 16 d)) (pr_d r) | _ => false end) cs
  && Z.eqb (init_data_list_size (TabDef.tini (pr_A r))) (8 * pr_n r) && mem_idf (pr_A r) TabDef.tab_ids.
Definition eff_l (f : ident) (l : list eff) : bool := match sh_eff f with Some l' => eff_same l' l | None => false end.
Lemma rows_ok : forallb (fun r => rcells r && eff_l (pr_f r) (pr_l r) && forallb (x_ok (pr_k r) (pr_s r) (pr_d r)) (pr_l r)) play_rows = true.
Proof. vm_compute. reflexivity. Qed.
(* every case WMotR can take has a row for each shot of its array *)
Lemma rows_all : forallb (fun p => existsb (Z.eqb (pc_k p)) NO_CUT ||
  forallb (fun s => existsb (fun r => Z.eqb (pr_k r) (pc_k p) && Pos.eqb (pr_A r) (pc_A p) && Z.eqb (pr_n r) (pc_n p) && Z.eqb (pr_s r) (Z.of_nat s)) play_rows)
    (seq 0 (Z.to_nat (pc_n p)))) play_cases = true.
Proof. vm_compute. reflexivity. Qed.
