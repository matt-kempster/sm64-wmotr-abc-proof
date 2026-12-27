(* ======================================================================= *)
(* CamEffTab.v -- the bodies CamHoleTab's walk rejects, by EFFECT: what a    *)
(* run may do to the cells the camera shares with clause H.  One effect:     *)
(*   e_cut   Camera.cutscene := 0, or kept                                   *)
(*   e_tim   gCutsceneTimer := a constant (the last one stored), or kept     *)
(*   e_ts    gTimeStopState: TIME_STOP_ENABLED | TIME_STOP_DIALOG turned on  *)
(*           (true) or off (false), or kept                                  *)
(*   e_obj, e_rec   sObjectCutscene, gRecentCutscene := 0, or kept           *)
(* Everything else clause H reads is kept.  Effects compose (e_seq), so a    *)
(* body gets the list of effects of its paths by computation (es).           *)
(* A statement CamHoleTab's walk accepts has the effect e_id.                *)
(* cutscene_event(f, c, ..) runs f or nothing.                               *)
(* Soundness: CamEff.v.                                                     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Clight Clightdefs Errors.
From SM64.Generated Require camera object_helpers object_list_processor.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA Require RoCensus CamCutCensus.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab.
From SM64.Proofs.WMotRRequiresA.Unwired Require CamWrites.
From SM64.Proofs Require CameraModeBody MtxfBody SpawnBodies.
Import ListNotations.
Local Open Scope Z_scope.

Record eff : Type := E5 { e_cut : bool; e_tim : option Z; e_ts : option bool; e_obj : bool; e_rec : bool }.
Notation E c t s := (E5 c t s false false).
Definition e_id : eff := E false None None.
Definition later {A} (a b : option A) : option A := match b with Some _ => b | None => a end.
Definition e_seq (a b : eff) : eff := E5 (e_cut a || e_cut b) (later (e_tim a) (e_tim b)) (later (e_ts a) (e_ts b)) (e_obj a || e_obj b) (e_rec a || e_rec b).
Definition eff_eq : forall a b : eff, {a = b} + {a <> b}.
Proof. decide equality; [ apply bool_dec | apply bool_dec | apply option_eq, bool_dec | apply option_eq, Z.eq_dec | apply bool_dec ]. Defined.
Definition un (a b : list eff) : list eff := nodup eff_eq (a ++ b).
Definition cp (a b : list eff) : list eff := nodup eff_eq (flat_map (fun x => map (e_seq x) b) a).
(* the effects of the paths that fall through, break and return *)
Record res : Type := R { r_n : list eff; r_b : list eff; r_r : list eff }.
Definition r_seq (a b : res) : res := R (cp (r_n a) (r_n b)) (un (r_b a) (cp (r_n a) (r_b b))) (un (r_r a) (cp (r_n a) (r_r b))).
Definition r_un (a b : res) : res := R (un (r_n a) (r_n b)) (un (r_b a) (r_b b)) (un (r_r a) (r_r b)).
Definition r_one (l : list eff) : res := R l [] [].

Definition etab := list (ident * (fsig * list eff)).
Definition et_find (x : ident) (t : etab) : option (fsig * list eff) :=
  match find (fun p => Pos.eqb (fst p) x) t with Some (_, r) => Some r | None => None end.
Definition et_sig (t : etab) : ftab := map (fun e => (fst e, fst (snd e))) t.
Definition TIMER : ident := camera._gCutsceneTimer.
Definition TS : ident := object_list_processor._gTimeStopState.
Definition OBJC : ident := camera._sObjectCutscene.
Definition RECC : ident := camera._gRecentCutscene.
Definition SHOT : ident := camera._sCutsceneShot.
Definition TSC (x : ident) : bool := Pos.eqb x TIMER || Pos.eqb x OBJC || Pos.eqb x RECC.

Section ES.
Variables (ce : composite_env) (lv : list ident) (tc : ident -> fcls) (rc : fcls) (t2 : etab).
Notation fx' := (fx ce ch_FP ch_pins lv tc).
Definition good (s : statement) : bool :=
  SpawnBodies.sw_chk (fp_set ce ch_FP ch_pins lv tc) (fp_storeF ch_spc ce ch_FP ch_pins lv tc) (fp_call ce ch_FP ch_pins ch_tab ch_it lv tc) (fp_ret ce ch_FP ch_pins lv tc rc) s
  && ch_stm ce ch_FP ch_pins lv tc s && fl_stm lv s.
(* the store of a cell *)
Definition e_store (l r : expr) : option eff :=
  if negb (fp_storeF TSC ce ch_FP ch_pins lv tc l r) then None else
  match kval r with
  | Some n =>
      match l with
      | Evar x ty => if Pos.eqb x TIMER && negb (mem_idf x lv) && proj_sumbool (type_eq ty tshort) then Some (E false (Some (Int.signed (Int.sign_ext 16 n))) None)
          else if (Pos.eqb x OBJC || Pos.eqb x RECC) && negb (mem_idf x lv) && proj_sumbool (type_eq ty tuchar) && Int.eq n Int.zero then Some (E5 false None None (Pos.eqb x OBJC) (Pos.eqb x RECC)) else None
      | Efield a f ty => if Pos.eqb f camera._cutscene && proj_sumbool (type_eq ty tuchar) && Int.eq n Int.zero && Z.eqb (ch_off ce (typeof a) f) 48
            && match flv ce ch_FP ch_pins lv tc a with fC k => Z.eqb k cf_SZ | _ => false end then Some (E true None None) else None
      | _ => None end
  | None => None end%bool.
Definition e_call (o : option ident) (a : expr) (al : list expr) : option (list eff) :=
  match CameraModeBody.direct_fid a with
  | None => None
  | Some g =>
      if mem_idf g lv then None else
      if Pos.eqb g object_helpers._set_time_stop_flags || Pos.eqb g object_helpers._clear_time_stop_flags then
        match o, al with
        | None, [x] => match kval x with
            | Some n => if Int.testbit n 1 && negb (Int.testbit n 6) then Some [E false None (Some (Pos.eqb g object_helpers._set_time_stop_flags))] else None
            | None => None end
        | _, _ => None end
      else if Pos.eqb g camera._cutscene_event then
        match o, al with
        | None, [f; c; _; _] =>
            match CameraModeBody.direct_fid f, fx' c with
            | Some h, fC k => if negb (Z.eqb k cf_SZ) || mem_idf h lv then None else
                match ft_find h ch_tab, et_find h t2 with
                | Some ([c1], _), _ => if fle (fC k) c1 then Some [e_id] else None
                | None, Some (([c1], _), l) => if fle (fC k) c1 then Some (un [e_id] l) else None
                | _, _ => None end
            | _, _ => None end
        | _, _ => None end
      else match et_find g t2 with
        | Some ((pcs, rc'), l) => if fargs_ok ce ch_FP ch_pins lv tc al pcs && match o with None => true | Some id => fle rc' (tc id) end then Some l else None
        | None => None end
  end%bool.
Fixpoint es (s : statement) : option res :=
  match s with
  | Sskip => Some (r_one [e_id])
  | Sbreak => Some (R [] [e_id] [])
  | Sreturn None => Some (R [] [] [e_id])
  | Sreturn (Some _) => if good s then Some (R [] [] [e_id]) else None
  | Sset _ _ => if good s then Some (r_one [e_id]) else None
  | Sassign l r => if good s then Some (r_one [e_id]) else option_map (fun x => r_one [x]) (e_store l r)
  | Scall o a al => if good s then Some (r_one [e_id]) else option_map r_one (e_call o a al)
  | Ssequence a b => if fl_pair lv a b && good s then Some (r_one [e_id]) else
      match es a, es b with Some x, Some y => Some (r_seq x y) | _, _ => None end
  | Sifthenelse _ a b => match es a, es b with Some x, Some y => Some (r_un x y) | _, _ => None end
  | Sswitch _ l => match es_ls l with Some (_, x) => Some (R (un [e_id] (un (r_n x) (r_b x))) [] (r_r x)) | None => None end
  | _ => if good s then Some (R [e_id] [e_id] [e_id]) else None
  end
(* from the head, and from any label *)
with es_ls (l : labeled_statements) : option (res * res) :=
  match l with
  | LSnil => Some (r_one [e_id], r_one [e_id])
  | LScons _ s r => match es s, es_ls r with
      | Some x, Some (h, a) => let y := r_seq x h in Some (y, r_un y a) | _, _ => None end
  end.
End ES.
(* one body, over the entries t2 *)
Definition ef_body (ce : composite_env) (t2 : etab) (s : fsig) (f : Clight.function) : option (list eff) :=
  let lv := map fst (fn_vars f) in
  let tc := ftc_of ce ch_FP ch_pins (ch_tab ++ et_sig t2)%list ch_it (fst s) f in
  if fpar_ok tc (map fst (fn_params f)) (fst s) && Nat.eqb (List.length (fn_params f)) (List.length (fst s)) then
    match es ce lv tc (snd s) t2 (fn_body f) with Some x => Some (un (r_n x) (r_r x)) | None => None end
  else None.
Definition ef_ent (t2 : etab) (e : ident * nat * fsig) : option (list eff) :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p => match (prog_defmap p) ! fid with Some (Gfun (Internal f)) => ef_body (prog_comp_env p) t2 s f | _ => None end
  | None => None end.
(* the live bodies, callees first: rounds until nothing is added *)
Definition ef_live : list (ident * nat * fsig) := filter (fun e => mem_idf (fst (fst e)) ch_bad && RoCensus.memi (fst (fst e)) CamWrites.cl_all) cf_walk.
Definition ef_round (t2 : etab) : etab :=
  fold_left (fun t e => match et_find (fst (fst e)) t with Some _ => t | None =>
    match ef_ent t e with Some l => (fst (fst e), (snd e, l)) :: t | None => t end end) ef_live t2.
Definition ef_tab : etab := Eval vm_compute in ef_round (ef_round (ef_round [])).
(* each entry is its own body's result over the entries after it (callees) *)
Definition eff_same (a b : list eff) : bool := if list_eq_dec eff_eq a b then true else false.
Fixpoint ef_chk (t : etab) : bool :=
  match t with
  | [] => true
  | (x, (s, l)) :: t' => ef_chk t' && match find (fun e => Pos.eqb (fst (fst e)) x) ef_live with
      | Some (_, i, _) => match ef_ent t' (x, i, s) with Some l' => eff_same l l' | None => false end
      | None => false end
  end%bool.
Lemma ef_tab_ok : ef_chk ef_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition names (l : list ident) : list string := map CamWrites.string_of_ident l.
Definition ef_left : list string := names (filter (fun x => match et_find x ef_tab with Some _ => false | None => true end) (map (fun e => fst (fst e)) ef_live)).
Lemma ef_left_value : (List.length ef_live, List.length ef_tab) = (72%nat, 61%nat) /\ ef_left =
  ["cap_switch_save"; "clear_time_stop_flags"; "set_time_stop_flags"; "cutscene_event"; "cutscene_door_mode"; "cutscene_cap_switch_press"; "start_cutscene";
   "play_cutscene"; "camera_course_processing"; "init_camera"; "update_camera"]%string.
Proof. split; vm_compute; reflexivity. Qed.
(* the effects of a function a shot may name *)
Definition ef_of (x : ident) : option (list eff) :=
  match ft_find x ch_tab with Some _ => Some [e_id] | None => option_map snd (et_find x ef_tab) end.
(* play_cutscene's tail zeroes the timer and the shot when the duration is 0
   or the timer's stop bit is on: so in every shot WMotR can play, the
   cutscene ends only with both zeroed (CAM.c_new) *)
Definition stops (dur : Z) (x : eff) : bool :=
  negb (e_cut x) || Z.eqb dur 0 || match e_tim x with Some t => Z.eqb t (-32768) | None => false end.
Definition shot_live : list (ident * nat * ident * bool * Z) := filter (fun r => let '(a, _, _, _, _) := r in negb (RoCensus.memi a (camera._sCutsceneCapSwitchPress :: CamCutCensus.EX))) CamCutCensus.shot_rows.
Definition shot_left : list string := names (nodup Pos.eq_dec (flat_map (fun r => let '(_, _, f, _, dur) := r in
  match ef_of f with Some l => if forallb (stops dur) l then [] else [f] | None => [f] end) shot_live)).
(* time stops: which arrays' shots ask for one or end one *)
Definition ts_arrays : list string := names (nodup Pos.eq_dec (flat_map (fun r => let '(a, _, f, _, _) := r in
  match ef_of f with Some l => if existsb (fun x => match e_ts x with Some _ => true | None => false end) l then [a] else [] | None => [] end) shot_live)).
(* CUTSCENE_CAP_SWITCH_PRESS apart (SavePin.cut_no): all but cutscene_door_mode, which calls camera_course_processing *)
Lemma shots_stop : List.length shot_live = 94%nat /\ shot_left = ["cutscene_door_mode"]%string
  /\ ts_arrays = ["sCutsceneReadMessage"; "sCutsceneDialog"]%string.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* the shots CAM looks at: the cannon's first shot changes no cell; the
   message's first shot leaves (LOOP) only with the time stop ended; both
   ends *)
Lemma shots_named : map ef_of [camera._cutscene_prepare_cannon; camera._cutscene_read_message; camera._cutscene_read_message_end; camera._cutscene_dialog_end] =
  [Some [e_id]; Some [E false (Some 32767) (Some false); E false None (Some true); e_id]; Some [E true None None]; Some [E true None (Some false)]].
Proof. vm_compute. reflexivity. Qed.
