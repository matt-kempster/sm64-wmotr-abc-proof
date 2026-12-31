(* DryProbe.v -- a checker for `no store hits Mario's words 8 (particleFlags), 20 (terrainSoundAddend), 112, 118 but by |= of harmless bits', and its census. *)
(* It evaluates every value to: AP b z (Mario's state, or gMarioState, at offset z); AN (a pointer to neither, or no pointer); AD (a number without the *)
(* bits WAT); AT (unknown), one class per temporary, per function and argument classes.  ROOTS: his pointer cells, assumed to hold AN (OPEN: show it at each dispatch). *)
(* A store is good to AN, or to a cell of his apart from WATCH and ROOTS.  `ph': a step (perform_ground_step, perform_air_step) was made. *)
(* census_acts: the 72 handlers of R_noA reach 255 functions (339 with their classes).  Only the listed ones are not good; the steps, the sound of the *)
(* ground and play_sound_and_spawn_particles (PfDry) are apart.  No handler makes a second step on one path, and no store in a listed body sets a bit of WAT. *)
(* census_steps: the two steps.  Their stores of floorHeight need find_floor's result; the store to originOffset is the one of the riding-shell branch. *)
(* Not in either census: mario_process_interactions' handlers (an indirect call) and what spawns objects. *)
(* NOT a proof about runs yet: the soundness theorem is missing.  Plan: AN means `a valid block among: gObjectPool, the globals the code names in a store, *)
(* and blocks newer than the handler's entry'.  So all other blocks (tables, surface lists) stay as at the entry, which gives PfDry.tsa_dry its TABS, and *)
(* find_floor its floor_data (GeoStay.fd_lo: floorHeight >= -11000).  sTerrainSounds cannot be kept apart by SafeB: SafeB_syms_ok does not exclude it (no_safeb). *)
(* By hand: vec3f_set, vec3s_set, vec3f_copy, vec3f_cross, vec3f_normalize, find_vector_perpendicular_to_plane (their pointer parameter lives in memory); *)
(* set_mario_animation, set_mario_anim_with_accel (m->animList->bufTarget: FfWorld.ff_Lb, a class for gMarioAnimsBuf); set_camera_mode (ScmFoot.scm_foot); *)
(* common_landing_cancels (its indirect call is behind INPUT_A_PRESSED: a class for the input word); the externals osRecvMesg, osPiStartDma, *)
(* osInvalDCache, sqrtf, load_sequence (the premises TRUST.md lists). *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Memdata Coqlib Maps Integers AST Ctypes Cop Clight Ctypesdefs.
From SM64.Generated Require mario mario_step mario_actions_submerged mario_actions_cutscene mario_actions_airborne mario_actions_moving mario_actions_stationary mario_actions_automatic mario_actions_object.
From SM64.Proofs.WMotRRequiresA Require ObjTable NoAActions ParticleBits.
From SM64.Proofs.WMotRRequiresA Require FrameSplit.
From SM64.Proofs Require CensusV2 SpawnInit.
Import ListNotations.
Local Open Scope Z_scope.
Module PB := ParticleBits.
Definition nm := string_of_ident.
Definition fm : PTree.t function := fold_right (fun x t => PTree.set (fst x) (snd x) t) (PTree.empty _) PB.funs.
Fixpoint memi (x : ident) (l : list ident) := match l with [] => false | y :: r => Pos.eqb x y || memi x r end.

Inductive av := AP (g : bool) (z : Z) | AN | AD | AT.   (* AP false: Mario's state; AP true: gMarioState *)
Definition aveq (a b : av) : bool := match a, b with AP g z, AP h y => eqb g h && (z =? y) | AN, AN | AD, AD | AT, AT => true | _, _ => false end.
Definition jn (a b : av) : av := if aveq a b then a else match a, b with AN, AD | AD, AN => AN | _, _ => AT end.
Definition tenv := PTree.t av.
Definition gt (T : tenv) x := match T ! x with Some a => a | None => AN end.
Definition ROOTS : list Z := [120;124;128;132;136;140;144;148;152;156;160].
Definition fo sn f := match FrameSplit.mario_fo sn f with Some (z, Full) => Some z | _ => None end.
Definition psz (t : type) : option Z := match typeconv t with Tpointer t' _ => match t' with Tstruct _ _ | Tunion _ _ => None | _ => Some (sizeof (PTree.empty _) t') end | _ => None end.
Definition loadc (t : type) (a : av) : av :=
  match access_mode t with
  | By_value Mint32 => match a with AP true 0 => AP false 0 | AP false z => if z =? 8 then AD else if existsb (Z.eqb z) ROOTS then AN else AT | _ => AT end
  | By_value _ => AN
  | By_reference | By_copy => a
  | By_nothing => AN end.

(* (address class, value class) *)
Fixpoint ax (L : list ident) (T : tenv) (e : expr) : av * av :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Esizeof _ _ | Ealignof _ _ => (AT, AN)
  | Etempvar x _ => (AT, gt T x)
  | Ecast a _ => (AT, snd (ax L T a))
  | Eunop _ a _ => (AT, AN)
  | Eaddrof a _ => (AT, fst (ax L T a))
  | Ebinop o a b _ => (AT, match o with
      | Oadd | Osub => match snd (ax L T a), psz (typeof a), b with
          | AP g z, Some s, Econst_int n _ => AP g (match o with Oadd => z + s * Int.signed n | _ => z - s * Int.signed n end)
          | AN, _, _ | AD, _, _ => match snd (ax L T b) with AN | AD => AN | _ => AT end
          | _, _, _ => AT end
      | Oor => match snd (ax L T a), PB.kval b with AD, Some n => if Z.land n 4448 =? 0 then AD else AN | _, _ => AN end
      | Oand => match snd (ax L T a) with AD => AD | _ => AN end
      | _ => AN end)
  | Evar x t => let A := if memi x L then AN else if Pos.eqb x mario._gMarioState then AP true 0 else if Pos.eqb x level_update._gMarioStates then AP false 0 else if Pos.eqb x mario._sTerrainSounds then AT else AN in (A, loadc t A)
  | Ederef a t => let A := snd (ax L T a) in (A, loadc t A)
  | Efield a f t => let A := match fst (ax L T a), typeof a with AP false z, Tstruct sn _ => match fo sn f with Some d => AP false (z + d) | None => AT end | AN, _ => AN | _, _ => AT end in (A, loadc t A)
  end.
Definition ae L T e := snd (ax L T e).
Definition al L T e := fst (ax L T e).

Definition RETN : list ident := [].
Fixpoint tstep (L : list ident) (T0 : tenv) (s : statement) (T : tenv) : tenv :=
  match s with
  | Sset x a => PTree.set x (match T ! x with Some b => jn b (ae L T0 a) | None => ae L T0 a end) T
  | Scall (Some x) (Evar f _) _ => PTree.set x (if memi f RETN then match T ! x with Some b => jn b AN | None => AN end else AT) T
  | Scall (Some x) _ _ => PTree.set x AT T
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => tstep L T0 b (tstep L T0 a T)
  | Sswitch _ l => tstepl L T0 l T
  | Slabel _ a => tstep L T0 a T
  | _ => T end
with tstepl L T0 l T := match l with LSnil => T | LScons _ s r => tstepl L T0 r (tstep L T0 s T) end.
Fixpoint iter {A} (n : nat) (f : A -> A) (x : A) := match n with O => x | S k => iter k f (f x) end.
Fixpoint params (ps : list (ident * type)) (l : list av) (T : tenv) : tenv :=
  match ps, l with (x, _) :: r, a :: l' => params r l' (PTree.set x a T) | _, _ => T end.
Definition infer (f : function) (l : list av) : tenv := let T0 := params (fn_params f) l (PTree.empty _) in iter 6 (fun T => tstep (map fst (fn_vars f)) T (fn_body f) T0) T0.

(* reaches a step *)
Definition callees (f : function) : list ident := flat_map (fun s => match s with Scall _ (Evar g _) _ => [g] | _ => [] end) (PB.subs (fn_body f)).
Definition STEPS := [mario_step._perform_ground_step; mario_step._perform_air_step].
Definition reach1 (S : PTree.t unit) : PTree.t unit := PTree.fold (fun acc id f => if existsb (fun g => match S ! g with Some _ => true | None => false end) (callees f) then PTree.set id tt acc else acc) fm S.
Definition SR : PTree.t unit := iter 12 reach1 (fold_right (fun x t => PTree.set x tt t) (PTree.empty _) STEPS).
Definition isS x := match SR ! x with Some _ => true | None => false end.

(* problems, calls, phase out (true: a step was made; false after a statement that cannot end normally) *)
Record res := R { pb : list string; cl : list (ident * bool * list av); ph : bool }.
Definition avs (a : av) : string := match a with AP true _ => "G" | AP false _ => "M" | AN => "n" | AD => "d" | AT => "T" end.
Fixpoint sh (e : expr) : string := match e with
  | Etempvar x _ => nm x | Evar x _ => "@" ++ nm x | Efield a f _ => sh a ++ "." ++ nm f | Ederef a _ => "*(" ++ sh a ++ ")" | Eaddrof a _ => "&" ++ sh a
  | Ecast a _ => sh a | Ebinop _ a b _ => sh a ++ "#" ++ sh b | Eunop _ a _ => "u" ++ sh a | _ => "k" end.
Definition WATCH : list (Z * Z) := [(8,4);(20,4);(112,4);(118,2)].
Definition szc t := match access_mode t with By_value c => size_chunk c | _ => 1000 end.
Definition store_ok (L : list ident) (T : tenv) (l r : expr) : bool :=
  match al L T l with
  | AN => true
  | AP false z => let n := szc (typeof l) in
     if z =? 8 then match ae L T r with AD => true | _ => match PB.kval r with Some 0 => true | _ => false end end
     else forallb (fun w => (z + n <=? fst w) || (fst w + snd w <=? z)) WATCH
       && (negb (existsb (Z.eqb z) ROOTS) || match ae L T r with AN | AD => true | _ => false end)
       && forallb (fun w => (z =? w) || (z + n <=? w) || (w + 4 <=? z)) ROOTS && (0 <=? z)
  | _ => false end.
Fixpoint ck (L : list ident) (T : tenv) (p : bool) (s : statement) : res :=
  match s with
  | Sassign l r => R (if store_ok L T l r then [] else [String.append (sh l) (String.append " := " (String.append (sh r) (avs (ae L T r))))]) [] p
  | Scall _ (Evar g _) l => R (if isS g && p then [String.append "2nd step " (nm g)] else []) [(g, p, map (ae L T) l)] (p || isS g)
  | Scall _ e _ => R [String.append "indirect " (sh e)] [] p
  | Sbuiltin _ _ _ _ => R ["builtin"%string] [] p
  | Ssequence a b => let r1 := ck L T p a in let r2 := ck L T (ph r1) b in R (pb r1 ++ pb r2) (cl r1 ++ cl r2) (ph r2)
  | Sifthenelse _ a b => let r1 := ck L T p a in let r2 := ck L T p b in R (pb r1 ++ pb r2) (cl r1 ++ cl r2) (ph r1 || ph r2)
  | Sloop a b => let r1 := ck L T p a in let r2 := ck L T (ph r1) b in R (pb r1 ++ pb r2 ++ (if ph r2 && negb p then ["step in loop"%string] else [])) (cl r1 ++ cl r2) (ph r2)
  | Sswitch _ l => ckl L T p p l
  | Slabel _ a => ck L T p a
  | _ => R [] [] p end
with ckl L T p0 p l := match l with LSnil => R [] [] p | LScons _ s r => let r1 := ck L T p s in let r2 := ckl L T p0 (if PB.leaves s then p0 else ph r1) r in R (pb r1 ++ pb r2) (cl r1 ++ cl r2) (ph r1 || ph r2) end.
Definition ck1 (c : ident * bool * list av) : option res := let '(f, p, l) := c in match fm ! f with Some fd => Some (ck (map fst (fn_vars fd)) (infer fd l) p (fn_body fd)) | None => None end.

(* handled apart *)
Definition SPEC : list ident := STEPS ++ [mario._mario_get_terrain_sound_addend; mario._play_sound_and_spawn_particles].
Fixpoint alb (a b : list av) := match a, b with [], [] => true | x :: r, y :: s => aveq x y && alb r s | _, _ => false end.
Definition ceq (a b : ident * bool * list av) := let '(f, p, l) := a in let '(g, q, m) := b in Pos.eqb f g && eqb p q && alb l m.
Fixpoint go (n : nat) (todo done : list (ident * bool * list av)) (probs : list (ident * list string)) (ext : list ident) :=
  match n, todo with
  | S k, c :: r => let f := fst (fst c) in
      if existsb (ceq c) done || memi f SPEC then go k r done probs ext else
      match ck1 c with
      | Some x => go k (cl x ++ r) (c :: done) (match pb x with [] => probs | l => (f, l) :: probs end) ext
      | None => go k r done probs (if memi f ext then ext else f :: ext) end
  | _, _ => (List.length todo, List.length done, List.length (nodup Pos.eq_dec (map (fun c => fst (fst c)) done)), map (fun x => (nm (fst x), snd x)) probs, map nm ext) end.
(* the handlers of actions in R_noA *)
Fixpoint arms (on : bool) (l : labeled_statements) : list ident := match l with LSnil => [] | LScons z s r =>
  let o := on || match z with Some a => existsb (Z.eqb a) NoAActions.R_noA_list | None => false end in
  (if o then flat_map (fun s => match s with Scall _ (Evar g _) _ => [g] | _ => [] end) (PB.subs s) else []) ++ arms (if PB.leaves s then false else o) r end.
Definition DISP := [mario._mario_execute_stationary_action; mario._mario_execute_moving_action; mario._mario_execute_airborne_action; mario._mario_execute_submerged_action; mario._mario_execute_cutscene_action; mario._mario_execute_automatic_action; mario._mario_execute_object_action].
Definition HS := flat_map (fun d => match fm ! d with Some f => flat_map (fun s => match s with Sswitch _ l => arms false l | _ => [] end) (PB.subs (fn_body f)) | None => [] end) DISP.
Fixpoint outc (s : statement) : list ident := match s with Scall _ (Evar g _) _ => [g] | Ssequence a b | Sifthenelse _ a b | Sloop a b => outc a ++ outc b | Slabel _ a => outc a | _ => [] end.
Definition ORD := nodup Pos.eq_dec (flat_map (fun d => match fm ! d with Some f => outc (fn_body f) | None => [] end) DISP).
Definition EMA := nodup Pos.eq_dec (filter (fun x => negb (memi x DISP)) (callees mario.f_execute_mario_action)).
Definition census (l : list ident) := let '(todo, _, funcs, probs, ext) := go 4000 (map (fun h => (h, false, [AP false 0])) l) [] [] [] in (todo, funcs, nodup string_dec (map fst probs), ext).
Lemma census_acts : census HS = (0%nat, 255%nat,
  ["common_landing_cancels"; "vec3f_cross"; "vec3f_normalize"; "find_vector_perpendicular_to_plane"; "vec3f_set"; "set_mario_anim_with_accel";
   "set_camera_mode"; "vec3s_set"; "vec3f_copy"; "set_mario_animation"], ["osRecvMesg"; "osPiStartDma"; "osInvalDCache"; "sqrtf"; "load_sequence"])%string.
Proof. vm_compute. reflexivity. Qed.
Definition step_calls := flat_map (fun s => match ck1 (s, false, [AP false 0; AN; AN]) with Some r => cl r | None => [] end) STEPS.
Lemma census_steps : (let '(todo, _, funcs, probs, ext) := go 4000 step_calls [] [] [] in (todo, funcs, nodup string_dec (map fst probs), ext)) =
  (0%nat, 21%nat, ["check_ledge_grab"; "perform_air_quarter_step"; "vec3s_set"; "vec3f_set"; "vec3f_copy"; "perform_ground_quarter_step"], [])%string.
Proof. vm_compute. reflexivity. Qed.
Lemma no_safeb : CensusV2.mem_id mario._sTerrainSounds SpawnInit.non_safeb_syms = false.
Proof. vm_compute. reflexivity. Qed.
(* who can make a step: no call of execute_mario_action but the dispatchers *)
Lemma steps_apart : existsb isS (ORD ++ EMA) = false.
Proof. vm_compute. reflexivity. Qed.
