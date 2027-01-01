(* Copy of DryActCk.v with the bit of PARTICLE_FIRE added to the mask (4448 -> 6496); delete it when DryActCk.v's own mask has the bit. *)
(* FireActCk.v -- FireCk's checker for the action handlers: the protected cells W are a parameter, sTerrainSounds is a protected block, *)
(* and calls through common_landing_cancels' function pointer are followed.  FireActSound.v: it is sound. *)
(* A value has a class (av): where it points if it is a pointer.  A function is checked for the classes of its arguments. *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Memdata Coqlib Maps Integers AST Ctypes Cop Clight Ctypesdefs.
From SM64.Generated Require camera mario mario_step interaction level_update mario_actions_moving.
From SM64.Proofs.WMotRRequiresA Require LsContract ObjTable NoAActions ParticleBits FrameSplit.
From SM64.Proofs.WMotRRequiresA Require Import AnimData.
From SM64.Proofs Require CensusV2 SpawnInit.
From SM64.Proofs.WMotRRequiresA Require DryProbe.
Import ListNotations.
Local Open Scope Z_scope.
Module D := DryProbe.
Notation memi := D.memi.
(* the body of a function: the first unit that defines it *)
Definition maps : list (PTree.t (globdef Clight.fundef type)) := map (fun p : Clight.program => prog_defmap p) ObjTable.lprogs.
Fixpoint ffd (l : list (PTree.t (globdef Clight.fundef type))) (f : ident) : option function := match l with [] => None | M :: r => match M ! f with Some (Gfun (Internal fn)) => Some fn | _ => ffd r f end end.
Definition fbody (f : ident) : option function := ffd maps f.

Inductive av :=
  | AP (z : Z)     (* Mario's state, byte z *)
  | AB (z : Z)     (* gMarioAnimsBuf, byte z *)
  | AG             (* gMarioState *)
  | AN             (* no pointer *)
  | AD             (* a number without the bits WAT *)
  | AS             (* a block of SafeB, not sTerrainSounds *)
  | AO             (* AS, and neither the area's block nor sMarioCamState (the object pool, a body state, a camera state) *)
  | AE (z : Z)     (* what m->area points to, byte z *)
  | AF (z : Z)     (* what gMarioAnimsBuf.bufTarget points to, byte z *)
  | AU             (* a block of SafeB *)
  | AQ             (* an audio block (LsContract.ls_ids) *)
  | AI (x : ident) (* what global x holds: a block of SafeB if x is one *)
  | AH             (* none of: Mario's state, gMarioState, gMarioAnimsBuf, gGlobalTimer, an audio block, a block of SafeB *)
  | AX             (* AS or AH *)
  | AT.            (* anything *)
Definition aveq (a b : av) : bool := match a, b with AP z, AP y | AB z, AB y | AE z, AE y | AF z, AF y => z =? y | AI x, AI y => Pos.eqb x y | AQ, AQ | AG, AG | AN, AN | AD, AD | AS, AS | AO, AO | AU, AU | AH, AH | AX, AX | AT, AT => true | _, _ => false end.
Definition le_av (a b : av) : bool := aveq a b || match a, b with _, AT => true | AD, _ => true | AN, _ => true | (AS | AO | AE _ | AF _ | AH), AX => true | (AO | AE _ | AF _), AS => true | (AS | AO | AE _ | AF _), AU => true | _, _ => false end && negb (aveq b AD).
Definition dn (a : av) : av := match a with AO | AE _ | AF _ => AS | _ => a end.
Definition jn (a b : av) : av := if le_av a b then b else if le_av b a then a else match dn a, dn b with AS, AS => AS | AS, AU | AU, AS | AU, AU => AU | AS, AH | AH, AS => AX | _, _ => AT end.
Definition tenv := PTree.t av.
Definition gt (T : tenv) x := match T ! x with Some a => a | None => AN end.
Definition SROOTS : list Z := [120;124;128;132;136;144;148;152].   (* CensusV2.chase_root_fields *)
Definition fo sn f := match FrameSplit.mario_fo sn f with Some (z, Full) => Some z | _ => None end.
Definition SAFE : list ident := mario_actions_moving._sFloorAlignMatrix :: CensusV2.safe_ptr_syms ++ SpawnInit.bhv_data_syms.
Definition STAB : PTree.t av := fold_right (fun x t => PTree.set x AQ t) (fold_right (fun x t => PTree.set x AS t) (fold_right (fun x t => PTree.set x AH t) (PTree.empty _) SpawnInit.non_safeb_syms) SAFE) LsContract.ls_ids.
Definition gcls (x : ident) : av :=
  if Pos.eqb x mario._gMarioState then AG else if Pos.eqb x level_update._gMarioStates then AP 0 else if Pos.eqb x mario._gMarioAnimsBuf then AB 0 else if Pos.eqb x interaction._gGlobalTimer then AT else if Pos.eqb x mario._sTerrainSounds then AT
  else match STAB ! x with Some a => a | None => AX end.
Definition is32 (t : type) : bool := match t with Tint I32 _ _ => true | _ => false end.
Definition blk (a : av) : av := match a with AP _ | AG | AB _ => AT | AE _ | AF _ => AS | AD => AN | _ => a end.   (* after pointer arithmetic *)
Definition small (t : type) : bool := match t with Tint I8 _ _ | Tint I16 _ _ | Tfloat _ _ | Tlong _ _ => true | _ => false end.
Definition asty (t : type) (a : av) : av := if small t then AN else match a with AD => AN | _ => a end.   (* after a cast to t *)
Definition weak (a : av) : av := match a with AD => AN | _ => a end.
Fixpoint flat (t : type) : bool := match t with Tint _ _ _ | Tfloat _ _ | Tlong _ _ | Tpointer _ _ => true | Tarray t _ _ => flat t | _ => false end.
Definition psz (t : type) : option Z := match t with Tpointer t' _ | Tarray t' _ _ => if flat t' then Some (sizeof (PTree.empty _) t') else None | _ => None end.
Definition loadc (t : type) (a : av) : av :=
  match access_mode t with
  | By_value Mint32 => match a with
      | AG => AP 0 | AS | AO | AU | AF _ => AU
      | AE z => if z =? 36 then AS else AU
      | AP z => if z =? 8 then AD else if z =? 144 then AE 0 else if existsb (Z.eqb z) SROOTS then AO else if z =? 160 then AB 0 else AT
      | AB z => if z =? 8 then AF 0 else AT
      | _ => AT end
  | By_value _ | By_nothing => AN
  | By_reference | By_copy => a end.
Definition dryn (n : Z) : bool := Z.land n 6496 =? 0.

(* sMarioCamState points to gPlayerCameraState (FfWorld.cam_pins) *)
Definition glc (x : ident) (A a : av) : av := match A with AX => match a with AT => AI x | _ => a end | AS => if Pos.eqb x camera._sMarioCamState then match a with AU => AS | _ => a end else a | _ => a end.

(* (class of the address, class of the value) *)
Fixpoint ax (L : list ident) (T : tenv) (e : expr) : av * av :=
  match e with
  | Econst_int n _ => (AT, if dryn (Int.unsigned n) then AD else AN)
  | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Esizeof _ _ | Ealignof _ _ => (AT, AN)
  | Etempvar x _ => (AT, gt T x)
  | Ecast a t => (AT, if is32 t && is32 (typeof a) then snd (ax L T a) else asty t (snd (ax L T a)))
  | Eunop _ a _ => (AT, AN)
  | Eaddrof a _ => (AT, fst (ax L T a))
  | Ebinop o a b _ => (AT, let A := snd (ax L T a) in let B := snd (ax L T b) in match o with
      | Oadd => match A, psz (typeof a), b with
          | AP z, Some s, Econst_int n (Tint I32 Signed _) => AP (z + s * Int.signed n)
          | _, _, _ => jn (blk A) (blk B) end
      | Osub => blk A
      | Oor => if is32 (typeof a) && is32 (typeof b) then match A, B with AD, AD => AD | _, _ => AN end else AN
      | Oand => if is32 (typeof a) && is32 (typeof b) then match A, B with AD, _ | _, AD => AD | _, _ => AN end else AN
      | Oshl => match a, b with Econst_int x (Tint I32 _ _), Econst_int y (Tint I32 _ _) => if dryn (Int.unsigned (Int.shl x y)) then AD else AN | _, _ => AN end
      | _ => AN end)
  | Evar x t => let A := if memi x L then AH else gcls x in (A, if negb (memi x L) && Pos.eqb x interaction._gGlobalTimer && match access_mode t with By_value _ => true | _ => false end then AN else glc x A (loadc t A))
  | Ederef a t => let A := snd (ax L T a) in (A, loadc t A)
  | Efield a f t =>
      let d := match typeof a with Tstruct sn _ => fo sn f | _ => None end in
      let A := match snd (ax L T a) with
        | AP z => match d with Some d => AP (z + d) | None => AT end
        | AB z => match d with Some d => AB (z + d) | None => AT end
        | AE z => match d with Some d => AE (z + d) | None => AS end
        | AF z => match d with Some d => AF (z + d) | None => AS end
        | AG => AT | AN | AD => AT | A => A end in (A, loadc t A)
  end.
Definition ae L T e := snd (ax L T e).
Definition al L T e := fst (ax L T e).

(* NULL passed for a pointer counts as a pointer to SafeB *)
Definition wid (t : type) (a : av) : av := match t, a with Tpointer _ _, (AN | AD) => AO | _, _ => a end.
Definition isfun (t : type) : bool := match t with Tfunction _ _ _ => true | _ => false end.
(* an indirect call: by its type, the functions of that type (every unit) *)
Definition ofty (t : type) : list ident := nodup Pos.eq_dec (flat_map (fun M => flat_map (fun x => match snd x with Gfun fd => if type_eq (type_of_fundef fd) t then [fst x] else [] | _ => [] end) (PTree.elements M)) maps).
Definition CAMTY : type := Tfunction (tptr (Tstruct camera._Camera noattr) :: tptr tfloat :: tptr tfloat :: nil) tint cc_default.
Definition INTTY : type := Tfunction (tptr (Tstruct mario._MarioState noattr) :: tuint :: tptr (Tstruct mario._Object noattr) :: nil) tuint cc_default.
Definition CAMF : list ident := Eval vm_compute in ofty CAMTY.
Definition INTF : list ident := Eval vm_compute in ofty INTTY.
Definition ACTTY : type := Tfunction (tptr (Tstruct mario._MarioState noattr) :: tuint :: tuint :: nil) tint cc_default.
Definition ACTF : list ident := Eval vm_compute in ofty ACTTY.
Definition IND (t : type) : list ident := if type_eq t CAMTY then CAMF else if type_eq t INTTY then INTF else if type_eq t ACTTY then ACTF else [].
Definition fty (t : type) : type := match t with Tpointer u _ => u | _ => t end.
Section CK.
Variable W : list (Z * Z).
Variable RT : ident -> list av -> av.   (* the class of a function's result *)
Definition args (L : list ident) (T : tenv) (g : expr) (l : list expr) : list av :=
  match fty (typeof g) with Tfunction ts _ _ => map (fun x => wid (fst x) (asty (fst x) (ae L T (snd x)))) (combine ts l) | _ => map (fun _ => AT) l end.
Definition fun_cls L T (e : expr) l : av := match typeof e with Tfunction _ t _ => if small t then AN else weak (match e with Evar f _ => RT f (args L T e l) | _ => AT end) | _ => AT end.
Definition up x a (T : tenv) : tenv := PTree.set x (match T ! x with Some b => jn b a | None => a end) T.
Fixpoint tstep (L : list ident) (T0 : tenv) (s : statement) (T : tenv) : tenv :=
  match s with
  | Sset x a => up x (ae L T0 a) T
  | Scall (Some x) e l => up x (fun_cls L T0 e l) T
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => tstep L T0 b (tstep L T0 a T)
  | Sswitch _ l => tstepl L T0 l T
  | Slabel _ a => tstep L T0 a T
  | _ => T end
with tstepl L T0 l T := match l with LSnil => T | LScons _ s r => tstepl L T0 r (tstep L T0 s T) end.
Definition infer (f : function) (l : list av) : tenv :=
  let T0 := fold_left (fun T x => PTree.set (fst (fst x)) (snd x) T) (combine (fn_params f) l) (PTree.empty _) in
  D.iter 4 (fun T => tstep (map fst (fn_vars f)) T (fn_body f) T0) T0.
Definition szc t := match access_mode t with By_value c => size_chunk c | _ => 1000 end.
Definition safe (a : av) := match a with AN | AD | AS | AO | AE _ | AF _ => true | _ => false end.
Definition safeU (a : av) := match a with AU => true | _ => safe a end.
Definition rootv (a : av) := match a with AN | AD | AO => true | _ => false end.
Definition W0 : list (Z * Z) := [(8,4);(20,4);(104,4);(112,4);(118,2);(160,4)].
Definition W1 : list (Z * Z) := [(8,4);(118,2);(160,4)].   (* inside a step *)
Definition npc (a : av) := match a with AN | AD => true | _ => false end.
Definition same (L : list ident) (l : expr) (a : av) : bool := match l with Evar x _ => match a with AI y => negb (memi x L) && Pos.eqb x y | _ => false end | _ => false end.
Definition store_ok (L : list ident) (T : tenv) (l r : expr) : bool :=
  match access_mode (typeof l) with By_value _ =>
  match al L T l with
  | AH => true
  | AS | AE _ => safe (asty (typeof l) (ae L T r))
  | AO => safeU (asty (typeof l) (ae L T r))
  | AF z => (0 <=? z) && (z + szc (typeof l) <=? BUFSZ) && safeU (asty (typeof l) (ae L T r))
  | AX => safe (asty (typeof l) (ae L T r)) || same L l (asty (typeof l) (ae L T r))
  | AQ => npc (asty (typeof l) (ae L T r))
  | AP z => let n := szc (typeof l) in
     if z =? 8 then is32 (typeof l) && is32 (typeof r) && match ae L T r with AD => true | _ => false end
     else forallb (fun w => (z + n <=? fst w) || (fst w + snd w <=? z)) W
       && (negb (existsb (Z.eqb z) SROOTS) || negb (z =? 144) && rootv (asty (typeof l) (ae L T r)))
       && forallb (fun w => (z =? w) || (z + n <=? w) || (w + 4 <=? z)) SROOTS && (0 <=? z) && (z + n <=? 200)
  | AB z => let n := szc (typeof l) in (0 <=? z) && ((z + n <=? 8) || (12 <=? z)) && (z + n <=? 200)
  | _ => false end | _ => false end.
Definition avs (a : av) : string := match a with AP _ => "M" | AB _ => "B" | AG => "G" | AN => "n" | AD => "d" | AS => "S" | AO => "O" | AU => "U" | AE _ => "E" | AF _ => "F" | AH => "H" | AQ => "Q" | AI _ => "I" | AX => "X" | AT => "T" end.
Record res := R { pb : list string; cl : list (ident * list av) }.
Definition app r1 r2 := R (pb r1 ++ pb r2) (cl r1 ++ cl r2).
Definition chkb (b : bool) (s : string) := if b then [] else [s].
Variable ret : av.   (* the class of the result of the function being checked *)
(* the quarter steps' `floor = &gWaterSurfacePseudoFloor; floor->originOffset = x;' *)
Definition psd (L : list ident) (T : tenv) (a b : statement) : bool :=
  match a, b with
  | Sassign (Evar f (Tpointer _ _)) (Eaddrof (Evar g _) (Tpointer _ _)), Ssequence (Sset t (Evar f' (Tpointer _ _))) (Sassign (Efield (Ederef (Etempvar t' _) (Tstruct _ _)) _ (Tfloat F32 _)) (Etempvar _ (Tfloat _ _))) =>
      Pos.eqb f f' && Pos.eqb t t' && memi f L && negb (memi g L) && match gcls g with AH | AX => true | _ => false end && aveq (gt T t) AT
  | _, _ => false end.
Fixpoint ck (L : list ident) (T : tenv) (s : statement) : res :=
  match s with
  | Sset x a => R (chkb (le_av (ae L T a) (gt T x)) ("temp " ++ D.nm x)) []
  | Sassign l r => R (chkb (store_ok L T l r) (D.sh l ++ avs (al L T l) ++ " := " ++ D.sh r ++ avs (ae L T r))) []
  | Scall o (Evar g _ as e) l => R (chkb (negb (memi g L) && isfun (typeof e) && match o with Some x => le_av (fun_cls L T e l) (gt T x) | None => true end) ("temp of " ++ D.nm g)) [(g, args L T e l)]
  | Scall o e l => R (chkb (match IND (fty (typeof e)) with [] => false | _ => true end && match o with Some x => aveq (gt T x) AT | None => true end) ("indirect " ++ D.sh e)) (map (fun g => (g, args L T e l)) (IND (fty (typeof e))))
  | Sbuiltin _ _ _ _ => R ["builtin"%string] []
  | Ssequence a b => if psd L T a b then R [] [] else app (ck L T a) (ck L T b)
  | Sifthenelse _ a b | Sloop a b => app (ck L T a) (ck L T b)
  | Sswitch _ l => ckl L T l
  | Slabel _ a => ck L T a
  | Sreturn (Some e) => R (chkb (le_av (ae L T e) ret) "return") []
  | _ => R [] [] end
with ckl L T l := match l with LSnil => R [] [] | LScons _ s r => app (ck L T s) (ckl L T r) end.
End CK.
Fixpoint les (T : tenv) (ps : list (ident * type)) (l : list av) : bool := match ps, l with [], [] => true | p :: ps, a :: l => le_av a (gt T (fst p)) && les T ps l | _, _ => false end.
Section GO.
Variable W : list (Z * Z).
Variable RT : ident -> list av -> av.
Definition ckf (f : function) (l : list av) (r : av) : res :=
  let T := infer RT f l in let x := ck W RT r (map fst (fn_vars f)) T (fn_body f) in R (chkb (les T (fn_params f) l) "params" ++ pb x) (cl x).
Definition ck1 (c : ident * list av) : option res := match fbody (fst c) with Some fd => Some (ckf fd (snd c) (RT (fst c) (snd c))) | None => None end.
Fixpoint alb (a b : list av) := match a, b with [], [] => true | x :: r, y :: s => aveq x y && alb r s | _, _ => false end.
Definition ceq (a b : ident * list av) := Pos.eqb (fst a) (fst b) && alb (snd a) (snd b).
Variable SPEC : list ident.
Fixpoint go (n : nat) (todo : list (ident * list av)) (done : list (ident * list av)) (probs : list (ident * list av * list string)) (ext : list (ident * list av)) :=
  match n, todo with
  | S k, c :: r =>
      if existsb (ceq c) done then go k r done probs ext else
      if memi (fst c) SPEC then go k r (c :: done) probs (c :: ext) else
      match ck1 c with
      | Some x => go k (cl x ++ r) (c :: done) (match pb x with [] => probs | l => (c, l) :: probs end) ext
      | None => go k r (c :: done) probs (c :: ext) end
  | _, _ => (todo, done, probs, ext) end.
Definition show n l := let '(todo, done, probs, ext) := go n l [] [] [] in
  (List.length todo, List.length done, map (fun x => (D.nm (fst (fst x)), String.concat "" (map avs (snd (fst x))), snd x)) probs, map (fun x => (D.nm (fst x), String.concat "" (map avs (snd x)))) ext).
End GO.
Definition SP : list ident := map ident_of_string ["vec3f_set"; "vec3s_set"; "vec3f_copy"; "vec3f_add"; "vec3f_cross"; "vec3f_normalize"; "find_vector_perpendicular_to_plane";
  "play_sound_and_spawn_particles"; "load_sequence"; "vec3s_copy"]%string.
(* the class of a result, checked at each Sreturn; AT for what is not checked *)
Definition RAT : list ident := SP ++ map ident_of_string ["save_file_get_flags"; "set_mario_action_cutscene"; "set_mario_action_submerged"; "set_mario_action_airborne"; "set_mario_action_moving"; "approach_s32";
  "area_get_warp_node"; "resolve_and_return_wall_collisions"; "determine_knockback_action"; "take_damage_from_interact_object"; "update_and_return_cap_flags"; "common_landing_cancels"]%string.
Definition RAU : list ident := map ident_of_string ["virtual_to_segmented"; "find_ceil_from_list"; "find_floor_from_list"]%string.
Definition RET (f : ident) (l : list av) : av := if memi f RAT then AT else if Pos.eqb f (ident_of_string "segmented_to_virtual") then hd AT l else
  match fbody f with Some fd => match fn_return fd with Tint _ _ _ => AN | Tpointer _ _ => if memi f RAU then AU else AS | _ => AT end | None => AT end.
Definition HI := nodup Pos.eq_dec (flat_map (fun d => match d with Init_addrof f _ => [f] | _ => [] end) (gvar_init interaction.v_sInteractionHandlers)).

Definition cHI := map (fun h => (h, [AP 0; AN; AO])) HI.
Definition cHS := map (fun h => (h, [AP 0])) D.HS.

(* a run makes at most this many calls of ONE *)
Section CNT.
Variable ONE : list ident.
Fixpoint cnt (s : statement) : nat :=
  match s with
  | Scall _ (Evar g _) _ => if memi g ONE then 1 else 0
  | Ssequence a b => cnt a + cnt b
  | Sloop a b => match cnt a + cnt b with O => O | _ => 99 end
  | Sifthenelse _ a b => Nat.max (cnt a) (cnt b)
  | Sswitch _ l => cntl l
  | Slabel _ a => cnt a
  | _ => 0 end%nat
with cntl l : nat := match l with LSnil => 0 | LScons _ s r => cnt s + cntl r end%nat.
End CNT.
