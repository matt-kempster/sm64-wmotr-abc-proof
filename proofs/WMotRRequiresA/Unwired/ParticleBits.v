(* ======================================================================= *)
(* ParticleBits.v -- who sets Mario's particle bits 6 (WATER_SPLASH) and     *)
(* 9 (PLUNGE_BUBBLE), the two rows of sParticleTypes that spawn a script of  *)
(* ObjLists.waves.  By computation over the generated bodies:                *)
(*   pf_census    every function that stores to particleFlags new bits in    *)
(*                WB = 1<<6 | 1<<9, or bits that are not a constant: the     *)
(*                handlers of two actions, and set_swimming_at_surface_      *)
(*                particles, whose bits are its argument                     *)
(*   pf_swim      that argument is 1 << 7 or 1 << 10 at each of its calls    *)
(*   pf_addr      particleFlags' address is taken nowhere                    *)
(*   plunge_acts  the two handlers are called only from the dispatchers'     *)
(*                arms for actions outside NoAActions.R_noA                  *)
(*   wave_rows    the rows of the table whose script is in `waves' are the   *)
(*                ones whose flag meets WB; the other rows' are in           *)
(*                LinkWalk.bset                                              *)
(* This is a census of the C, NOT yet a statement about a run: that the      *)
(* result of execute_mario_action has no bit of WB needs a walk that carries *)
(* the word (bm, 8) through it.                                              *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Integers AST Ctypes Cop Clight.
From SM64.Generated Require mario mario_actions_submerged mario_actions_cutscene object_list_processor.
From SM64.Proofs.WMotRRequiresA Require ObjTable LinkWalk NoAActions.
From SM64.Proofs.WMotRRequiresA.Unwired Require ObjLists.
Import ListNotations.
Local Open Scope Z_scope.
Module OLP := object_list_processor.
Module SUB := mario_actions_submerged.
Module CUT := mario_actions_cutscene.

(* the bits of bhvWaterSplash's and bhvPlungeBubble's rows *)
Definition WB : Z := Z.lor (Z.shiftl 1 6) (Z.shiftl 1 9).
Definition PF : ident := mario._particleFlags.
Definition fmem (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.

(* ---- 1. the bits a store can add ---- *)
Fixpoint kval (e : expr) : option Z :=
  match e with
  | Econst_int n _ => Some (Int.unsigned n)
  | Ebinop Oshl a b _ => match kval a, kval b with Some x, Some y => Some (Int.unsigned (Int.repr (Z.shiftl x y))) | _, _ => None end
  | Ebinop Oor a b _ => match kval a, kval b with Some x, Some y => Some (Z.lor x y) | _, _ => None end
  | _ => None end.
(* t | bits, t & anything, or a constant; t is a temporary that holds the old word *)
Definition adds (e : expr) : option Z :=
  match e with
  | Ebinop Oor (Etempvar _ _) b _ => kval b
  | Ebinop Oand (Etempvar _ _) _ _ => Some 0
  | _ => kval e end.
Definition bad (e : expr) : bool := match adds e with Some b => negb (Z.land b WB =? 0) | None => true end.

(* ---- 2. every statement, every expression ---- *)
Fixpoint subs (s : statement) : list statement :=
  s :: match s with
       | Ssequence a b => subs a ++ subs b
       | Sifthenelse _ a b => subs a ++ subs b
       | Sloop a b => subs a ++ subs b
       | Sswitch _ l => subs_l l
       | Slabel _ a => subs a
       | _ => [] end
with subs_l (l : labeled_statements) : list statement :=
  match l with LSnil => [] | LScons _ s r => subs s ++ subs_l r end.
Definition is_pf (e : expr) : bool := match e with Efield _ f _ => Pos.eqb f PF | _ => false end.
Definition bad_st (s : statement) : bool := match s with Sassign l r => is_pf l && bad r | _ => false end.
(* particleFlags under an address-of *)
Fixpoint has_pf (e : expr) : bool :=
  match e with
  | Efield a f _ => Pos.eqb f PF || has_pf a
  | Ederef a _ | Eunop _ a _ | Ecast a _ | Eaddrof a _ => has_pf a
  | Ebinop _ a b _ => has_pf a || has_pf b
  | _ => false end.
Fixpoint adr_pf (e : expr) : bool :=
  match e with
  | Eaddrof a _ => has_pf a
  | Efield a _ _ | Ederef a _ | Eunop _ a _ | Ecast a _ => adr_pf a
  | Ebinop _ a b _ => adr_pf a || adr_pf b
  | _ => false end.
Definition st_es (s : statement) : list expr :=
  match s with
  | Sassign a b => [a; b] | Sset _ a => [a] | Scall _ f l => f :: l | Sbuiltin _ _ _ l => l
  | Sifthenelse a _ _ => [a] | Sreturn (Some a) => [a] | Sswitch a _ => [a] | _ => [] end.

Definition funs : list (ident * function) :=
  flat_map (fun p : Clight.program => flat_map (fun d : ident * globdef Clight.fundef type => match d with (id, Gfun (Internal f)) => [(id, f)] | _ => [] end) (prog_defs p)) ObjTable.lprogs.
Definition names (t : statement -> bool) : list ident := map fst (filter (fun x : ident * function => existsb t (subs (fn_body (snd x)))) funs).

Lemma pf_census : names bad_st = [CUT._act_fall_after_star_grab; SUB._set_swimming_at_surface_particles; SUB._act_water_plunge].
Proof. vm_compute. reflexivity. Qed.
Lemma pf_addr : names (fun s => existsb adr_pf (st_es s)) = [].
Proof. vm_compute. reflexivity. Qed.

(* ---- 3. the one store of a parameter ---- *)
(* a use of f that is not the called function of a call with a good last argument *)
Fixpoint uses (f : ident) (e : expr) : bool :=
  match e with
  | Evar x _ => Pos.eqb x f
  | Efield a _ _ | Ederef a _ | Eunop _ a _ | Ecast a _ | Eaddrof a _ => uses f a
  | Ebinop _ a b _ => uses f a || uses f b
  | _ => false end.
Definition SWM : ident := SUB._set_swimming_at_surface_particles.
Definition swim_bad (s : statement) : bool :=
  match s with
  | Scall _ (Evar g _) l => existsb (uses SWM) l || (Pos.eqb g SWM && match l with [_; a] => match kval a with Some b => negb (Z.land b WB =? 0) | None => true end | _ => true end)
  | _ => existsb (uses SWM) (st_es s) end.
Lemma pf_swim : names swim_bad = [].
Proof. vm_compute. reflexivity. Qed.
(* the store in it is of its parameter, which it never sets *)
Lemma swim_param : filter bad_st (subs (fn_body SUB.f_set_swimming_at_surface_particles))
    = filter (fun s => match s with Sassign l (Ebinop Oor (Etempvar _ _) (Etempvar x _) _) => is_pf l && Pos.eqb x SUB._particleFlag | _ => false end) (subs (fn_body SUB.f_set_swimming_at_surface_particles))
  /\ existsb (fun s => match s with Sset x _ | Scall (Some x) _ _ | Sbuiltin (Some x) _ _ _ => Pos.eqb x SUB._particleFlag | _ => false end) (subs (fn_body SUB.f_set_swimming_at_surface_particles)) = false.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- 4. the two handlers ---- *)
Definition HB : list ident := [CUT._act_fall_after_star_grab; SUB._act_water_plunge].
Definition uses_h (s : statement) : bool := existsb (fun e => existsb (fun f => uses f e) HB) (st_es s).
Lemma hb_users : names uses_h = [CUT._mario_execute_cutscene_action; SUB._mario_execute_submerged_action].
Proof. vm_compute. reflexivity. Qed.
Fixpoint leaves (s : statement) : bool :=
  match s with Sbreak | Sreturn _ => true | Ssequence a b => leaves a || leaves b | _ => false end.
(* the labels whose run can enter an arm that uses one of them; None: the default, or an arm before it that falls through *)
Fixpoint arms (pend : list (option Z)) (l : labeled_statements) : list (option Z) :=
  match l with
  | LSnil => []
  | LScons z s r => let p := z :: pend in (if existsb uses_h (subs s) then p else []) ++ arms (if leaves s then [] else p) r end.
Definition arms_of (f : function) : list (option Z) := flat_map (fun s => match s with Sswitch _ l => arms [] l | _ => [] end) (subs (fn_body f)).
(* and no use of them outside a switch *)
Fixpoint out_sw (s : statement) : bool :=
  match s with
  | Sswitch _ _ => false
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => out_sw a || out_sw b
  | Slabel _ a => out_sw a
  | _ => uses_h s end.
Definition not_noA (z : option Z) : bool := match z with Some a => negb (existsb (Z.eqb a) NoAActions.R_noA_list) | None => false end.
Lemma plunge_acts :
  forallb not_noA (arms_of CUT.f_mario_execute_cutscene_action ++ arms_of SUB.f_mario_execute_submerged_action) = true
  /\ out_sw (fn_body CUT.f_mario_execute_cutscene_action) = false /\ out_sw (fn_body SUB.f_mario_execute_submerged_action) = false
  /\ List.length (arms_of CUT.f_mario_execute_cutscene_action) = 1%nat /\ List.length (arms_of SUB.f_mario_execute_submerged_action) = 1%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ---- 5. the table ---- *)
(* (particleFlag, script) of each row *)
Fixpoint rows (l : list init_data) : list (Z * ident) :=
  match l with
  | Init_int32 f :: Init_int32 _ :: Init_int8 _ :: Init_space _ :: Init_addrof s _ :: r => (Int.unsigned f, s) :: rows r
  | _ => [] end.
Definition TAB : list (Z * ident) := rows (gvar_init OLP.v_sParticleTypes).
Lemma wave_rows : List.length TAB = 18%nat
  /\ map snd (filter (fun r => negb (Z.land (fst r) WB =? 0)) TAB) = [object_list_processor._bhvWaterSplash; object_list_processor._bhvPlungeBubble]
  /\ forallb (fun r => Bool.eqb (negb (Z.land (fst r) WB =? 0)) (ObjLists.mem_i (snd r) ObjLists.waves)) TAB = true
  /\ forallb (fun r => negb (Z.land (fst r) WB =? 0) || fmem (snd r) LinkWalk.bset) TAB = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
