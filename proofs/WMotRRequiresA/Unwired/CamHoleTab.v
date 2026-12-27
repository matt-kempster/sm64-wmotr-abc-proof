(* ======================================================================= *)
(* CamHoleTab.v -- CamFootKit's walk of the camera's bodies, with the cells *)
(* the camera shares with clause H taken OUT of its footprint: the globals  *)
(* gCutsceneTimer, sCutsceneShot, gRecentCutscene, sObjectCutscene,         *)
(* gTimeStopState and gMarioStates leave FP, and every store into the       *)
(* Camera must stay off its byte 48 (cutscene).  ch_bad is the list of      *)
(* bodies that fail: the writers and their callers.                         *)
(* Soundness: CamHole.v.                                                    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Clight Clightdefs Errors.
From SM64.Generated Require camera object_list_processor level_update.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs Require UcTable CameraModeBody.
Import ListNotations.
Local Open Scope Z_scope.

Definition ch_cells : list ident :=
  [camera._gCutsceneTimer; camera._sCutsceneShot; camera._gRecentCutscene; camera._sObjectCutscene; object_list_processor._gTimeStopState;
   level_update._gMarioStates].
Definition ch_FP : list ident := filter (fun x => negb (mem_idf x ch_cells)) cf_FP.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.
Definition ch_pins : list (ident * fcls) :=
  [($"gCamera", fC cf_SZ); ($"sMarioCamState", fF); ($"sLuigiCamState", fF); ($"gSecondCameraFocus", fN); ($"gMarioState", fA)].
(* the vec leaves write 12 bytes from their first argument: below byte 48
   when 72 bytes of the Camera are left *)
Definition ch_leaf : ftab :=
  map (fun e => let '(fid, (pcs, rc)) := e in (fid, (match pcs with fFC _ :: r => fFC 72 :: r | _ => pcs end, rc)))
    (filter (fun e => negb (Pos.eqb (fst e) ($"set_mario_npc_dialog"))) cf_leaf).
Definition ch_it : fitab := [(CameraModeBody.trans_ty, ([fC cf_SZ; fFC 104; fFC 92], fN))].

Local Close Scope string_scope.
(* ---- the store test ---- *)
Section HOLE.
Variables (ce : composite_env) (FP : list ident) (pins : list (ident * fcls)) (lv : list ident) (tc : ident -> fcls).
Notation flv := (flv ce FP pins lv tc).
Definition ch_off (sty : type) (f : ident) : Z :=
  match sty with
  | Tstruct id _ => match ce ! id with
      | Some co => match field_offset ce f (co_members co) with OK (d, Full) => d | _ => 0 end | None => 0 end
  | _ => 0 end.
Definition ch_whole (a : expr) : bool := match flv a with fC m | fFC m => Z.eqb m cf_SZ | _ => false end.
Definition ch_store (l : expr) : bool :=
  match flv l with
  | fC n | fFC n => Z.leb (60 + chunk_size_of (typeof l)) n
      || match l with Efield a f _ => ch_whole a && Z.leb 49 (ch_off (typeof a) f) | _ => false end
  | _ => true end%bool.
Fixpoint ch_stm (s : statement) : bool :=
  match s with
  | Sassign l _ => ch_store l
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => ch_stm a && ch_stm b
  | Sswitch _ l => ch_ls l
  | Slabel _ a => ch_stm a
  | _ => true end%bool
with ch_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => ch_stm s && ch_ls r end%bool.
End HOLE.
Definition ch_body (ce : composite_env) (tab : ftab) (it : fitab) (s : fsig) (f : Clight.function) : bool :=
  ch_stm ce ch_FP ch_pins (map fst (fn_vars f)) (ftc_of ce ch_FP ch_pins tab it (fst s) f) (fn_body f).
Definition ch_ent (tab : ftab) (e : ident * nat * fsig) : bool :=
  let '(fid, i, s) := e in
  match nth_error lprogs i with
  | Some p => match (prog_defmap p) ! fid with
      | Some (Gfun (Internal f)) => fchk (prog_comp_env p) ch_FP ch_pins tab ch_it s f && ch_body (prog_comp_env p) tab ch_it s f
      | _ => false end
  | None => false end.
Definition ch_tabof (w : list (ident * nat * fsig)) : ftab := (map (fun e => let '(fid, _, s) := e in (fid, s)) w ++ ch_leaf)%list.
(* drop the failing bodies until none fails *)
Fixpoint ch_iter (n : nat) (w : list (ident * nat * fsig)) : list (ident * nat * fsig) * list (list ident) :=
  match n with
  | O => (w, nil)
  | S k => let t := ch_tabof w in let b := filter (fun e => negb (ch_ent t e)) w in
      match b with nil => (w, nil) | _ => let '(w', l) := ch_iter k (filter (ch_ent t) w) in (w', map (fun e => fst (fst e)) b :: l) end
  end.
Eval vm_compute in (map (map Ctypesdefs.string_of_ident) (snd (ch_iter 12 cf_walk))).
