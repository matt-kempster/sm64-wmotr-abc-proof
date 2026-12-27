(* ======================================================================= *)
(* CamStatTab.v -- which values get_cutscene_from_mario_status can return:   *)
(* a walk over what is assigned to a set D of temporaries.  A value is a    *)
(* literal of CLIST, a cell of sDanceCutsceneTable, another temporary of D,  *)
(* or the result of the two functions it calls (same walk).  The walked      *)
(* statements store nothing.                                                *)
(* Soundness: CamStat.v.                                                    *)
(* ======================================================================= *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib Maps AST Integers Ctypes Clight Clightdefs Errors.
From SM64.Generated Require camera.
From SM64.Proofs.WMotRRequiresA Require Import CamFootKit CamFootTable CamFootInst ObjTable.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import CamFlag CamHoleTab CamEffTab CamKnowTab.
Import ListNotations.
Local Open Scope Z_scope.

Definition DTAB : ident := camera._sDanceCutsceneTable.
(* the dance table's bytes, then the literals *)
Definition DVALS : list Z := [165; 143; 166; 167; 175; 0; 0; 0; 0; 1].
Definition CLIST : list Z := DVALS ++ [130; 131; 133; 134; 135; 139; 140; 141; 142; 149; 151; 152; 153; 154; 155; 156; 157; 158; 159; 160; 169; 170; 172; 174; 177; 178].
Definition inl (n : int) : bool := existsb (Z.eqb (Int.unsigned n)) CLIST.
Definition small (t : type) : bool := proj_sumbool (type_eq t tuchar) || proj_sumbool (type_eq t tshort) || proj_sumbool (type_eq t tint).
Section PW.
Variable D : ident -> bool.
Fixpoint aok (a : expr) : bool :=
  match a with
  | Econst_int n _ => inl n
  | Etempvar t _ => D t
  | Ecast b ty => aok b && ity (typeof b) && small ty
  | Ederef (Ebinop Cop.Oadd (Evar T (Tarray ta _ _)) (Etempvar _ tb) _) ty => Pos.eqb T DTAB && proj_sumbool (type_eq ta tuchar) && proj_sumbool (type_eq tb tuchar) && proj_sumbool (type_eq ty tuchar)
  | _ => false end.
Definition karg (a : expr) : bool := match a with Econst_int n ty => inl n && proj_sumbool (type_eq ty tint) | _ => false end.
Definition cok (a : expr) (al : list expr) : bool :=
  match a with Evar g (Tfunction _ _ _) => Pos.eqb g camera._determine_dance_cutscene || Pos.eqb g camera._open_door_cutscene && forallb karg al | _ => false end.
Fixpoint pw (s : statement) : bool :=
  match s with
  | Sset t a => negb (D t) || aok a
  | Scall _ a al => cok a al
  | Ssequence a b | Sifthenelse _ a b => pw a && pw b
  | Sswitch _ l => pw_ls l
  | Sreturn (Some a) => aok a && ity (typeof a)
  | Sskip | Sbreak | Sreturn None => true
  | _ => false end
with pw_ls (l : labeled_statements) : bool := match l with LSnil => true | LScons _ s r => pw s && pw_ls r end.
End PW.
Definition mD (D : list ident) (t : ident) : bool := mem_idf t D.
Definition D_open : list ident := [camera._pullResult; camera._pushResult; camera._result].
Definition D_dance : list ident := [camera._cutscene; camera._t'1].
(* get_cutscene_from_mario_status, cut at its own shape: read c->cutscene;
   if 0, read and clear the object's, then g_rest; then the door status and
   the return *)
Definition g_parts : option (statement * expr * statement * statement * statement * statement) :=
  match fn_body camera.f_get_cutscene_from_mario_status with
  | Ssequence p (Ssequence (Sifthenelse c (Ssequence q (Ssequence z r)) Sskip) w) => Some (p, c, q, z, r, w) | _ => None end.
(* _cutscene and the temporaries that hold a call's result *)
Fixpoint cres (s : statement) : list ident :=
  match s with Scall (Some t) _ _ => [t] | Ssequence a b | Sifthenelse _ a b => cres a ++ cres b | Sswitch _ l => cres_ls l | _ => [] end
with cres_ls (l : labeled_statements) : list ident := match l with LSnil => [] | LScons _ s r => cres s ++ cres_ls r end.
Definition D_get : list ident := camera._cutscene :: match g_parts with Some (_, _, _, _, r, _) => cres r | None => [] end.
Lemma pw_open : pw (mD D_open) (fn_body camera.f_open_door_cutscene) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pw_dance : pw (mD D_dance) (fn_body camera.f_determine_dance_cutscene) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pw_get : match g_parts with Some (_, _, _, _, r, _) => pw (mD D_get) r | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* none of them stops time, is the cap switch's, or one of FfWorld.cut_w's two *)
Lemma clist_ok : forallb (fun n => negb (existsb (Z.eqb n) [162; 163; 171; 161; 144; 168; 150])) CLIST = true.
Proof. vm_compute. reflexivity. Qed.
