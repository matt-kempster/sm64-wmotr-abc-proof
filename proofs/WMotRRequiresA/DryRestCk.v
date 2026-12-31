(* DryRestCk.v -- the walks of update_mario_inputs that DryRestIn uses, computed once on the link of the twelve units. *)
From Coq Require Import ZArith List Bool.
From compcert Require Import Coqlib Maps AST Integers Globalenvs Ctypes Cop Clight Ctypesdefs.
From SM64.Generated Require mario.
From SM64.Proofs Require Import MarioModel.LinkedTwelve Interp.LinkGenv WMotRRequiresA.AirXc WMotRRequiresA.FpWalk WMotRRequiresA.UmiFoot WMotRRequiresA.GeoFoot.
Import ListNotations.
Local Open Scope Z_scope.
Module M := mario.

Definition p1 : list (Z * Z) := [(2, 2); (164, 4); (4, 4)].
Definition e_pf : expr := mf M._particleFlags tuint.
Definition e_ts : expr := mf M._terrainSoundAddend tuint.
Definition gg : list (Z * Z) := [(2, 2); (116, 2)].
Lemma u0_eq : upc 0 = Sassign e_pf (Econst_int (Int.repr 0) tint).
Proof. reflexivity. Qed.
Definition t9 : ident := match gpc 9 with Ssequence (Scall (Some t) _ _) _ => t | _ => 1%positive end.
Lemma g9_eq : gpc 9 = Ssequence (Scall (Some t9) (Evar M._mario_get_terrain_sound_addend (Tfunction [tptr tMS] tuint cc_default)) [em]) (Sassign e_ts (Etempvar t9 tuint)).
Proof. reflexivity. Qed.
Lemma t9_m : t9 <> M._m.
Proof. intros H. vm_compute in H. discriminate H. Qed.
Definition in_walks (ge : genv) : bool :=
  forallb (fpx_chk ge M._m p1 [] no_call) [upc 1; upc 2; upc 3]
  && cell_is ge e_pf 8 4 && cell_is ge e_ts 20 4
  && forallb (fpx_chk ge M._m gg [] geo_ok) [gpc 8; gpc 10; sq_st; gpc 12; gpc 13; gpc 14].
Set Default Timeout 1500.
Lemma in_chk12 : match ge12 with Some ge => in_walks ge | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Lemma in_strt : forallb strt [gpc 8; gpc 9; gpc 10; sq_st; gpc 12; gpc 13; gpc 14; wall_st wo1 wr1; wall_st wo2 wr2; ff_st M._t'46 M._t'47 M._t'48 M._t'1; null_st; ceil_st; gas_st; gpc 6] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma in_nset : forallb (nset M._m) [wall_st wo1 wr1; wall_st wo2 wr2; ff_st M._t'46 M._t'47 M._t'48 M._t'1; null_st; ceil_st; gas_st; gpc 6] = true.
Proof. vm_compute. reflexivity. Qed.

