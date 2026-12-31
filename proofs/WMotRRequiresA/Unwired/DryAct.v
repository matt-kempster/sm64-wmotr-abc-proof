(* DryAct.v -- DryRow.r_act: the functions DryCk's check does not accept. *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Ctypesdefs Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope. Local Open Scope list_scope.
Definition STEPS : list ident := map ident_of_string ["perform_air_step"; "perform_ground_step"].
Definition SPA := SP ++ STEPS.
Definition ACL : list (ident * list av) := Eval vm_compute in let '(_, done, _, _) := go W0 RET SPA 3000 cHS [] [] [] in done.
Definition fs := Eval vm_compute in nodup Pos.eq_dec (map fst ACL).
Fixpoint ones (n : nat) (O : list ident) := match n with O => O | S k => ones k (STEPS ++ filter (fun f => match fbody f with Some fn => negb (Nat.eqb (cnt O (fn_body fn)) 0) && negb (memi f STEPS) | None => false end) fs) end.
Definition ONES := Eval vm_compute in ones 6 STEPS.
Definition ONE7 := Eval vm_compute in ones 7 STEPS.
Goal True.
exact I.
Qed.
