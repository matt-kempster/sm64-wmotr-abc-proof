(* DryAct.v -- the 72 handlers of R_noA (DryProbe.HS): a run that ends with a good floorHeight keeps DryActSound.Iv in mode KA, *)
(* i.e. particleFlags without the bits WAT and a sound word that is not the water sound; from contracts for the leaves only (leaves, spawns). *)
(* The good floorHeight at the end: HeightInvariant.InRange of the end's cells (FrameSplit.chain_step). *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Floats Values AST Events Ctypes Cop Ctypesdefs Clight ClightBigstep Memory Globalenvs Linking.
From SM64.Generated Require level_update mario interaction mario_step.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjKit.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.DryActCk Unwired.DryActSound Unwired.DryActOne Unwired.DryActStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Definition PAS : ident := mario_step._perform_air_step.
Definition PGS : ident := mario_step._perform_ground_step.
Definition STEPS : list ident := [PAS; PGS].
Definition SPWN : ident := mario._play_sound_and_spawn_particles.
Definition LV : list ident := SP ++ map ident_of_string ["osRecvMesg"; "osPiStartDma"; "osInvalDCache"; "sqrtf"]%string.
Notation calls := (list (ident * list av)).
Definition cls (W : list (Z * Z)) (roots : calls) : calls := let '(_, done, _, _) := go W RET (LV ++ STEPS) 3000 roots [] [] [] in done.
(* the handlers, the steps being leaves *)
Definition ACL : calls := Eval vm_compute in cls W0 cHS.
(* inside a step *)
Definition BCL : calls := Eval vm_compute in cls W1 (cl (ckf W1 RET mario_step.f_perform_air_step [AP 0; AN] AN) ++ cl (ckf W1 RET mario_step.f_perform_ground_step [AP 0] AN)).
(* after a step's sound store *)
Fixpoint peel (n : nat) (s : statement) : statement := match n, s with S k, Ssequence _ q => peel k q | _, _ => s end.
Definition RA : statement := peel 5 (fn_body mario_step.f_perform_air_step).
Definition RG : statement := peel 2 (fn_body mario_step.f_perform_ground_step).
Lemma sh_a : shape (fn_body mario_step.f_perform_air_step) RA.
Proof. unfold RA. cbn [fn_body mario_step.f_perform_air_step peel]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Qed.
Lemma sh_g : shape (fn_body mario_step.f_perform_ground_step) RG.
Proof. unfold RG. cbn [fn_body mario_step.f_perform_ground_step peel]. repeat first [ refine (sh_hit _ _ _); discriminate | apply sh_pre; [ reflexivity | ] ]. Qed.
Definition ckR (f : function) (l : list av) (R : statement) : res := ck W0 RET AN (map fst (fn_vars f)) (infer RET f l) R.
Definition RCL : calls := Eval vm_compute in cls W0 (cl (ckR mario_step.f_perform_air_step [AP 0; AN] RA) ++ cl (ckR mario_step.f_perform_ground_step [AP 0] RG)).

Definition inl (l : calls) (c : ident * list av) : bool := existsb (ceq c) l.
Definition good_c (W : list (Z * Z)) (l : calls) (c : ident * list av) : bool :=
  memi (fst c) LV || match ck1 W RET c with Some x => match pb x with [] => forallb (inl l) (cl x) | _ => false end | None => false end.
Lemma bcl_ok : forallb (good_c W1 BCL) BCL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma rcl_ok : forallb (good_c W0 RCL) RCL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma acl_ok : forallb (fun c => memi (fst c) STEPS || good_c W0 ACL c) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma sp_out : forallb (fun c => negb (Pos.eqb (fst c) SPWN)) (BCL ++ RCL) = true /\ forallb (fun c => negb (Pos.eqb (fst c) SPWN) || match snd c with [AP 0; AN; AN] => true | _ => false end) ACL = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma st_args : forallb (fun c => negb (memi (fst c) STEPS) || if Pos.eqb (fst c) PAS then alb (snd c) [AP 0; AN] else alb (snd c) [AP 0]) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Definition stepc (f : function) (l : list av) (R : statement) : bool :=
  match pb (ckf W1 RET f l AN) with [] => true | _ => false end && forallb (inl BCL) (cl (ckf W1 RET f l AN)) && aveq (gt (infer RET f l) mario._m) (AP 0)
  && match pb (ckR f l R) with [] => true | _ => false end && forallb (inl RCL) (cl (ckR f l R)).
Lemma step_c : stepc mario_step.f_perform_air_step [AP 0; AN] RA = true /\ stepc mario_step.f_perform_ground_step [AP 0] RG = true.
Proof. split; vm_compute; reflexivity. Qed.

(* the functions that may reach a step; each makes at most one step per run *)
Definition fs : list ident := Eval vm_compute in nodup Pos.eq_dec (map fst ACL).
Definition cntf (O : list ident) (f : ident) : nat := match fbody f with Some fn => cnt O (fn_body fn) | None => 0 end.
Fixpoint ones (n : nat) (O : list ident) := match n with O => O | S k => ones k (STEPS ++ filter (fun f => negb (memi f STEPS) && negb (memi f LV) && negb (Nat.eqb (cntf O f) 0)) fs) end.
Definition ONES : list ident := Eval vm_compute in ones 6 STEPS.
Lemma one_cnt : forallb (fun f => memi f STEPS || (Nat.leb (cntf ONES f) 1 && negb (memi f LV))) ONES = true.
Proof. vm_compute. reflexivity. Qed.
Lemma one_free : forallb (fun c => memi (fst c) ONES || memi (fst c) LV || match ck1 W0 RET c with Some x => forallb (fun d => negb (memi (fst d) ONES)) (cl x) | None => false end) ACL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma one_ind : forallb (fun g => negb (memi g ONES)) (CAMF ++ INTF ++ ACTF) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma st_ones : forallb (fun f => memi f ONES) STEPS = true /\ forallb (fun c => inl ACL c) cHS = true.
Proof. split; vm_compute; reflexivity. Qed.
