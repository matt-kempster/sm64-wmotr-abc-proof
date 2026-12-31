(* LidSpawn.v -- the init of an unlocked lid, with values: the new object stands at the lid's home (LidStep.removed drops this).    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead LidHold LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
(* LidStep.go, but a cast of a known float keeps its value *)
Ltac fcst := let v := fresh "v" in let E := fresh "E" in intros v E;
  match type of E with sem_cast (Vsingle ?f) _ _ _ = _ => change (Some (Vsingle f) = Some v) in E end; injection E as <-.
Ltac gof := repeat (first [ stp | gl | ldk | ldu | (split; [ reflexivity | ]) | stf | fcst | progress anyv ]; rewrite ?add_repr; cbn [Z.add]; evs).
Ltac sts := let m1 := fresh "mm" in let S := fresh "S" in intros m1 S; ofs S; carry S.
Ltac ldv := lazymatch goal with |- forall v, Mem.load _ _ _ _ = Some v -> _ => let v := fresh "vb" in let E := fresh "Lb" in intros v E; ofs E end.
Lemma cast_ii : forall v m v', sem_cast v tint tint m = Some v' -> v' = v.
Proof. intros [| i | | | | b o] m v' E; unfold sem_cast, tint in E; cbn [classify_cast] in E; change Archi.ptr64 with false in E; cbn iota in E;
  first [ discriminate E | injection E as <-; reflexivity ]. Qed.
Lemma cst_ii : forall m v (K : val -> Prop), K v -> cst m v tint tint K.
Proof. intros m v K H. destruct v; cbn [cst tint sint]; try exact H; intros v' E; apply cast_ii in E; subst v'; exact H. Qed.
Ltac cii := apply cst_ii.
Ltac gos := repeat (first [ stp | gl | ldk | ldv | (split; [ reflexivity | ]) | sts | fcst | cii ]; rewrite ?add_repr; cbn [Z.add]; evs).
Section LS.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OB._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Variables (Iv : mem -> Prop) (fx fy fz : float32).
Definition home (m : mem) : Prop := Mem.load Mfloat32 m Ob (oo + 356) = Some (Vsingle fx) /\ Mem.load Mfloat32 m Ob (oo + 360) = Some (Vsingle fy)
  /\ Mem.load Mfloat32 m Ob (oo + 364) = Some (Vsingle fz).
Hypothesis Hsp : forall m v m1, Iv m -> Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> spawn ge Ob oo m v m1 -> sp_ok Ob bco oo v m1 /\ home m1.
(* the stores one by one: the child's four, then the lid's action and flags *)
Theorem init_vals : forall m t0 m' vr, Iv m -> Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> unl_ok ge true m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_init) [] t0 m' vr ->
  exists m1 co vb a b c mm n, spawn ge Ob oo m (Vptr Ob (Ptrofs.repr co)) m1 /\ (0 <= co /\ co + 608 <= 4294967295) /\ (co + 608 <= oo \/ oo + 608 <= co)
    /\ Mem.load Mint32 m1 Ob (oo + 324) = Some vb /\ Mem.store Mint32 m1 Ob (co + 324) vb = Some a
    /\ Mem.store Mfloat32 a Ob (co + 160) (Vsingle fx) = Some b /\ Mem.store Mfloat32 b Ob (co + 164) (Vsingle fy) = Some c /\ Mem.store Mfloat32 c Ob (co + 168) (Vsingle fz) = Some mm
    /\ Mem.store Mint32 mm Ob (oo + 332) (Vint (Int.repr 3)) = Some n /\ Mem.store Mint16signed n Ob (oo + 116) (Vint (Int.repr 0)) = Some m'.
Proof using All.
  intros m t0 m' vr HI Lc Hu H. fstart OB.f_bhv_cannon_closed_init. stp. stp. intros vu mu Cu. apply Hu in Cu as (-> & ->).
  evs. stp. rewrite b2i_one. evs.
  go. lv. intros bc Sbc va Ea. cbn in Ea. injection Ea as <-. intros vc m1 Cs. assert (Ss : spawn ge Ob oo m vc m1) by (exists bc; split; [ exact Sbc | exact Cs ]).
  destruct (Hsp _ _ _ HI Lc Ss) as ((Lc1 & co & -> & Co1 & Co2 & Apt) & Hx & Hy & Hz). clear Cs Lc. evs.
  replace (oo + 356) with (oo + 136 + 0 + 4 * 55) in Hx by lia. replace (oo + 360) with (oo + 136 + 0 + 4 * 56) in Hy by lia. replace (oo + 364) with (oo + 136 + 0 + 4 * 57) in Hz by lia.
  gos.
  unfold Post; evs. change (Int.sign_ext 16 (Int.repr 0)) with (Int.repr 0) in *.
  exists m1, co, vb. do 5 eexists. split; [ exact Ss | ]. split; [ lia | ]. split; [ exact Apt | ].
  repeat (split; [ match goal with |- Mem.load ?c ?m ?b _ = _ => rewrite <- Lb | S : Mem.store _ ?m _ _ _ = _ |- Mem.store _ ?m _ _ _ = _ => rewrite <- S end; f_equal; lia | ]).
  match goal with S : Mem.store Mint16signed _ _ _ _ = _ |- _ => exact S end.
Qed.
End LS.
