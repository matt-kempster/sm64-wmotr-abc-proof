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
Theorem init_vals : forall m t0 m' vr, Iv m -> Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo)) -> unl_ok ge true m ->
  eval_funcall function_entry2 ge m (Internal OB.f_bhv_cannon_closed_init) [] t0 m' vr ->
  exists m1 co, spawn ge Ob oo m (Vptr Ob (Ptrofs.repr co)) m1 /\ (0 <= co /\ co + 608 <= 4294967295) /\ (co + 608 <= oo \/ oo + 608 <= co)
    /\ fr (Rd Ob oo co) m1 m' /\ Mem.load Mint32 m' bco 0 = Some (Vptr Ob (Ptrofs.repr oo))
    /\ (Mem.load Mint32 m' Ob (oo + 332) = Some (Vint (Int.repr 3)) /\ Mem.load Mint16signed m' Ob (oo + 116) = Some (Vint (Int.repr 0))) /\ home m'
    /\ Mem.load Mfloat32 m' Ob (co + 160) = Some (Vsingle fx) /\ Mem.load Mfloat32 m' Ob (co + 164) = Some (Vsingle fy) /\ Mem.load Mfloat32 m' Ob (co + 168) = Some (Vsingle fz).
Proof using All.
  intros m t0 m' vr HI Lc Hu H. fstart OB.f_bhv_cannon_closed_init. stp. stp. intros vu mu Cu. apply Hu in Cu as (-> & ->).
  evs. stp. rewrite b2i_one. evs.
  go. lv. intros bc Sbc va Ea. cbn in Ea. injection Ea as <-. intros vc m1 Cs. assert (Ss : spawn ge Ob oo m vc m1) by (exists bc; split; [ exact Sbc | exact Cs ]).
  destruct (Hsp _ _ _ HI Lc Ss) as ((Lc1 & co & -> & Co1 & Co2 & Apt) & Hx & Hy & Hz). clear Cs Lc. evs.
  replace (oo + 356) with (oo + 136 + 0 + 4 * 55) in Hx by lia. replace (oo + 360) with (oo + 136 + 0 + 4 * 56) in Hy by lia. replace (oo + 364) with (oo + 136 + 0 + 4 * 57) in Hz by lia.
  pose proof (fr_refl (Rd Ob oo co) m1) as F.
  gof. unfold Post; evs. exists m1, co. unfold home. split; [ exact Ss | split; [ exact (conj Co1 Co2) | split; [ exact Apt | split; [ assumption | split; [ assumption | ] ] ] ] ].
  split; [ at2 | ]. repeat split; match goal with
    | L : Mem.load ?ch ?m ?b ?z = Some ?v |- Mem.load ?ch ?m ?b ?z' = Some ?v => replace z' with z by num; exact L end.
Qed.
End LS.
