(** Ordinary downhill braking on a fixed very slippery face. Verify the
    operands in the generated expressions, then the maximum over EVERY
    prefix of the specified length. No assumption that a contact persists. *)
From Coq Require Import List Bool ZArith Reals Lia Lra.
From Flocq Require Import BinarySingleNaN Binary.
From compcert Require Import AST Ctypes Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require us_mario_actions_moving jp_mario_actions_moving
 us_math_util jp_math_util.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed GroundSource GroundSpeed
 FrontData SlideSpeed ChargeLimit T11Ground T11Facing RorySteering EarlyGround Brake868 FloorWindow.
Import ListNotations.
Module BrakePeaks.
Module D := FrontData.
Module E := EarlyGround.
Module F := T11Facing.
Local Open Scope Z_scope.
Definition scale := word 1045220557.
Definition accel := word 1084856730.
Definition drag := Float32.mul (single_int 2) scale.

Definition brake_call f s :=
 match s with
 | Scall _ (Evar g _) [_;Econst_single d _] =>
   Pos.eqb f g && D.same d (single_int 2)
 | _ => false end.
Definition class_drag coef decel s :=
 match s with
 | Sswitch _ (LScons (Some 19) (Ssequence (Sset d
      (Ebinop Omul (Etempvar c _) (Econst_single k _) _)) Sbreak) _) =>
   Pos.eqb d decel && Pos.eqb c coef && D.same k scale
 | _ => false end.
Definition class_gain slope s :=
 match s with
 | Sswitch _ (LScons (Some 19) (Ssequence
      (Sset a (Econst_single k _)) Sbreak) _) =>
   Pos.eqb a slope && D.same k accel
 | _ => false end.
Definition approach f v decel s :=
 match s with
 | Ssequence (Sset a (Efield _ x _))
     (Scall _ (Evar g _) [Etempvar b _; Econst_single k _;
                          Etempvar inc _; Etempvar dec _]) =>
   Pos.eqb a b && Pos.eqb f g && Pos.eqb x v &&
   Pos.eqb inc decel && Pos.eqb dec decel && D.same k (word 0)
 | _ => false end.
Definition substep cur dec s :=
 match s with
 | Sset r (Ebinop Osub (Etempvar x _) (Etempvar d _) _) =>
   Pos.eqb r cur && Pos.eqb x cur && Pos.eqb d dec
 | _ => false end.
Definition gain_store v slope steep s :=
 match s with
 | Ssequence (Sset a (Efield _ x _))
    (Sassign (Efield _ y _) (Ebinop Oadd (Etempvar b _)
      (Ebinop Omul (Etempvar h _) (Etempvar k _) _) _)) =>
   Pos.eqb a b && Pos.eqb x v && Pos.eqb y v &&
   Pos.eqb h slope && Pos.eqb k steep
 | _ => false end.
Definition checks brake slow increase applySlow applyAccel
  approachId decel coef v slope steep root x z :=
 occurs (brake_call applySlow) brake &&
 occurs (class_drag coef decel) slow &&
 occurs (approach approachId v decel) slow &&
 occurs (fun s => match s with Scall _ (Evar f _) [_] =>
      Pos.eqb f applyAccel | _ => false end) slow &&
 occurs (class_gain slope) increase &&
 occurs (ChargeLimit.norm_store x z root steep) increase &&
 occurs (gain_store v slope steep) increase.
Module J.
Import jp_mario_actions_moving.
Definition code := checks (fn_body f_act_braking) (fn_body f_apply_slope_decel)
 (fn_body f_apply_slope_accel) _apply_slope_decel _apply_slope_accel
 _approach_f32 _decel _decelCoef _forwardVel _slopeAccel _steepness _sqrtf _x _z &&
 occurs (substep jp_math_util._current jp_math_util._dec) (fn_body jp_math_util.f_approach_f32).
End J.
Module U.
Import us_mario_actions_moving.
Definition code := checks (fn_body f_act_braking) (fn_body f_apply_slope_decel)
 (fn_body f_apply_slope_accel) _apply_slope_decel _apply_slope_accel
 _approach_f32 _decel _decelCoef _forwardVel _slopeAccel _steepness _sqrtf _x _z &&
 occurs (substep us_math_util._current us_math_util._dec) (fn_body us_math_util.f_approach_f32).
End U.

Definition on_face data i g :=
 match PSSMesh.face data i with
 | None => false
 | Some t =>
   let '(x,_,z) := PSSMesh.normal t in
   let k := D.fac t in
   D.same (Float32.mul accel (speed32 (D.mul_i k x) (D.mul_i k z))) g
 end.
Definition post := word 1057404080.
Definition steep := word 1084839111.
Definition bend := word 1066540929.
Definition first := word 1066973438.
Definition second := word 1063541599.
Definition map_ok data :=
 on_face data 1220 post && on_face data 1541 post && on_face data 868 steep &&
 on_face data 1466 bend && on_face data 826 first && on_face data 855 second.
Definition code := J.code && U.code && map_ok E.jp && map_ok E.us.
Lemma syntax : code=true.
Proof. vm_compute. reflexivity. Qed.

(** The check includes the domain of the positive approach branch. *)
Definition tick g s := Float32.add (Float32.sub s drag) g.
Fixpoint speed (g s:float32) (n:nat) :=
 match n with O=>s | S k=> speed g (tick g s) k end.
Fixpoint check g s n top :=
 match n with
 | O => D.same s top && is_finite 24 128 s && Float32.cmp Clt drag s
 | S k => is_finite 24 128 s && Float32.cmp Clt drag s &&
          Float32.cmp Clt s top && check g (tick g s) k top
 end.

Local Open Scope R_scope.
Definition peak g s n top :=
 speed g s n=top /\ finite32 top /\
 forall j, (j<=n)%nat -> finite32 (speed g s j) /\
 real32 drag < real32 (speed g s j) /\
 ((j<n)%nat -> real32 (speed g s j)<real32 top).
Lemma drag_ok : finite32 drag.
Proof. vm_compute. reflexivity. Qed.
Lemma sound g s n top : check g s n top=true -> peak g s n top.
Proof.
 revert s. induction n as [|k IH]; intros s H; cbn [check] in H;
 rewrite !andb_true_iff in H.
 - destruct H as [[A B] C]. apply ChargeLimit.bits_eq in A. subst top.
   change (finite32 s) in B. apply (lt_float _ _ drag_ok B) in C.
   split;[reflexivity|]. split;[exact B|]. intros j L.
   replace j with O by lia. cbn [speed]. split;[exact B|]. split;[exact C|lia].
 - destruct H as [[[A B] C] H]. destruct (IH _ H) as [R [T F0]].
   change (finite32 s) in A. apply (lt_float _ _ drag_ok A) in B.
   apply (lt_float _ _ A T) in C.
   split;[exact R|]. split;[exact T|]. intros [|j] L.
   + exact (conj A (conj B (fun _=>C))).
   + destruct (F0 j ltac:(lia)) as [P [Q R0]].
     split;[exact P|]. split;[exact Q|]. intro L0. apply R0. lia.
Qed.
Lemma after g s n : speed g s (S n) = tick g (speed g s n).
Proof. revert s. induction n; intros; [reflexivity|apply IHn]. Qed.

Record run := Run { gain:float32; entry:float32; steps:nat; last:float32; next:float32 }.
Definition stated r := peak (gain r) (entry r) (steps r) (last r) /\
 speed (gain r) (entry r) (S (steps r))=next r /\ finite32 (next r).
Definition certified r :=
 check (gain r) (entry r) (steps r) (last r) &&
 D.same (tick (gain r) (last r)) (next r) && is_finite 24 128 (next r).
Lemma verify r : certified r=true -> stated r.
Proof.
 unfold certified. rewrite !andb_true_iff. intros [[A B] C].
 apply sound in A. split;[exact A|]. split;[|exact C].
 rewrite after,(proj1 A). apply ChargeLimit.bits_eq;exact B.
Qed.
Definition right := Run post (word 1117125403) 1568 (word 1133014944) (word 1133019079).
Definition left := Run post (word 1117115990) 1568 (word 1133012591) (word 1133016726).
Definition rory := Run post (word 1133766246) 835 (word 1137218971) (word 1137223106).
Definition angle := Run post (word 1133766246) 848 (word 1137272726) (word 1137276861).
Definition corner := Run post (word 1133766246) 972 (word 1137785466) (word 1137789601).
Definition tunnel := Run steep (single_int 35) 118 (word 1142492510) (word 1142572654).
Definition road := Run bend (word 1128166747) 254 (word 1136486823) (word 1136511124).
Definition pair828 := Run first (word 1133204337) 128 (word 1136531057) (word 1136557047).
Definition pair840 := Run second (word 1133252493) 205 (word 1136557708) (word 1136573831).
Definition rows := [left; right; rory; angle; corner; tunnel; road; pair828; pair840].
Lemma all : Forall stated rows.
Proof.
 apply Forall_forall. intros r H. apply verify.
 assert (C:forallb certified rows=true) by (vm_compute; reflexivity).
 rewrite forallb_forall in C. exact (C r H).
Qed.


(** A conditional maximum in the straight line from the +35 test pose.
    Check all four rounded positions per grounded update. Floor 868
    must pass the projected triangle tests at every one. *)
Module B := Brake868.
Module W := PSSWindow.
Definition component m v face table dest cosine s :=
 match s with
 | Ssequence (Sset c (Efield (Ederef (Etempvar q _) _) f _))
   (Ssequence (Sset a (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar p _) _) h _)
        (Econst_int i _) _) _))
   (Ssequence (Sset b (Ederef (Ebinop Oadd arr
      (Ebinop Oshr (Ecast (Etempvar a' _) (Tint I16 Unsigned _))
        (Econst_int j _) _) _) _))
   (Sassign (Efield (Ederef (Etempvar r _) _) dst _)
     (Ebinop Omul (Etempvar c' _) (Etempvar b' _) _)))) =>
   Pos.eqb p m && Pos.eqb q m && Pos.eqb r m && Pos.eqb face h &&
   Int.eq i Int.one && Int.eq j (Int.repr 4) && F.table_base table cosine arr &&
   Pos.eqb a a' && Pos.eqb b b' && Pos.eqb c c' && Pos.eqb f v && Pos.eqb dst dest
 | _ => false end.
Definition emit m field vel axis s :=
 match s with
 | Ssequence (Sset a (Efield (Ederef (Etempvar p _) _) f _))
    (Sassign (Ederef (Ebinop Oadd (Efield (Ederef (Etempvar q _) _) v _)
         (Econst_int i _) _) _) (Etempvar b _)) =>
    Pos.eqb p m && Pos.eqb q m && Pos.eqb field f && Pos.eqb vel v &&
    Pos.eqb a b && Int.eq i (Int.repr axis)
 | _ => false end.
Definition outputs m v face table sx sz vel body :=
 occurs (component m v face table sx false) body &&
 occurs (component m v face table sz true) body &&
 occurs (emit m sx vel 0) body && occurs (emit m sz vel 2) body.
Module Jo.
Import jp_mario_actions_moving.
Definition ok := outputs _m _forwardVel _faceAngle _gSineTable _slideVelX _slideVelZ _vel
  (fn_body f_apply_slope_accel).
End Jo.
Module Uo.
Import us_mario_actions_moving.
Definition ok := outputs _m _forwardVel _faceAngle _gSineTable _slideVelX _slideVelZ _vel
  (fn_body f_apply_slope_accel).
End Uo.
Definition sx := word 1030249058.
Definition sz := word 3212809848.
Definition ny := word 1030129719.
Definition line_source :=
 Jo.ok=true /\ Uo.ok=true /\ W.JP.ok=true /\ W.US.ok=true /\
 T11Ground.source=true /\ B.threshold /\
 RorySteering.lookup F.jp 32176 sx sz /\ RorySteering.lookup F.us 32176 sx sz.
Lemma line_checked : line_source.
Proof.
 refine (conj _ (conj _ (conj _ (conj _ (conj T11Ground.source_checked
        (conj B.threshold_ok (conj _ _))))))); vm_compute; reflexivity.
Qed.

Definition step p s a := Float32.add p
 (Float32.mul ny (Float32.div (Float32.mul s a) (single_int 4))).
Definition inside x z :=
 match Float32.to_int x,Float32.to_int z with
 | Some i, Some j =>
    let h := fun p q => Z.leb 0 (W.det (Int.signed i) (Int.signed j) p q) in
    let '(a,b,c) := B.target in h a b && h b c && h c a
 | _,_ => false end.
Fixpoint quarters n x z s :=
 match n with
 | O => Some (x,z)
 | S k =>
   let u:=step x s sx in let w:=step z s sz in
   if inside u w then quarters k u w s else None
 end.
Fixpoint ground n : option (float32*float32*float32) :=
 match n with
 | O => Some (word 3313328742,word 1162606592,entry tunnel)
 | S k =>
   match ground k with
   | Some (x,z,s) =>
     let t:=tick steep s in
     match quarters 4 x z t with Some (i,j)=>Some (i,j,t) | None=>None end
   | None => None end
 end.
Definition survives n := exists x z s,ground n=Some (x,z,s).
Definition terminal :=
 match ground 118 with
 | Some (x,z,s) =>
   let t:=tick steep s in
   match quarters 2 x z t with
   | Some (p,q) => D.same s (last tunnel) && D.same t (next tunnel) &&
                   negb (inside (step p t sx) (step q t sz))
   | None => false end
 | None => false end.
Lemma end_checked : terminal=true.
Proof. vm_compute. reflexivity. Qed.
Lemma blocked : ground 119=None.
Proof. vm_compute. reflexivity. Qed.
Lemma motion n x z s : ground n=Some (x,z,s) ->
 s=speed steep (entry tunnel) n.
Proof.
 revert x z s. induction n as [|j IH]; intros x z s H.
 - inversion H. reflexivity.
 - change (ground (S j)=Some (x,z,s)) in H.
   cbn [ground] in H. destruct (ground j) as [[[u v] w]|] eqn:A;[|discriminate].
   destruct (quarters 4 u v (tick steep w)) as [[p q]|] eqn:C;[|discriminate].
   inversion H;subst. rewrite after. now rewrite (IH u v w eq_refl).
Qed.
Lemma duration n : survives n -> (n<=118)%nat.
Proof.
 intros (x&z&s&H). destruct (le_dec n 118);[assumption|].
 assert (bad: forall i, (119<=i)%nat -> ground i=None).
 { intros i Q. induction Q;[exact blocked|]. cbn [ground]. now rewrite IHQ. }
 rewrite (bad n ltac:(lia)) in H. discriminate.
Qed.
Definition straight :=
 terminal=true /\ survives 118 /\
 forall n x z s, ground n=Some (x,z,s) ->
 (n<=118)%nat /\ real32 s<=real32 (last tunnel) /\
 real32 (tick steep s)<=real32 (next tunnel).
Lemma straight_ok : straight.
Proof.
 split;[exact end_checked|]. split.
 - pose proof end_checked as T. unfold terminal in T.
   destruct (ground 118) as [[[x z] s]|] eqn:P;[|discriminate].
   exists x,z,s. exact P.
 - intros n x z s H. pose proof (duration n (ex_intro _ x (ex_intro _ z (ex_intro _ s H)))) as L.
   pose proof all as R. rewrite Forall_forall in R.
   destruct (R tunnel ltac:(unfold rows; simpl; tauto)) as [[A [V P]] [N T]].
   rewrite (motion _ _ _ _ H), <- after.
   change (speed steep (entry tunnel) 118=last tunnel) in A.
   change (speed steep (entry tunnel) 119=next tunnel) in N.
   change (forall j,(j<=118)%nat -> finite32 (speed steep (entry tunnel) j) /\
     real32 drag<real32 (speed steep (entry tunnel) j) /\
     ((j<118)%nat -> real32 (speed steep (entry tunnel) j)<real32 (last tunnel))) in P.
   assert (C:real32 (last tunnel)<real32 (next tunnel)).
   { apply (lt_float _ _ V T). vm_compute. reflexivity. }
   assert (U:forall k,(k<=118)%nat ->
     real32 (speed steep (entry tunnel) k)<=real32 (last tunnel)).
   { intros k K. destruct (Nat.eq_dec k 118) as [->|B0];[rewrite A; lra|].
     apply Rlt_le. exact (proj2 (proj2 (P k K)) ltac:(lia)). }
   split;[exact L|]. split;[exact (U n L)|].
   destruct (Nat.eq_dec n 118) as [->|B0];[rewrite N; lra|].
   pose proof (U (S n) ltac:(lia)). lra.
Qed.
Definition boundary := code=true /\ Forall stated rows /\ line_source /\ straight.
Theorem checked : boundary.
Proof. exact (conj syntax (conj all (conj line_checked straight_ok))). Qed.
End BrakePeaks.
Theorem brake_peaks_checked : BrakePeaks.boundary.
Proof. exact BrakePeaks.checked. Qed.
