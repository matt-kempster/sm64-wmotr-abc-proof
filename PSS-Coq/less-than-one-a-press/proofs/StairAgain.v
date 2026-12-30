(** Repeated floor checks at a real seam. Supply an air quarter with
    no wall displacement and a spent bounce. The stair and launch are
    alternative outcomes. Also check a separate supported slide from
    behind the platform through its first rebound. No entry from the
    warp, action execution or wall clearance is assumed proved. *)
From Coq Require Import List ZArith Bool.
From compcert Require Import AST Clight Cop Floats Integers.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround Brake868 StaticGap
  Headroom PinLastWall Supported1597 BounceClock.
Import ListNotations PSSMesh.
Module StairAgain.
Local Open Scope Z_scope.
Module B := Brake868.
Module S := Supported1597.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.

Definition loss f s : list Z :=
 match s with
 | Sset i (Ebinop Oadd (Ebinop Omul (Ebinop Omul
    (Ebinop Odiv _ (Econst_single d _) _) _ _) (Econst_single k _) _)
    (Econst_single base _) _) =>
   if Pos.eqb i f &&
      Int.eq (Float32.to_bits d) (Int.repr 1107296256) &&
      Int.eq (Float32.to_bits k) (Int.repr 1017370378)
   then [PinLastWall.bits base] else []
 | _=>[] end.
Definition on_slide field f :=
 existsb (Z.eqb 1064682127) (BounceClock.events (loss field) (fn_body f)).

(** All static upward faces at the unchanged query and the first ground
    destination. The numeric labels refer to packed triangle offsets. *)
Definition mesh d :=
 let fs:=StaticGap.group StaticGap.upward (StaticGap.whole d) in
 S.under (-6178) 5241 fs=map (B.decode d) [77;969;1098;1123] /\
 S.under (-6178) 5321 fs=map (B.decode d) [77;969;1098;1115;1125] /\
 S.under (-6178) 5398 fs=map (B.decode d) [77;969;1120].
Lemma meshes : mesh EarlyGround.jp /\ mesh EarlyGround.us.
Proof. split;unfold mesh;vm_compute;repeat split;reflexivity. Qed.

(** Under static first-vertex priority on these flat faces, the highest
    eligible floor wins. Read its height from the binary32 plane. *)
Definition matches d z (q:float32) i h :=
 match B.decode d i with
 | Some t =>
   let y:=Headroom.height t (-6178) z in
   (B.y (fst (fst t))=?h) && Float32.cmp Ceq y (single_int h) && S.accepted q y
 | _=>false end.
Definition misses d z (q:float32) i :=
 match B.decode d i with
 | Some t=>negb (S.accepted q (Headroom.height t (-6178) z))
 | _=>false end.
Definition steps d :=
 let y:=word 3314683648 in
 let a:=S.advance y (word 1108738048) (single_int 1) in
 let z:=S.advance (word 1168362496) (single_int 320) (single_int 1) in
 let b:=single_int (-4587) in let c:=single_int (-4510) in
 let v:=Float32.mul (single_int 320) (word 1064682127) in
 let w:=S.advance z v (single_int 1) in
 forallb (misses d 5241 y) [77;1098;1123] && matches d 5241 y 969 (-8191) &&
 (PinLastWall.bits a=?3314664448) && (S.idx a=? -4664) &&
 (PinLastWall.bits z=?1168526336) && (S.idx z=?5321) &&
 forallb (misses d 5321 a) [77;1115;1125] && matches d 5321 a 1098 (-4587) &&
 forallb (misses d 5321 b) [77;1115] && matches d 5321 b 1125 (-4510) &&
 misses d 5321 c 77 && matches d 5321 c 1115 (-4484) &&
 (PinLastWall.bits v=?1134139801) && (PinLastWall.bits w=?1168683622) &&
 (S.idx w=?5398) && forallb (misses d 5398 b) [77;1120] &&
 matches d 5398 b 969 (-8191) &&
 Float32.cmp Cgt b (Float32.add (single_int (-8191)) (single_int 100)).
(** Straight from the apron on 1796, X = -6178.5. Supply the neutral
    loss and air drag, ordinary quarter schedule and no wall displacement.
    The deck is out of range until the 1786 seam. The extra contenders
    are listed even where their planes are far overhead. *)
Definition rear_mesh d :=
 let fs:=StaticGap.group StaticGap.upward (StaticGap.whole d) in
 S.under (-6178) 6140 fs=map (B.decode d) [77;969;1108] /\
 (forall z, In z [6037;5934;5832;5730;5627] ->
    S.under (-6178) z fs=map (B.decode d) [77;969;1117]) /\
 (forall z, In z [5525;5423] ->
    S.under (-6178) z fs=map (B.decode d) [77;969;1120]).
Lemma rear_meshes : rear_mesh EarlyGround.jp /\ rear_mesh EarlyGround.us.
Proof.
 split;unfold rear_mesh;split;[|split| |split];
 try (intros z H;cbn in H;repeat destruct H as [<-|H];try contradiction);
 vm_compute;reflexivity.
Qed.
Definition below d z y deck :=
 forallb (misses d z y) [77;deck] && matches d z y 969 (-8191).
Definition rear d :=
 let b:=single_int (-4587) in
 let v:=Float32.mul (word 1138102272) (word 1064682127) in
 let u:=Float32.sub v (word 1068289229) in
 let t:=Float32.sub u (word 1068289229) in
 let step:=fun z speed=>S.advance z (Float32.neg speed) (single_int 1) in
 let z0:=word 1170202880 in let z1:=step z0 v in
 let z2:=step z1 u in let z3:=step z2 u in let z4:=step z3 u in let z5:=step z4 u in
 let z6:=step z5 t in let z7:=step z6 t in let z8:=step z7 t in
 let fall:=fun y=>S.advance y (single_int (-4)) (single_int 1) in
 let y6:=fall b in let y7:=fall y6 in let y8:=fall y7 in
 (S.idx z0=?6140) && misses d 6140 b 77 && matches d 6140 b 1108 (-4587) &&
 (S.idx z1=?6037) && (S.idx z2=?5934) && (S.idx z3=?5832) &&
 (S.idx z4=?5730) && (S.idx z5=?5627) && (S.idx z6=?5525) && (S.idx z7=?5423) &&
 forallb (fun z=>below d z b 1117) [6037;5934;5832;5730;5627] &&
 below d 5525 y6 1120 && below d 5423 y7 1120 &&
 (PinLastWall.bits t=?1137452646) && (PinLastWall.bits z8=?1168526334) &&
 (S.idx z8=?5321) && Float32.cmp Ceq y8 (single_int (-4590)) &&
 forallb (misses d 5321 y8) [77;1115;1125] && matches d 5321 y8 1098 (-4587).
Definition boundary :=
 rear_mesh EarlyGround.jp /\ rear_mesh EarlyGround.us /\
 rear EarlyGround.jp=true /\ rear EarlyGround.us=true /\
 on_slide J._lossFactor J.f_update_sliding=true /\
 on_slide U._lossFactor U.f_update_sliding=true /\
 mesh EarlyGround.jp /\ mesh EarlyGround.us /\
 steps EarlyGround.jp=true /\ steps EarlyGround.us=true.
Theorem checked : boundary.
Proof.
 split;[exact (proj1 rear_meshes)|]. split;[exact (proj2 rear_meshes)|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[exact (proj1 meshes)|]. split;[exact (proj2 meshes)|].
 split;vm_compute;reflexivity.
Qed.
End StairAgain.
Theorem stair_again_checked : StairAgain.boundary.
Proof. exact StairAgain.checked. Qed.
