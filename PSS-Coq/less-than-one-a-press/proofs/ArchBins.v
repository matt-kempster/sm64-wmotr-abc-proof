(** Cumulative X+Z screen at the upper arch. The calculator rounds up
    the sum of each reachable sine and cosine, in thousandths. Recheck
    all bins from both generated tables, including angle wrap. *)
From Coq Require Import List ZArith Lia Reals Lra Bool.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate RoryCosine RorySteering
  SkipPinData Drift.
Import PSSMesh ListNotations.
Module ArchBins.
Import SkipPinData.
Local Open Scope Z_scope.

Definition curve i := nth (Z.to_nat i)
 [-1412;-1407;-1398;-1387;-1371;-1353;-1331;-1306;-1278;
  -1246;-1211;-1174;-1134;-1091;-1046;-998;-948;-895;-840;
  -783;-725;-664;-602;-539;-474;-406;-339;-271;-203;-134;
  -65;5;74;143;212] 212.
Lemma increasing : forallb (fun k => curve (Z.of_nat k) <=? curve (Z.of_nat k+1))
 (seq 0 34)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma monotone i j : 0<=i<=j -> j<=34 -> curve i<=curve j.
Proof.
 intros [P L] Q. remember (Z.to_nat (j-i)) as n eqn:R. revert j L Q R.
 induction n as [|n IH]; intros j L Q R; [replace j with i by lia;lia|].
 specialize (IH (j-1) ltac:(lia) ltac:(lia) ltac:(lia)).
 assert (D:curve (j-1)<=curve (j-1+1)).
 { pose proof increasing as G. rewrite forallb_forall in G.
   specialize (G (Z.to_nat (j-1)) ltac:(apply in_seq;lia)).
   rewrite Z2Nat.id in G by lia. apply Z.leb_le in G. exact G. }
 replace (j-1+1) with j in D by lia. lia.
Qed.

Definition first k :=
 Z.max 0 ((Z.max (-25080-(angle k+15)) (angle k+24069) + 512) / 513).
Definition row k (p:init_data*init_data) :=
 (34 <? first k) ||
 match p with
 | (Init_float32 a,Init_float32 c) =>
   match fixed a,fixed c with
   | Some i, Some j => 1000*(i+j) <=? curve (first k)*17179869184
   | _,_ => false end
 | _ => false end.
Fixpoint check k l :=
 match l with [] => true | p::rest => row k p && check (k+1) rest end.
Lemma jp : check 0 (F.dirs F.jp)=true. Proof. vm_compute. reflexivity. Qed.
Lemma us : check 0 (F.dirs F.us)=true. Proof. vm_compute. reflexivity. Qed.
Lemma select k l j p : check k l=true -> nth_error l j=Some p ->
 row (k+Z.of_nat j) p=true.
Proof.
 revert k j. induction l as [|t r IH]; intros k [|j] H T; try discriminate.
 - inversion T; subst t. rewrite Z.add_0_r. cbn [check] in H. apply andb_true_iff in H. tauto.
 - cbn [check] in H. apply andb_true_iff in H as [_ H].
   replace (k+Z.of_nat (S j)) with (k+1+Z.of_nat j) by lia.
   exact (IH _ _ H T).
Qed.

Definition cone i w := -25080-513*i<=w<= -24069+513*i.
Lemma arrived i w : 0<=i<=34 -> cone i w ->
 0<=first (0+Z.of_nat (RoryCosine.bin w))<=i.
Proof.
 intros I W. unfold cone in W. unfold first, angle, RoryCosine.bin.
 replace (w mod 65536) with (w+65536) by
   (pose proof (Z.div_mod w 65536 ltac:(lia));pose proof (Z.mod_pos_bound w 65536 ltac:(lia));lia).
 rewrite Z2Nat.id by (apply Z.div_pos;lia).
 pose proof (Z.div_mod (w+65536) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (w+65536) 16 ltac:(lia)).
 split; [lia|]. apply Z.max_lub; [lia|]. apply Z.lt_succ_r. apply Z.div_lt_upper_bound; lia.
Qed.

Local Open Scope R_scope.
Definition directions table := forall i w a c,
 (0<=i<=34)%Z -> cone i w -> K.lookup table w a c ->
 1000*(real32 a+real32 c)<=IZR (curve i).
Lemma directions_ok table : check 0 (F.dirs table)=true -> directions table.
Proof.
 intros T i w a c I W L.
 pose proof (arrived i w I W) as A.
 pose proof (monotone _ _ A (proj2 I)) as D.
 pose proof (select _ _ _ _ T L) as B0. unfold row in B0.
 apply orb_true_iff in B0 as [B0|B0]; [apply Z.ltb_lt in B0;lia|].
 destruct (fixed a) as [j|] eqn:J; try discriminate.
 destruct (fixed c) as [l|] eqn:G; try discriminate.
 apply Z.leb_le in B0. apply IZR_le in B0,D.
 rewrite !mult_IZR,plus_IZR in B0. rewrite (exact_fixed _ _ J),(exact_fixed _ _ G). lra.
Qed.
Definition boundary := directions F.jp /\ directions F.us.
Theorem checked : boundary.
Proof. exact (conj (directions_ok _ jp) (directions_ok _ us)). Qed.
End ArchBins.
Theorem arch_bins_checked : ArchBins.boundary.
Proof. exact ArchBins.checked. Qed.
