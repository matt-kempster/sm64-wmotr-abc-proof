(** When can a glancing contact be followed by a reflection on
    the same wall? Both signed sides of the glancing test matter.
    No assumption about the stick or the starting facing. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Floats Integers.
From Flocq Require Import Binary.
From PSS.Proofs Require Import Mesh Source RailGate EarlyGround EastTurn SecondTurn
  YawControl SlideOffset RoryCosine Uphill ClimbBarrier.
Import ListNotations PSSMesh SecondTurn YawControl.
Local Open Scope Z_scope.
Module GlanceExit.
Definition glance n h := 10922<=Z.abs (short (n-h))<=21845.
Definition core n s := 10923<=Z.abs (short (n-s))<=21845.

(** Turn toward the nearer parallel or antiparallel direction. We
    only need the case where that turn is strictly less than 90 degrees. *)
Lemma between d r :
 -32768<=d<=32767 -> -10923<=r<=10923 ->
 (d=r \/ d=r-32768 \/ d=r+32768) ->
 Z.min 0 r <= d-adjusted d <= Z.max 0 r.
Proof.
 intros D R H. unfold adjusted.
 repeat match goal with
 | |- context[if ?b then _ else _] =>
    let T:=fresh in destruct b eqn:T;
    [rewrite andb_true_iff in T;repeat rewrite Z.ltb_lt in T;
     try rewrite Z.leb_le in T;lia|
     rewrite andb_false_iff in T;repeat rewrite Z.ltb_ge in T;
     try rewrite Z.leb_gt in T]
 end. lia.
Qed.

Lemma representative g t :
 10922<=Z.abs g<=21845 -> 10923<=Z.abs t<=21845 ->
 exists b, (b=t \/ b=t-32768 \/ b=t+32768) /\
 ((10922<=g<=21845 /\ 10922<=b<=21845) \/
  (-21845<=g<= -10922 /\ -21845<=b<= -10922)).
Proof.
 intros G T. destruct (Z_le_dec 0 g),(Z_le_dec 0 t).
 - exists t. lia.
 - exists (t+32768). lia.
 - exists (t-32768). lia.
 - exists t. lia.
Qed.

Theorem stays n h s :
 glance n h -> core n s -> glance n (slide h s).
Proof.
 unfold glance,core,slide. intros G T.
 destruct (representative _ _ G T) as [b [B C]].
 destruct (short_spec (n-h)) as [_ [i I]].
 destruct (short_spec (n-s)) as [_ [j J]].
 destruct (short_spec (h-s)) as [D [k K]].
 pose proof (between _ (b-short (n-h)) D ltac:(lia) ltac:(lia)) as R.
 destruct (short_spec (s+adjusted (short (h-s)))) as [_ [l L]].
 destruct (short_spec (n-short (s+adjusted (short (h-s))))) as [E [m M]].
 clear G T B J D. lia.
Qed.

Definition reflected n s := short (n-short (s-n)+32768).
Definition leaves h s := glance (-18872) h /\ 16384<=s<=35741 /\
 passes (-18872) (slide h s).
Lemma bend h s : leaves h s ->
 16384<=s<=24818 /\ reflected (-18872) s= -4976-s.
Proof.
 intros [G [S A]]. assert (B:~core (-18872) s) by
  (intro H;apply A;exact (stays _ _ _ G H)).
 unfold core in B.
 destruct (short_spec (-18872-s)) as [D [i I]].
 unfold reflected.
 destruct (short_spec (s- -18872)) as [E [j J]].
 destruct (short_spec (-18872-short (s- -18872)+32768)) as [F [k K]].
 lia.
Qed.

(** Bins touched by the entire range of 16-bit reflected headings.
    The speed-four case uses the same sine/cosine pair as a ground
    reflection. Compare rounded products directly as binary32. *)
Definition component dirs k :=
 match nth_error dirs k with
 | Some (Init_float32 x,Init_float32 z) =>
   let vx:=Float32.mul (single_int 4) x in
   let vz:=Float32.mul (single_int 4) z in
   ClimbBarrier.finite vx && ClimbBarrier.finite vz &&
   Float32.cmp Cle vx (word 3213836288) &&
   Float32.cmp Cle (word 3228946432) vz
 | _ => false end.
Definition table dirs := forallb (component dirs) (seq 2233 529).
Lemma jp : table ClimbBarrier.dj=true.
Proof. vm_compute;reflexivity. Qed.
Lemma us : table ClimbBarrier.du=true.
Proof. vm_compute;reflexivity. Qed.
Lemma vectors dirs h s : table dirs=true -> leaves h s ->
 component dirs (RoryCosine.bin (reflected (-18872) s))=true.
Proof.
 intros T H. destruct (bend _ _ H) as [B C].
 unfold table in T. rewrite forallb_forall in T. apply T.
 rewrite C. unfold RoryCosine.bin. apply in_seq.
 replace ((-4976-s) mod 65536) with (60560-s) by
  (replace (-4976-s) with (60560-s+(-1)*65536) by lia;
   rewrite Z.mod_add by lia;rewrite Z.mod_small by lia;reflexivity).
 pose proof (Z.mod_pos_bound (60560-s) 16 ltac:(lia)) as F.
 pose proof (Z.div_mod (60560-s) 16 ltac:(lia)) as L.
 split.
 - apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. change (2233<=(60560-s)/16). lia.
 - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. change ((60560-s)/16<2762). lia.
Qed.
Definition boundary :=
 SlideOffset.boundary /\ Uphill.angles /\
 (forall n h s,glance n h -> core n s -> glance n (slide h s)) /\
 (forall h s,leaves h s ->
    16384<=s<=24818 /\ reflected (-18872) s= -4976-s /\
    component ClimbBarrier.dj (RoryCosine.bin (reflected (-18872) s))=true /\
    component ClimbBarrier.du (RoryCosine.bin (reflected (-18872) s))=true).
Theorem checked : boundary.
Proof.
 split;[exact slide_offset_checked|]. split;[exact Uphill.angles_ok|].
 split;[exact stays|]. intros h s H. destruct (bend _ _ H) as [A B].
 split;[exact A|]. split;[exact B|]. split; eapply vectors;eauto using jp,us.
Qed.
End GlanceExit.
Theorem glance_exit_checked : GlanceExit.boundary.
Proof. exact GlanceExit.checked. Qed.
