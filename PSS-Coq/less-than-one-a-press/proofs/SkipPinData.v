(** A first-landing test for the airborne butt slide after skipping Rory's pin.
    This is a conditional certificate. A controller trace supplies the launch
    and the bounds on the difference between the accumulated motion and the
    actual floor query. No initial pose or collision outcome is assumed reachable. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From Flocq Require Import Binary Core.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource GroundSpeed
  T11Ground T11Facing EarlyGround Brake868 RoryCosine RorySteering
  RoryFlight Landing1494.
Import ListNotations PSSMesh.

Module SkipPinData.
Module B := Brake868.
Module E := EarlyGround.
Module F := T11Facing.
Module K := RorySteering.
Local Open Scope Z_scope.

(** A broad first pass using X, Z and height. Test the actual binary32
    slope only when the cheaper bounds leave a possible contact. *)
Definition phi p := 11*B.z p-4*B.px p.
Definition tilt p := phi p + 25*(B.y p+2835).
Definition sumxz p := B.px p+B.z p.
Definition flank p := sumxz p - B.y p.
Definition region t :=
  (-3060 <=? B.low B.y t) &&
  ((859 <=? B.low B.px t) ||
   ((-2590 <=? B.low B.y t) && (B.high sumxz t <=? -7133) && (B.high flank t <=? -4687)) ||
   ((-53825 <=? B.low phi t) && (-53825 <=? B.low tilt t))).
Definition high_enough t :=
  Float32.cmp Cge (normal_y (normal t)) (word 1065098332).
Definition row t :=
 (B.y (normal t) <=? 0) || (B.high B.y t <=? -8191) ||
 (-2342 <? B.low B.y t) ||
 (75*B.high B.px t-102*B.low B.y t <? 147402) ||
 (-572427 <? 75*B.low B.z t+102*B.low B.y t) ||
 (75*B.high B.z t-102*B.low B.y t <? -298173) ||
 region t || negb (high_enough t).
Definition mesh d := headers d && forallb (fun n =>
 match B.decode d (Z.of_nat n) with Some t => row t | _ => false end)
 (seq 0 1126).
Lemma jp_mesh : mesh E.jp = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_mesh : mesh E.us = true. Proof. vm_compute. reflexivity. Qed.

(** Use integers at scale 2^34, including the small nonzero table entries
    near a cardinal heading. No trigonometric approximation is needed. *)
Definition fixed (f : float32) : option Z :=
 match f with
 | B754_zero _ _ _ => Some 0
 | B754_finite _ _ s m e _ =>
    let i := if s then Z.neg m else Z.pos m in
    if e =? -23 then Some (i*2048) else
    if e =? -24 then Some (i*1024) else
    if e =? -25 then Some (i*512) else
    if e =? -26 then Some (i*256) else
    if e =? -27 then Some (i*128) else
    if e =? -28 then Some (i*64) else
    if e =? -29 then Some (i*32) else
    if e =? -30 then Some (i*16) else
    if e =? -31 then Some (i*8) else
    if e =? -32 then Some (i*4) else
    if e =? -33 then Some (i*2) else
    if e =? -34 then Some (i*1) else None
 | _ => None end.

Lemma exact_fixed f i : fixed f = Some i ->
 real32 f = (IZR i / 17179869184)%R.
Proof.
 destruct f as [s| | |s m e H]; try discriminate.
 - intro E0. inversion E0. cbn [real32 B2R]. lra.
 - unfold fixed.
   repeat match goal with
   | |- context [if ?e =? ?k then _ else _] =>
     destruct (e =? k) eqn:D; [apply Z.eqb_eq in D; subst e | clear D]
   end; try discriminate; intro T; inversion T; subst i;
     destruct s; try rewrite mult_IZR; try rewrite neg_IZR;
     cbn [real32 B2R]; unfold F2R; cbn [Fnum Fexp];
     unfold SpecFloat.cond_Zopp; cbn [Z.opp];
     repeat match goal with
     | |- context [bpow radix2 (-23)] => change (bpow radix2 (-23)) with (/8388608)%R
     | |- context [bpow radix2 (-24)] => change (bpow radix2 (-24)) with (/16777216)%R
     | |- context [bpow radix2 (-25)] => change (bpow radix2 (-25)) with (/33554432)%R
     | |- context [bpow radix2 (-26)] => change (bpow radix2 (-26)) with (/67108864)%R
     | |- context [bpow radix2 (-27)] => change (bpow radix2 (-27)) with (/134217728)%R
     | |- context [bpow radix2 (-28)] => change (bpow radix2 (-28)) with (/268435456)%R
     | |- context [bpow radix2 (-29)] => change (bpow radix2 (-29)) with (/536870912)%R
     | |- context [bpow radix2 (-30)] => change (bpow radix2 (-30)) with (/1073741824)%R
     | |- context [bpow radix2 (-31)] => change (bpow radix2 (-31)) with (/2147483648)%R
     | |- context [bpow radix2 (-32)] => change (bpow radix2 (-32)) with (/4294967296)%R
     | |- context [bpow radix2 (-33)] => change (bpow radix2 (-33)) with (/8589934592)%R
     | |- context [bpow radix2 (-34)] => change (bpow radix2 (-34)) with (/17179869184)%R
     end; field.
Qed.

Definition angle k := 16*k-65536.
Definition test k a c :=
 match fixed a,fixed c with
 | Some s,Some z =>
    (s <=? 0) && (-1415*17179869184 <=? 1000*(s+z)) &&
    (1026*(11*z-4*s) <=? 17179869184*Z.max 0 (angle k+20596))
 | _,_ => false end.
Fixpoint scan k (l:list (init_data*init_data)) :=
 match l with
 | [] => true
 | p::r => ((angle k <? -32768) || (-7696 <? angle k) ||
    match p with (Init_float32 a,Init_float32 c) => test k a c | _ => false end)
    && scan (k+1) r
 end.
Lemma jp_scan : scan 0 (F.dirs F.jp) = true. Proof. vm_compute. reflexivity. Qed.
Lemma us_scan : scan 0 (F.dirs F.us) = true. Proof. vm_compute. reflexivity. Qed.
Lemma pick k l j a c :
 scan k l = true -> nth_error l j = Some (Init_float32 a, Init_float32 c) ->
 -32768 <= angle (k+Z.of_nat j) <= -7696 -> test (k+Z.of_nat j) a c = true.
Proof.
 revert k j. induction l as [|p r IH]; intros k [|j] S H L; try discriminate.
 - inversion H; subst p. simpl in S. apply andb_true_iff in S as [S _].
   rewrite !orb_true_iff,!Z.ltb_lt in S. rewrite Z.add_0_r in L |- *.
   destruct S as [[S|S]|S]; [lia|lia|exact S].
 - simpl in S. apply andb_true_iff in S as [_ S].
   replace (k+Z.of_nat (Datatypes.S j)) with (k+1+Z.of_nat j) in L |- * by lia.
   exact (IH _ _ S H L).
Qed.
End SkipPinData.
