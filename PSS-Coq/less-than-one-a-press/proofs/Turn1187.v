(** A necessary launch window after 1193/1194 -> 1187/1188.
    No existence of a contact, selected support, input, or flight is assumed
    globally. The compared flight lets the stick change at every update. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Integers Floats.
From LessThanOneAPress.Generated Require jp_math_util us_math_util.
From PSS.Proofs Require Import Mesh EarlyGround EastTurn SecondTurn T11Facing
  RailGate YawControl FreshSlide FreshAir RorySteering ReturnAir Source FrontData SkipPinData RoryCosine.
Import ListNotations SecondTurn.
Module Turn1187.
Local Open Scope Z_scope.
Definition floor_yaw d t i :=
 match PSSMesh.face d i with
 | Some tri => option_map short (EastTurn.surface_yaw t tri)
 | None => None
 end.
Definition rest := [-31491;-23289;-31501;-32595;-32768].
Definition data d t :=
 map (EastTurn.yaw d t) [1135;1136;1008;1009;1199;1200;1193;1194;1187;1188] =
 map (@Some Z) [7757;7757;-24245;-24245;11548;11548;-1297;-1297;-14177;-14177] /\
 map (floor_yaw d t) [1513;1499;1512;1517;1518;1583;1584;1220;1541] =
 map (@Some Z) [-20634;-31491;-23289;-31501;-32595;-32595;-32768;-32768;-32768].
Lemma jp : data EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable).
Proof. split; vm_compute; reflexivity. Qed.
Lemma us : data EarlyGround.us (gvar_init us_math_util.v_gArctanTable).
Proof. split; vm_compute; reflexivity. Qed.

Definition front a := bounce 11548 (bounce (-24245) (bounce 7757 a)).
Definition back h := bounce (-14177) (bounce (-1297) h).
Definition hits h := 16384<=h<=32767 /\ passes (-1297) h /\
                     passes (-14177) (bounce (-1297) h).
Lemma before a : -3000<=a<=3000 -> front a=21564-a.
Proof.
 intro A. unfold front,bounce,EastTurn.turn.
 rewrite (small (7757-(a-7757))) by lia.
 destruct (short_spec (-24245-(7757-(a-7757) - -24245))) as [R [k K]].
 destruct (short_spec (11548-(short (-24245-(7757-(a-7757) - -24245))-11548))) as [T [j J]].
 lia.
Qed.
Lemma outgoing h : hits h -> 20549<=h /\ back h=h-25760 /\ -5211<=back h<=7007.
Proof.
 intros [H [P _]]. unfold passes in P.
 assert (L:20549<=h).
 { destruct (Z_le_gt_dec 20549 h);[assumption|].
   rewrite small in P by lia. lia. }
 unfold back,bounce,EastTurn.turn.
 destruct (short_spec (-1297-(h - -1297))) as [U [k K]].
 destruct (short_spec (-14177-(short (-1297-(h - -1297)) - -14177))) as [V [j J]].
 lia.
Qed.
Definition selects p y := FreshSlide.good (Int.repr p) (Int.repr y).
Definition agrees y :=
 Bool.eqb (selects (-20634) y) (y <=? -4251) &&
 forallb (fun p => negb (selects p y)) rest.
Fixpoint test (k:nat) lo :=
 match k with O=>agrees lo | S j=>test j lo && test j (lo+2^Z.of_nat j) end.
Lemma cover k lo : test k lo=true -> forall y, lo<=y<lo+2^Z.of_nat k -> agrees y=true.
Proof.
 revert lo. induction k as [|k IH];intros lo T y R.
 - change (lo<=y<lo+1) in R. replace y with lo by lia. exact T.
 - cbn [test] in T. apply andb_true_iff in T as [A B].
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in R by lia.
   destruct (Z_lt_dec y (lo+2^Z.of_nat k)).
   + apply (IH _ A); lia.
   + apply (IH _ B); lia.
Qed.
Definition choice := forall h, hits h ->
 (selects (-20634) (back h)=true <-> h<=21509) /\
 (forall p, In p rest -> selects p (back h)=false).
Lemma use_check : test 14 (-5211)=true -> choice.
Proof.
 intros T h H. destruct (outgoing h H) as [_ [E R]].
 pose proof (cover _ _ T (back h) ltac:(change (-5211<=back h< -5211 + 16384);lia)) as C.
 unfold agrees in C. apply andb_true_iff in C as [A B].
 apply (proj1 (Bool.eqb_true_iff _ _)) in A. split.
 - rewrite A, Z.leb_le. lia.
 - intros p P. rewrite forallb_forall in B. specialize (B p P).
   now apply negb_true_iff.
Qed.

(** Permit any new slide direction. The first grounded action can
    correct the facing by 512 before the flight even starts. *)
Definition limit table := forall h d s n y v,
 hits h -> ReturnAir.flight table (YawControl.slide (back h) d) s n y v ->
 n<=30 -> (real32 s<=1217/4)%R -> (real32 FreshAir.landing<=real32 v)%R ->
 ReturnAir.gap y<=512 ->
 20549<=h<=20608 /\ -5211<=back h<= -5152 /\
 (forall a, -3000<=a<=3000 -> front a=h -> 956<=a<=1015).
Lemma limit_ok table : ReturnAir.window table -> limit table.
Proof.
 intros W h d s n y v H T N S V Y.
 specialize (W _ _ _ _ _ T N S V).
 destruct (outgoing h H) as [L [E R]].
 destruct (YawControl.sliding_limit (back h) d) as [k K].
 assert (D: -32768<=YawControl.slide (back h) d<=32767).
 { unfold YawControl.slide. exact (proj1 (short_spec _)). }
 assert (F: -5723<=YawControl.slide (back h) d<=7519) by lia.
 unfold ReturnAir.gap,RorySteering.dist in W,Y.
 rewrite Z.mod_small in W by lia.
 rewrite Z.min_l in W by lia.
 split;[lia|]. split;[lia|]. intros a A C. rewrite (before _ A) in C. lia.
Qed.
(** For the tested region at 1136, even an arbitrary number of straight
    grounded quarters cannot reach 1008/1009 without a large correction.
    dx,dz include every displacement beyond the ordinary heading vector,
    including pushes, quarter-step rounding and any geometry passes. *)
Module Q := SkipPinData.
Definition plane d :=
 FrontData.coefficients d 1008 (word 3208295182) (word 3207538614) (word 3310441890) &&
 FrontData.coefficients d 1009 (word 3208295182) (word 3207538614) (word 3310441890) &&
 forallb (fun i=>match PSSMesh.face d i with
   | Some (( (_,_,a), (_,_,b)), (_,_,c)) =>
      (a<=? -3419) && (b<=? -3419) && (c<=? -3419)
   | _=>false end) [1008;1009].
Definition steep row :=
 match row with
 | (Init_float32 a,Init_float32 b) =>
    match Q.fixed a,Q.fixed b with
    | Some x,Some z => 89*x<=?500*z
    | _,_=>false end
 | _=>false end.
Definition sector t := forallb steep (firstn 4 (skipn 906 (T11Facing.dirs t)))=true.
Lemma member {A} (d:list A) start width i e :
  (start <= i < start + width)%nat -> nth_error d i = Some e ->
  In e (firstn width (skipn start d)).
Proof.
  revert d i. induction start as [|k IH]; intros d i I H.
  - simpl. revert d i I H. induction width as [|w IH]; intros d i I H; [lia|].
    destruct d as [|a d]; destruct i; simpl in *; try discriminate.
    + left. congruence.
    + right. apply IH with i; [lia|exact H].
  - destruct d as [|a d]; destruct i; try lia; simpl in *; try discriminate.
    apply IH with i; [lia|exact H].
Qed.
Lemma sector_ok t h a c : sector t -> 956<=h<=1015 ->
 RorySteering.lookup t (bounce 7757 h) a c ->
 (89*real32 a <= 500*real32 c)%R.
Proof.
 intros D H L. unfold sector in D. rewrite forallb_forall in D.
 unfold RorySteering.lookup in L.
 eapply member with (start:=906%nat) (width:=4%nat) in L.
 - specialize (D _ L). cbn [steep] in D.
   destruct (Q.fixed a) as [i|] eqn:A;[|discriminate].
   destruct (Q.fixed c) as [j|] eqn:C;[|discriminate].
   apply Z.leb_le in D. apply IZR_le in D.
   rewrite !mult_IZR in D.
   rewrite (Q.exact_fixed _ _ A),(Q.exact_fixed _ _ C). lra.
 - unfold RoryCosine.bin,bounce,EastTurn.turn.
   rewrite small by lia. rewrite Z.mod_small by lia.
   assert (B:906<=(7757-(h-7757))/16) by (apply Z.div_le_lower_bound;lia).
   assert (C:(7757-(h-7757))/16<910) by (apply Z.div_lt_upper_bound;lia).
   split; [apply Nat2Z.inj_le|apply Nat2Z.inj_lt]; rewrite Z2Nat.id by lia;
     change (Z.of_nat 906) with 906; try change (Z.of_nat (906+4)) with 910; lia.
Qed.
Local Open Scope R_scope.
Definition correction t := forall h a c x z r dx dz u w,
 (956<=h<=1015)%Z -> RorySteering.lookup t (bounce 7757 h) a c ->
 x<= -6431 -> -3816<=z -> 0<=r ->
 u=x+r*real32 a+dx -> w=z+r*real32 c+dz ->
 w<= -3418 ->
 real32 (word 3208295182)*u + real32 (word 3207538614)*w +
     real32 (word 3310441890)<=51 ->
 975/2 < (89/500)*dx-dz.
Lemma shift t : sector t -> correction t.
Proof.
 intros S h a c x z r dx dz u w H L X Z0 R U W P B.
 pose proof (Rmult_le_compat_l r _ _ R (sector_ok _ _ _ _ S H L)) as V.
 rewrite (Q.exact_fixed (word 3208295182) (-12529186816)%Z ltac:(vm_compute;reflexivity)) in B.
 rewrite (Q.exact_fixed (word 3207538614) (-11754461184)%Z ltac:(vm_compute;reflexivity)) in B.
 change (real32 (word 3310441890)) with (-13718946 * /4096) in B.
 lra.
Qed.
Local Open Scope Z_scope.
Lemma table_checked : test 14 (-5211)=true.
Proof. vm_compute. reflexivity. Qed.
Definition boundary :=
 data EarlyGround.jp (gvar_init jp_math_util.v_gArctanTable) /\
 data EarlyGround.us (gvar_init us_math_util.v_gArctanTable) /\
 EastTurn.JP.code=true /\ EastTurn.US.code=true /\ guards=true /\
 FreshSlide.boundary /\ YawControl.boundary /\ choice /\
 back (front 0)= -4196 /\ selects (-20634) (back (front 0))=false /\
 plane EarlyGround.jp=true /\ plane EarlyGround.us=true /\
 correction T11Facing.jp /\ correction T11Facing.us /\
 limit T11Facing.jp /\ limit T11Facing.us.
Theorem checked : boundary.
Proof.
 destruct ReturnAir.checked as [[_ [J _]] [_ [U _]]].
 refine (conj jp (conj us (conj (proj1 EastTurn.checked)
   (conj (proj1 (proj2 EastTurn.checked)) (conj _
   (conj FreshSlide.checked (conj YawControl.checked (conj (use_check table_checked)
   _)))))))).
 - vm_compute; reflexivity.
 - split; [reflexivity|]. split; [vm_compute;reflexivity|].
   split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
   split; [apply shift;vm_compute;reflexivity|]. split; [apply shift;vm_compute;reflexivity|].
   exact (conj (limit_ok _ J) (limit_ok _ U)).
Qed.
End Turn1187.
Theorem turn1187_checked : Turn1187.boundary.
Proof. exact Turn1187.checked. Qed.
