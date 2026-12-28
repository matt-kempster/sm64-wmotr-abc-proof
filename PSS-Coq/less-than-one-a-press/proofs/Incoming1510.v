(** Incoming air slide before the double launch at 1510. Face yaw, stored
    slide yaw and position corrections are deliberately distinct. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats.
From PSS.Proofs Require Import Mesh RailGate ChargeLimit T11Ground T11Facing
  Rail1177 WallOrders YawCosts SkipPinData SkipGround StaticGap Plane32
  EarlyGround Headroom Relaunch.
Import PSSMesh ListNotations.

Module Incoming1510.
Import SkipPinData.
Local Open Scope Z_scope.

Definition stored table :=
  YawCosts.octant table (-14224) = false /\
  YawCosts.octant table (-14225) = true /\
  YawCosts.octant table (-14216) = true.

(** Every ordinary static support spanning this elevation band. *)
Definition region t := (B.high B.y t <? -2401) || (-1499 <? B.low B.y t) ||
                       (B.high B.px t <=? 2378).
Definition mesh d := forallb (fun f=>match f with
  | Some t => region t | None => false end) (Relaunch.floors d).

(** A generously rounded envelope for up to 21 movements, counting
    backward from an arrival yaw in [-14736,-13712]. *)
Definition cap i :=
 if (3014 <=? i) && (i <=? 3399) then -58800000 else
 if (2822 <=? i) && (i <=? 3591) then -46900000 else -21800000.
Definition valid i (e:init_data) :=
 if (2533 <=? i) && (i <=? 3880) then
  match e with
  | Init_float32 a => match Rail1177.scaled a with
    | Some k => (k <=? cap i) && T11Facing.bounded a
    | None => false end
  | _ => false end
 else true.
Fixpoint entries (i:Z) (d:list init_data) : bool :=
 match d with
 | [] => true
 | e::l => valid i e && entries (i+1) l
 end.

Lemma index_ok d i n e :
 entries i d=true -> nth_error d n=Some e -> valid (i+Z.of_nat n) e=true.
Proof.
 revert i n. induction d as [|a l IH]; intros i [|n] C N; try discriminate.
 - inversion N; subst. simpl in C. apply andb_true_iff in C.
   rewrite Z.add_0_r. exact (proj1 C).
 - cbn [entries] in C. apply andb_true_iff in C.
   rewrite Nat2Z.inj_succ. replace (i+Z.succ (Z.of_nat n)) with (i+1+Z.of_nat n) by lia.
   exact (IH _ n (proj2 C) N).
Qed.

Definition step_cost j := if j <? 6 then 262 else if j <? 12 then 209 else 95.
Definition cost j := if j <=? 6 then 262*j else if j <=? 12 then 1572+209*(j-6)
                     else 2826+95*(j-12).
Lemma increase j : 0<=j -> cost (j+1)=cost j+step_cost j.
Proof.
 unfold cost,step_cost. repeat match goal with
 | |- context[if ?c then _ else _] => destruct c eqn:? end; lia.
Qed.

Definition bin a := (a+65536)/16.
Definition cone j a := -14736-513*j<=a<= -13712+513*j.
Lemma table_entry table j a b :
 entries 0 table=true -> 0<=j<=20 -> cone j a ->
 nth_error table (Z.to_nat (bin a))=Some (Init_float32 b) ->
 exists k, Rail1177.scaled b=Some k /\ T11Facing.bounded b=true /\
  k <= (if j <? 6 then -58800000 else if j <? 12 then -46900000 else -21800000).
Proof.
 intros T J A H. pose proof (index_ok _ _ _ _ T H) as W.
 unfold cone in A.
 pose proof (Z.div_mod (a+65536) 16 ltac:(lia)) as DM.
 pose proof (Z.mod_pos_bound (a+65536) 16 ltac:(lia)) as MB.
 assert (I:2533<=bin a<=3880) by (unfold bin;lia).
 rewrite Z.add_0_l,Z2Nat.id in W by lia.
 unfold valid in W. rewrite (proj2 (Z.leb_le _ _) (proj1 I)),
 (proj2 (Z.leb_le _ _) (proj2 I)) in W.
 cbn [andb] in W. destruct (Rail1177.scaled b) as [k|] eqn:K; try discriminate.
 apply andb_true_iff in W as [L B0]. apply Z.leb_le in L.
 exists k. split;[reflexivity|]. split;[exact B0|].
 unfold cap in L. unfold bin in L.
 destruct (j <? 6) eqn:S0.
 - assert (A0: (3014 <=? (a+65536)/16) && ((a+65536)/16 <=? 3399) = true)
     by (apply andb_true_iff; split; apply Z.leb_le; lia).
   now rewrite A0 in L.
 - destruct (j <? 12) eqn:S1.
   + assert (A1: (2822 <=? (a+65536)/16) && ((a+65536)/16 <=? 3591) = true)
       by (apply andb_true_iff; split; apply Z.leb_le; lia).
     rewrite A1 in L.
     destruct ((3014 <=? (a+65536)/16) && ((a+65536)/16 <=? 3399)); lia.
   + destruct ((3014 <=? (a+65536)/16) && ((a+65536)/16 <=? 3399));
     destruct ((2822 <=? (a+65536)/16) && ((a+65536)/16 <=? 3591)); lia.
Qed.

Local Open Scope R_scope.
Lemma x_cost table j a b v :
 entries 0 table=true -> (0<=j<=20)%Z -> cone j a ->
 nth_error table (Z.to_nat (bin a))=Some (Init_float32 b) ->
 finite32 v -> 300<=real32 v<=512 ->
 real32 (Float32.mul v b)<= -IZR (step_cost j).
Proof.
 intros T J A H V L. destruct (table_entry _ _ _ _ T J A H) as (k&K&U&D).
 apply T11Facing.unit in U as [F W]. apply Rail1177.scaled_exact in K.
 destruct (T11Ground.mul13 v b V F ltac:(nra)) as [_ [_ [_ P]]].
 rewrite K in P. apply IZR_le in D.
 assert (R:IZR k<=0).
 { destruct (j <? 6)%Z; destruct (j <? 12)%Z; lra. }
 assert (Q:real32 v*(IZR k/67108864)<=300*(IZR k/67108864)) by nra.
 unfold step_cost. destruct (j <? 6)%Z; destruct (j <? 12)%Z; lra.
Qed.

(** Sum of the full intended horizontal velocities. The difference
    between that sum and the observed movement is charged separately. *)
Inductive flight (table:list init_data) : Z -> R -> Prop :=
| finish : flight table 0 0
| earlier : forall j dx a b v,
    flight table j dx -> (0<=j<=20)%Z -> cone j a ->
    nth_error table (Z.to_nat (bin a))=Some (Init_float32 b) ->
    finite32 v -> 300<=real32 v<=512 ->
    flight table (j+1) (dx+real32 (Float32.mul v b)).

Lemma charge table n dx : entries 0 table=true -> flight table n dx ->
 dx<= -IZR (cost n).
Proof.
 intros T H. induction H as [|j dx a b v S IH J A H V L].
 - change (0<= -0). lra.
 - pose proof (x_cost _ _ _ _ _ T J A H V L) as C.
   rewrite increase, plus_IZR by lia. lra.
Qed.

Lemma at_height (upper lower east x:Z) y h :
 (((upper <? -2401) || (-1499 <? lower) || (east <=? 2378))%Z=true) ->
 IZR x<=IZR east -> IZR lower<=h<=IZR upper ->
 -2400<=y<= -1500 -> -1/8<=y-h<=1/8 -> IZR x<=2378.
Proof.
 intros M X W Y R.
 rewrite !orb_true_iff, !Z.ltb_lt, Z.leb_le in M.
 destruct M as [[M|M]|M]; [apply IZR_lt in M|apply IZR_lt in M|apply IZR_le in M];lra.
Qed.

Local Opaque StaticGap.whole StaticGap.group.
Lemma east d i t x z :
 Plane32.all_faces d -> mesh d=true -> Relaunch.site d i t x z ->
 -2400<=real32 (Headroom.height t x z)<= -1500 -> IZR x<=2378.
Proof.
 intros P M S Y.
 destruct (Relaunch.project _ _ _ _ _ P S) as (h&H&_&_&R).
 destruct (SkipGround.project _ _ _ _ H) as [X [W _]].
 unfold SkipGround.spans in X,W.
 unfold mesh in M. rewrite forallb_forall in M.
 specialize (M _ (StaticGap.member _ _ _ _ (proj1 S))).
 change (region t=true) in M.
 exact (at_height (B.high B.y t) (B.low B.y t) (B.high B.px t) x _ h M (proj2 X) W Y R).
Qed.

Definition necessary d table := forall i t x z X Xend n dx,
 Relaunch.site d i t x z ->
 -2400<=real32 (Headroom.height t x z)<= -1500 -> X<=IZR x+1 ->
 flight table n dx -> 1575<=Xend ->
 ((10<=n)%Z -> 1604<=Xend-X-dx) /\
 ((12<=n)%Z -> 2022<=Xend-X-dx) /\
 ((16<=n)%Z -> 2402<=Xend-X-dx).
Local Opaque Headroom.height.
Lemma needed d table : Plane32.all_faces d -> mesh d=true -> entries 0 table=true ->
 necessary d table.
Proof.
 intros P M T i t x z X Xend n dx S Y A H B0.
 pose proof (east _ _ _ _ _ P M S Y) as V.
 pose proof (charge _ _ _ T H) as W.
 assert (K:(10<=n -> 2408<=cost n)%Z /\
  (12<=n -> 2826<=cost n)%Z /\ (16<=n -> 3206<=cost n)%Z).
 { intros. unfold cost. destruct (n <=? 6)%Z; destruct (n <=? 12)%Z; lia. }
 destruct K as [L [D G]].
 repeat split; intro C; [specialize (L C); apply IZR_le in L|
   specialize (D C); apply IZR_le in D|specialize (G C); apply IZR_le in G];lra.
Qed.

Definition boundary :=
 YawCosts.slide_calls=true /\ stored WallOrders.jp_atan /\ stored WallOrders.us_atan /\
 necessary E.jp F.jp /\ necessary E.us F.us.
Lemma jp_mesh : mesh E.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us_mesh : mesh E.us=true. Proof. vm_compute. reflexivity. Qed.
Lemma jp_columns : entries 0 F.jp=true. Proof. vm_compute. reflexivity. Qed.
Lemma us_columns : entries 0 F.us=true. Proof. vm_compute. reflexivity. Qed.
Theorem checked : boundary.
Proof.
 destruct Plane32.checked as [J U].
 split;[exact (proj1 YawCosts.discrete_checked)|].
 split;[vm_compute;repeat split;reflexivity|].
 split;[vm_compute;repeat split;reflexivity|].
 exact (conj (needed _ _ J jp_mesh jp_columns) (needed _ _ U us_mesh us_columns)).
Qed.
End Incoming1510.
Theorem incoming1510_checked : Incoming1510.boundary.
Proof. exact Incoming1510.checked. Qed.
