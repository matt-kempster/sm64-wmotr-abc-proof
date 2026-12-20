(** The +20560 direction on the fast return. All physical statements
    expose the movement assumptions. Sine table bounds use generated JP
    and US data. The guard calculus is the one in WallOrders. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate T11Facing InsideRail
  EastTurn SecondTurn Shortcut1194 WallOrders Aim1001 YawControl.
Import ListNotations PSSMesh EastTurn SecondTurn WallOrders YawControl.
Module Yaw1201.
Local Open Scope Z_scope.

Definition geometry d table :=
  map (yaw d table) [735;770;1135;1007;1204;1015;1201;1202] =
    map (@Some Z) [32768;-16384;7757;-20277;14002;-18776;13925;13925] /\
  PSSMesh.face d 1135 = Some ((-5790,-3590,-4473),(-5790,-3487,-4473),(-6564,-3638,-3761)) /\
  PSSMesh.face d 1015 = Some ((-695,-2928,-4526),(-695,-2825,-4526),(-562,-2733,-5096)) /\
  PSSMesh.face d 1201 = Some ((-1493,-2835,-5435),(-1493,-2733,-5435),(-1634,-2825,-4848)).

Definition line := [7757;-20277;14002;-18776;13925].
Definition chain a b c d e r :=
  turns 7757 a b /\ turns (-20277) b c /\ turns 14002 c d /\
  turns (-18776) d e /\ turns 13925 e r.
Definition signed_yaw h := -32768 <= h <= 32767.
Definition bin r := 20560 <= r <= 20575.

Lemma reverse n a b : signed_yaw a -> turns n a b -> a = bounce n b.
Proof.
  intros A [_ E]. unfold signed_yaw in A. unfold bounce, turn in *.
  destruct (short_spec (n-(a-n))) as [_ [k K]].
  destruct (short_spec (n-(b-n))) as [B [j J]]. lia.
Qed.
Lemma signed_after n a b : turns n a b -> signed_yaw b.
Proof. intros [_ <-]. apply (proj1 (short_spec _)). Qed.

(** General inverse for arbitrary known turning orders, with the same
    glancing guard in reverse. A normal may be 32768 in the wall table. *)
Lemma invert_turn n h r : signed_yaw h -> turns n h r -> turns n r h.
Proof.
  intros H T. split.
  - destruct T as [P E]. unfold passes in *. intro B. apply P.
    unfold bounce,turn in E.
    destruct (short_spec (n-h)) as [A [i I]].
    destruct (short_spec (n-r)) as [C [j J]].
    destruct (short_spec (n-(h-n))) as [_ [k K]].
    assert (L : short (n-h) + short (n-r) = 65536*(i+j-k)) by lia.
    lia.
  - symmetry. exact (reverse n _ _ H T).
Qed.
Lemma compose ns tail h r e : sequence ns h r -> sequence tail r e ->
  sequence (ns++tail) h e.
Proof.
  intros P Q. induction P as [|n ns a b c T S IH].
  - exact Q.
  - cbn. eapply more; [exact T|exact (IH Q)].
Qed.
Lemma reverse_path ns h r : sequence ns h r -> signed_yaw h -> sequence (rev ns) r h.
Proof.
  intro P. induction P as [|n ns a b c T S IH]; intro H.
  - constructor.
  - cbn. eapply compose; [apply IH; exact (signed_after n a b T)|].
    eapply more; [exact (invert_turn n a b H T)|constructor].
Qed.
Definition query ns target := forward (rev ns) target.
Lemma any_target ns h r : signed_yaw h -> signed_yaw r ->
  (sequence ns h r <-> query ns r = Some h).
Proof.
  intros H R. unfold query. rewrite forward_checked. split.
  - intro P. exact (reverse_path _ _ _ P H).
  - intro P. pose proof (reverse_path _ _ _ P R) as B. now rewrite rev_involutive in B.
Qed.
Lemma unique ns h r x : signed_yaw h -> signed_yaw r ->
  query ns r = Some x -> sequence ns h r -> h=x.
Proof. intros H R Q P. apply (any_target ns h r H R) in P. congruence. Qed.

Definition queries :=
  (forall ns h r, signed_yaw h -> signed_yaw r ->
    (sequence ns h r <-> query ns r = Some h)) /\
  (forall ns h r x, signed_yaw h -> signed_yaw r ->
    query ns r = Some x -> sequence ns h r -> h=x) /\
  query [13925] 20560 = Some 7290 /\ query [13925] (-12208) = Some (-25478) /\
  query line 20560 = Some (-2158) /\
  query [2963] (-14032) = None.
Lemma queries_checked : queries.
Proof.
  split; [exact any_target|]. split; [exact unique|]. vm_compute; repeat split; reflexivity.
Qed.

Lemma input1201 e r : signed_yaw e -> turns 13925 e r -> bin r ->
  e = 27850-r /\ 7275 <= e <= 7290.
Proof.
  intros E T R. pose proof (reverse _ _ _ E T) as Y.
  unfold bin in R. unfold bounce,turn in Y. rewrite small in Y by lia. lia.
Qed.

Definition inverse := forall a b c d e r,
  signed_yaw a -> chain a b c d e r -> bin r ->
  e = 27850-r /\ d = 134+r /\ c = 27870-r /\
  b = r-2888 /\ a = 18402-r /\ -2173 <= a <= -2158.
Lemma inverse_checked : inverse.
Proof.
  intros a b c d e r A (B&C&D&E&R) Y.
  destruct (input1201 _ _ (signed_after _ _ _ E) R Y) as [H I].
  pose proof (reverse _ _ _ (signed_after _ _ _ D) E) as F.
  pose proof (reverse _ _ _ (signed_after _ _ _ C) D) as G.
  pose proof (reverse _ _ _ (signed_after _ _ _ B) C) as J.
  pose proof (reverse _ _ _ A B) as K.
  unfold bin in Y. unfold bounce,turn in F,G,J,K.
  destruct (short_spec (-18776-(e- -18776))) as [U [u V]].
  assert (L : d=134+r) by lia.
  rewrite small in G by lia.
  destruct (short_spec (-20277-(c- -20277))) as [W [w Q]].
  assert (M : b=r-2888) by lia.
  rewrite small in K by lia. lia.
Qed.

(** Bounded facing edits can be combined in any order. No assumption of
    stick access to a given intended angle or slide vector is needed. *)
Inductive edits : Z -> Z -> Z -> Prop :=
| keep h : edits h h 0
| walking_edit h y k i : edits h y k -> edits h (walk y i) (k+2048)
| sliding_edit h y k s : edits h y k -> edits h (slide y s) (k+512).
Lemma sum_edits h y k : edits h y k -> budget h y k.
Proof.
  intro E. induction E.
  - exists 0. lia.
  - destruct IHE as [p P]. destruct (walking_limit y i) as [q Q].
    exists (p+q). lia.
  - destruct IHE as [p P]. destruct (sliding_limit y s) as [q Q].
    exists (p+q). lia.
Qed.
(** Allow steering before, between and after any fixed list of turns.
    A common reflection negates the signed yaw difference modulo 65536.
    Bounds therefore add even when the reference uses no steering. *)
Inductive mixed : list Z -> Z -> Z -> Z -> Prop :=
| finish h r k : edits h r k -> mixed [] h r k
| via n ns h x y r p q : edits h x p -> turns n x y ->
    mixed ns y r q -> mixed (n::ns) h r (p+q).
Lemma interleaved ns h r k : mixed ns h r k ->
  forall a b t, forward ns a = Some b -> budget a h t -> budget b r (t+k).
Proof.
  intro P. induction P as [h r k E|n ns h x y r p q E T M IH];
    intros a b t F [u U].
  - simpl in F. injection F as H. subst b.
    destruct (sum_edits _ _ _ E) as [v V]. exists (u+v). lia.
  - simpl in F. destruct (accepted n a); [|discriminate].
    replace (t+(p+q)) with (t+p+q) by lia.
    apply (IH _ _ _ F).
    destruct (sum_edits _ _ _ E) as [v V].
    destruct T as [_ D]. unfold bounce,turn in *.
    destruct (short_spec (n-(x-n))) as [_ [i I]].
    destruct (short_spec (n-(a-n))) as [_ [j J]].
    exists (j-i-u-v). lia.
Qed.

(** Work backward without reducing intermediate facings modulo 65536.
    Each ordinary reflection reverses the sign of any later error. The
    accumulated walk/slide allowance still bounds the difference. *)
Fixpoint unwind (ns : list Z) (r : Z) :=
  match ns with
  | [] => r
  | n :: rest => 2*n - unwind rest r
  end.
Lemma unwind_budget ns h r k : mixed ns h r k -> budget h (unwind ns r) k.
Proof.
  intro M. induction M as [h r k E|n ns h x y r p q E T M IH].
  - exact (sum_edits _ _ _ E).
  - destruct (sum_edits _ _ _ E) as [i I]. destruct IH as [j J].
    destruct T as [_ B]. unfold bounce, turn in B.
    destruct (short_spec (n-(x-n))) as [_ [l L]].
    cbn [unwind]. exists (l+i-j). lia.
Qed.
Lemma unsteered ns h r : sequence ns h r -> mixed ns h r 0.
Proof.
  intro P. induction P as [|n ns a b c T S IH].
  - constructor. constructor.
  - exact (via n ns a a b c 0 0 (keep a) T IH).
Qed.

(** Start at the final 770 turn. Two distinct observed orders then
    traverse the same normals and both turn twice at 1042 and 1189. *)
Definition twice_tail := [13468;-4605;27308;-20277;11548;-10825;23664;-10825;23664;-10825].
Definition twice := -16384 :: twice_tail.
Definition twice_geometry d table :=
  map (yaw d table) [770;1128;1209;1055;1014;1200;1190;1042;1189;1042;1189] =
    map (@Some Z) twice /\
  map (yaw d table) [770;1128;1210;1056;1014;1199;1190;1042;1189;1042;1189] =
    map (@Some Z) twice.

(** The limiting guard is on 770, not the last turn on 1189. Permit
    arbitrary steering before 770 and charge only edits after that turn.
    The other excluded sector is relevant when the speed sign flips. *)
Definition twice_limit := forall a h r k,
  turns (-16384) a h -> mixed twice_tail h r k ->
  Z.min (r+24568) (-13643-r) <= k /\ Z.min (r-8199) (19124-r) <= k.
Lemma twice_limit_checked : twice_limit.
Proof.
  intros a h r k [G B] M.
  destruct (unwind_budget _ _ _ _ M) as [i I].
  cbn [twice_tail unwind] in I.
  unfold bounce, turn in B. unfold passes in G.
  destruct (short_spec (-16384-(a- -16384))) as [_ [j J]].
  destruct (short_spec (-16384-a)) as [A [l L]].
  assert (H : -k <= r+2722-short (-16384-a)+65536*(5+i-j+l) <= k) by lia.
  split; lia.
Qed.
Definition twice_result :=
  twice_geometry InsideRail.jp jp_atan /\ twice_geometry InsideRail.us us_atan /\
  forward twice (-5463) = Some (-13643) /\
  twice_limit /\
  (forall a r, sequence twice a r ->
     ~ (-24567 <= r <= -13644) /\ ~ (8200 <= r <= 19123)) /\
  (forall a h k, turns (-16384) a h -> mixed twice_tail h (-14033) k -> 390 <= k).
Lemma twice_checked : twice_result.
Proof.
  split; [vm_compute; split; reflexivity|].
  split; [vm_compute; split; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [exact twice_limit_checked|]. split.
  - intros a r S. unfold twice in S.
    inversion S as [|n ns x y z T P]; subst.
    destruct (twice_limit_checked _ _ _ _ T (unsteered _ _ _ P)). lia.
  - intros a h k T M. exact (proj1 (twice_limit_checked _ _ _ _ T M)).
Qed.

Definition positive_ids := [770;779;770;779;783;1129;1209;1054;1156;997;1195;1014;1201].
Definition positive_line := [-16384;16384;-16384;16384;-16669;13468;-4605;
                             30854;367;-27572;9784;-20277;13925].
Definition steering :=
  (forall ns h r k, mixed ns h r k ->
    forall a b t, forward ns a = Some b -> budget a h t -> budget b r (t+k)) /\
  map (yaw InsideRail.jp jp_atan) positive_ids = map (@Some Z) positive_line /\
  map (yaw InsideRail.us us_atan) positive_ids = map (@Some Z) positive_line /\
  forward positive_line (-7498) = Some 20156 /\
  query positive_line 20560 = Some (-7902) /\
  (forall r k, mixed line 0 r k -> bin r -> 2158 <= k) /\
  (forall r k, mixed positive_line (-7498) r k -> bin r -> 404 <= k).
Lemma steering_checked : steering.
Proof.
  split; [exact interleaved|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; intros r k P B; unfold bin in B.
  - destruct (interleaved _ _ _ _ P 0 18402 0 ltac:(vm_compute; reflexivity)
              ltac:(exists 0; lia)) as [j J]. lia.
  - destruct (interleaved _ _ _ _ P (-7498) 20156 0 ltac:(vm_compute; reflexivity)
              ltac:(exists 0; lia)) as [j J]. lia.
Qed.

Definition techniques :=
  (forall e r k, edits 9448 e k -> signed_yaw e -> turns 13925 e r ->
    bin r -> 2158 <= k) /\
  (forall r k, edits 18402 r k -> bin r -> 2158 <= k) /\
  (forall a k, edits (-32768) a k -> -2173 <= a <= -2158 -> 30595 <= k) /\
  (forall ns a, Forall (fun n => exists j, n=8192*j) ns ->
    sequence ns (short (32768+32768)) a -> ~ (-2173 <= a <= -2158)) /\
  edits 9448 7290 2560.
Lemma techniques_checked : techniques.
Proof.
  split.
  - intros e r k L A B C. destruct (sum_edits _ _ _ L).
    destruct (input1201 _ _ A B C). lia.
  - split.
    + intros r k E B. destruct (sum_edits _ _ _ E). unfold bin in B. lia.
    + split.
      * intros a k E B. destruct (sum_edits _ _ _ E). lia.
      * split.
        -- intros ns a N S. destruct (Aim1001.axial _ _ _ S N (ex_intro _ 0 eq_refl)).
           lia.
        -- exact (sliding_edit _ _ _ 7290 (walking_edit _ _ _ 7290 (keep 9448))).
Qed.

(** One extra local reflection interleaved with arbitrary walk/slide
    updates. The rectangle covers the two intermediate contact windows
    from the 1015 and 1201 checkpoints (per-axis cap 425, padding 120).
    Only the box-intersection condition is used in this lemma. *)
Definition local_box (t:triangle) :=
  let '((a,_,b),(c,_,e),(f,_,g)) := t in
  (Z.min a (Z.min c f) <=? -488) && (-1700 <=? Z.max a (Z.max c f)) &&
  (Z.min b (Z.min e g) <=? -3970) && (-6000 <=? Z.max b (Z.max e g)).
Definition walls_near d := filter (fun p => local_box (snd p)) (walls d).
Definition verify d table :=
  Nat.eqb (length (walls_near d)) 22 &&
  forallb (fun p => match surface_yaw table (snd p) with
            | Some n => 5512 <=? Z.abs (short (2*n-9448-7290))
            | None => false end) (walls_near d).
Definition local_turn d table :=
  length (walls_near d) = 22%nat /\
  forall id t n p q x y e r, In (id,t) (walls_near d) ->
    surface_yaw table t = Some n ->
    edits 9448 x p -> turns n x y -> edits y e q ->
    signed_yaw e -> turns 13925 e r -> bin r -> 5497 <= p+q.
Lemma local_turn_ok d table : verify d table = true -> local_turn d table.
Proof.
  unfold verify. rewrite andb_true_iff, Nat.eqb_eq.
  intros [L V]. split; [exact L|].
  intros id t n p q x y e r I N P [_ Y] Q E R B.
  apply (proj1 (forallb_forall _ _) V) in I.
  cbn [snd] in I. rewrite N in I. apply Z.leb_le in I.
  destruct (sum_edits _ _ _ P) as [a A].
  destruct (sum_edits _ _ _ Q) as [b C].
  destruct (input1201 _ _ E R B) as [_ D].
  unfold bounce,turn in Y.
  destruct (short_spec (n-(x-n))) as [_ [i J]].
  destruct (short_spec (2*n-9448-7290)) as [H [j K]].
  assert (U : -p-q-15 <= short (2*n-9448-7290) + 65536*(i+a-b-j) <= p+q+15) by lia.
  clear - H U I. lia.
Qed.

(** Extra ordinary turns at selected checkpoints. Even remote walls and
    repeated normals are allowed. These exclusions target exact angles. *)
Definition extra ns :=
  unavailable ns 0 (-2158) 7290 /\ unavailable ns 9448 7290 20560 /\
  unavailable ns 18402 20560 20560 /\ unavailable ns 32706 (-7602) (-7602).
Lemma extra_checked : extra (headings InsideRail.jp jp_atan) /\
                      extra (headings InsideRail.us us_atan).
Proof.
  assert (J : extra (headings InsideRail.jp jp_atan)).
  { unfold extra. split; [apply skip_ok; vm_compute; reflexivity|].
    split; [apply skip_ok; vm_compute; reflexivity|].
    split; apply skip_ok; vm_compute; reflexivity. }
  split; [exact J|]. destruct both_checked as [_ [_ [W T]]].
  unfold headings. rewrite <- W, <- T. exact J.
Qed.

(** Displacement bounds. The entering motion is backward. t sums the
    nonnegative ground travel factors. u and v include every departure
    from that projection, including pushes and rounding. *)
Local Open Scope R_scope.
Import Shortcut1194.
Definition start_leg d := forall h a b x z X Zp t u v,
  (-2173 <= h <= -2158)%Z -> lookup d h a b ->
  0 <= t -> X = x - t * real32 a + u -> Zp = z - t * real32 b + v ->
  X <= -5690 -> Zp <= -3661 ->
  (-6869 <= x -> 3700 <= z -> 316 < -u-13/64*v) /\
  (-5945 <= x -> -1878 <= z -> 107 < -u-13/64*v).

Definition last_leg (d:list init_data) := forall e r a x X t u,
  signed_yaw e -> turns 13925 e r -> bin r ->
  nth_error d (Z.to_nat (e/16)) = Some (Init_float32 a) ->
  -795 <= x -> X <= -1458 -> 0 <= t ->
  X = x - t*real32 a + u ->
  663 <= 165/256*t - u /\ (t <= 1000 -> 18 < -u).

Definition tables_ok d :=
  sector d (upper (word 3192913920)) 3960 2 /\
  sector d (upper (single_int 1)) 4984 2 /\
  sector d (upper (word 1059389440)) 454 2.
Lemma travel d : tables_ok d -> start_leg d /\ last_leg d.
Proof.
  intros [A [B C]]. split.
  - intros h a b x z X Zp t u v H [F G] T J K P Q.
    assert (I : (3960 <= index h <= 3961)%Z)
      by (unfold index; split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r;
        apply Z.div_lt_upper_bound]; lia).
    pose proof (high _ _ (use_sector _ _ _ _ _ _ A F ltac:(lia))
       ltac:(vm_compute; reflexivity)) as S.
    pose proof (high _ _ (use_sector _ _ _ _ _ _ B G ltac:(lia))
       ltac:(vm_compute; reflexivity)) as D.
    assert (U : real32 (word 3192913920) = -13/64)
      by (unfold word,real32; vm_compute; try reflexivity; lra).
    assert (V : real32 (single_int 1) = 1)
      by (unfold single_int,real32; vm_compute; try reflexivity; lra).
    rewrite U in S. rewrite V in D.
    pose proof (Rmult_le_compat_l t _ _ T S).
    pose proof (Rmult_le_compat_l t _ _ T D). split; intros; lra.
  - intros e r a x X t u E R Y F W Q T J.
    destruct (input1201 _ _ E R Y) as [_ H].
    assert (I : (454 <= e/16 <= 455)%Z)
      by (split; [apply Z.div_le_lower_bound|apply Z.lt_succ_r; apply Z.div_lt_upper_bound]; lia).
    pose proof (high _ _ (use_sector _ _ _ _ _ _ C F ltac:(lia))
       ltac:(vm_compute; reflexivity)) as S.
    assert (U : real32 (word 1059389440) = 165/256)
      by (unfold word,real32; vm_compute; try reflexivity; lra).
    rewrite U in S. pose proof (Rmult_le_compat_l t _ _ T S). split; [|intro]; lra.
Qed.

Local Open Scope Z_scope.
Definition boundary :=
  queries /\
  geometry InsideRail.jp jp_atan /\ geometry InsideRail.us us_atan /\
  forward line 0 = Some 18402 /\
  forward line (-2158) = Some 20560 /\
  (forall e r, signed_yaw e -> turns 13925 e r -> bin r ->
    e=27850-r /\ 7275 <= e <= 7290) /\
  inverse /\ techniques /\ steering /\ twice_result /\
  local_turn InsideRail.jp jp_atan /\ local_turn InsideRail.us us_atan /\
  (extra (headings InsideRail.jp jp_atan) /\ extra (headings InsideRail.us us_atan)) /\
  (start_leg T11Facing.jp /\ last_leg T11Facing.jp) /\
  (start_leg T11Facing.us /\ last_leg T11Facing.us).
Theorem checked : boundary.
Proof.
  split; [exact queries_checked|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; repeat split; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact input1201|]. split; [exact inverse_checked|].
  split; [exact techniques_checked|].
  split; [exact steering_checked|].
  split; [exact twice_checked|].
  split; [apply local_turn_ok; vm_compute; reflexivity|].
  split; [apply local_turn_ok; vm_compute; reflexivity|].
  split; [exact extra_checked|].
  split; apply travel; unfold tables_ok; repeat split; vm_compute; reflexivity.
Qed.
End Yaw1201.
Theorem yaw1201_checked : Yaw1201.boundary.
Proof. exact Yaw1201.checked. Qed.
