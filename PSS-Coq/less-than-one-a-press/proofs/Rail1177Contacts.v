(** Seven residual two-wall cases from the horizontal clipping calculation
    in positive-reverse.py.  The clipping and the exhaustiveness of this
    list are external.  Recheck the incompatible vertical coordinates on
    both maps, including the possible reflected directions. *)
From Coq Require Import List Bool ZArith Reals Lra Lia.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate AxisSpeed InsideRail T11Facing
  Direct1042 Rail1177.
Import ListNotations Rail1177.
Module RailContacts.
Local Open Scope Z_scope.

Record case_data := Case {
  target : aim; ago : Z; upper : bool; raw : box
}.
Definition rect (x X z Z : Z) : box :=
  ((8192*x,8192*X),(8192*z,8192*Z)).
Definition cases := [
  Case a79 7 true  (rect 1923 1925 (-5874) (-5872));
  Case a79 8 false (rect 1915 1917 (-5843) (-5841));
  Case a74 8 true  (rect 1926 1928 (-5868) (-5866));
  Case a74 9 false (rect 1918 1920 (-5836) (-5834));
  Case a04 6 true  (rect 1894 1896 (-5895) (-5893));
  Case direct14485 8 true  (rect 1927 1929 (-5865) (-5863));
  Case direct14485 9 false (rect 1919 1921 (-5833) (-5831)) ].

Definition phase c := ago c mod 4 =? 0.
Definition approaches c :=
  (yaw (target c),false) ::
  (if phase c && upper c then
     (* The new reflected range -7633 through -7618 spans two table bins. *)
     if yaw (target c) =? -14032 then [(-7633,true);(-7618,true)]
     else [(-7665,true);(-7650,true)]
   else []).
Definition heading table (m : Z * bool) :=
  let n := Z.to_nat ((65536 + fst m)/16) in
  match nth_error (T11Facing.dirs table) n with
  | Some (Init_float32 x, Init_float32 z) =>
      if snd m then Some (Float32.neg x,Float32.neg z) else Some (x,z)
  | _ => None
  end.
Definition low c := if upper c then -2268 else -2240.
Definition high c := if upper c then -2262 else -2237.
Definition clear c t p :=
  let h := height t p in
  Float32.cmp Clt h (single_int (low c)) ||
  Float32.cmp Clt (single_int (high c)) h.
Definition check_motion table c t m :=
  match heading table m, scaled (grade t) with
  | Some (a,b), Some g =>
    match scaled a, scaled b with
    | Some dx, Some dz =>
      forallb (clear c t) (probes (backwards (target c) (ago c) dx dz (raw c) g) t)
    | _,_ => false
    end
  | _,_ => false
  end.
Definition check fs table c :=
  forallb (fun t =>
    (negb (phase c) || forallb (clear c t) (probes (raw c) t)) &&
    forallb (check_motion table c t) (approaches c)) fs.

Local Open Scope R_scope.
(** A double hit requires the projected query to be on the shared
    diagonal from (Y,Z)=(-2231,-5586) to (-2170,-6267).
    Allow a full 0.3 in query height, including projection error. *)
Definition seam c z h :=
  let y := -2231 - 61/681 * (z + 5586) in
  let off := if upper c then 60 else 30 in
  -3/10 <= h+off-y <= 3/10.
Lemma needed c x z h : In c cases -> inside (raw c) x z ->
  seam c (real32 z) h -> IZR (low c) <= h <= IZR (high c).
Proof.
  intros H [_ Zs] D. unfold cases in H.
  destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
    cbv [raw rect within snd fst seam low high upper] in Zs, D |- *;
    rewrite !mult_IZR in Zs; lra.
Qed.

Lemma invalid c t p x z : In c cases -> inside (raw c) x z ->
  finite32 (height t p) -> seam c (real32 z) (real32 (height t p)) ->
  clear c t p = true -> False.
Proof.
  intros C B F S D. pose proof (needed _ _ _ _ C B S).
  assert (L : (-8192 <= low c <= 8192)%Z) by (unfold low; destruct upper; lia).
  assert (U : (-8192 <= high c <= 8192)%Z) by (unfold high; destruct upper; lia).
  destruct (exact_int _ L) as [A E]. destruct (exact_int _ U) as [K G].
  unfold clear in D. apply orb_true_iff in D as [D|D].
  - apply (proj1 (lt_float _ _ F E)) in D. lra.
  - apply (proj1 (lt_float _ _ G F)) in D. lra.
Qed.

Definition from_step table c t p x z :=
  exists m a b i j v, In m (approaches c) /\
    heading table m = Some (a,b) /\ support t i j p /\
    allowed (srange (target c) (ago c)) v /\
    axis i (grade t) a v x /\ axis j (grade t) b v z.

Definition excluded fs table c :=
  forall x z t p, inside (raw c) x z -> In t fs -> finite32 (height t p) ->
    ((phase c = true /\ support t x z p) \/ from_step table c t p x z) ->
    ~ seam c (real32 z) (real32 (height t p)).

Lemma verified fs table c : In c cases -> check fs table c = true -> excluded fs table c.
Proof.
  intros C H x z t p B T F Motion S. apply (invalid _ _ _ _ _ C B F S).
  unfold check in H. rewrite forallb_forall in H. specialize (H _ T).
  apply andb_true_iff in H as [U V].
  destruct Motion as [[A D]|[m [a [b [i [j [v [M [E [P [Speed [X Zs]]]]]]]]]]]].
  - rewrite A in U. cbn [negb orb] in U. rewrite forallb_forall in U.
    exact (U _ (covers _ _ _ _ _ B D)).
  - rewrite forallb_forall in V. specialize (V _ M).
    unfold check_motion in V. rewrite E in V.
    destruct (scaled (grade t)) as [g|] eqn:G; [|discriminate].
    destruct (scaled a) as [dx|] eqn:Ax; [|discriminate].
    destruct (scaled b) as [dz|] eqn:Az; [|discriminate].
    rewrite forallb_forall in V. apply V. eapply covers; [|exact P].
    split.
    + exact (enclosure _ _ _ _ _ _ _ _ _ (proj1 B) Ax G X Speed).
    + exact (enclosure _ _ _ _ _ _ _ _ _ (proj2 B) Az G Zs Speed).
Qed.

Definition edition d table :=
  PSSMesh.face d 1189 = Some ((2085,-2231,-5586),(2085,-2129,-5586),(1683,-2170,-6267))%Z /\
  PSSMesh.face d 1190 = Some ((2085,-2231,-5586),(1683,-2170,-6267),(1683,-2272,-6267))%Z /\
  forall c, In c cases -> excluded (faces d) table c.
Definition boundary :=
  Direct1042.data /\ edition InsideRail.us T11Facing.us /\ edition InsideRail.jp T11Facing.jp.
Lemma all_cases d table : forallb (check (faces d) table) cases = true ->
  forall c, In c cases -> excluded (faces d) table c.
Proof.
  rewrite forallb_forall. intros A c C. exact (verified _ _ c C (A c C)).
Qed.
End RailContacts.

Theorem rail1177_contacts_checked : RailContacts.boundary.
Proof.
  split; [exact Direct1042.data_checked|].
  split; unfold RailContacts.edition;
    split; [vm_compute; reflexivity| |vm_compute; reflexivity|];
    split; [vm_compute; reflexivity|apply RailContacts.all_cases; vm_compute; reflexivity
           |vm_compute; reflexivity|apply RailContacts.all_cases; vm_compute; reflexivity].
Qed.
