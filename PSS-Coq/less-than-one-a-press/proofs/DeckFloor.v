(** Ground-pound startup over the box platform. A geometric floor
    candidate need not be the game's returned surface. We prove existence
    and handle every accepted static floor at least as high in list
    priority. List installation, lookup, and use of the returned height
    at this poll remain explicit conditions on the execution. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Floats Integers.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
  Brake868 T11Floor Outer975 FloorWindow SkipGround StaticGap Plane32
  Headroom RoadPoll BoxStar.
Import PSSMesh.
Module DeckFloor.
Module E := EarlyGround.
Module B := Brake868.
Module W := PSSWindow.
Module D := StaticGap.
Module G := SkipGround.
Module H := Headroom.
Module P := Plane32.
Module R0 := RoadPoll.
Local Open Scope Z_scope.

(** The last group is outside the range of PSSMesh.face, so use
    full-stream zero-based triangle indices and check the vertices. *)
Definition north : triangle :=
 ((-6720,-4484,6068),(-5994,-4484,6068),(-5994,-4484,5342)).
Definition south : triangle :=
 ((-6720,-4484,6068),(-5994,-4484,5342),(-6720,-4484,5342)).
Definition faces d :=
 D.is_face D.upward d 1117 north /\ D.is_face D.upward d 1120 south.
Lemma geometry : faces E.jp /\ faces E.us.
Proof.
 unfold faces,D.is_face.
 split; split; (split;[lia|split;vm_compute;reflexivity]).
Qed.
Definition region x z := -6503<=x<= -6267 /\ 5652<=z<=5888.
Definition deck i t := (i=1117 /\ t=north) \/ (i=1120 /\ t=south).
Lemma cover d x z : faces d -> region x z ->
 exists i t, deck i t /\ D.is_face D.upward d i t /\ W.passes x z t.
Proof.
 intros [A B0] [[X1 X2] [Z1 Z2]]. destruct (Z_le_dec (-652) (x+z)).
 - exists 1117,north. split;[left;auto|]. split;[exact A|].
   unfold north,W.passes,W.det. lia.
 - exists 1120,south. split;[right;auto|]. split;[exact B0|].
   unfold south,W.passes,W.det. lia.
Qed.
(** Bounding boxes suffice to separate every potentially earlier
    upward face except the deck and a much higher road. *)
Definition safe t :=
 (R0.priority t <? -4484) ||
 (B.high B.px t <? -6503) || (-6267 <? B.low B.px t) ||
 (B.high B.z t <? 5652) || (5888 <? B.low B.z t) ||
 (-2027 <=? B.low B.y t) ||
 ((B.low B.y t =? -4484) && (B.high B.y t =? -4484)).
Definition scan d := forallb (fun a=>match a with Some t=>safe t | _=>false end)
 (D.group D.upward (D.whole d))=true.
Lemma scans : scan E.jp /\ scan E.us.
Proof. split;vm_compute;reflexivity. Qed.

Local Open Scope R_scope.
Lemma footprint x y z : BoxStar.ready (real32 x) (real32 y) (real32 z) ->
 region (T11Floor.index x) (T11Floor.index z) /\ BoxStar.low (real32 y).
Proof.
 intros A. apply BoxStar.exact_target in A. destruct A as [R1 Y].
 destruct (BoxStar.outer_ok _ _ R1) as [X Z0].
 pose proof (Outer975.trunc x). pose proof (Outer975.trunc z).
 split;[unfold region;repeat split;apply le_IZR;lra|exact Y].
Qed.
(** Include the full later ground-pound and direct-contact height bands.
    The upper endpoint leaves 1/8 for the binary32 floor error. *)
Definition band y := -4435<=y<= -3985.
Lemma present d x y z : faces d -> P.all_faces d -> region x z ->
 finite32 y -> band (real32 y) ->
 exists i t, deck i t /\ R0.available d x y z i t.
Proof.
 intros A F L FY Y. destruct (cover _ _ _ A L) as (i&t&K&T&Pass).
 exists i,t. split;[exact K|]. split;[exact T|]. split;[exact Pass|].
 unfold region in L. unfold band in Y.
 destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&R1&Fin&U).
 destruct (G.project _ _ _ _ Q) as [_ [S _]]. unfold G.spans in S.
 assert (E0:B.high B.y t = (-4484)%Z) by (destruct K as [[_ ->]|[_ ->]];reflexivity).
 rewrite E0 in S. apply R0.accepts;try assumption;lra.
Qed.
Lemma prior d x y z i t : scan d -> P.all_faces d -> region x z ->
 finite32 y -> band (real32 y) -> R0.available d x y z i t ->
 (-4484<=R0.priority t)%Z ->
 -4484-1/8<=real32 (H.height t x z)<= -4484+1/8 /\
 R0.near y (H.height t x z).
Proof.
 intros M F V FY Y [T [Pass Acc]] J.
 unfold region in V. unfold band in Y. unfold scan in M.
 rewrite forallb_forall in M. specialize (M _ (D.member _ _ _ _ T)).
 change (safe t=true) in M. unfold safe in M.
 rewrite !orb_true_iff,andb_true_iff,!Z.ltb_lt,Z.leb_le,!Z.eqb_eq in M.
 destruct (R0.heights _ _ _ _ _ F T Pass ltac:(lia) ltac:(lia)) as (m&Q&R1&Fin&U).
 destruct (G.project _ _ _ _ Q) as [X [S [Z0 _]]]. unfold G.spans in X,S,Z0.
 assert (XZ:(B.low B.px t<=x<=B.high B.px t /\ B.low B.z t<=z<=B.high B.z t)%Z)
   by (repeat split;apply le_IZR;lra).
 pose proof (H.rise_ok y _ ltac:(lra) Fin ltac:(lra) Acc) as Bound.
 assert (L:(B.low B.y t < -2027)%Z).
 { destruct (Z_le_dec (-2027) (B.low B.y t)) as [N|N];[apply IZR_le in N;lra|lia]. }
 assert (C:(B.low B.y t= -4484 /\ B.high B.y t= -4484)%Z) by lia.
 rewrite (proj1 C),(proj2 C) in S.
 split;[lra|apply R0.nearby;try assumption;lra].
Qed.

Definition result d x y z :=
 let u:=T11Floor.index x in let v:=T11Floor.index z in
 exists i base, deck i base /\ R0.available d u y v i base /\
 forall j t, R0.available d u y v j t ->
 (R0.priority base<=R0.priority t)%Z ->
 -4484-1/8<=real32 (H.height t u v)<= -4484+1/8 /\
 Float32.cmp Cgt (Float32.sub y (H.height t u v)) (single_int 500)=false.
Definition support d := forall x y z, finite32 y ->
 BoxStar.ready (real32 x) (real32 y) (real32 z) -> result d x y z.
Definition extended d := forall x y z, finite32 y ->
 BoxStar.radius_test (real32 x) (real32 z) -> band (real32 y) -> result d x y z.
Lemma wide d : faces d -> scan d -> P.all_faces d -> extended d.
Proof.
 intros A M F x y z FY Y V.
 destruct (BoxStar.outer_ok _ _ Y) as [X Z0].
 pose proof (Outer975.trunc x). pose proof (Outer975.trunc z).
 assert (L:region (T11Floor.index x) (T11Floor.index z))
   by (unfold region;repeat split;apply le_IZR;lra).
 destruct (present _ _ _ _ A F L FY V) as (i&base&K&T).
 exists i,base. split;[exact K|]. split;[exact T|]. intros j t Q J.
 assert (E0:R0.priority base=(-4484)%Z) by (destruct K as [[_ ->]|[_ ->]];reflexivity).
 rewrite E0 in J. destruct (prior _ _ _ _ _ _ M F L FY V Q J) as [U [_ [_ W0]]].
 exact (conj U W0).
Qed.
Lemma supported d : faces d -> scan d -> P.all_faces d -> support d.
Proof.
 intros A M F x y z FY Y. apply BoxStar.exact_target in Y. destruct Y as [T K].
 apply (wide d A M F x y z FY T). unfold band,BoxStar.low in *. lra.
Qed.
Definition boundary := faces E.jp /\ faces E.us /\ support E.jp /\ support E.us.
Lemma checked : boundary.
Proof.
 destruct geometry as [J U]. destruct scans as [A C]. destruct P.checked as [F G0].
 exact (conj J (conj U (conj (supported _ J A F) (supported _ U C G0)))).
Qed.
End DeckFloor.
Theorem deck_floor_checked : DeckFloor.boundary. Proof. exact DeckFloor.checked. Qed.
