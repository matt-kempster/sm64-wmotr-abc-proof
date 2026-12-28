(** Exact JP one-stick optima from the two recorded lower landings.
    The edge variant requires losing the starting triangle in projection
    by the observed quarter, assuming a front reset to Z = -1828 and
    no lateral corrections. Other floors and actions remain separate. *)
From Coq Require Import List ZArith Reals Bool Lia Lra.
From compcert Require Import AST Integers Floats.
From PSS.Proofs Require Import Source Mesh FloorWindow GroundSource RailGate
 AxisSpeed GroundSpeed FrontData SlideSpeed ChargeLimit T11Ground T11Facing
 Oblique982 EastTurn EarlyGround RoryCosine Departure1040 LipOpt.
Import ListNotations.
Module LowerPeaks.
Import Departure1040.
Module C := ChargeLimit.
Module D := FrontData.
Module L := LipOpt.
Local Open Scope Z_scope.
Record release := Cut {site: C.side; line:Z; data: landing; px:float32;
   ny:float32; sn:float32; cs:float32; delay:nat; top:float32; edge:float32}.
Definition east := Cut C.East 982
 (atLip (word 3191634980) (word 1137180679) (word 3284664327) 10 0)
 (word 3316871255) (word 1065247380) (word 3157257474) (word 1065352249)
 2 (word 1137217426) (word 1137217396).
Definition west := Cut C.West 1131
 (atLip (word 1059628537) (word 1137180611) (word 3284664211) (-10) (-20))
 (word 3319389947) (word 1065187682) (word 3191059652) (word 1065092841)
 4 (word 1137225824) (word 1137225734).
Definition triangle r := match site r with
 | C.East => ((-5845,-3931,-1778),(-5743,-3931,-1777),(-5721,-3839,-2592))
 | C.West => ((-6841,-3788,-2797),(-6942,-3788,-2815),(-6972,-3931,-1794))
 end.
Definition mesh r :=
 PSSMesh.face EarlyGround.jp (line r)=Some (triangle r) /\
 normal_y (PSSMesh.normal (triangle r))=ny r /\
 exists y, EastTurn.surface_yaw arc (triangle r)=Some y /\
 nth_error jp (RoryCosine.bin y)=Some (Init_float32 (sn r),Init_float32 (cs r)).
Lemma sites : mesh east /\ mesh west.
Proof.
 split;unfold mesh; (split;[vm_compute;reflexivity|]); (split;[apply C.bits_eq;vm_compute;reflexivity|]).
 - exists (-102). split;vm_compute;reflexivity.
 - exists (-1835). split;vm_compute;reflexivity.
Qed.

(** Both return speeds are negative, so there is no enhancement of
    the negative cosine in update_sliding. *)
Definition output r m a c :=
 let p:=data r in
 let u:=O.rot (sx p) (sz p) m a in
 let w:=Float32.sub (sz p) (Float32.mul (Float32.mul (Float32.mul u m) a) O.turn) in
 let v0:=speed32 (sx p) (sz p) in let v1:=speed32 u w in
 let after:=fun t f=>C.accelerate (site r) (O.factor m c) f (C.normed v0 v1 t) in
 let x:=after u (sn r) in (x,speed32 x (after w (cs r))).
Definition stays r x :=
 match Float32.to_int x with
 | Some i =>
     let h:=fun p q=>Z.leb 0 (PSSWindow.det (Int.signed i) (-1828) p q) in
     let '(a,b,c):=triangle r in h a b && h b c && h c a
 | None => false end.
Fixpoint out_by r n x d :=
 match n with O=>false | S j=>
   let t:=Float32.add x d in if stays r t then out_by r j t d else true
 end.
Definition leaves r (pair:float32*float32) :=
 out_by r (delay r) (px r)
   (Float32.mul (ny r) (Float32.div (fst pair) (single_int 4))).
Definition readout r x y :=
 match nth_error jp (RoryCosine.bin (direction (data r) x y)) with
 | Some (Init_float32 a,Init_float32 c)=>output r (strength x y) a c
 | _ => (word 0,word 0)
 end.
Definition ok r pair :=
 band (top r) (snd pair) &&
 (if band (edge r) (snd pair) then true else negb (leaves r pair)).
Definition scan r :=
 forallb (fun t=>match t with
  | (Init_float32 a,Init_float32 c)=>ok r (output r one a c)
  | _ =>false end) jp &&
 forallb (fun x=>forallb (fun y=> if 4096 <=? radius x y then true
    else ok r (readout r x y)) offsets) offsets.
Lemma all_sticks r : scan r=true -> forall x y, ok r (readout r x y)=true.
Proof.
 unfold scan. rewrite andb_true_iff. intros [H G] x y.
 destruct (Z_le_gt_dec 4096 (radius x y)) as [S|S].
 - assert (U:strength x y=one).
   { unfold strength. rewrite (proj2 (Z.leb_le _ _) S). reflexivity. }
   assert (N:(RoryCosine.bin (direction (data r) x y)<length jp)%nat).
   { rewrite L.size. unfold RoryCosine.bin.
     pose proof (Z.mod_pos_bound (direction (data r) x y) 65536 ltac:(lia)) as B.
     apply Nat2Z.inj_lt. change (Z.of_nat 4096) with 4096%Z.
     rewrite Z2Nat.id by (apply Z.div_pos;lia). apply Z.div_lt_upper_bound;lia. }
   apply nth_error_Some in N. unfold readout.
   destruct (nth_error jp (RoryCosine.bin (direction (data r) x y))) as [[a c]|] eqn:E;
      [|contradiction].
   rewrite forallb_forall in H. specialize (H (a,c) (nth_error_In _ _ E)).
   rewrite U. clear E G U S. destruct a,c; try discriminate H;exact H.
 - assert (X: -63<=x<=63 /\ -63<=y<=63) by (unfold radius in S; split;split;nia).
   rewrite forallb_forall in G. specialize (G x (L.small _ (proj1 X))).
   rewrite forallb_forall in G. specialize (G y (L.small _ (proj2 X))).
   rewrite (proj2 (Z.leb_gt 4096 (radius x y)) ltac:(lia)) in G. exact G.
Qed.

Definition use_pad r x y := readout r (L.dead x) (L.dead y).
Definition optimum r i j :=
 L.legal i j /\ L.legal (-7) (-128) /\
 snd (use_pad r (-7) (-128))=top r /\ leaves r (use_pad r (-7) (-128))=false /\
 snd (use_pad r i j)=edge r /\ leaves r (use_pad r i j)=true /\
 forall x y, L.legal x y ->
 let out:=use_pad r x y in
 L.within (snd out) (top r) /\ (leaves r out=true -> L.within (snd out) (edge r)).
Lemma upper r : scan r=true -> finite32 (top r) -> finite32 (edge r) ->
 forall x y, L.legal x y ->
 let out:=use_pad r x y in
 L.within (snd out) (top r) /\ (leaves r out=true -> L.within (snd out) (edge r)).
Proof.
 intros H T E x y _ out.
 pose proof (all_sticks _ H (L.dead x) (L.dead y)) as U.
 unfold ok in U. change (band (top r) (snd out) &&
   (if band (edge r) (snd out) then true else negb (leaves r out))=true) in U.
 apply andb_true_iff in U. destruct U as [P Q].
 split;[exact (L.band_ok _ _ T P)|].
 intro A. apply L.band_ok;[exact E|].
 destruct (band (edge r) (snd out));[reflexivity|]. rewrite A in Q. discriminate.
Qed.
Lemma winners r i j : scan r=true -> finite32 (top r) -> finite32 (edge r) ->
 L.legal i j -> D.same (snd (use_pad r (-7) (-128))) (top r)=true ->
 leaves r (use_pad r (-7) (-128))=false ->
 D.same (snd (use_pad r i j)) (edge r)=true -> leaves r (use_pad r i j)=true ->
 optimum r i j.
Proof.
 intros H T E A P Q V W. split;[exact A|]. split;[unfold L.legal;lia|].
 exact (conj (C.bits_eq _ _ P) (conj Q (conj (C.bits_eq _ _ V)
     (conj W (upper _ H T E))))).
Qed.
Definition boundary := L.operations=true /\ T11Ground.source=true /\
 PSSWindow.JP.ok=true /\ C.source=true /\ mesh east /\ mesh west /\
 optimum east 8 (-128) /\ optimum west (-9) (-121).
Lemma assemble : scan east=true -> scan west=true -> boundary.
Proof.
 intros tested_east tested_west. destruct sites as [A B].
 refine (conj L.ops (conj T11Ground.source_checked (conj _
      (conj C.source_checked (conj A (conj B (conj _ _))))))).
 - vm_compute. reflexivity.
 - apply winners;[exact tested_east| | |unfold L.legal;lia| | | |];vm_compute;reflexivity.
 - apply winners;[exact tested_west| | |unfold L.legal;lia| | | |];vm_compute;reflexivity.
Qed.
Lemma tested_east : scan east=true.
Proof. vm_compute. reflexivity. Qed.
Lemma tested_west : scan west=true.
Proof. vm_compute. reflexivity. Qed.
Theorem checked : boundary.
Proof. exact (assemble tested_east tested_west). Qed.
End LowerPeaks.
Theorem lower_peaks_checked : LowerPeaks.boundary.
Proof. exact LowerPeaks.checked. Qed.
