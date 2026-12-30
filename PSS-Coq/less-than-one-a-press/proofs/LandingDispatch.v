(** Fourth landing in the nine archived arch boxes. The calculator supplies
    the spatial enclosure of the third-to-fourth flight.
    A mesh check and a timer lemma apply to that flight. Separately, run
    the generated first branch of each slide helper through the timer store.
    The result stops before update_sliding. It does not assume execution
    of a particular controller history or rule out an external action change. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Mesh Source RailGate GroundSource EarlyGround
  Brake868 FastReset Height868 GroundChoice Landing1494 Height1021 BounceClock
  FreshSlide PinLanding RemoteSlide DeckPound Direct1597 Spent1541 FourReturns.
Import ListNotations PSSMesh Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module LandingDispatch.
(* Name the generated functions directly. Module aliases here duplicate
   the large Clight environments in the proof object. *)

(** AABB of the fourth landing, padded to include both geometry polls.
    Classify all faces overlapping the box, including walls. The face
    labels below belong to the first collision group. *)
Definition nearby t :=
 (1660 <=? Brake868.high Brake868.px t) && (Brake868.low Brake868.px t <=? 2327) &&
 (-1541 <=? Brake868.high Brake868.y t) && (Brake868.low Brake868.y t <=? -1159) &&
 (278 <=? Brake868.high Brake868.z t) && (Brake868.low Brake868.z t <=? 564).
Definition support t :=
 let ny := normal_y (normal t) in
 (0 <? Brake868.y (normal t)) && (Brake868.px (normal t) =? 0) && (Brake868.z (normal t) <? 0) &&
 Height868.slippery t &&
 negb (Float32.cmp Clt ny (word 1049997758)) &&
 negb (Float32.cmp Cge ny (word 1065098332)).
Definition wall t :=
 (0 <? Brake868.px (normal t)) && (Brake868.y (normal t) =? 0) && (Brake868.z (normal t) =? 0) &&
 (Brake868.low Brake868.px t =? 2275) && (Brake868.high Brake868.px t =? 2275).
Definition floors := [1234;1235;1240;1244].
Definition walls := [1311;1312;1313;1314].
Definition row d n :=
 let i := Z.of_nat n in
 match Brake868.decode d i with
 | Some t =>
   if nearby t then
     (i <? 968) &&
     ((existsb (Z.eqb (683+i)) floors && support t) ||
      (existsb (Z.eqb (683+i)) walls && wall t))
   else true
 | None => false
 end.
Definition mesh d :=
 headers d && pair_at d (Brake868.first 1126) 65 67 &&
 forallb (row d) (seq 0 1126) &&
 forallb (fun label => match face d label with
  | Some t => nearby t && support t | None => false end) floors.
Lemma meshes : mesh EarlyGround.jp=true /\ mesh EarlyGround.us=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Stop the time budget at landing. The +240 previously allowed for
    subsequent supporting quarters cannot contribute to the landing Y.
    The optional rebound may occur at any height within its snap.
    A direct landing is covered by m=0, b=h and w=h. *)
Local Open Scope R_scope.
Definition flight s a t := exists j k m h b w,
 (1<=j /\ 4*j-3<=k<=4*j /\ k+Z.of_nat m<=2048 /\
   t=j+(Z.of_nat m+3)/4)%Z /\
 Direct1597.ordinary s k h /\ real32 b<=real32 h+80 /\
 Spent1541.arc j b m w /\ real32 a<=real32 w+80.
Lemma height s a t : flight s a t ->
 real32 a+22.5*IZR t<=real32 s+512.5.
Proof.
 intros (j&k&m&h&b&w&[J [[K _] [Q T]]]&D&B0&R&H).
 pose proof (FourReturns.price j m k J K) as F0.
 assert (P:(Spent1541.sum j m-2*Direct1597.dist k+180*t<=2812)%Z).
 { rewrite T. unfold FourReturns.bill in F0.
   pose proof (Z.div_mod (Z.of_nat m+3) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (Z.of_nat m+3) 4 ltac:(lia)).
   destruct (64<=?Z.of_nat m)%Z;lia. }
 destruct (Direct1597.height _ _ _ D) as [_ V].
 pose proof (Spent1541.height _ _ _ _ R).
 apply IZR_le in Q,P. rewrite plus_IZR in Q.
 rewrite plus_IZR,minus_IZR,!mult_IZR in P. lra.
Qed.
Definition young := forall s a count,
 flight s a count -> real32 s<= -1483 -> -1482<=real32 a ->
 (count<=22 /\ ((-1460<=real32 a)%R -> (count<=21)%Z) /\
  forall n t b, BounceClock.segment n t b -> n<count -> t=n /\ (t+1) mod 65536<=30)%Z.
Lemma young_ok : young.
Proof.
 intros s a count D S A. pose proof (height _ _ _ D).
 assert (L:(count<=22)%Z).
 { assert (B0:IZR count<IZR 23) by lra. apply lt_IZR in B0. lia. }
 split;[exact L|]. split.
 { intro H0. assert (B0:IZR count<IZR 22) by lra. apply lt_IZR in B0. lia. }
 intros n t b M N. destruct (BounceClock.count _ _ _ M) as [P [E _]].
 rewrite Z.mod_small in E by lia. rewrite Z.mod_small by lia. lia.
Qed.
Local Open Scope Z_scope.

(** A stomach-slide departure uses freefall. The butt slide and stomach
    slide helpers both test the timer before any jump or rollout input.
    The common tail calls update_sliding with a stop threshold of 4. *)
Definition stomach fn :=
 match fn_body fn with
 | Ssequence (Ssequence (Scall _ (Evar callee _)
      [Etempvar m _;_;Econst_int dest _;_]) _) _ =>
   Pos.eqb callee jp_mario_actions_moving._stomach_slide_action &&
   Pos.eqb m jp_mario_actions_moving._m &&
   Int.eq dest (Int.repr 16779404)
 | _ => false end.
Definition timer := GroundChoice.field jp_mario_actions_moving._actionTimer tushort.
Definition prefix a b buttons :=
 Ssequence (Sset a timer)
  (Sifthenelse (Ebinop Oeq (Etempvar a tushort) (GroundChoice.lit 5) tint) buttons
    (Ssequence (Sset b timer)
      (Sassign timer (Ebinop Oadd (Etempvar b tushort) (GroundChoice.lit 1) tint)))).
Definition slide ret :=
 Scall (Some ret) (Evar jp_mario_actions_moving._update_sliding (Tfunction [FastReset.ptr;tfloat] tint cc_default))
   [FastReset.mario;Econst_single (word 1082130432) tfloat].
Definition before (second:bool) := if second then Int.one else Int.zero.
Definition after second := Int.add (before second) Int.one.
Definition dispatch f a b ret := exists buttons test tail,
 fn_body f=Ssequence (prefix a b buttons)
     (Ssequence (Ssequence (slide ret) test) tail) /\
 forall ge le m block second,
 FreshSlide.layout ge -> le ! jp_mario_actions_moving._m=Some (Vptr block Ptrofs.zero) ->
 Mem.load Mint16unsigned m block 26=Some (Vint (before second)) ->
 Mem.valid_access m Mint16unsigned block 26 Writable ->
 exists le' m',
   exec_stmt function_entry2 ge empty_env le m (prefix a b buttons)
     E0 le' m' Out_normal /\
   Mem.load Mint16unsigned m' block 26=Some (Vint (after second)) /\
   FreshSlide.same m m' block.
Lemma dispatch_ok f a b ret :
 jp_mario_actions_moving._m<>a -> jp_mario_actions_moving._m<>b ->
 (exists buttons test tail, fn_body f=Ssequence (prefix a b buttons)
     (Ssequence (Ssequence (slide ret) test) tail)) ->
 dispatch f a b ret.
Proof.
 intros A B0 (buttons&test&tail&Body).
 exists buttons,test,tail. split;[exact Body|].
 intros ge le m block second (co&C0&_&_&_&T) P L V.
 destruct (Mem.valid_access_store _ _ _ _ (Vint (after second)) V) as [m' W].
 exists (PTree.set b (Vint (before second)) (PTree.set a (Vint (before second)) le)),m'.
 split.
 - unfold prefix,timer.
   eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
   + eapply exec_Sset with (v:=Vint (before second)).
     eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26)) (bf:=Full).
     * unfold GroundChoice.field. FreshSlide.field_read co T P C0.
     * eapply deref_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact L].
   + eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
     * eapply eval_Ebinop with (v1:=Vint (before second)) (v2:=Vint (Int.repr 5)).
       -- apply eval_Etempvar. apply PTree.gss.
       -- constructor.
       -- destruct second;reflexivity.
     * reflexivity.
     * eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
       -- eapply exec_Sset with (v:=Vint (before second)).
          eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26)) (bf:=Full).
          ++ unfold GroundChoice.field. eapply eval_Efield_struct with (co:=co).
             ** eapply eval_Elvalue.
                --- apply eval_Ederef. apply eval_Etempvar. rewrite PTree.gso by exact A. exact P.
                --- apply deref_loc_copy. reflexivity.
             ** reflexivity.
             ** exact C0.
             ** exact T.
          ++ eapply deref_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact L].
       -- eapply exec_Sassign with (loc:=block) (bf:=Full)
            (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26))
            (v2:=Vint (after second)) (v:=Vint (after second)).
          ++ unfold GroundChoice.field. eapply eval_Efield_struct with (co:=co).
             ** eapply eval_Elvalue.
                --- apply eval_Ederef. apply eval_Etempvar. rewrite !PTree.gso by assumption. exact P.
                --- apply deref_loc_copy. reflexivity.
             ** reflexivity.
             ** exact C0.
             ** exact T.
          ++ eapply eval_Ebinop with (v1:=Vint (before second)) (v2:=Vint Int.one).
             ** apply eval_Etempvar. apply PTree.gss.
             ** constructor.
             ** reflexivity.
          ++ destruct second;reflexivity.
          ++ eapply assign_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact W].
 - split.
   + rewrite (Mem.load_store_same _ _ _ _ _ _ W). destruct second;reflexivity.
   + unfold FreshSlide.same. repeat split;
       rewrite (Mem.load_store_other _ _ _ _ _ _ W) by (simpl;lia); reflexivity.
Qed.

Definition paths :=
 dispatch jp_mario_actions_moving.f_common_slide_action_with_jump
   jp_mario_actions_moving._t'4 jp_mario_actions_moving._t'5 jp_mario_actions_moving._t'3 /\
 dispatch us_mario_actions_moving.f_common_slide_action_with_jump
   us_mario_actions_moving._t'4 us_mario_actions_moving._t'5 us_mario_actions_moving._t'3 /\
 dispatch jp_mario_actions_moving.f_stomach_slide_action
   jp_mario_actions_moving._t'6 jp_mario_actions_moving._t'7 jp_mario_actions_moving._t'5 /\
 dispatch us_mario_actions_moving.f_stomach_slide_action
   us_mario_actions_moving._t'6 us_mario_actions_moving._t'7 us_mario_actions_moving._t'5.
Lemma paths_ok : paths.
Proof.
 unfold paths. repeat apply conj. all: apply dispatch_ok;
   [discriminate|discriminate|do 3 eexists;reflexivity].
Qed.
Definition boundary :=
 mesh EarlyGround.jp=true /\ mesh EarlyGround.us=true /\ young /\
 BounceClock.boundary /\ Height868.guards=true /\ GroundChoice.boundary /\ FreshSlide.boundary /\
 RemoteSlide.entry=true /\ PinLanding.handler jp_mario_actions_moving.f_common_landing_cancels /\
 PinLanding.handler us_mario_actions_moving.f_common_landing_cancels /\ DeckPound.inventory /\
 stomach jp_mario_actions_moving.f_act_stomach_slide=true /\
 stomach us_mario_actions_moving.f_act_stomach_slide=true /\ paths.
Theorem checked : boundary.
Proof.
 destruct meshes as [P Q]. destruct PinLanding.landing as [K L].
 split;[exact P|]. split;[exact Q|]. split;[exact young_ok|].
 split;[exact BounceClock.checked|]. split;[exact Height868.guards_ok|].
 split;[exact GroundChoice.checked|]. split;[exact FreshSlide.checked|].
 split;[exact RemoteSlide.entry_ok|]. split;[exact K|]. split;[exact L|].
 split;[exact DeckPound.observed|]. split;[reflexivity|]. split;[reflexivity|].
 exact paths_ok.
Qed.
End LandingDispatch.
Theorem landing_dispatch_checked : LandingDispatch.boundary.
Proof. exact LandingDispatch.checked. Qed.
