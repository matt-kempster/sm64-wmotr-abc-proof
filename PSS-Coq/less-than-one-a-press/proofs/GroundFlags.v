(** Control after a grounded action change.  Do not identify the
    camera word at the end of a frame with the input Mario consumed. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Events Coqlib Globalenvs Integers Maps Memory Values Errors.
From LessThanOneAPress.Generated Require jp_mario us_mario
  jp_mario_actions_moving us_mario_actions_moving.
From PSS.Generated Require jp_pss_camera us_pss_camera.
From PSS.Proofs Require Import Source FastReset CameraRequest FlagPoll.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module GroundFlags.
Module P := FlagPoll.
Module F := FastReset.
Module C := CameraRequest.
Module M := jp_mario.
Module J := jp_mario_actions_moving.
Module U := us_mario_actions_moving.

(** Execute the actual reset of input, regardless of the old 16 bits. *)
Definition reset f := P.nth_stmt 1 (fn_body f).
Definition zero := Sassign F.input (Econst_int Int.zero tint).
Definition resets f :=
  forall ge le m b,
    F.layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
    Mem.valid_access m Mint16unsigned b 2 Writable ->
    exists m', exec_stmt function_entry2 ge empty_env le m (reset f) E0 le m' Out_normal /\
               Mem.load Mint16unsigned m' b 2 = Some (Vint Int.zero).
Lemma wipe f : reset f = zero -> resets f.
Proof.
  intros H ge le m b (co&D&T) Ptr W.
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) W) as [m' Store].
  exists m'. rewrite H. split.
  - eapply exec_Sassign with (loc:=b) (bf:=Full)
      (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 2))
      (v2:=Vint Int.zero) (v:=Vint Int.zero).
    + unfold F.input, F.mario, F.ptr. eapply eval_Efield_struct with (co:=co).
      * eapply eval_Elvalue; [apply eval_Ederef; apply eval_Etempvar; exact Ptr|].
        apply deref_loc_copy. reflexivity.
      * reflexivity.
      * exact D.
      * exact T.
    + constructor.
    + reflexivity.
    + eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact Store].
  - exact (Mem.load_store_same _ _ _ _ _ _ Store).
Qed.

(** Inventory only direct writes of m->input. Recognize the paired
    load/OR/store, reject any other store except zero. *)
Definition direct dst := F.field_on_m M._input dst.
Fixpoint edits s : list Z :=
  match s with
  | Ssequence a b =>
    match a,b with
    | Sset t src, Sassign dst (Ebinop Oor (Etempvar u t1) (Econst_int k _) _) =>
       if direct dst then
         [if direct src && Pos.eqb t u then Int.unsigned k else -1]
       else []
    | _,_ => edits a ++ edits b
    end
  | Sassign dst (Econst_int k _) =>
    if direct dst then [if Int.eq k Int.zero then 0 else -1] else []
  | Sassign dst _ => if direct dst then [-1] else []
  | Sloop a b | Sifthenelse _ a b => edits a ++ edits b
  | Slabel _ a => edits a
  | Sswitch _ ls => labels ls
  | _ => []
  end
with labels ls :=
  match ls with
  | LSnil => []
  | LScons _ a r => edits a ++ labels r
  end.
Definition before := [2;128;8192;16384;32768;1;8;64;4;512;256].
Definition after := [32;1024].
Definition inputs f buttons stick geo :=
  edits (fn_body f) = 0 :: 16 :: after /\
  map (fun g => edits (fn_body g)) [buttons;stick;geo] =
   [[2;128;8192;16384;32768];[1];[8;64;4;512;256]] /\
  edits (fn_body buttons) ++ edits (fn_body stick) ++ edits (fn_body geo) = before /\
  F.calls M._update_mario_button_inputs (P.nth_stmt 4 (fn_body f)) = true /\
  F.calls M._update_mario_joystick_inputs (P.nth_stmt 5 (fn_body f)) = true /\
  F.calls M._update_mario_geometry_inputs (P.nth_stmt 6 (fn_body f)) = true.
Definition rebuild :=
  inputs M.f_update_mario_inputs M.f_update_mario_button_inputs
    M.f_update_mario_joystick_inputs M.f_update_mario_geometry_inputs /\
  inputs us_mario.f_update_mario_inputs us_mario.f_update_mario_button_inputs
    us_mario.f_update_mario_joystick_inputs us_mario.f_update_mario_geometry_inputs.
Lemma inventory : rebuild.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Conditional on only these direct mask stores between the fragments,
    even arbitrary subsets, repetitions and reorderings work. *)
Fixpoint rebuild_word (xs:list Z) w :=
  match xs with
  | [] => w
  | k::r => rebuild_word r (Int.zero_ext 16 (Int.or w (Int.repr k)))
  end.
Lemma unchanged xs : Forall (fun k => In k (before ++ after)) xs ->
  forall w, Int.testbit (rebuild_word xs w) 4 = Int.testbit w 4.
Proof.
  induction 1 as [|k l H _ IH]; intro w; [reflexivity|].
  cbn [rebuild_word]. rewrite IH.
  rewrite Int.bits_zero_ext by lia.
  change (Int.testbit (Int.or w (Int.repr k)) 4 = Int.testbit w 4).
  rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia).
  assert (K : Int.testbit (Int.repr k) 4 = false).
  { simpl in H. repeat destruct H as [<-|H]; try contradiction; reflexivity. }
  now rewrite K, orb_false_r.
Qed.
Lemma absent c : Int.testbit c 13 = false -> Int.and c P.mask = Int.zero.
Proof.
  intro H. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_and by assumption. rewrite Int.bits_zero.
  change (Int.testbit c i && Int.testbit (Int.shl Int.one (Int.repr 13)) i = false).
  rewrite Int.bits_shl by assumption. change (Int.unsigned (Int.repr 13)) with 13.
  destruct (zlt i 13); [apply andb_false_r|]. rewrite Int.bits_one.
  destruct (zeq (i-13) 0); [assert (i=13) by lia; subst i; now rewrite H|apply andb_false_r].
Qed.

(** Complete truth table for the camera clause, including an action
    change on the ground. No claim of full execution across calls. *)
Definition decision c a := Int.testbit c 13 && negb (P.denied a).
Definition result f :=
  forall ge le m b g c a pre post,
    Forall (fun k => In k before) pre -> Forall (fun k => In k after) post ->
    P.poll ge le m b g c a (rebuild_word pre Int.zero) ->
    Mem.valid_access m Mint16unsigned b 2 Writable ->
    Mem.valid_access m Mint16signed g 0 Writable ->
    exists le' m' cam w,
      P.operation f ge le m le' m' /\
      Mem.load Mint16signed m' g 0 = Some (Vint cam) /\
      Mem.load Mint16unsigned m' b 2 = Some (Vint w) /\
      Int.testbit cam 13 = decision c a /\
      Int.testbit (rebuild_word post w) 4 = decision c a.
Lemma decide f table act :
  P.active table f act -> P.ineligible f -> P.no_request f -> result f.
Proof.
  intros Active No Idle ge le m b g c a pre post H K Poll W Cam.
  assert (R : Int.testbit (rebuild_word pre Int.zero) 4 = false).
  { rewrite unchanged; [reflexivity|]. eapply Forall_impl; [|exact H].
    intros x X. apply in_or_app. now left. }
  assert (Post : forall w, Int.testbit (rebuild_word post w) 4 = Int.testbit w 4).
  { apply unchanged. eapply Forall_impl; [|exact K]. intros x X. apply in_or_app. now right. }
  unfold decision. destruct (Int.testbit c 13) eqn:C0.
  - destruct (P.denied a) eqn:D.
    + destruct (No _ _ _ _ _ _ _ _ C0 D Poll Cam) as (l&n&v&E&V&Off&I).
      exists l,n,v,(rebuild_word pre Int.zero). rewrite Post.
      exact (conj E (conj V (conj I (conj Off R)))).
    + destruct (Active [] c ge le m b g a _ (Forall_nil _) C0 D Poll W)
        as (l&n&E&V&On&I&_).
      exists l,n,c,(Int.or (Int.zero_ext 16 (rebuild_word pre Int.zero)) F.bit).
      refine (conj E (conj V (conj I (conj On _)))).
      rewrite Post,Int.bits_or by (unfold Int.zwordsize; simpl; lia).
      replace (Int.testbit F.bit 4) with true by reflexivity. apply orb_true_r.
  - destruct Poll as [L Ptr S Diff Flag Ac I].
    exists (PTree.set M._t'10 (Vint c) le),m,c,(rebuild_word pre Int.zero).
    rewrite Post. exact (conj (Idle _ _ _ _ _ S Flag (absent c C0))
      (conj Flag (conj I (conj C0 R)))).
Qed.

(** Check the slide camera's normal branch. It tests a fresh edge,
    not buttonDown. Reassertion changes only the later camera state. *)
Definition slide_set s :=
  match s with
  | Ssequence (Sset t (Efield (Ederef (Etempvar p _) _) field _))
    (Sifthenelse (Ebinop Oand (Etempvar t' _) (Econst_int k _) _)
      (Ssequence (Sset a (Evar src _))
        (Sassign (Evar dst _) (Ebinop Oor (Etempvar a' _) (Econst_int bit _) _))) Sskip) =>
      Pos.eqb field jp_pss_camera._buttonPressed && Pos.eqb t t' &&
      Int.eq k (Int.repr 8) && Pos.eqb src M._gCameraMovementFlags && Pos.eqb dst src &&
      Pos.eqb a a' && Int.eq bit P.mask
  | _ => false end.
Definition sets :=
  occurs slide_set (fn_body jp_pss_camera.f_mode_slide_camera) &&
  occurs slide_set (fn_body us_pss_camera.f_mode_slide_camera).
Lemma reassert c : C.on (C.apply_edit (C.add P.mask) c).
Proof.
  unfold C.on,C.apply_edit. rewrite Int.bits_sign_ext by (unfold Int.zwordsize; simpl; lia).
  change (Int.testbit (Int.or c P.mask) 13 = true).
  rewrite Int.bits_or by (unfold Int.zwordsize; simpl; lia).
  replace (Int.testbit P.mask 13) with true by reflexivity. apply orb_true_r.
Qed.
Definition boundary :=
  rebuild /\ sets = true /\ (forall c, C.on (C.apply_edit (C.add P.mask) c)) /\
  resets M.f_update_mario_inputs /\ resets us_mario.f_update_mario_inputs /\
  result M.f_update_mario_inputs /\ result us_mario.f_update_mario_inputs.
Theorem checked : boundary.
Proof.
  destruct P.checked as (_&_&_&Au&Aj&Iu&Ij&Nu&Nj).
  split; [exact inventory|]. split; [vm_compute;reflexivity|].
  split; [exact reassert|]. split; [apply wipe;reflexivity|].
  split; [apply wipe;reflexivity|]. split; eapply decide; eassumption.
Qed.
End GroundFlags.
