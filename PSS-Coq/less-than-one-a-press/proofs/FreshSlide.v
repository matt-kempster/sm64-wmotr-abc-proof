(** The automatic BEGIN_SLIDING choice and a new aerial timer.
    The facing function and the final two writes of set_mario_action are
    local Clight executions. The linking guards are explicit syntax checks.
    No controller ability to call these fragments is assumed as a fact. *)
From Coq Require Import Bool List ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Errors Events Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario us_mario.
From PSS.Proofs Require Import GroundChoice BounceClock.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module FreshSlide.
Module M := jp_mario.
Module U := us_mario.
Module G := GroundChoice.

Definition layout (ge : genv) :=
  exists co, (ge : composite_env) ! M._MarioState = Some co /\
    field_offset ge M._faceAngle (co_members co) = OK (44,Full) /\
    field_offset ge M._floorAngle (co_members co) = OK (116,Full) /\
    field_offset ge M._actionState (co_members co) = OK (24,Full) /\
    field_offset ge M._actionTimer (co_members co) = OK (26,Full).

Definition delta floor face :=
  Int.sign_ext 16 (Int.sub floor (Int.sign_ext 16 face)).
Definition good floor face :=
  Int.lt (Int.repr (-16384)) (delta floor face) &&
  Int.lt (delta floor face) (Int.repr 16384).

Definition downhill f :=
  forall ge le m b floor face,
    layout ge ->
    le ! M._m = Some (Vptr b Ptrofs.zero) ->
    le ! M._turnYaw = Some (Vint Int.zero) ->
    Mem.load Mint16signed m b 46 = Some (Vint face) ->
    Mem.load Mint16signed m b 116 = Some (Vint floor) ->
    exists le', exec_stmt function_entry2 ge empty_env le m (fn_body f)
      E0 le' m (Out_return (Some (Val.of_bool (good floor face), tint))).

Ltac seq := eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
Ltac tmp := apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; apply PTree.gss.
Ltac field_read co off p c :=
  eapply eval_Efield_struct with (co:=co);
    [eapply eval_Elvalue; [apply eval_Ederef;apply eval_Etempvar;
      repeat rewrite PTree.gso by discriminate; exact p|apply deref_loc_copy;reflexivity]
    |reflexivity|exact c|exact off].

Lemma run_downhill : downhill M.f_mario_facing_downhill.
Proof.
  intros ge le m b floor face (co&C&F&A&St&T) P Y L H.
  eexists. cbn [fn_body M.f_mario_facing_downhill].
  seq.
  - seq.
    + eapply exec_Sset with (v:=Vint face).
      eapply eval_Elvalue with (ofs:=Ptrofs.repr 46) (bf:=Full).
      * apply eval_Ederef.
        eapply eval_Ebinop with (v1:=Vptr b (Ptrofs.repr 44)) (v2:=Vint Int.one).
        -- eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 44)) (bf:=Full).
           ++ field_read co F P C.
           ++ apply deref_loc_reference. reflexivity.
        -- constructor.
        -- reflexivity.
      * eapply deref_loc_value with (chunk:=Mint16signed); [reflexivity|exact L].
    + eapply exec_Sset with (v:=Vint (Int.sign_ext 16 face)).
      eapply eval_Ecast with (v1:=Vint face); [tmp|reflexivity].
  - seq.
    + seq.
      * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false).
        -- apply eval_Etempvar. repeat rewrite PTree.gso by discriminate. exact Y.
        -- reflexivity.
        -- apply exec_Sset. constructor.
      * eapply exec_Sifthenelse with (v1:=Vint Int.zero) (b:=false); [tmp|reflexivity|constructor].
    + seq.
      * seq.
        -- eapply exec_Sset with (v:=Vint floor).
           eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 116)) (bf:=Full).
           ++ field_read co A P C.
           ++ eapply deref_loc_value with (chunk:=Mint16signed); [reflexivity|exact H].
        -- eapply exec_Sset with (v:=Vint (delta floor face)).
           eapply eval_Ecast with (v1:=Vint (Int.sub floor (Int.sign_ext 16 face))).
           ++ eapply eval_Ebinop with (v1:=Vint floor) (v2:=Vint (Int.sign_ext 16 face));
                [tmp|tmp|reflexivity].
           ++ reflexivity.
      * eapply exec_Sseq_1 with (t1:=E0) (t2:=E0)
           (le1:=PTree.set M._t'2 (Val.of_bool (good floor face)) _).
        -- eapply exec_Sifthenelse with
             (v1:=Val.of_bool (Int.lt (Int.repr (-16384)) (delta floor face)))
             (b:=Int.lt (Int.repr (-16384)) (delta floor face)).
           ++ eapply eval_Ebinop with (v1:=Vint (Int.repr (-16384))) (v2:=Vint (delta floor face)).
              ** eapply eval_Eunop with (v1:=Vint (Int.repr 16384)); [constructor|reflexivity].
              ** tmp.
              ** reflexivity.
           ++ destruct Int.lt; reflexivity.
           ++ unfold good. destruct (Int.lt (Int.repr (-16384)) (delta floor face)); apply exec_Sset.
              ** eapply eval_Ecast with (v1:=Val.of_bool (Int.lt (delta floor face) (Int.repr 16384))).
                 --- eapply eval_Ebinop with (v1:=Vint (delta floor face)) (v2:=Vint (Int.repr 16384));
                     [tmp|constructor|reflexivity].
                 --- destruct Int.lt; reflexivity.
              ** constructor.
        -- apply exec_Sreturn_some. tmp.
Qed.
(** Only the last two stores and return are executed here. The earlier
    call to set_mario_action and its action/argument updates remain
    separate preconditions. These writes do not change the facing,
    speed, stored slide components, or the selected action. *)
Fixpoint drop (n:nat) (s:statement) :=
  match n,s with S k,Ssequence _ t => drop k t | _,_ => s end.

Definition reset :=
  Ssequence (Sassign (G.field M._actionState tushort) (G.lit 0))
   (Ssequence (Sassign (G.field M._actionTimer tushort) (G.lit 0)) (G.ret 1)).
Definition same (m n:mem) b :=
   Mem.load Mint32 n b 12=Mem.load Mint32 m b 12 /\
   Mem.load Mint16signed n b 46=Mem.load Mint16signed m b 46 /\
   Mem.load Mfloat32 n b 84=Mem.load Mfloat32 m b 84 /\
   Mem.load Mfloat32 n b 88=Mem.load Mfloat32 m b 88 /\
   Mem.load Mfloat32 n b 92=Mem.load Mfloat32 m b 92.
Definition clock f :=
  forall ge le m b,
  layout ge -> le ! M._m = Some (Vptr b Ptrofs.zero) ->
  Mem.valid_access m Mint16unsigned b 24 Writable ->
  Mem.valid_access m Mint16unsigned b 26 Writable ->
  exists n, exec_stmt function_entry2 ge empty_env le m (drop 6 (fn_body f))
    E0 le n (Out_return (Some (Vint Int.one,tint))) /\
    Mem.load Mint16unsigned n b 24 = Some (Vint Int.zero) /\
    Mem.load Mint16unsigned n b 26 = Some (Vint Int.zero) /\
    same m n b.
Lemma run_clock f : drop 6 (fn_body f)=reset -> clock f.
Proof.
 intros Body ge le m b (co&C&F&A&St&T) P S0 S1.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) S0) as [n W].
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ W _ _ _ _ S1) as S.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) S) as [o V].
 exists o. split.
 - rewrite Body. unfold reset. seq.
   + eapply exec_Sassign with (loc:=b) (bf:=Full)
       (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24))
       (v2:=Vint Int.zero) (v:=Vint Int.zero).
     * unfold G.field. field_read co St P C.
     * constructor.
     * reflexivity.
     * eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact W].
   + seq.
     * eapply exec_Sassign with (loc:=b) (bf:=Full)
         (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 26))
         (v2:=Vint Int.zero) (v:=Vint Int.zero).
       -- unfold G.field. field_read co T P C.
       -- constructor.
       -- reflexivity.
       -- eapply assign_loc_value with (chunk:=Mint16unsigned); [reflexivity|exact V].
     * apply exec_Sreturn_some. constructor.
 - split.
   + rewrite (Mem.load_store_other _ _ _ _ _ _ V) by (simpl;lia).
     exact (Mem.load_store_same _ _ _ _ _ _ W).
   + split; [exact (Mem.load_store_same _ _ _ _ _ _ V)|].
     unfold same. repeat split;
      rewrite (Mem.load_store_other _ _ _ _ _ _ V) by (simpl;lia);
      rewrite (Mem.load_store_other _ _ _ _ _ _ W) by (simpl;lia); reflexivity.
Qed.
(** Extract the actual action 80 arm using CompCert's selection function,
    then run the conditional immediately following the zero-turn call. *)
Definition arm f :=
  match drop 3 (fn_body f) with
  | Ssequence (Sswitch (Etempvar id _) arms) _ =>
    if Pos.eqb id M._action then
      match select_switch 80 arms with
      | LScons _ s _ => s
      | _ => Sskip
      end
    else Sskip
  | _ => Sskip
  end.
Definition branch :=
  Sifthenelse (Etempvar M._t'5 tint)
     (Sset M._action (G.lit 8651858))
     (Sset M._action (G.lit 9176147)).
Definition choice (b:bool) := Int.repr (if b then 8651858 else 9176147).
Definition automatic f :=
  arm f = Ssequence
   (Ssequence
     (Scall (Some M._t'5)
       (Evar M._mario_facing_downhill (Tfunction
        [tptr (Tstruct M._MarioState noattr);tint] tint cc_default))
       [Etempvar M._m (tptr (Tstruct M._MarioState noattr)); G.lit 0])
     branch) Sbreak.
Lemma choose ge le m d :
  le ! M._t'5=Some (Val.of_bool d) ->
  exec_stmt function_entry2 ge empty_env le m branch E0
    (PTree.set M._action (Vint (choice d)) le) m Out_normal.
Proof.
  intro E. unfold branch.
  eapply exec_Sifthenelse with (v1:=Val.of_bool d) (b:=d).
  - apply eval_Etempvar. exact E.
  - destruct d; reflexivity.
  - destruct d; apply exec_Sset; constructor.
Qed.

(** The slope is the observed floorAngle on the next poll of each
    replay. The controller histories and the angle calculation are not
    derived here. Check every possible signed 16-bit facing, including
    both open endpoints of the comparison. *)
Definition accepts yaw := good (Int.repr (-24864)) (Int.repr yaw).
Definition legal yaw := (yaw <=? -8481) || (24289 <=? yaw).
Fixpoint window (k:nat) (lo:Z) : bool :=
  match k with
  | O => Bool.eqb (accepts lo) (legal lo)
  | S k' => window k' lo && window k' (lo + 2^Z.of_nat k')
  end.
Lemma sound k lo : window k lo=true -> forall y, lo<=y<lo + 2^Z.of_nat k ->
    accepts y = legal y.
Proof.
  revert lo. induction k as [|k IH]; intros lo H y R.
  - change (lo<=y<lo+1) in R. replace y with lo by lia.
    apply Bool.eqb_true_iff. exact H.
  - cbn [window] in H. apply andb_true_iff in H as [A B].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in R by lia.
    destruct (Z_lt_dec y (lo+2^Z.of_nat k)).
    + apply (IH _ A); lia.
    + apply (IH _ B); lia.
Qed.
Lemma table_ok : window 16 (-32768)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma range_ok y : -32768<=y<=32767 ->
  (accepts y=true <-> y<= -8481 \/ 24289<=y).
Proof.
  intro R. rewrite (sound _ _ table_ok y ltac:(change (-32768<= y< -32768 + 65536);lia)).
  unfold legal. rewrite orb_true_iff,!Z.leb_le. reflexivity.
Qed.
Definition target :=
  (forall y, -32768<=y<=32767 -> (accepts y=true <-> y<= -8481 \/ 24289<=y)) /\
  choice (accepts 31702)=Int.repr 8651858 /\
  choice (accepts 15626)=Int.repr 9176147 /\
  (forall y k, -32768<=y<=32767 -> accepts y=true ->
       8663 <= Z.abs (y-15626+65536*k)) /\
  accepts (15626+8663)=true.
Lemma target_ok : target.
Proof.
 split; [exact range_ok|]. split; [reflexivity|]. split; [reflexivity|].
 split; [|reflexivity]. intros y k H A. apply range_ok in A; lia.
Qed.

Definition boundary :=
 downhill M.f_mario_facing_downhill /\ downhill U.f_mario_facing_downhill /\
 automatic M.f_set_mario_action_moving /\ automatic U.f_set_mario_action_moving /\
 (forall ge le m d, le ! M._t'5=Some (Val.of_bool d) ->
    exec_stmt function_entry2 ge empty_env le m branch E0
      (PTree.set M._action (Vint (choice d)) le) m Out_normal) /\
 target /\
 BounceClock.JP.relaunch=true /\ BounceClock.US.relaunch=true /\
 clock M.f_set_mario_action /\ clock U.f_set_mario_action.
Theorem checked : boundary.
Proof.
 split; [exact run_downhill|]. split; [exact run_downhill|].
 split; [reflexivity|]. split; [reflexivity|].
 split; [exact choose|]. split; [exact target_ok|].
 split; [reflexivity|]. split; [reflexivity|].
 split; apply run_clock; reflexivity.
Qed.
End FreshSlide.
Theorem fresh_slide_checked : FreshSlide.boundary.
Proof. exact FreshSlide.checked. Qed.
