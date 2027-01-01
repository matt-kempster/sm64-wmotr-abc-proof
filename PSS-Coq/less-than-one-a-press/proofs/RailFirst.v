(** First landing in an airborne butt slide. Run the whole fresh,
    descending case from the landing decision through both writes, or
    to the grounded call. No execution of perform_air_step is assumed
    to have been proved, nor are the landing coordinates supplied here. *)
From Coq Require Import List Bool ZArith Lia.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
  Errors Events Floats Integers Maps Memory Values.
From LessThanOneAPress.Generated Require jp_mario_actions_airborne us_mario_actions_airborne.
From PSS.Generated Require jp_pss_collision us_pss_collision.
From PSS.Proofs Require Import Source Mesh RailGate GroundSource FreshSlide
  Landing1494 RailRepeat.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.

Module RailFirst.
Import jp_mario_actions_airborne.
Module R := RailRepeat.
Definition vel := Ederef
 (Ebinop Oadd (R.field _vel (tarray tfloat 3)) (R.lit 1) (tptr tfloat)) tfloat.
Definition down := Ssequence (Sset _t'13 vel)
 (Sset _t'5 (Ecast (Ebinop Olt (Etempvar _t'13 tfloat)
    (Econst_single (word 0) tfloat) tint) tbool)).
Definition lift := Ssequence (Sset _t'9 vel)
 (Sassign vel (Ebinop Odiv (Eunop Oneg (Etempvar _t'9 tfloat) tfloat)
    (Econst_single (word 1073741824) tfloat) tfloat)).
Definition body tag := Ssequence (R.gate down (R.slope tag)) (R.cmd lift).
Definition passes y := Float32.cmp Cge y (word 1065098332).

(** Offsets of the actual fields read and written below. The floor
    pointer can refer to a nonzero offset in the surface pool. *)
Definition mario_layout (ge:genv) := exists co,
 (ge:composite_env) ! _MarioState = Some co /\
 field_offset ge _actionState (co_members co) = OK (24,Full) /\
 field_offset ge _vel (co_members co) = OK (72,Full) /\
 field_offset ge _floor (co_members co) = OK (104,Full).
Definition floor_layout (ge:genv) tag := exists surf vec,
 (ge:composite_env) ! _Surface = Some surf /\
 field_offset ge _normal (co_members surf) = OK (28,Full) /\
 (ge:composite_env) ! tag = Some vec /\
 field_offset ge _y (co_members vec) = OK (4,Full).
Definition normal_at off := Ptrofs.add (Ptrofs.add off (Ptrofs.repr 28)) (Ptrofs.repr 4).

Lemma velocity ge l m b :
 mario_layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 eval_lvalue ge empty_env l m vel b (Ptrofs.repr 76) Full.
Proof.
 intros (co&C&S&V&F) P.
 apply eval_Ederef.
 eapply eval_Ebinop with (v1:=Vptr b (Ptrofs.repr 72)) (v2:=Vint Int.one).
 - eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 72)) (bf:=Full).
   + unfold R.field,R.mario. FreshSlide.field_read co V P C.
   + apply deref_loc_reference. reflexivity.
 - constructor.
 - reflexivity.
Qed.
Lemma read_vel ge l m b v :
 mario_layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle v) ->
 eval_expr ge empty_env l m vel (Vsingle v).
Proof.
 intros L P H. eapply eval_Elvalue; [apply (velocity _ _ _ _ L P)|].
 eapply deref_loc_value with (chunk:=Mfloat32);[reflexivity|exact H].
Qed.

Lemma slope ge tag l m b s off y :
 mario_layout ge -> floor_layout ge tag ->
 l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint32 m b 104 = Some (Vptr s off) ->
 Mem.load Mfloat32 m s (Ptrofs.unsigned (normal_at off)) = Some (Vsingle y) ->
 exists l', exec_stmt function_entry2 ge empty_env l m (R.slope tag)
     E0 l' m Out_normal /\ l' ! _m = l ! _m /\ l' ! _t'6 = Some (Val.of_bool (passes y)).
Proof.
 intros (co&C&S&V&F) (surf&vec&U&N&W&Y) P H A.
 eexists. split.
 - unfold R.slope. FreshSlide.seq.
   + eapply exec_Sset with (v:=Vptr s off).
     eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 104)) (bf:=Full).
     * unfold R.field,R.mario. FreshSlide.field_read co F P C.
     * eapply deref_loc_value with (chunk:=Mint32); [reflexivity|exact H].
   + FreshSlide.seq.
     * eapply exec_Sset with (v:=Vsingle y).
       eapply eval_Elvalue with (ofs:=normal_at off) (bf:=Full).
       -- unfold normal_at. eapply eval_Efield_struct with (co:=vec);[|reflexivity|exact W|exact Y].
          eapply eval_Elvalue;[|apply deref_loc_copy;reflexivity].
          eapply eval_Efield_struct with (co:=surf);[|reflexivity|exact U|exact N].
          eapply eval_Elvalue;[apply eval_Ederef;FreshSlide.tmp|apply deref_loc_copy;reflexivity].
       -- eapply deref_loc_value with (chunk:=Mfloat32);[reflexivity|exact A].
     * eapply exec_Sset with (v:=Val.of_bool (passes y)).
       eapply eval_Ecast with (v1:=Val.of_bool (passes y)).
       -- eapply eval_Ebinop with (v1:=Vsingle y) (v2:=Vsingle (word 1065098332));
            [FreshSlide.tmp|constructor|reflexivity].
       -- destruct (passes y); reflexivity.
 - split; [repeat rewrite PTree.gso by discriminate;reflexivity|apply PTree.gss].
Qed.
Lemma fresh ge tag l m b s off y v :
 mario_layout ge -> floor_layout ge tag ->
 l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 24 = Some (Vint Int.zero) ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle v) ->
 Float32.cmp Clt v (word 0) = true ->
 Mem.load Mint32 m b 104 = Some (Vptr s off) ->
 Mem.load Mfloat32 m s (Ptrofs.unsigned (normal_at off)) = Some (Vsingle y) ->
 exists l', exec_stmt function_entry2 ge empty_env l m (R.gate down (R.slope tag))
     E0 l' m Out_normal /\ l' ! _m = l ! _m /\ l' ! _t'6 = Some (Val.of_bool (passes y)).
Proof.
 intros L K P A D B H N.
 set (t:=PTree.set _t'5 (Vint Int.one)
     (PTree.set _t'13 (Vsingle v) (PTree.set _t'12 (Vint Int.zero) l))).
 assert (Q:t ! _m = l ! _m) by
   (unfold t;repeat rewrite PTree.gso by discriminate;reflexivity).
 destruct (slope ge tag t m b s off y L K (eq_trans Q P) H N) as (l'&E&M&G).
 exists l'. split; [|split;[exact (eq_trans M Q)|exact G]].
 unfold R.gate.
 eapply exec_Sseq_1 with (t1:=E0) (t2:=E0) (le1:=t) (m1:=m).
 - unfold t. FreshSlide.seq.
   + eapply exec_Sset with (v:=Vint Int.zero).
     destruct L as (co&C&S&V&F).
     eapply eval_Elvalue with (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24)) (bf:=Full).
     * unfold R.flag,R.field,R.mario. FreshSlide.field_read co S P C.
     * eapply deref_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact A].
   + eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true).
     * eapply eval_Ebinop with (v1:=Vint Int.zero) (v2:=Vint Int.zero);
        [FreshSlide.tmp|constructor|reflexivity].
     * reflexivity.
     * unfold down. FreshSlide.seq.
       -- eapply exec_Sset with (v:=Vsingle v).
          eapply read_vel;[exact L|rewrite PTree.gso by discriminate;exact P|exact D].
       -- eapply exec_Sset. eapply eval_Ecast with (v1:=Vint Int.one);[|reflexivity].
          eapply eval_Ebinop with (v1:=Vsingle v) (v2:=Vsingle (word 0));
            [FreshSlide.tmp|constructor|].
          change (Some (Val.of_bool (Float32.cmp Clt v (word 0)))=Some (Vint Int.one)).
          now rewrite B.
 - eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true);
       [unfold t;FreshSlide.tmp|reflexivity|exact E].
Qed.

Definition after m n b v :=
 Mem.load Mfloat32 n b 76 = Some (Vsingle (Landing1494.rebound v)) /\
 Mem.load Mint16unsigned n b 24 = Some (Vint Int.one) /\
 Mem.load Mint16unsigned n b 26 = Mem.load Mint16unsigned m b 26 /\
 Mem.load Mfloat32 n b 72 = Mem.load Mfloat32 m b 72 /\
 Mem.load Mfloat32 n b 80 = Mem.load Mfloat32 m b 80 /\
 Mem.load Mint16signed n b 56 = Mem.load Mint16signed m b 56 /\
 FreshSlide.same m n b.

Lemma store ge l m b v :
 mario_layout ge -> l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle v) ->
 Mem.valid_access m Mfloat32 b 76 Writable ->
 Mem.valid_access m Mint16unsigned b 24 Writable ->
 l ! _t'6 = Some (Vint Int.one) ->
 exists l' n, exec_stmt function_entry2 ge empty_env l m (R.cmd lift)
    E0 l' n Out_normal /\ after m n b v.
Proof.
 intros L P D A B H.
 destruct (Mem.valid_access_store _ _ _ _ (Vsingle (Landing1494.rebound v)) A) as [n W].
 pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ W _ _ _ _ B) as T.
 destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) T) as [o U].
 exists (PTree.set _t'9 (Vsingle v) l),o. split.
 - eapply exec_Sifthenelse with (v1:=Vint Int.one) (b:=true);
      [apply eval_Etempvar;exact H|reflexivity|].
   FreshSlide.seq.
   + unfold lift. FreshSlide.seq.
     * eapply exec_Sset with (v:=Vsingle v). eapply read_vel; eassumption.
     * eapply exec_Sassign with (loc:=b) (bf:=Full) (ofs:=Ptrofs.repr 76)
         (v2:=Vsingle (Landing1494.rebound v)) (v:=Vsingle (Landing1494.rebound v)).
       -- apply velocity;[exact L|rewrite PTree.gso by discriminate;exact P].
       -- eapply eval_Ebinop with (v1:=Vsingle (Float32.neg v)) (v2:=Vsingle (word 1073741824)).
          ++ eapply eval_Eunop with (v1:=Vsingle v);[FreshSlide.tmp|reflexivity].
          ++ constructor.
          ++ reflexivity.
       -- reflexivity.
       -- eapply assign_loc_value with (chunk:=Mfloat32);[reflexivity|exact W].
   + destruct L as (co&C&S&V&F).
     eapply exec_Sassign with (loc:=b) (bf:=Full) (ofs:=Ptrofs.add Ptrofs.zero (Ptrofs.repr 24))
        (v2:=Vint Int.one) (v:=Vint Int.one).
     * unfold R.flag,R.field,R.mario. FreshSlide.field_read co S P C.
     * constructor.
     * reflexivity.
     * eapply assign_loc_value with (chunk:=Mint16unsigned);[reflexivity|exact U].
 - unfold after. split.
   + rewrite (Mem.load_store_other _ _ _ _ _ _ U) by (simpl;lia).
     exact (Mem.load_store_same _ _ _ _ _ _ W).
   + split; [exact (Mem.load_store_same _ _ _ _ _ _ U)|].
     unfold FreshSlide.same. repeat split;
       rewrite (Mem.load_store_other _ _ _ _ _ _ U) by (simpl;lia);
       rewrite (Mem.load_store_other _ _ _ _ _ _ W) by (simpl;lia);reflexivity.
Qed.

(** On a rejected slope stop at the call to set_mario_action. On
    success include both writes. No hypotheses about bounce success. *)
Definition outcome f tag ge l m b v (ok:bool) :=
 if ok then exists l' n, exec_stmt function_entry2 ge empty_env l m
    (R.landing f) E0 l' n Out_normal /\ after m n b v
 else exists l', exec_stmt function_entry2 ge empty_env l m
    (R.gate down (R.slope tag)) E0 l' m Out_normal /\
    forall k, Clight.step2 ge (State f (R.cmd lift) k empty_env l' m)
        E0 (State f R.ground k empty_env l' m).

Definition execute f tag y ok := forall ge l m b s off v,
 mario_layout ge -> floor_layout ge tag ->
 l ! _m = Some (Vptr b Ptrofs.zero) ->
 Mem.load Mint16unsigned m b 24 = Some (Vint Int.zero) ->
 Mem.load Mfloat32 m b 76 = Some (Vsingle v) ->
 Float32.cmp Clt v (word 0) = true ->
 Mem.load Mint32 m b 104 = Some (Vptr s off) ->
 Mem.load Mfloat32 m s (Ptrofs.unsigned (normal_at off)) = Some (Vsingle y) ->
 Mem.valid_access m Mfloat32 b 76 Writable ->
 Mem.valid_access m Mint16unsigned b 24 Writable ->
 outcome f tag ge l m b v ok.

Lemma selected f tag y : R.landing f = body tag ->
 execute f tag y (passes y).
Proof.
 intros E ge l m b s off v L K P A D B H N V W.
 destruct (fresh ge tag l m b s off y v L K P A D B H N) as (t&G&Q&X).
 unfold outcome. destruct (passes y).
 - destruct (store ge t m b v L (eq_trans Q P) D V W X) as (u&n&O&Y).
   exists u,n. split;[|exact Y]. rewrite E. FreshSlide.seq;[exact G|exact O].
 - exists t. split; [exact G|]. intros k. apply R.select_ground. exact X.
Qed.

Definition region : list Z :=
 [1032;1033;1039;1040;1173;1174;1476] ++ map Z.of_nat (seq 1499 20).
Definition eligible : list Z :=
 [1039;1040;1173;1174;1476;1499;1502;1507;1508;1512;1513;1514;1516;1517;1518].
Definition listed i := existsb (Z.eqb i) eligible.
Definition grades d := PSSMesh.headers d && forallb (fun i =>
 match PSSMesh.face d i with
 | Some tri => Bool.eqb (passes (normal_y (PSSMesh.normal tri))) (listed i)
 | None => false end) region.
Definition checked f tag d :=
 R.landing f = body tag /\
 (forall y, execute f tag y (passes y)) /\
 PSSMesh.headers d = true /\
 forall i, In i region -> exists tri,
   PSSMesh.face d i = Some tri /\
   passes (normal_y (PSSMesh.normal tri)) = listed i /\
   execute f tag (normal_y (PSSMesh.normal tri)) (listed i).

Lemma apply_grades f tag d : R.landing f = body tag ->
 grades d = true -> checked f tag d.
Proof.
 intros E A. apply andb_true_iff in A as [T G].
 refine (conj E (conj (fun y => selected f tag y E) (conj T _))).
 intros i I. rewrite forallb_forall in G. specialize (G _ I).
 destruct (PSSMesh.face d i) as [t|] eqn:F;[|discriminate].
 exists t. split; [reflexivity|]. apply Bool.eqb_prop in G.
 split; [exact G|]. rewrite <- G. apply selected. exact E.
Qed.

Definition boundary :=
 checked f_act_butt_slide_air __732 (gvar_init jp_pss_collision.v_pss_seg7_collision) /\
 checked us_mario_actions_airborne.f_act_butt_slide_air us_mario_actions_airborne.__769
    (gvar_init us_pss_collision.v_pss_seg7_collision).
End RailFirst.

Theorem rail_first_checked : RailFirst.boundary.
Proof.
 split; apply RailFirst.apply_grades; [reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
Qed.
