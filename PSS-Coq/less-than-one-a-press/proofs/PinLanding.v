(** Airborne approach to the 1220 entry in PinLastWall. The local comparison
    uses the two road triangles, no extra collisions, no wind, freefall from
    the supplied start. The action facts are checks of generated statements
    and local Clight steps, not execution of a whole frame. *)
From Coq Require Import List Bool ZArith Lia Reals Lra.
From compcert Require Import AST Clight Clightdefs ClightBigstep Cop Ctypes
 Events Floats Integers Maps Memory Smallstep Values.
From LessThanOneAPress.Generated Require jp_mario us_mario
 jp_mario_actions_moving us_mario_actions_moving.
From PSS.Proofs Require Import Source Mesh RailGate EarlyGround GroundChoice
 FastReset FreshSlide Height868 T11Ground T11Facing AirSteering RoryApproach
 RoryCosine RorySteering PinLastWall Turn1187 WallOrders GroundSource SlideSpeed
 Departure1040 Oblique982 LipOpt FrontData PinSpeed PinGap RoryThird.
Import ListNotations Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Module PinLanding.
Module M := jp_mario_actions_moving.
Module U := us_mario_actions_moving.
Module F := FastReset.
Module G := GroundChoice.
Module P := PinLastWall.
Module R0 := RoryApproach.

(** Check the water comparison, call and the bit set by the generated
    geometry input poll. The ordinary dry, non-null branch is assumed. *)
Definition dry m input level slippery st :=
 match st with
 | Ssequence
    (Ssequence _ (Ssequence (Sset t (Efield _ a _))
      (Sifthenelse (Ebinop Ogt _ (Ebinop Osub (Etempvar h _) (Econst_int k _) _) _)
         (Ssequence (Scall (Some i) (Evar f _) [Etempvar p _])
           (Sset j (Ecast (Etempvar u _) _))) _)))
    (Sifthenelse (Etempvar b _)
      (Ssequence (Sset v (Efield _ r _))
         (Sassign (Efield _ w _) (Ebinop Oor (Etempvar e _) (Econst_int flag _) _))) Sskip) =>
    Pos.eqb a level && Pos.eqb t h && Int.eq k (Int.repr 40) &&
    Pos.eqb f slippery && Pos.eqb p m && Pos.eqb i u && Pos.eqb j b &&
    Pos.eqb r input && Pos.eqb w input && Pos.eqb v e && Int.eq flag (Int.repr 8)
 | _ => false end.
Definition jp_poll :=
 let f:=jp_mario.f_update_mario_geometry_inputs in
 occurs (dry jp_mario._m jp_mario._input jp_mario._waterLevel
   jp_mario._mario_floor_is_slippery) (fn_body f).
Definition us_poll :=
 let f:=us_mario.f_update_mario_geometry_inputs in
 occurs (dry us_mario._m us_mario._input us_mario._waterLevel
   us_mario._mario_floor_is_slippery) (fn_body f).
Lemma polls : jp_poll=true /\ us_poll=true.
Proof. split; vm_compute;reflexivity. Qed.
Lemma bit raw : Int.and (Int.or raw (Int.repr 8)) (Int.repr 8)=Int.repr 8.
Proof.
 apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and,Int.bits_or by assumption.
 destruct (Int.testbit (Int.repr 8) i),(Int.testbit raw i);reflexivity.
Qed.

(** Step from a true should_begin_sliding result through the read of the
    freefall landing descriptor. No controller conditions on this step. *)
Definition field := Efield
 (Ederef (Etempvar M._landingAction (tptr (Tstruct M._LandingAction noattr)))
   (Tstruct M._LandingAction noattr)) M._slideAction tuint.
Definition setter := Scall (Some M._t'2)
 (Evar M._set_mario_action (Tfunction [F.ptr;tuint;tuint] tuint cc_default))
 [F.mario; Etempvar M._t'18 tuint; G.lit 0].
Definition ret := Sreturn (Some (Etempvar M._t'2 tuint)).
Definition branch := Sifthenelse (Etempvar M._t'3 tint)
 (Ssequence (Ssequence (Sset M._t'18 field) setter) ret) Sskip.
Definition handler f :=
 exists steep timer tail,
 fn_body f=Ssequence steep (Ssequence timer (Ssequence
   (Ssequence (Scall (Some M._t'3)
      (Evar M._should_begin_sliding (Tfunction [F.ptr] tint cc_default))
      [F.mario]) branch) tail)) /\
 (forall ge le m k, le ! M._t'3=Some (Vint Int.one) ->
    eval_expr ge empty_env le m field (Vint (Int.repr 80)) ->
    @Smallstep.star _ _ Clight.step2 ge
      (State f branch (Kseq tail k) empty_env le m) E0
      (State f setter (Kseq ret (Kseq tail k)) empty_env
        (PTree.set M._t'18 (Vint (Int.repr 80)) le) m)).
Lemma landing : handler M.f_common_landing_cancels /\ handler U.f_common_landing_cancels.
Proof.
 split; unfold handler; do 3 eexists;split;try reflexivity.
 all: intros ge le m k L A;unfold branch;
   eapply star_left; [eapply step_ifthenelse with (v1:=Vint Int.one) (b:=true);
      [apply eval_Etempvar;exact L|reflexivity]| |reflexivity].
 all: G.seqs; G.seqs; eapply star_left;[eapply step_set;exact A| |reflexivity].
 all: G.next_seq; apply star_refl.
Qed.

Definition patch d t :=
 map (Turn1187.floor_yaw d t) [1220;1541]=[Some (-32768);Some (-32768)] /\
 map (fun i => match PSSMesh.face d i with
    | Some tri => let y:=normal_y (PSSMesh.normal tri) in
       Height868.slippery tri && negb (Float32.cmp Clt y (word 1049997758))
    | _=>false end) [1220;1541]=[true;true].
Definition roads := patch EarlyGround.jp WallOrders.jp_atan /\
 patch EarlyGround.us WallOrders.us_atan /\
 FreshSlide.good (Int.repr (-32768)) (Int.repr (-24368))=true /\
 FreshSlide.choice true = Int.repr 8651858.
Lemma surface : roads.
Proof. unfold roads,patch. repeat split;vm_compute;reflexivity. Qed.

(** Quarter steps use the previous floor only as support. The raw proposed
    position falls below the road on the first quarter of update four. *)
Definition fall_q a c w dy (p:option (float32*float32*float32)) :=
 match p with
 | Some (x,y,z)=>Some
    (Float32.add x (Float32.div (Float32.mul w a) (single_int 4)),
     Float32.add y (single_int dy),
     Float32.add z (Float32.div (Float32.mul w c) (single_int 4)))
 | _=>None end.
Definition open_q a c w dy p :=
 match fall_q a c w dy p with
 | Some (x,y,z) as q =>
   match P.ground true x z with
   | Some h=> if Float32.cmp Clt h y then q else None
   | _=>None end
 | _=>None end.
Definition slow s := RorySteering.airspeed s (single_int 1) (single_int 0).
Definition free4 a c w dy p :=
 let q:=open_q a c w dy in q (q (q (q p))).
Definition neutral table :=
 match nth_error (T11Facing.dirs table) (RoryCosine.bin (-24368)) with
 | Some (Init_float32 a,Init_float32 c) =>
   let p:=Some (word 1158138661,single_int (-1863),word 3305312976) in
   let w:=slow (word 1134134184) in let u:=slow w in
   let v:=slow u in let s:=slow v in
   let p1:=free4 a c w (-5) p in let p2:=free4 a c u (-6) p1 in
   let p3:=free4 a c v (-7) p2 in
   match fall_q a c s (-8) p3 with
   | Some (x,y,z) =>
     match P.ground false x z with
     | Some h=> if Float32.cmp Cle y h && P.clear x h z
          then Some (P.bits x,P.bits y,P.bits h,P.bits z,P.bits s) else None
     | _=>None end
   | _=>None end
 | _=>None end.
Definition landed t :=
 neutral t=Some (1152811008,3304251392,3304244890,3308118016,1133957236).
Lemma exact_b : landed T11Facing.jp /\ landed T11Facing.us.
Proof. split;vm_compute;reflexivity. Qed.
(** Replay the two relative angles generated by the actual full sticks,
    with the JP camera yaw at -3072 and -4096 respectively. *)
Module D := Departure1040.
Module O := Oblique982.
Definition stick camera := D.atLip (word 0) (word 0) (word 0) (-24368) camera.
Definition pads :=
 let x:=LipOpt.dead (-68) in let y:=LipOpt.dead (-128) in
 let u:=LipOpt.dead (-127) in let v:=LipOpt.dead (-59) in
 (D.direction (stick (-3072)) x y,D.direction (stick (-4096)) u v,
   P.bits (D.strength x y),P.bits (D.strength u v)).
Lemma raw : pads=(16395,8198,1065353216,1065353216).
Proof. vm_compute;reflexivity. Qed.

Definition sideways table :=
 match nth_error (T11Facing.dirs table) (RoryCosine.bin (-24368)),
       nth_error (T11Facing.dirs table) (RoryCosine.bin (-24368+16384)),
       nth_error (T11Facing.dirs table) (RoryCosine.bin 16395) with
 | Some (Init_float32 a,Init_float32 c),Some (Init_float32 b,Init_float32 e),
   Some (Init_float32 i,Init_float32 j) =>
   let p:=Some (word 1158162140,single_int (-1863),word 3305336744) in
   let w:=slow (word 1134134184) in let u:=slow w in
   let v:=slow u in let s:=RorySteering.airspeed v j D.one in
   let p1:=free4 a c w (-5) p in let p2:=free4 a c u (-6) p1 in
   let p3:=free4 a c v (-7) p2 in
   let dx:=AirSteering.component a b s (AirSteering.side D.one i) in
   let dz:=AirSteering.component c e s (AirSteering.side D.one i) in
   match fall_q dx dz D.one (-8) p3 with
   | Some (x,y,z) =>
     match P.ground false x z with
     | Some h=> if Float32.cmp Cle y h && P.clear x h z
          then Some (x,h,z,s,dx,dz) else None
     | _=>None end
   | _=>None end
 | _,_,_=>None end.

(** The first slide uses the uncapped vector. The stored slide yaw is
    -24368 just before the slide, a separate replay condition. *)
Definition launch table :=
 match sideways table,nth_error (T11Facing.dirs table) (RoryCosine.bin 8198) with
 | Some (x,h,z,s,dx,dz), Some (Init_float32 i,Init_float32 j) =>
   let a:=O.rot dx dz D.one i in
   let c:=Float32.sub dz (Float32.mul (Float32.mul a i) O.turn) in
   let old:=speed32 dx dz in let now:=speed32 a c in
   let loss:=O.factor D.one j in
   let out:=fun t g=>Float32.mul
       (Float32.add (Float32.div (Float32.mul t old) now) g) loss in
   let '(_,_,nz):=PSSMesh.normal P.start_floor in
   let gravity:=Float32.mul (single_int 10) (FrontData.mul_i (FrontData.fac P.start_floor) nz) in
   let vx:=out a (word 0) in let vz:=out c gravity in
   let next:=fun r d=>PinSpeed.move r d D.one in
   let r:=next x vx in let q:=next z vz in
   match P.hits false r h q,P.hits true r h q with
   | (false,false),(true,true) =>
     let fx:=PinGap.X true r q in let fz:=PinGap.Zout true r q in
     match P.ground true fx fz with
     | Some h1=>
       let rx:=next fx vx in let rz:=next fz vz in
       let front:=PinGap.front false rz in
       match P.hits false rx h1 rz,P.hits true rx h1 front with
       | (true,false),(true,false)=>
         Some (P.bits x,P.bits h,P.bits z,P.bits s,
               P.bits rx,P.bits h1,P.bits (PinGap.front true front),P.bits (speed32 vx vz))
       | _,_=>None end
     | _=>None end
   | _,_=>None end
 | _,_=>None end.
Definition shifted t :=
 launch t=Some (1152843776,3304248159,3308134400,1133957236,
                1152717606,3304226908,3308027904,1133925512).
Lemma shifted_ok : shifted T11Facing.jp /\ shifted T11Facing.us.
Proof. split;vm_compute;reflexivity. Qed.
(** Why the original Z loses this particular sequence even if the stick
    changes. Both road floors have the same grade. The two uncorrected
    quarter increments therefore agree up to position arithmetic. A 50
    catch after passing below the 24 band is followed by a 24 front-only
    catch in the working example. The latter must miss the side projection
    at the Z=-2810 end. *)
Local Open Scope R_scope.
Definition phase := forall z dz q pushed next,
 -1/100<=q-(z+dz)<=1/100 -> q<= -2834+1/100 ->
 pushed<= -2760+1/100 ->
 -1/100<=next-(pushed+dz)<=1/100 ->
 -2810-1/100<=next -> z<= -278395/100.
Lemma phase_ok : phase.
Proof. unfold phase. intros. lra. Qed.

(** The old prefix bound can be sharpened at the actual direction. *)
Definition exact_direction t :=
 RorySteering.lookup t (-24368) (word 3208157131) (word 3207684013) /\
 RorySteering.lookup t (-24368+16384) (word 3207684013) (word 1060673483).
Definition west v s := real32
 (AirSteering.component (word 3208157131) (word 3207684013) v s).
Lemma one_step v s :
 finite32 v -> 290<=real32 v<=512 -> finite32 s -> -10<=real32 s<=10 ->
 west v s <= -202.
Proof.
 intros V A S C.
 assert (I:real32 (word 3208157131)= -12097483 * /16777216) by reflexivity.
 assert (J:real32 (word 3207684013)= -11624365 * /16777216) by reflexivity.
 destruct (T11Ground.mul13 v (word 3208157131) V ltac:(vm_compute;reflexivity)
   ltac:(rewrite I;lra)) as [X [_ E]].
 destruct (T11Ground.mul13 s (word 3207684013) S ltac:(vm_compute;reflexivity)
   ltac:(rewrite J;lra)) as [Y [_ H]].
 rewrite I in E. rewrite J in H.
 destruct (T11Ground.plus13 _ _ X Y ltac:(lra)) as [_ [_ L]].
 unfold west,AirSteering.component. lra.
Qed.
Inductive prior : Z -> R -> Prop :=
 | start : prior 0%Z 0
 | more n dx v s : prior n dx -> finite32 v -> 290<=real32 v<=512 ->
   finite32 s -> -10<=real32 s<=10 -> prior (n+1)%Z (dx+west v s).
Lemma displacement n dx : prior n dx -> dx<= -202*IZR n.
Proof.
 intro H. induction H as [|n x v s P IH V A S C].
 - change (0<= -202*0). lra.
 - rewrite plus_IZR. pose proof (one_step _ _ V A S C). lra.
Qed.
Definition approach d t :=
 exact_direction t /\
 (forall x y z n dx extra X, RoryThird.live d x y z -> y<= -1450 ->
   prior n dx -> X<=x+dx+extra ->
   X<=2378-202*IZR n+extra /\
   ((4<=n)%Z -> 2172<=X -> 602<=extra) /\
   ((5<=n)%Z -> 2178428/1000<=X -> 810428/1000<=extra)) /\
 (forall x y z dx extra X, RoryThird.live d x y z -> y<= -1450 ->
   R0.flight t 5 dx -> X<=x+dx+extra -> 2178428/1000<=X ->
   700428/1000<=extra).
Lemma support d : R0.supports d -> forall x y z,
 RoryThird.live d x y z -> y<= -1450 -> x<=2378.
Proof.
 intros U x y z (i&t&I&K&B&H&L) Y.
 pose proof (U _ _ _ _ _ I K B H) as G0. unfold R0.bounds in G0. lra.
Qed.
Lemma limit d t : exact_direction t -> R0.supports d -> R0.west t -> approach d t.
Proof.
 intros A D W. split;[exact A|]. split.
 - intros x y z n dx extra X U Y P H.
   pose proof (support d D x y z U Y). pose proof (displacement _ _ P).
   split;[lra|]. split;intros N J;apply IZR_le in N;lra.
 - intros x y z dx extra X U Y P H J. pose proof (support d D x y z U Y).
   pose proof (R0.distance _ W _ _ P). lra.
Qed.

(** Stored yaw need not equal facing for access to the observed launch
    band. Walk the edge of a square of full-strength pads. Each next
    direction covers the space between it and the previous one. *)
Local Open Scope Z_scope.
Definition back x := if x <? 0 then x-6 else if 0 <? x then x+6 else 0.
Definition edge f n := map (fun k => let '(x,y):=f (2*Z.of_nat (S k)) in
    (back x,back y)) (seq 0 n).
Definition square :=
 edge (fun i=>(i,-120)) 60 ++ edge (fun i=>(120,i-120)) 120 ++
 edge (fun i=>(120-i,120)) 120 ++ edge (fun i=>(-120,120-i)) 120 ++
 edge (fun i=>(i-120,-120)) 60.
Definition view a c := D.atLip (word 0) (word 0) (word 0) a c.
Definition offset a c x y := D.direction (view a c) (LipOpt.dead x) (LipOpt.dead y).
Definition lift d := if d <=? 0 then d+65536 else d.
Definition valid x y :=
 let u:=LipOpt.dead x in let v:=LipOpt.dead y in
 (-128<=?x) && (x<=?127) && (-128<=?y) && (y<=?127) &&
 (4096<=?D.radius u v) &&
 (match nth_error D.arc (D.index u v) with Some (Init_int16 _)=>true | _=>false end).
Fixpoint net lo ps :=
 match ps with
 | []=>65536<=?lo
 | (x,y)::tl=> let d:=lift (offset 0 0 x y) in
    valid x y && (d<=?lo+287) && net d tl
 end.
Lemma covered : net 0 square=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pick ps : forall lo z, net lo ps=true -> lo<=z<65536 ->
 exists x y, valid x y=true /\ z<=lift (offset 0 0 x y)<=z+287.
Proof.
 induction ps as [|[x y] tl IH]; intros lo z N H.
 - simpl in N. apply Z.leb_le in N. lia.
 - change ((valid x y && (lift (offset 0 0 x y)<=?lo+287)) &&
        net (lift (offset 0 0 x y)) tl=true) in N.
   rewrite !andb_true_iff,Z.leb_le in N. destruct N as [[A B] C].
   destruct (Z_le_gt_dec z (lift (offset 0 0 x y))).
   + exists x,y. split;[exact A|lia].
   + eapply IH;[exact C|lia].
Qed.
Lemma relative x y a c : valid x y=true ->
 LipOpt.legal x y /\ D.strength (LipOpt.dead x) (LipOpt.dead y)=D.one /\
 offset a c x y = c + offset 0 0 x y - a.
Proof.
 unfold valid. rewrite !andb_true_iff. intros [[[[[X Y] Z0] W] R] I].
 split.
 - unfold LipOpt.legal. repeat rewrite Z.leb_le in *. lia.
 - split;[unfold D.strength;rewrite R;reflexivity|].
   apply Z.leb_le in R. unfold offset,D.direction.
   assert (E:(D.radius (LipOpt.dead x) (LipOpt.dead y) =? 0)=false)
     by (apply Z.eqb_neq;lia).
   rewrite E.
   destruct (nth_error D.arc (D.index (LipOpt.dead x) (LipOpt.dead y)))
     as [[]|];try discriminate.
   change (D.cam (view a c)) with c. change (D.sy (view a c)) with a.
   change (D.cam (view 0 0)) with 0. change (D.sy (view 0 0)) with 0. lia.
Qed.
Definition retarget := forall a c, exists x y,
 LipOpt.legal x y /\ D.strength (LipOpt.dead x) (LipOpt.dead y)=D.one /\
 8176 <= (offset a c x y) mod 65536 <= 8463.
Lemma band : retarget.
Proof.
 intros a c. set (t:=a-c+8176).
 pose proof (Z.mod_pos_bound t 65536 ltac:(lia)) as H.
 destruct (pick _ _ _ covered H) as (x&y&V&P0).
 destruct (relative x y a c V) as (L&S&R).
 exists x,y. split;[exact L|]. split;[exact S|].
 set (r:=lift (offset 0 0 x y)-t mod 65536+8176).
 assert (B:8176<=r<=8463) by (unfold r;lia).
 assert (E:exists k, offset a c x y = r+k*65536).
 { pose proof (Z.div_mod t 65536 ltac:(lia)).
   unfold r,lift. destruct (offset 0 0 x y <=? 0).
   - exists (-(t/65536)-1). unfold t in *. lia.
   - exists (-(t/65536)). unfold t in *. lia. }
 destruct E as [k K]. rewrite K,Z.mod_add by lia. rewrite Z.mod_small by lia. exact B.
Qed.

Definition boundary :=
 retarget /\
 AirSteering.air_code=true /\ Height868.guards=true /\ jp_poll=true /\ us_poll=true /\
 (forall raw, Int.and (Int.or raw (Int.repr 8)) (Int.repr 8)=Int.repr 8) /\
 G.boundary /\ handler M.f_common_landing_cancels /\ handler U.f_common_landing_cancels /\
 roads /\ FreshSlide.boundary /\ P.local_mesh EarlyGround.jp /\ P.local_mesh EarlyGround.us /\
 LipOpt.operations=true /\ pads=(16395,8198,1065353216,1065353216)%Z /\
 landed T11Facing.jp /\ landed T11Facing.us /\
 shifted T11Facing.jp /\ shifted T11Facing.us /\ phase /\
 approach EarlyGround.jp T11Facing.jp /\ approach EarlyGround.us T11Facing.us.
Theorem checked : boundary.
Proof.
 split;[exact band|].
 destruct polls as [J U0]. destruct landing as [L R].
 destruct exact_b as [A B]. destruct shifted_ok as [C D].
 destruct R0.checked as (S&T&W&Y&_).
 split;[exact AirSteering.air_code_ok|]. split;[exact Height868.guards_ok|].
 split;[exact J|]. split;[exact U0|]. split;[exact bit|]. split;[exact G.checked|].
 split;[exact L|]. split;[exact R|]. split;[exact surface|]. split;[exact FreshSlide.checked|].
 split;[exact (proj1 P.local_jp)|]. split;[exact (proj1 P.local_us)|].
 split;[exact LipOpt.ops|]. split;[exact raw|]. split;[exact A|]. split;[exact B|].
 split;[exact C|]. split;[exact D|]. split;[exact phase_ok|]. split.
 - apply limit;[split;vm_compute;reflexivity|exact S|exact W].
 - apply limit;[split;vm_compute;reflexivity|exact T|exact Y].
Qed.
End PinLanding.
Theorem pin_landing_checked : PinLanding.boundary.
Proof. exact PinLanding.checked. Qed.
