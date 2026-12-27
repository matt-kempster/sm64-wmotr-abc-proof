(* ======================================================================= *)
(* BuddyEnv.v -- what the buddy's update needs beside clause H (HoldFrame),  *)
(* the spine's invariant and BuddyPlace.bplace.  Four facts, no more:       *)
(*   be_ptr   gMarioState is &gMarioStates[0].  Constant: nobody writes it.  *)
(*            GOAL 1's MWF says it only IF the load succeeds                *)
(*   be_file  gCurrSaveFileNum is 1 .. 4.  Constant in the level: only the   *)
(*            file menu writes it                                           *)
(*   be_flr   a static floor under his point (3684, 4660) is level, at a     *)
(*            height -8200 .. -2738, and the first one that passes on his cell's    *)
(*            list is -2738 (BuddyGeo.top).  Level data.  (A dynamic one never is   *)
(*            under him: LidHold.ds)                                        *)
(*            The same first floor under Mario's entry point is 1669 (etop)        *)
(* No wall pushes his point: HoldMore.walls_off (his_walls).               *)
(*   be_gfx   gGfxPoolEnd points into gGfxPools                             *)
(*   be_rcs   the first word of bhvBowserCourseRedCoinStar                  *)
(* env_b checks all but etop, BuddyStart runs it at the real start; etop's *)
(* own check there is EntryStart.                                          *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require level_update mario save_file behavior_data.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold BuddyGeo.
Import ListNotations.
Local Open Scope Z_scope.

Definition flr0 (ge : genv) (m : mem) : Prop :=
  forall hd s, floor_head ge m hd -> on_list m hd s -> sobj m s = Some (Vint Int.zero) -> level m s.
Definition flr1 (ge : genv) (m : mem) : Prop := flr0 ge m /\ top ge m /\ etop ge m.
Record buddy_env (ge : genv) (m : mem) : Prop := {
  be_ptr : forall bp bs, Genv.find_symbol ge mario._gMarioState = Some bp -> Genv.find_symbol ge level_update._gMarioStates = Some bs ->
    Mem.load Mint32 m bp 0 = Some (Vptr bs Ptrofs.zero);
  be_file : exists f, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4;
  be_flr : flr1 ge m;
  be_gfx : gfx_ok ge m;
  (* the Bowser course coin star's script: the red coin's init reads its first word (its list); no slot of WMotR runs it *)
  be_rcs : forall b, Genv.find_symbol ge behavior_data._bhvBowserCourseRedCoinStar = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)) }.

(* SpawnWalk.PIN *)
Lemma be_pin : forall ge m, buddy_env ge m -> (forall bp bs, Genv.find_symbol ge mario._gMarioState = Some bp -> Genv.find_symbol ge level_update._gMarioStates = Some bs ->
    Mem.load Mint32 m bp 0 = Some (Vptr bs Ptrofs.zero))
  /\ (forall b, Genv.find_symbol ge behavior_data._bhvBowserCourseRedCoinStar = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)))
  /\ (forall bpe bg, Genv.find_symbol ge SM64.Generated.memory._gGfxPoolEnd = Some bpe -> Genv.find_symbol ge SM64.Generated.buffers._gGfxPools = Some bg ->
    exists o, Mem.load Mint32 m bpe 0 = Some (Vptr bg o)).
Proof.
  intros ge m E. split; [ exact (be_ptr _ _ E) | split; [ exact (be_rcs _ _ E) | ] ]. intros bpe bg S1 S2. destruct (be_gfx _ _ E) as (b1 & b2 & o & T1 & T2 & L).
  rewrite S1 in T1. rewrite S2 in T2. injection T1 as <-. injection T2 as <-. exists o. exact L.
Qed.

Definition ptr_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge mario._gMarioState, Genv.find_symbol ge level_update._gMarioStates with
  | Some bp, Some bs => match CM.load Mint32 m bp 0 with Some (Vptr b o) => Pos.eqb b bs && Ptrofs.eq o Ptrofs.zero | _ => false end
  | _, _ => false end.
Definition file_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mint16signed save_file._gCurrSaveFileNum 0 with Some (Vint f) => (1 <=? Int.signed f) && (Int.signed f <=? 4) | _ => false end.
Definition rcs_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge behavior_data._bhvBowserCourseRedCoinStar with
  | Some b => match CM.load Mint32 m b 0 with Some (Vint w) => Int.eq w (Int.repr 393216) | _ => false end | None => true end.
Definition env_b (ge : genv) (m : mem) : bool := ptr_b ge m && file_b ge m && geo_b ge m && gfx_b ge m && rcs_b ge m.
Theorem env_ok : forall ge m, env_b ge m = true -> etop ge m -> buddy_env ge m.
Proof.
  intros ge m H Et. unfold env_b in H. apply andb_prop in H as (H & Rc). apply andb_prop in H as (H & Gx). apply andb_prop in H as (H & Ge). apply andb_prop in H as (P & F).
  destruct (geo_ok ge m Ge) as (_ & Fl & Tp). constructor.
  - intros bp bs S1 S2. unfold ptr_b in P. rewrite S1, S2, CM.load_eq in P. destruct (Mem.load Mint32 m bp 0) as [[]|]; try discriminate P.
    apply andb_prop in P as (P1 & P2). apply Pos.eqb_eq in P1 as ->. pose proof (Ptrofs.eq_spec i Ptrofs.zero) as Q. rewrite P2 in Q. rewrite Q. reflexivity.
  - unfold file_b in F. destruct (gl ge m Mint16signed save_file._gCurrSaveFileNum 0) as [[ | f | | | | ]|]; try discriminate F.
    apply andb_prop in F as (F1 & F2). exists f. split; [ reflexivity | ]. apply Z.leb_le in F1, F2. lia.
  - split; [ intros hd s Fh O _; exact (Fl hd s Fh O) | exact (conj Tp Et) ].
  - exact (gfx_b_ok ge m Gx).
  - intros b Sb. unfold rcs_b in Rc. rewrite Sb, CM.load_eq in Rc. destruct (Mem.load Mint32 m b 0) as [[ | w | | | | ]|]; try discriminate Rc. apply Int.same_if_eq in Rc. subst w. reflexivity.
Qed.
