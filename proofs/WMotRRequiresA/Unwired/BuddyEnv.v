(* ======================================================================= *)
(* BuddyEnv.v -- what the buddy's update needs beside clause H (HoldFrame),  *)
(* the spine's invariant and BuddyPlace.bplace.  Five facts, no more:       *)
(*   be_ptr   gMarioState is &gMarioStates[0].  Constant: nobody writes it.  *)
(*            GOAL 1's MWF says it only IF the load succeeds                *)
(*   be_file  gCurrSaveFileNum is 1 .. 4.  Constant in the level: only the   *)
(*            file menu writes it                                           *)
(*   be_flr   a static floor under his point (3684, 4660) is level, at a     *)
(*            height -8200 .. -2700.  Level data.  (A dynamic one never is   *)
(*            under him: LidHold.ds)                                        *)
(*   be_wall  no wall of his cell pushes his point, for a radius up to 100.  *)
(*            As HoldMore.walls_off (radius 50, the strip): level data and   *)
(*            the loaded boxes and lids                                     *)
(*   be_gfx   gGfxPoolEnd points into gGfxPools                             *)
(* env_b checks them; BuddyStart runs it at the real start.                 *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require level_update mario save_file.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold BuddyGeo.
Import ListNotations.
Local Open Scope Z_scope.

Definition flr0 (ge : genv) (m : mem) : Prop :=
  forall hd s, floor_head ge m hd -> on_list m hd s -> sobj m s = Some (Vint Int.zero) -> level m s.
Record buddy_env (ge : genv) (m : mem) : Prop := {
  be_ptr : forall bp bs, Genv.find_symbol ge mario._gMarioState = Some bp -> Genv.find_symbol ge level_update._gMarioStates = Some bs ->
    Mem.load Mint32 m bp 0 = Some (Vptr bs Ptrofs.zero);
  be_file : exists f, gl ge m Mint16signed save_file._gCurrSaveFileNum 0 = Some (Vint f) /\ 1 <= Int.signed f <= 4;
  be_flr : flr0 ge m;
  be_wall : his_walls ge m;
  be_gfx : gfx_ok ge m }.

Definition ptr_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge mario._gMarioState, Genv.find_symbol ge level_update._gMarioStates with
  | Some bp, Some bs => match CM.load Mint32 m bp 0 with Some (Vptr b o) => Pos.eqb b bs && Ptrofs.eq o Ptrofs.zero | _ => false end
  | _, _ => false end.
Definition file_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mint16signed save_file._gCurrSaveFileNum 0 with Some (Vint f) => (1 <=? Int.signed f) && (Int.signed f <=? 4) | _ => false end.
Definition env_b (ge : genv) (m : mem) : bool := ptr_b ge m && file_b ge m && geo_b ge m && gfx_b ge m.
Theorem env_ok : forall ge m, env_b ge m = true -> buddy_env ge m.
Proof.
  intros ge m H. unfold env_b in H. apply andb_prop in H as (H & Gx). apply andb_prop in H as (H & Ge). apply andb_prop in H as (P & F).
  destruct (geo_ok ge m Ge) as (W & Fl). constructor.
  - intros bp bs S1 S2. unfold ptr_b in P. rewrite S1, S2, CM.load_eq in P. destruct (Mem.load Mint32 m bp 0) as [[]|]; try discriminate P.
    apply andb_prop in P as (P1 & P2). apply Pos.eqb_eq in P1 as ->. pose proof (Ptrofs.eq_spec i Ptrofs.zero) as Q. rewrite P2 in Q. rewrite Q. reflexivity.
  - unfold file_b in F. destruct (gl ge m Mint16signed save_file._gCurrSaveFileNum 0) as [[ | f | | | | ]|]; try discriminate F.
    apply andb_prop in F as (F1 & F2). exists f. split; [ reflexivity | ]. apply Z.leb_le in F1, F2. lia.
  - intros hd s Fh O _. exact (Fl hd s Fh O).
  - exact W.
  - exact (gfx_b_ok ge m Gx).
Qed.
