(* ======================================================================= *)
(* PoolStart (GOAL 2, 2026-12-25): PoolData's pool_w at a memory.           *)
(*   pool_of_obj    pool_data from obj_w (StartSat proves obj_w at the      *)
(*                  real start state)                                       *)
(*   fa_b           floor_slot and area_cur, checked: StartTerrain.wchk     *)
(*                  runs it on the witness memory                           *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require surface_load area level_update.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorExec RegRange FfWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld.
From SM64.Proofs.WMotRRequiresA Require Import PoolData.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.

(* ---- 1. from obj_w ---- *)
Lemma slot_of_b : forall base cap sz o, 0 < sz -> OW.in_slot base (cap * sz) sz (Ptrofs.unsigned o) = true ->
  slot_of base cap sz o.
Proof.
  intros base cap sz o P H. pose proof (OW.in_slot_spec _ _ _ _ P H) as (A & B & _).
  unfold OW.in_slot in H. apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. apply Z.eqb_eq in H.
  pose proof (Z_div_mod_eq_full (Ptrofs.unsigned o - Ptrofs.unsigned base) sz) as E. rewrite H in E.
  exists ((Ptrofs.unsigned o - Ptrofs.unsigned base) / sz). split; nia.
Qed.

Lemma slots_of_swalk : forall P no so pool m f hd l, OW.swalk P no m f hd = Some l ->
  Forall (OW.surf_obj_at P so pool m) l -> slot_list P no so m hd.
Proof.
  intros P no so pool m. induction f as [| f IH]; intros hd l H F; [discriminate H |].
  cbn [OW.swalk] in H. destruct hd as [| i | | | | b o]; try discriminate H.
  - destruct (Int.eq i Int.zero) eqn:E; [| discriminate H]. apply Int.same_if_eq in E. subst i. constructor.
  - destruct (Pos.eqb b P) eqn:Eb; [| discriminate H]. destruct (OW.in_np no (Ptrofs.unsigned o)) eqn:N; [| discriminate H].
    cbn [andb] in H. apply Pos.eqb_eq in Eb. subst b. rewrite !OW.CM.load_eq in H.
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s |] eqn:Ls; [| discriminate H].
    destruct (Mem.load Mint32 m P (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx |] eqn:Ln; [| discriminate H].
    destruct (OW.swalk P no m f nx) as [l' |] eqn:W; [| discriminate H]. cbn [option_map] in H. injection H as <-.
    inversion F as [| s0 l0 (os & -> & S & _) F']; subst.
    apply sl_cons with os nx; [exact (slot_of_b no 7000 8 o ltac:(lia) N) | exact (slot_of_b so 2300 48 os ltac:(lia) S)
      | exact Ls | exact Ln | exact (IH nx l' W F')].
Qed.

Theorem pool_of_surf : forall ge pool m, OW.surf_obj_ok ge pool m -> pool_data ge m.
Proof.
  intros ge pool m (P & no & so & HP & G1 & G2 & (LY1 & LY2) & W).
  exists P, no, so. split; [exact HP | split; [exact G1 | split; [exact G2 | split; [exact LY1 | split; [exact LY2 |]]]]].
  intros hd (id & bp & o & Hin & Hs & L). destruct (W id bp _ hd Hin Hs L) as (l & Hw & F).
  exact (slots_of_swalk _ _ _ _ _ _ _ _ Hw F).
Qed.

Theorem pool_of_obj : forall ge bm m, OW.obj_w ge bm m -> pool_data ge m.
Proof.
  intros ge bm m (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & _ & _ & _ & _ & _ & _ & _ & C).
  exact (pool_of_surf ge pool m (OW.ow_surf_obj _ _ _ _ _ _ _ _ _ _ _ _ C)).
Qed.

(* ---- 2. m->floor and m->area ---- *)
Lemma pd_offs : PD_FLOOR = FFW_FLOOR /\ PD_AREA = FFW_AREA. Proof. split; reflexivity. Qed.
Definition fa_b (ge : genv) (m : mem) : bool :=
  match Genv.find_symbol ge level_update._gMarioStates, Genv.find_symbol ge surface_load._sSurfacePool,
        Genv.find_symbol ge level_update._gCurrentArea with
  | Some bm, Some bs, Some ga =>
      match OW.CM.load Mint32 m bm PD_FLOOR, OW.CM.load Mint32 m bs 0 with
      | Some (Vptr sb s), Some (Vptr P so) => Pos.eqb sb P && OW.in_slot so (SURFS * 48) 48 (Ptrofs.unsigned s)
      | _, _ => false end
      && match OW.CM.load Mint32 m bm PD_AREA, OW.CM.load Mint32 m ga 0 with
         | Some (Vptr b o), Some (Vptr b' o') => Pos.eqb b b' && Ptrofs.eq o o'
         | _, _ => false end
  | _, _, _ => false end.
Lemma fa_b_sound : forall (ge : genv) m bm, Genv.find_symbol ge level_update._gMarioStates = Some bm -> fa_b ge m = true ->
  floor_slot ge bm m /\ area_cur ge bm m.
Proof.
  intros ge m bm Sb H. unfold fa_b in H. rewrite Sb in H.
  destruct (Genv.find_symbol ge surface_load._sSurfacePool) as [bs |] eqn:Ss; [| discriminate H].
  destruct (Genv.find_symbol ge level_update._gCurrentArea) as [ga |] eqn:Sg; [| discriminate H].
  rewrite !OW.CM.load_eq in H. apply andb_prop in H as [H1 H2]. split.
  - intros bs' P so sb s Hs Lp Lf. rewrite Ss in Hs. injection Hs as <-. rewrite Lf, Lp in H1.
    apply andb_prop in H1 as [E S]. apply Pos.eqb_eq in E. exact (conj E (slot_of_b so SURFS 48 s ltac:(lia) S)).
  - intros ga' Hs. rewrite Sg in Hs. injection Hs as <-.
    destruct (Mem.load Mint32 m bm PD_AREA) as [[| | | | | b o] |]; try discriminate H2.
    destruct (Mem.load Mint32 m ga 0) as [[| | | | | b' o'] |]; try discriminate H2.
    apply andb_prop in H2 as [E S]. apply Pos.eqb_eq in E. subst b'.
    pose proof (Ptrofs.eq_spec o o') as X. rewrite S in X. subst o'. reflexivity.
Qed.
