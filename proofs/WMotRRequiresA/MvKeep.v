(* ====================================================================== *)
(* MvKeep (GOAL 2): the walk checks for a handler that may call           *)
(* align_with_floor.                                                      *)
(*                                                                        *)
(* The slides call it, so Mario's object's throwMatrix may point into     *)
(* sFloorAlignMatrix after the call, and that matrix's region is          *)
(* clobbered.  fkT_ok is FfKeepCheck.fk_ok with those two allowed; the    *)
(* fkT_ lemmas are FfKeep's for it.  kfinalT is KbRun.kfinal with the     *)
(* matrix a named global of the walk (gtabM) and fkT_ok; kfinal gives it  *)
(* (kfinal_T), so KbRow.kb_row takes kfinalT.  ffw_rebuild_thr rebuilds   *)
(* the frame world when throwMatrix moved into the matrix.                *)
(* ====================================================================== *)

From Coq Require Import List ZArith Lia Bool Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events Globalenvs
  Ctypes Clight ClightBigstep.
From SM64.Generated Require mario_actions_moving.
From SM64.Proofs Require Import Interp.SymExec2 MarioModel.LinkedTwelve HeightInvariant HeightMoveCatalog WMotRLevel WMotRWorld.
From SM64.Proofs Require Import Generic.ClosedMem Generic.ClightClosed.
From SM64.Proofs.WMotRRequiresA Require Import FloorHeight FloorExec AirRun AirMatch AirMove FfClass NoAActions FfKeepCheck FfKeep
  RetOk BoxCheck FfRun KbRun FfWorld MvAlign.
From SM64.Proofs.WMotRRequiresA Require WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import PoolData.
Import ListNotations.
Local Open Scope Z_scope.

(* the walk's named globals, with sFloorAlignMatrix *)
Definition gtabM : list (ident * positive) := (mario_actions_moving._sFloorAlignMatrix, RFA) :: gtabF.

Section CHK.
Variables (nbase : positive) (R0 : list (positive * Z)) (kv : list (positive * Z * memory_chunk * sval)).
Variables (rM rO rLD rA kS : positive) (clok : list positive).

(* fk_same without the throwMatrix cell *)
Definition fk_sameT : list (positive * Z * memory_chunk) :=
  [(rM, 2, Mint16unsigned); (rM, 100, Mint32); (rM, 124, Mint32); (rM, 132, Mint32);
   (rM, 136, Mint32); (rM, 144, Mint32); (rM, 156, Mint32); (rM, 160, Mint32);
   (rM, 192, Mfloat32); (rM, 148, Mint32); (rLD, 8, Mint32); (rLD, 0, Mint32);
   (rO, O_INTERACT_STATUS, Mint32); (rO, NUMCOLL_OFF, Mint16signed);
   (rO, COLL_OFF, Mint32); (rO, COLL_OFF + 4, Mint32); (rO, COLL_OFF + 8, Mint32);
   (rO, COLL_OFF + 12, Mint32);
   (rO, O_INTERACT_TYPE, Mint32); (rO, O_POSY, Mfloat32); (rO, HITBOX_DOWN_OFF, Mfloat32);
   (rO, HITBOX_H_OFF, Mfloat32); (rM, 118, Mint16signed); (rM, 152, Mint32);
   (rO, 504, Mfloat32); (rM, 120, Mint32); (rM, 128, Mint32)]
  ++ map (fun x : Z * memory_chunk => (rO, fst x, snd x)) own_cells.
Lemma fkT_own : forall d ch, In (d, ch) own_cells -> In (rO, d, ch) fk_sameT.
Proof.
  intros d ch I. unfold fk_sameT. apply in_or_app. right.
  exact (in_map (fun x : Z * memory_chunk => (rO, fst x, snd x)) _ _ I).
Qed.

Definition fkT_ok (g : gst) : bool :=
  let LD := sload nbase R0 kv g in
  let same (k : positive * Z * memory_chunk) :=
    let '(r, o, ch) := k in
    match LD r o ch with Some a => sveqb a (init_cell kv r o ch) | None => false end in
  let surf (p : sval) := has (g_pc g) (Fuser kS (p :: wargs R0)) in
  match LD rM 12 Mint32 with
  | Some (Sconst (Vint a)) => existsb (Z.eqb (Int.unsigned a)) R_noA_list
                              && negb (existsb (Z.eqb (Int.unsigned a)) used_acts)
                              && (negb (existsb (Z.eqb (Int.unsigned a)) dlg_acts)
                                  || sveqb (Sconst (Vint a)) (init_cell kv rM 12 Mint32))
  | _ => false
  end
  && forallb same fk_sameT
  && match LD rM 104 Mint32 with
     | Some p => sveqb p (init_cell kv rM 104 Mint32) || (has (g_pc g) (Fworld p SZ_SURF) && surf p)
     | None => false
     end
  && match LD rM 96 Mint32 with
     | Some p => sveqb p (init_cell kv rM 96 Mint32) || sveqb p (Sconst (Vint Int.zero))
                 || (has (g_pc g) (Fworld p SZ_SURF) && surf p)
     | None => false
     end
  && match LD rO 80 Mint32 with
     | Some p => sveqb p (init_cell kv rO 80 Mint32) || is_mtx rA p
     | None => false
     end
  && forallb (fun r => existsb (Pos.eqb r) clok) (g_cl g).
End CHK.

Section FKT.
Variables (ge : genv) (nbase : positive) (R0 : list (positive * Z)) (gtab : list (ident * positive))
  (kv : list (positive * Z * memory_chunk * sval)) (m0 : mem)
  (uf : positive -> list (option val) -> Prop) (gp : meminj).
Hypothesis gp_old : forall b x, gp b = Some x -> Plt b (Mem.nextblock m0).
Variables (E : senv) (m : mem) (g : gst) (rM rO rLD rA kS : positive) (clok : list positive).
Hypothesis MM : MMg ge nbase R0 gtab kv m0 uf gp E m g.
Hypothesis HUS : forall vs, uf kS vs -> surf_on ge m0 vs.
Hypothesis OK : fkT_ok nbase R0 kv rM rO rLD rA kS clok g = true.
Hypothesis HBA : e_base E rA = Ptrofs.zero.

Local Notation LD := (sload nbase R0 kv g).
Local Notation den := (SymExec2.den ge m0 E).

Lemma fkT_ld : forall r o ch a, LD r o ch = Some a -> Mem.load ch m (e_blk E r) (addr E r o) = den a.
Proof.
  intros r o ch a L.
  exact (proj1 (sload_sound ge nbase R0 gtab kv (fun _ => None) (fun _ => false) m0 uf gp gp_old
                  E m g r o ch a MM L)).
Qed.

Lemma fkT_init : forall r o ch, den (init_cell kv r o ch) = Mem.load ch m0 (e_blk E r) (addr E r o).
Proof.
  intros r o ch. destruct MM as (EO & _).
  exact (proj1 (init_cell_den ge nbase R0 gtab kv m0 gp E r o ch EO)).
Qed.

Lemma fkT_sveq : forall a b, sveqb a b = true -> a = b.
Proof. intros a b H. unfold sveqb in H. destruct (sval_eq a b); [exact e | discriminate]. Qed.

Lemma fkT_has : forall f, has (g_pc g) f = true -> fact_holds ge R0 m0 uf E f.
Proof.
  intros f H. unfold has in H. apply existsb_exists in H as (x & Hx & Hb).
  unfold fbeq in Hb. destruct (fact_eq f x) as [<- |]; [| discriminate].
  destruct MM as (_ & _ & _ & _ & _ & _ & PC & _). exact (proj2 (PC f Hx)).
Qed.

Lemma fkT_parts :
  match LD rM 12 Mint32 with
  | Some (Sconst (Vint a)) => existsb (Z.eqb (Int.unsigned a)) R_noA_list
                              && negb (existsb (Z.eqb (Int.unsigned a)) used_acts)
                              && (negb (existsb (Z.eqb (Int.unsigned a)) dlg_acts)
                                  || sveqb (Sconst (Vint a)) (init_cell kv rM 12 Mint32))
  | _ => false
  end = true
  /\ forallb (fun k => let '(r, o, ch) := k in
       match LD r o ch with Some a => sveqb a (init_cell kv r o ch) | None => false end)
       (fk_sameT rM rO rLD) = true
  /\ match LD rM 104 Mint32 with
     | Some p => sveqb p (init_cell kv rM 104 Mint32)
                 || (has (g_pc g) (Fworld p SZ_SURF) && has (g_pc g) (Fuser kS (p :: wargs R0)))
     | None => false
     end = true
  /\ match LD rM 96 Mint32 with
     | Some p => sveqb p (init_cell kv rM 96 Mint32) || sveqb p (Sconst (Vint Int.zero))
                 || (has (g_pc g) (Fworld p SZ_SURF) && has (g_pc g) (Fuser kS (p :: wargs R0)))
     | None => false
     end = true
  /\ match LD rO 80 Mint32 with
     | Some p => sveqb p (init_cell kv rO 80 Mint32) || is_mtx rA p
     | None => false
     end = true
  /\ forallb (fun r => existsb (Pos.eqb r) clok) (g_cl g) = true.
Proof.
  pose proof OK as H. unfold fkT_ok in H. cbv zeta in H.
  repeat rewrite andb_true_iff in H. tauto.
Qed.

(* the action *)
Theorem fkT_action : exists a, Mem.load Mint32 m (e_blk E rM) (addr E rM 12) = Some (Vint a)
  /\ In (Int.unsigned a) R_noA_list /\ ~ In (Int.unsigned a) used_acts.
Proof using gp_old MM HUS OK.
  destruct fkT_parts as (H & _).
  destruct (LD rM 12 Mint32) as [s|] eqn:L; [| discriminate H].
  destruct s as [v | | | | | | | | |]; try discriminate H. destruct v; try discriminate H.
  exists i. split; [rewrite (fkT_ld _ _ _ _ L); reflexivity |].
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H Hn]. apply negb_true_iff in Hn. split.
  - apply existsb_exists in H as (x & Hx & Hz). apply Z.eqb_eq in Hz. rewrite Hz. exact Hx.
  - intros Hin. assert (Hx : existsb (Z.eqb (Int.unsigned i)) used_acts = true)
      by (apply existsb_exists; exists (Int.unsigned i); split; [exact Hin | apply Z.eqb_refl]).
    congruence.
Qed.

(* a dialog action after was the action before *)
Theorem fkT_dlg : forall a, Mem.load Mint32 m (e_blk E rM) (addr E rM 12) = Some (Vint a) ->
  In (Int.unsigned a) dlg_acts -> Mem.load Mint32 m0 (e_blk E rM) (addr E rM 12) = Some (Vint a).
Proof using gp_old MM HUS OK.
  intros a La I. destruct fkT_parts as (H & _).
  destruct (LD rM 12 Mint32) as [s|] eqn:L; [| discriminate H].
  destruct s as [v | | | | | | | | |]; try discriminate H. destruct v; try discriminate H.
  rewrite (fkT_ld _ _ _ _ L) in La. cbn [SymExec2.den] in La. injection La as ->.
  apply andb_true_iff in H as [_ H]. apply orb_true_iff in H as [H | H].
  - apply negb_true_iff in H. exfalso.
    assert (Hx : existsb (Z.eqb (Int.unsigned a)) dlg_acts = true)
      by (apply existsb_exists; exists (Int.unsigned a); split; [exact I | apply Z.eqb_refl]).
    congruence.
  - rewrite <- fkT_init, <- (fkT_sveq _ _ H). reflexivity.
Qed.

(* the kept cells *)
Theorem fkT_cell : forall r o ch, In (r, o, ch) (fk_sameT rM rO rLD) ->
  Mem.load ch m (e_blk E r) (addr E r o) = Mem.load ch m0 (e_blk E r) (addr E r o).
Proof using gp_old MM HUS OK.
  intros r o ch Hin. destruct fkT_parts as (_ & H & _).
  rewrite forallb_forall in H. specialize (H _ Hin). cbn beta iota in H.
  destruct (LD r o ch) as [a|] eqn:L; [| discriminate H].
  rewrite (fkT_ld _ _ _ _ L), (fkT_sveq _ _ H). apply fkT_init.
Qed.

(* a stored surface: FfKeep.fk_surf *)
Local Notation fk_surf := (FfKeep.fk_surf ge R0 m0 uf E).

Lemma fkT_surf_of : forall p v, den p = Some v ->
  has (g_pc g) (Fworld p SZ_SURF) = true -> has (g_pc g) (Fuser kS (p :: wargs R0)) = true ->
  fk_surf p v.
Proof.
  intros p v D H1 H2. pose proof (fkT_has _ H2) as U. cbn [fact_holds map] in U.
  rewrite D in U. destruct (HUS _ U) as (b & o & -> & St & Nr & Pl).
  exists b, o. split; [reflexivity |]. split; [exact D |].
  split; [exact (fkT_has _ H1) |]. split; [exact St | split; [exact Nr | exact Pl]].
Qed.

Theorem fkT_floor :
  Mem.load Mint32 m (e_blk E rM) (addr E rM 104) = Mem.load Mint32 m0 (e_blk E rM) (addr E rM 104)
  \/ exists p v, Mem.load Mint32 m (e_blk E rM) (addr E rM 104) = Some v /\ fk_surf p v.
Proof using gp_old MM HUS OK.
  destruct fkT_parts as (_ & _ & H & _).
  destruct (LD rM 104 Mint32) as [p|] eqn:L; [| discriminate H].
  pose proof (fkT_ld _ _ _ _ L) as D.
  apply orb_true_iff in H as [H | H].
  - left. rewrite D, (fkT_sveq _ _ H). apply fkT_init.
  - right. apply andb_true_iff in H as [H1 H2].
    destruct (den p) as [v|] eqn:Dp.
    + exists p, v. split; [exact D | exact (fkT_surf_of p v Dp H1 H2)].
    + exfalso. pose proof (fkT_has _ H1) as (b & o & Dp' & _). congruence.
Qed.

Theorem fkT_wall :
  Mem.load Mint32 m (e_blk E rM) (addr E rM 96) = Mem.load Mint32 m0 (e_blk E rM) (addr E rM 96)
  \/ Mem.load Mint32 m (e_blk E rM) (addr E rM 96) = Some (Vint Int.zero)
  \/ exists p v, Mem.load Mint32 m (e_blk E rM) (addr E rM 96) = Some v /\ fk_surf p v.
Proof using gp_old MM HUS OK.
  destruct fkT_parts as (_ & _ & _ & H & _).
  destruct (LD rM 96 Mint32) as [p|] eqn:L; [| discriminate H].
  pose proof (fkT_ld _ _ _ _ L) as D.
  apply orb_true_iff in H as [H | H]; [apply orb_true_iff in H as [H | H] |].
  - left. rewrite D, (fkT_sveq _ _ H). apply fkT_init.
  - right; left. rewrite D, (fkT_sveq _ _ H). reflexivity.
  - right; right. apply andb_true_iff in H as [H1 H2].
    destruct (den p) as [v|] eqn:Dp.
    + exists p, v. split; [exact D | exact (fkT_surf_of p v Dp H1 H2)].
    + exfalso. pose proof (fkT_has _ H1) as (b & o & Dp' & _). congruence.
Qed.

(* the throwMatrix cell: kept, or a pointer into region rA's block *)
Theorem fkT_throw :
  Mem.load Mint32 m (e_blk E rO) (addr E rO 80) = Mem.load Mint32 m0 (e_blk E rO) (addr E rO 80)
  \/ Mem.load Mint32 m (e_blk E rO) (addr E rO 80) = None
  \/ exists o, Mem.load Mint32 m (e_blk E rO) (addr E rO 80) = Some (Vptr (e_blk E rA) o).
Proof using gp_old MM HUS OK HBA.
  destruct fkT_parts as (_ & _ & _ & _ & H & _).
  destruct (LD rO 80 Mint32) as [p|] eqn:L; [| discriminate H].
  pose proof (fkT_ld _ _ _ _ L) as D.
  apply orb_true_iff in H as [H | H].
  - left. rewrite D, (fkT_sveq _ _ H). apply fkT_init.
  - right. destruct (den p) as [v|] eqn:Dp; [right | left; exact D].
    destruct (is_mtx_den _ _ _ _ _ _ H HBA Dp) as (o & -> & _). exists o. exact D.
Qed.

(* the frame: outside every region's range, nothing changed *)
Theorem fkT_frame : forall b z ch, Plt b (Mem.nextblock m0) ->
  (forall r sz, r0_size R0 r = Some sz ->
     e_blk E r <> b \/ Ptrofs.unsigned (e_base E r) + sz <= z
     \/ z + size_chunk ch <= Ptrofs.unsigned (e_base E r)) ->
  Mem.load ch m b z = Mem.load ch m0 b z.
Proof using gp_old MM HUS OK.
  intros b z ch Hb Hout.
  pose proof MM as (_ & _ & ENT & FR & _ & _ & _ & LOC & _).
  apply FR; [exact Hb | |].
  - intros [[[r o] ch'] sv] IN. cbn [skey cell_disj].
    destruct (ENT _ _ _ _ IN) as (IB & _). unfold inb in IB.
    destruct (Pos.ltb r nbase) eqn:Lt.
    + destruct (r0_size R0 r) as [sz|] eqn:S; [| discriminate IB].
      apply andb_true_iff in IB as [I1 I2]. apply Z.leb_le in I1. apply Z.leb_le in I2.
      unfold addr. destruct (Hout r sz S) as [N | [N | N]]; [left; exact N | right; left; lia | right; right; lia].
    + left. apply andb_true_iff in IB as [IB _]. apply andb_true_iff in IB as [IB _].
      apply existsb_exists in IB as (r' & Hr' & Er). apply Pos.eqb_eq in Er. subst r'.
      destruct (LOC r Hr') as (_ & _ & _ & Nold & _). intros Eq. rewrite <- Eq in Hb. exact (Nold Hb).
  - intros r _. unfold rng_disj. destruct (r0_size R0 r) as [sz|] eqn:S; [| exact I].
    exact (Hout r sz S).
Qed.
End FKT.

Lemma fk_same_app : forall rM rO rLD, fk_same rM rO rLD = fk_sameT rM rO rLD ++ [(rO, 80, Mint32)].
Proof. reflexivity. Qed.

(* what fk_ok checks, fkT_ok allows *)
Lemma fk_okT : forall nbase R0 kv rM rO rLD rA kS clok g,
  fk_ok nbase R0 kv rM rO rLD kS clok g = true ->
  fkT_ok nbase R0 kv rM rO rLD rA kS (rA :: clok) g = true.
Proof.
  intros nbase R0 kv rM rO rLD rA kS clok g H. unfold fk_ok in H. unfold fkT_ok. cbv zeta in H |- *.
  apply andb_true_iff in H as [H H5]. apply andb_true_iff in H as [H H4].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split;
    [apply andb_true_iff; split; [apply andb_true_iff; split; [exact H1 |] | exact H3] | exact H4] |] |].
  - rewrite fk_same_app, forallb_app in H2. apply andb_true_iff in H2 as [H2 _]. exact H2.
  - rewrite fk_same_app, forallb_app in H2. apply andb_true_iff in H2 as [_ H2].
    cbn [forallb] in H2. rewrite andb_true_r in H2. destruct (sload nbase R0 kv g rO 80 Mint32) as [p |]; [| discriminate H2].
    rewrite H2. reflexivity.
  - rewrite forallb_forall in H5 |- *. intros r Hr. cbn [existsb]. rewrite (H5 r Hr). apply orb_true_r.
Qed.

(* ---- the global table with sFloorAlignMatrix ---- *)
Lemma env_M : forall ge nb R0 kv m0 gp E, env_ok ge nb R0 gtabF kv m0 gp E ->
  Plt RFA nb -> e_base E RFA = Ptrofs.zero ->
  Genv.find_symbol ge mario_actions_moving._sFloorAlignMatrix = Some (e_blk E RFA) ->
  env_ok ge nb R0 gtabM kv m0 gp E.
Proof.
  intros ge nb R0 kv m0 gp E (A1 & A2 & A3 & A4 & A5) L B S. split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [| exact A5]]]].
  intros id r H. unfold gfind, gtabM in H. cbn [find fst] in H.
  destruct (Pos.eqb mario_actions_moving._sFloorAlignMatrix id) eqn:E1; [| exact (A4 id r H)].
  apply Pos.eqb_eq in E1. subst id. injection H as <-. auto.
Qed.

Lemma env_F : forall ge nb R0 kv m0 gp E, env_ok ge nb R0 gtabM kv m0 gp E ->
  env_ok ge nb R0 gtabF kv m0 gp E
  /\ Plt RFA nb /\ e_base E RFA = Ptrofs.zero
  /\ Genv.find_symbol ge mario_actions_moving._sFloorAlignMatrix = Some (e_blk E RFA).
Proof.
  intros ge nb R0 kv m0 gp E (A1 & A2 & A3 & A4 & A5).
  split; [| exact (A4 mario_actions_moving._sFloorAlignMatrix RFA eq_refl)].
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [| exact A5]]]].
  intros id r H. apply A4. unfold gfind, gtabM in *. cbn [find fst].
  destruct (Pos.eqb mario_actions_moving._sFloorAlignMatrix id) eqn:E1; [| exact H].
  apply Pos.eqb_eq in E1. subst id. vm_compute in H. discriminate H.
Qed.

Lemma MM_F : forall ge nb R0 kv m0 uf gp E m g, MMg ge nb R0 gtabM kv m0 uf gp E m g ->
  MMg ge nb R0 gtabF kv m0 uf gp E m g.
Proof. intros ge nb R0 kv m0 uf gp E m g (A & B). split; [exact (proj1 (env_F _ _ _ _ _ _ _ A)) | exact B]. Qed.

Lemma MM_M : forall ge nb R0 kv m0 uf gp E m g, MMg ge nb R0 gtabF kv m0 uf gp E m g ->
  Plt RFA nb -> e_base E RFA = Ptrofs.zero ->
  Genv.find_symbol ge mario_actions_moving._sFloorAlignMatrix = Some (e_blk E RFA) ->
  MMg ge nb R0 gtabM kv m0 uf gp E m g.
Proof. intros ge nb R0 kv m0 uf gp E m g (A & B) L Z S. split; [exact (env_M _ _ _ _ _ _ _ A L Z S) | exact B]. Qed.

(* a contract proved over gtabF is one over gtabM *)
Lemma CM_M : forall ge nb R0 kv m0 uf gp E m n0 gl m' v c, Ple nb n0 ->
  MMg ge nb R0 gtabM kv m0 uf gp E m c ->
  forall cp, CM ge nb R0 gtabF kv m0 uf gp E n0 gl m' v cp ->
  CM ge nb R0 gtabM kv m0 uf gp E n0 gl m' v cp.
Proof.
  intros ge nb R0 kv m0 uf gp E m n0 gl m' v c Ln (A & _) [g r] (E' & X & MM & R).
  destruct (env_F _ _ _ _ _ _ _ A) as (_ & L & Z & S).
  destruct (X RFA (Plt_Ple_trans _ _ _ L Ln)) as (B1 & B2 & _).
  exists E'. split; [exact X |]. split; [| exact R].
  apply MM_M; [exact MM | exact L | congruence | congruence].
Qed.

(* ---- m->marioBodyState = &gBodyStates[0], a known cell (FfWorld.ff_LBS):
   the punch, the walk and the butt slide store through it ---- *)
Definition kvM (acn : Z) (g : genv) : list (positive * Z * memory_chunk * sval) :=
  kvK acn g ++ [(RM, FFW_BODY, Mint32, Sptr RBS Ptrofs.zero)].

Lemma nlt_up : forall a n n', nlt n a -> Ple n n' -> nlt n' a.
Proof.
  induction a; cbn; intros n1 n2 H L; try tauto; try (unfold Plt, Ple in *; lia); eauto.
  destruct H; split; eauto.
Qed.

Lemma env_kv : forall ge nb R0 gt kv kv' m0 gp E, env_ok ge nb R0 gt kv m0 gp E ->
  (forall r o ch sv, In (r, o, ch, sv) kv' ->
     Plt r nb /\ sok nb nb sv /\ Mem.load ch m0 (e_blk E r) (addr E r o) = den ge m0 E sv) ->
  env_ok ge nb R0 gt kv' m0 gp E.
Proof.
  intros ge nb R0 gt kv kv' m0 gp E (A1 & A2 & A3 & A4 & _ & A6) H.
  split; [exact A1 | split; [exact A2 | split; [exact A3 | split; [exact A4 | split; [exact H | exact A6]]]]].
Qed.

Lemma env_kv_in : forall ge nb R0 gt kv m0 gp E, env_ok ge nb R0 gt kv m0 gp E ->
  forall r o ch sv, In (r, o, ch, sv) kv ->
     Plt r nb /\ sok nb nb sv /\ Mem.load ch m0 (e_blk E r) (addr E r o) = den ge m0 E sv.
Proof. intros ge nb R0 gt kv m0 gp E (_ & _ & _ & _ & A5 & _). exact A5. Qed.

(* fewer known cells *)
Lemma MM_kv : forall ge nb R0 gt kv kv' m0 uf gp E m g, incl kv' kv ->
  MMg ge nb R0 gt kv m0 uf gp E m g -> MMg ge nb R0 gt kv' m0 uf gp E m g.
Proof.
  intros ge nb R0 gt kv kv' m0 uf gp E m g I (A & B). split; [| exact B].
  apply (env_kv _ _ _ _ _ _ _ _ _ A). intros r o ch sv H. exact (env_kv_in _ _ _ _ _ _ _ _ A r o ch sv (I _ H)).
Qed.

(* a contract proved over fewer known cells *)
Lemma CM_kv : forall ge nb R0 gt kv kv' m0 uf gp E m n0 gl m' v c, Ple nb n0 -> incl kv' kv ->
  MMg ge nb R0 gt kv m0 uf gp E m c ->
  forall cp, CM ge nb R0 gt kv' m0 uf gp E n0 gl m' v cp ->
  CM ge nb R0 gt kv m0 uf gp E n0 gl m' v cp.
Proof.
  intros ge nb R0 gt kv kv' m0 uf gp E m n0 gl m' v c Ln I (A & _) [g r] (E' & X & (A' & B) & R).
  exists E'. split; [exact X |]. split; [| exact R]. split; [| exact B].
  apply (env_kv _ _ _ _ _ _ _ _ _ A'). intros r1 o ch sv H.
  destruct (env_kv_in _ _ _ _ _ _ _ _ A r1 o ch sv H) as (P & S & L).
  split; [exact P |]. split; [exact S |].
  destruct (X r1 (Plt_Ple_trans _ _ _ P Ln)) as (B1 & B2 & _). unfold addr in *. rewrite B1, B2, L.
  symmetry. apply (den_ext ge m0 E E' n0 sv); [| exact X]. exact (nlt_up _ _ _ (proj1 S) Ln).
Qed.

(* ---- the walk theorem's statement, over the known cells kv ----
   pcx: more start facts than pc0F (true of a fresh entry, KbRow.Hpcx);
   st: the walk kept pos[1] and floorHeight whatever it returned ---- *)
Definition clokT : list positive := RFA :: clokF.

Definition stv (st : bool) (v : val) : val := if st then Vundef else v.
Definition kfinalV (lp : Clight.program) (kv : list (positive * Z * memory_chunk * sval))
    (pcx : list fact) (st : bool) (bx : Prop) (fK : function) : Prop :=
  forall (m0 : mem) (gp : meminj),
  (forall b x, gp b = Some x -> Plt b (Mem.nextblock m0)) ->
  (forall ch b z v, gp b <> None -> Mem.load ch m0 b z = Some v -> val_old gp v) ->
  floor_data (globalenv lp) m0 ->
  Ple (Genv.genv_next (globalenv lp)) (Mem.nextblock m0) ->
  forall E t m' vres c0,
  env_ok (globalenv lp) NBF (R0F (globalenv lp)) gtabM kv m0 gp E ->
  (forall f, In f (pc0F (globalenv lp)) ->
     fact_holds (globalenv lp) (R0F (globalenv lp)) m0 (ufF (globalenv lp) m0 gp) E f) ->
  (forall f, In f pcx ->
     fact_holds (globalenv lp) (R0F (globalenv lp)) m0 (ufF (globalenv lp) m0 gp) E f) ->
  eval_funcall function_entry2 (globalenv lp) m0 (Internal fK)
    [Vptr (e_blk E RM) (Ptrofs.add (e_base E RM) Ptrofs.zero)] t m' vres ->
  read_cells (e_blk E RM) m0 c0 -> budget_ok c0 ->
  FloorRefreshOK wmotr_floor (R2 (c_posy c0)) (R2 (c_floorh c0)) ->
  exists E' gs, Ext E E' NBF
    /\ MMg (globalenv lp) NBF (R0F (globalenv lp)) gtabF kv m0
         (ufF (globalenv lp) m0 gp) gp E' m' gs
    /\ fkT_ok NBF (R0F (globalenv lp)) kv RM RO RLD RFA kS clokT gs = true
    /\ (bx -> cells_box (xboxo (globalenv lp) m0) m' E' (mario_box_cells RM))
    /\ RET (e_blk E RM) m0 m' (stv st vres)
    /\ exists c2, read_cells (e_blk E RM) m' c2 /\ MoveChain wmotr_floor wmotr_pole wmotr_cannon c0 c2
       /\ fro_ff c2.

Definition kfinalT (lp : Clight.program) (acn : Z) (fK : function) : Prop :=
  kfinalV lp (kvK acn (globalenv lp)) [] false True fK.

Lemma kfinal_T : forall lp acn fK, kfinal lp acn fK -> kfinalT lp acn fK.
Proof.
  intros lp acn fK K m0 gp GPO MC FD _ E t m' vres c0 EO PC _ EV RC Hb FRO.
  destruct (K m0 gp GPO MC FD E t m' vres c0 (proj1 (env_F _ _ _ _ _ _ _ EO)) PC EV RC Hb FRO)
    as (E' & gs & X & MM & FK & B & R).
  exists E', gs. split; [exact X |]. split; [exact MM |]. split; [| exact (conj (fun _ => B) R)].
  exact (fk_okT _ _ _ _ _ _ _ _ _ _ FK).
Qed.

(* ---- the frame world, throwMatrix moved into the matrix ---- *)
Theorem ffw_rebuild_thr : forall G bm m m' d gp',
  ffw_facts G bm m d ->
  Ple (Genv.genv_next G) (Mem.nextblock m) ->
  world_data G m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b ofs k p, Plt b (Mem.nextblock m) -> Mem.perm m b ofs k p -> Mem.perm m' b ofs k p) ->
  keepR (ff_rl_of bm d) m m' ->
  (forall b, fw_gp d b <> None -> gp' b <> None) -> closed_by gp' m' ->
  (forall ch b z, ffw_read bm d ch b z -> ~ (b = fw_bo d /\ z = Ptrofs.unsigned (fw_oo d) + FFW_THROW /\ ch = Mint32) ->
     Mem.load ch m' b z = Mem.load ch m b z) ->
  (exists o, Mem.load Mint32 m' (fw_bo d) (Ptrofs.unsigned (fw_oo d) + FFW_THROW) = Some (Vptr (fw_bfa d) o)) ->
  ffw_surf_ok G bm d m m' ->
  ffw G bm m'.
Proof.
  intros G bm m m' d gp' F Hg0 FD Hnb Hperm Hld Hinc HC' K THR ((fl' & Lf' & Wf') & SP' & SN').
  pose proof (wptr_keep_rl G bm m m' d F Hg0 Hld) as WK.
  pose proof (Ple_trans _ _ _ Hg0 Hnb) as Hgn.
  pose proof (Wff_keep2 G m m' _ Hnb Hperm Hld _ _ Hinc (ff_W _ _ _ _ F)) as W'.
  pose proof (floor_data_keep2 G m m' _ Hnb Hperm Hld _ (ff_W _ _ _ _ F) WK FD) as FD'.
  assert (KM : forall z ch, In (z, ch) ffw_bm_cells -> Mem.load ch m' bm z = Mem.load ch m bm z).
  { intros z ch H; apply K; [left; split; [reflexivity | exact H] |].
    intros (E & _). exact (ff_D1 _ _ _ _ F (eq_sym E)). }
  split; [exact Hgn |]. split; [| exact FD'].
  exists (mk_ffw_wit gp' (fw_bfi d) (fw_bmiss d) (fw_bcalls d) (fw_bsin d) (fw_ab d) (fw_biom d)
            (fw_bmq d) (fw_brm d) (fw_blk d) (fw_bpc d) (fw_bsr d) (fw_bsrc d) (fw_bsms d) (fw_bbs d)
            (fw_bfa d) (fw_bo d) (fw_oo d) (fw_bt d) (fw_ot d) fl' (fw_ar d) (fw_inp d) (fw_ctl d)).
  pose proof (floor_slot_next G bm m m' WK SN') as SL'.
  pose proof (area_cur_next G bm m m' WK (KM FFW_AREA Mint32 ltac:(unfold ffw_bm_cells; cbn [In]; auto 10)) (ff_Acur _ _ _ _ F)) as AC'.
  pose proof F as F0. destruct F0.
  eapply mk_ffw_facts; ffw_simpl;
    try first [ assumption | exact HC' | exact W' | exact Lf' | exact SP' | exact SL' | exact AC' | right; exact THR
          | exact (wfl_mono _ _ _ _ Hnb Wf')
          | apply (wblk_mono _ _ _ _ _ Hnb); assumption
          | apply Hinc; assumption
          | rewrite KM by (unfold ffw_bm_cells; cbn [In]; auto 10); assumption
          | rewrite K by (first [ solve [right; left; auto]
                                | solve [let E := fresh "E" in intros (E & _); congruence]
                                | solve [let E := fresh "E" in intros (_ & _ & E); discriminate E] ]);
            assumption
          | rewrite K by (first [ solve [right; right; right; right; right; auto]
                                | solve [let E := fresh "E" in intros (_ & _ & E); discriminate E] ]);
            assumption
          | let i := fresh "i" in let cb := fresh "cb" in let co := fresh "co" in
            let Hi := fresh "Hi" in let Hl := fresh "Hl" in
            intros i cb co Hi Hl; rewrite K in Hl;
            [ match goal with H : forall i' cb' co', 0 <= i' < 4 -> _ -> _ |- _ =>
                exact (H i cb co Hi Hl) end
            | right; right; left; split; [reflexivity |]; split; [reflexivity |]; exists i; auto
            | let E := fresh "E" in intros (_ & E & _); unfold FFW_COLL, FFW_THROW in E; lia ] ].
  - intros id b Hs. exact (Hinc b (ff_HS id b Hs)).
  - rewrite K; [assumption | right; left; auto |].
    intros (_ & E & _). pose proof (Ptrofs.unsigned_range (fw_oo d)). unfold FFW_THROW in E. lia.
  - destruct ff_HH as (h & L & Eh); exists h; split; [| exact Eh].
    rewrite K; [exact L | right; right; right; right; left; auto |].
    intros (_ & _ & E); discriminate E.
Qed.
