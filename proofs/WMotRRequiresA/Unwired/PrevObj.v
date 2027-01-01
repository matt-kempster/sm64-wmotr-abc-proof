(* PrevObj.v (unwired: for DrawCb's geo_move_mario_part_from_parent) -- what a proof that the prevObj of *)
(* Mario's slot stays NULL needs.  Mario's slot is in no frame row: MarioFoot.mf_cells and HoldKeep.slot_cells *)
(* are about the other slots (their 104 is parentObj; prevObj is byte 108).                                   *)
(*   prev_writers, fire_names, fire_natives, fire_data, mario_spawns_none: censuses over the linked units     *)
(*   fire_row      a number without the bits FirePf.WAT asks for no flame, and for children of NativeSpawn    *)
(*                 (FireRow.mario_dry_fire_ok: what execute_mario_action returns, without A, is such a number) *)
(*   calmF         ObjLists.calm without the flame's script: the script VM stays in it                        *)
(*   PN            the clause; pn_keep: a step that leaves its cells keeps it                                 *)
From Coq Require Import ZArith Lia List Bool String.
From compcert Require Import Coqlib Maps Integers Values AST Ctypes Clight ClightBigstep Memory Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_actions behavior_script spawn_object mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve SpawnInit.
From SM64.Proofs Require OsDmaFloor ActionValue.
From SM64.Proofs.WMotRRequiresA Require ObjTable ObjWorld ObjCensus ObjLists ParticleBits BhvVM BehaviorScripts NativeSpawn FrameSplit.
From SM64.Proofs.WMotRRequiresA.Unwired Require FirePf FireRow.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 300.
Module PB := ParticleBits.
Module OW := ObjWorld.
Module OL := ObjLists.
Definition FIRE : ident := behavior_data._bhvFireParticleSpawner.
Definition PREV : ident := spawn_object._prevObj.
Definition O_PREV : Z := 108.
Lemma prev_off : match (prog_comp_env spawn_object.prog) ! spawn_object._Object with
  | Some co => field_offset (prog_comp_env spawn_object.prog) PREV (co_members co) | None => Errors.Error nil end = Errors.OK (O_PREV, Full).
Proof. vm_compute. reflexivity. Qed.

(* ---- who stores the field: on a fresh or an unloaded slot NULL, bhv_cmd_spawn_obj the slot being run, the flame Mario's ---- *)
Definition sets_prev (s : statement) : bool := match s with Sassign (Efield _ f _) _ => Pos.eqb f PREV | _ => false end.
Definition WRI : list ident := map Ctypesdefs.ident_of_string ["allocate_object"; "unload_object"; "bhv_cmd_spawn_obj"; "bhv_flame_mario_loop"; "tuxies_mother_act_2"; "tuxies_mother_act_0"; "enemy_lakitu_sub_act_no_spiny"; "enemy_lakitu_sub_act_throw_spiny"; "enemy_lakitu_act_main"; "monty_mole_act_spawn_rock"; "monty_mole_act_throw_rock"; "bhv_monty_mole_update"; "mr_blizzard_act_spawn_snowball"; "mr_blizzard_act_rotate"; "mr_blizzard_act_throw_snowball"]%string.
Lemma prev_writers : (let l := PB.names sets_prev in (forallb (fun x => PB.fmem x WRI) l, forallb (fun x => PB.fmem x l) WRI)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* nobody takes its address *)
Fixpoint adr_prev (e : expr) : bool := match e with
  | Eaddrof (Efield _ f _) _ => Pos.eqb f PREV
  | Eaddrof a _ | Ederef a _ | Efield a _ _ | Ecast a _ | Eunop _ a _ => adr_prev a
  | Ebinop _ a b _ => adr_prev a || adr_prev b | _ => false end.
Lemma prev_addr : PB.names (fun s => existsb adr_prev (PB.st_es s)) = [].
Proof. vm_compute. reflexivity. Qed.

(* ---- the flame's script: no code names it, one table does ---- *)
Lemma fire_names : PB.names (fun s => existsb (PB.uses FIRE) (PB.st_es s)) = [].
Proof. vm_compute. reflexivity. Qed.
Definition holds (x : ident) (l : list init_data) : bool := existsb (fun d => match d with Init_addrof g _ => Pos.eqb g x | _ => false end) l.
Definition vars_with (x : ident) : list ident := flat_map (fun p : Clight.program => flat_map (fun d : ident * globdef Clight.fundef type =>
  match d with (id, Gvar v) => if holds x (gvar_init v) then [id] else [] | _ => [] end) (prog_defs p)) (behavior_data.prog :: ObjTable.lprogs).
Lemma fire_data : nodup Pos.eq_dec (vars_with FIRE) = [object_list_processor._sParticleTypes].
Proof. vm_compute. reflexivity. Qed.
Lemma flame_data : nodup Pos.eq_dec (vars_with behavior_actions._bhv_flame_mario_loop) = [FIRE].
Proof. vm_compute. reflexivity. Qed.
Lemma flame_calls : PB.names (fun s => existsb (PB.uses behavior_actions._bhv_flame_mario_loop) (PB.st_es s)) = [].
Proof. vm_compute. reflexivity. Qed.
(* bhvMario has no SPAWN_OBJ (0x2C): bhv_cmd_spawn_obj never runs with Mario as the current object *)
Lemma mario_spawns_none : existsb (fun d => match d with Init_int32 w => Int.unsigned (Int.shru w (Int.repr 24)) =? 44 | _ => false end) (BhvVM.words behavior_data._bhvMario) = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- the number Mario's update spawns from ---- *)
Lemma fire_rows : forallb (fun r => negb (Pos.eqb (snd r) FIRE) && NativeSpawn.kidc (snd r) || (Z.land (fst r) FirePf.WAT =? fst r)) PB.TAB = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fire_row : forall p f s, In (f, s) PB.TAB -> Int.and p (Int.repr FirePf.WAT) = Int.zero -> Int.and p (Int.repr f) <> Int.zero -> s <> FIRE /\ NativeSpawn.kidc s = true.
Proof.
  intros p f s I W N. pose proof (proj1 (forallb_forall _ _) fire_rows _ I) as Q. cbn [fst snd] in Q. apply orb_prop in Q as [Q | Q].
  - apply andb_prop in Q as (A & B). apply negb_true_iff, Pos.eqb_neq in A. exact (conj A B).
  - exfalso. apply N. apply Z.eqb_eq in Q. assert (E : Int.repr f = Int.and (Int.repr FirePf.WAT) (Int.repr f)).
    { apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_and, !Int.testbit_repr by exact Hi. rewrite <- Q at 1. rewrite Z.land_spec. apply andb_comm. }
    rewrite E, <- Int.and_assoc, W. apply Int.and_zero_l.
Qed.

(* ---- the scripts the slots run ---- *)
Definition calmF : list ident := filter (fun x => negb (Pos.eqb x FIRE)) OL.calm.
Lemma calmF_out : existsb (Pos.eqb FIRE) OL.calm = true /\ existsb (Pos.eqb FIRE) calmF = false.
Proof. split; vm_compute; reflexivity. Qed.
Lemma calmF_chk : OL.vm_chk BhvVM.vm_tab calmF = true.
Proof. vm_compute. reflexivity. Qed.
Definition calmF_list := OL.vm_chk_step _ _ calmF_chk.

(* ---- the clause ---- *)
Section PN.
Variable G : genv.
(* no walked slot runs the flame's script, and Mario's prevObj is NULL *)
Definition prev_null (m : mem) : Prop := forall pool gmo k, Genv.find_symbol G object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> 0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) ->
  Mem.load Mint32 m pool (k * OW.OSZ + O_PREV) = Some (Vint Int.zero).
Definition PN (m : mem) : Prop := OL.lists_g calmF G m /\ prev_null m.
Lemma pn_keep : forall m m', (OL.lists_g calmF G m -> OL.lists_g calmF G m') ->
  (forall gmo, Genv.find_symbol G object_list_processor._gMarioObject = Some gmo -> Mem.load Mint32 m' gmo 0 = Mem.load Mint32 m gmo 0) ->
  (forall pool gmo k, Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G object_list_processor._gMarioObject = Some gmo ->
     0 <= k < OW.NSLOT -> Mem.load Mint32 m gmo 0 = Some (OW.slot_v pool k) -> Mem.load Mint32 m' pool (k * OW.OSZ + O_PREV) = Mem.load Mint32 m pool (k * OW.OSZ + O_PREV)) ->
  PN m -> PN m'.
Proof.
  intros m m' A B C (L & P). split; [ exact (A L) | ]. intros pool gmo k S1 S2 Hk E. rewrite (B gmo S2) in E. rewrite (C pool gmo k S1 S2 Hk E). exact (P pool gmo k S1 S2 Hk E).
Qed.
(* a listed slot does not run it *)
Lemma pn_no_flame : forall m pool b L k o, PN m -> Genv.find_symbol G object_list_processor._gObjectPool = Some pool -> Genv.find_symbol G FIRE = Some b -> In L OL.nt_rings ->
  (exists la rs, Genv.find_symbol G object_list_processor._gObjectListArray = Some la /\ OW.rings m pool la = Some rs /\ In k (nth L rs [])) ->
  Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) <> Some (Vptr b o).
Proof.
  intros m pool b L k o ((pool' & la' & gmo & rs' & S1 & S2 & _ & R & _ & W) & _) Sp Sb HL (la & rs & Sl & R' & Ik) Ld.
  rewrite Sp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-. rewrite R in R'. injection R' as <-.
  destruct (W L k HL Ik) as (id & b' & o' & Iid & _ & Si & Ld'). rewrite Ld in Ld'. injection Ld' as <- _.
  pose proof (Genv.genv_vars_inj G _ _ Sb Si) as E. subst id.
  pose proof (proj2 calmF_out) as N. assert (T : existsb (Pos.eqb FIRE) calmF = true) by (apply existsb_exists; exists FIRE; split; [ exact Iid | apply Pos.eqb_refl ]). congruence.
Qed.
End PN.
