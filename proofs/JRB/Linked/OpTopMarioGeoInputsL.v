(* OpTopMarioGeoInputsL.v — 70-TU `linkorder` & write-global disjointness
   bridges for Stub #4 (`JRBTopAssembly.v`).
   0 `Admitted`, 0 custom axioms, 0 warnings. *)
From Coq Require Import Bool ZArith List String. Import ListNotations.
From compcert.common Require Import AST Values Memory Globalenvs Linking.
From compcert.cfrontend Require Import Clight.
From SM64.Generated Require
  mario mario_step math_util surface_collision level_update area audio_external sound_init object_list_processor.
From SM64.Proofs.Linked Require Import
  JRBLinkCore JRBLinkFull OpTopMarioGeoInputsA OpTopMarioGeoInputsF OpTopMarioGeoInputsG.

Local Opaque mario.prog mario_step.prog math_util.prog surface_collision.prog
  level_update.prog area.prog audio_external.prog sound_init.prog object_list_processor.prog.
Module M := mario. Module MS := mario_step. Module MU := math_util.
Module SC := surface_collision. Module LU := level_update.
Module AR := area. Module AE := audio_external. Module SI := sound_init.
Module OLP := object_list_processor.

Lemma tmi_geo_lo_8tus : forall lp, jrb_linked_full_70 lp ->
  linkorder M.prog lp /\ linkorder MU.prog lp /\ linkorder MS.prog lp /\ linkorder SC.prog lp /\
  linkorder LU.prog lp /\ linkorder AR.prog lp /\ linkorder AE.prog lp /\ linkorder SI.prog lp.
Proof.
  intros lp H70.
  destruct (jrb_linked_full_70_prefix lp H70) as (lp69 & H69 & Hlo69).
  destruct (jrb_linked_full_core_prefix lp69 H69) as (lpc & Hc & Hloc).
  assert (Hl : linkorder lpc lp) by exact (linkorder_trans _ _ _ Hloc Hlo69).
  assert (Hng : forall nm q, In (nm, q) jrb_full_ng37_named -> linkorder q lp)
    by (intros nm q Hin; exact (linkorder_trans _ _ _ (jrb_full_LO_ng37_member lp69 nm q H69 Hin) Hlo69)).
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_mario lpc Hc) Hl) |].
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_math_util lpc Hc) Hl) |].
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_mario_step lpc Hc) Hl) |].
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_surface_collision lpc Hc) Hl) |].
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_level_update lpc Hc) Hl) |].
  split; [exact (linkorder_trans _ _ _ (jrb_core_LO_area lpc Hc) Hl) |].
  split; [exact (Hng "audio_external"%string AE.prog ltac:(unfold jrb_full_ng37_named; cbn; tauto)) |].
  exact (Hng "sound_init"%string SI.prog ltac:(unfold jrb_full_ng37_named; cbn; tauto)).
Qed.

Lemma tmi_geo_write_ids_disj :
  forall id, In id (tmi_geo_write_globals ++ tmi_audio_write_globals) ->
    id <> OLP._gMarioStates /\ id <> M._gShowDebugText /\
    id <> OLP._gObjectPool /\ id <> SC._gEnvironmentRegions.
Proof.
  intros id Hin.
  assert (Hb : forallb (fun x => negb (Pos.eqb x OLP._gMarioStates) && negb (Pos.eqb x M._gShowDebugText) &&
                                 negb (Pos.eqb x OLP._gObjectPool) && negb (Pos.eqb x SC._gEnvironmentRegions))
                 (tmi_geo_write_globals ++ tmi_audio_write_globals) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hb; specialize (Hb id Hin).
  repeat match type of Hb with (_ && _)%bool = true => apply andb_true_iff in Hb; destruct Hb as [Hb ?] end.
  repeat split; apply Pos.eqb_neq; apply negb_true_iff; assumption.
Qed.

Lemma tmi_geo_all_globals_disj_from_syms : forall (ge : genv) m bm b_dbg bmobj_p b_env,
  Genv.find_symbol ge OLP._gMarioStates = Some bm ->
  Genv.find_symbol ge M._gShowDebugText = Some b_dbg ->
  Genv.find_symbol ge OLP._gObjectPool = Some bmobj_p ->
  Genv.find_symbol ge SC._gEnvironmentRegions = Some b_env ->
  (forall id b b_er o_er, In id (tmi_geo_write_globals ++ tmi_audio_write_globals) ->
     Genv.find_symbol ge id = Some b -> Mem.load Mptr m b_env 0 = Some (Vptr b_er o_er) -> b <> b_er) ->
  tmi_geo_all_globals_disj ge m bm b_dbg bmobj_p b_env.
Proof.
  intros ge m bm b_dbg bmobj_p b_env Sbm Sdbg Spool Senv Her id b Hi Hs.
  destruct (tmi_geo_write_ids_disj id Hi) as (N1 & N2 & N3 & N4).
  repeat split.
  - eapply Genv.global_addresses_distinct; [exact N1 | exact Hs | exact Sbm].
  - eapply Genv.global_addresses_distinct; [exact N2 | exact Hs | exact Sdbg].
  - eapply Genv.global_addresses_distinct; [exact N3 | exact Hs | exact Spool].
  - eapply Genv.global_addresses_distinct; [exact N4 | exact Hs | exact Senv].
  - intros b_er o_er Hld; exact (Her id b b_er o_er Hi Hs Hld).
Qed.
