(* ======================================================================= *)
(* LidReal.v -- the lid's native on the real linked program, and what clause *)
(* H reads after it (LidHold.rd_view).  Discharges LidStep's callees.        *)
(*   spawn_real   spawn_object: a slot k from the free list (or an eviction),*)
(*                everything else outside k and the links as it was          *)
(*   snd_real     cur_obj_play_sound_2 writes the two sound request globals  *)
(*   view_put     a step that keeps the cells H reads, apart from lid k0's,  *)
(*                turns the view v into put v l'                             *)
(*   loop_view    a real bhv_cannon_closed_loop run, then cur_obj_update's   *)
(*                timer step: the view is put v l' with upd1 (LidStep); and  *)
(*                init_view, the same for bhv_cannon_closed_init (D0)        *)
(* Premises: the objects step's own invariant (ObjWorld.ow_core), the audio  *)
(* invariant when the pool is full, the camera's block is no global's.       *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor surface_load behavior_script
  spawn_object object_helpers area spawn_sound audio_external level_update camera behavior_data.
From SM64.Proofs Require Import SymbolicLinking LinkedTwelve RealFrameLinked.
From SM64.Proofs.MarioModel Require AudioBodies CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjGeo ObjOrigin ObjCopy ObjChild.
From SM64.Proofs.WMotRRequiresA Require FullPool AudioInv RenderAnim ObjSelf SndXc UnloadObj LsContract ObjLoop.
From SM64.Proofs.WMotRRequiresA Require BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep.
Import ListNotations.
Local Open Scope Z_scope.
Module OLP := object_list_processor.
Module SS := spawn_sound.
Module AX := audio_external.

Lemma dm_ps : (prog_defmap AX.prog) ! SS._play_sound = Some (Gfun (Internal AX.f_play_sound)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_cps : (prog_defmap SS.prog) ! OB._cur_obj_play_sound_2 = Some (Gfun (Internal SS.f_cur_obj_play_sound_2)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_so : (prog_defmap OH.prog) ! OB._spawn_object = Some (Gfun (Internal OH.f_spawn_object)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_ini : (prog_defmap OB.prog) ! OB._bhv_cannon_closed_init = Some (Gfun (Internal OB.f_bhv_cannon_closed_init)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_act : (prog_defmap OB.prog) ! OB._cannon_door_act_opening = Some (Gfun (Internal OB.f_cannon_door_act_opening)).
Proof. vm_compute. reflexivity. Qed.
(* the script of the cannon the lid spawns, and its list *)
Lemma can_word : In OB._bhvCannon (map BhvVM.v_s BhvVM.vm_tab)
  /\ exists w, nth_error (BhvVM.words OB._bhvCannon) 0 = Some (Init_int32 w) /\ bhv_list w = 6.
Proof.
  split.
  - assert (E : existsb (Pos.eqb OB._bhvCannon) (map BhvVM.v_s BhvVM.vm_tab) = true) by (vm_compute; reflexivity).
    apply existsb_exists in E as (x & I & E). apply Pos.eqb_eq in E. subst x. exact I.
  - assert (E : match nth_error (BhvVM.words OB._bhvCannon) 0 with Some (Init_int32 w) => bhv_list w =? 6 | _ => false end = true) by (vm_compute; reflexivity).
    destruct (nth_error _ 0) as [[]|]; try discriminate E. eexists. split; [ reflexivity | apply Z.eqb_eq; exact E ].
Qed.

Section REAL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la fl bpg gol bco : block.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
Hypothesis Hco : Genv.find_symbol G OB._gCurrentObject = Some bco.

Lemma Hcs : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co.
Proof. exact (cenv_of lp _ (linked12_LO_surface_load lp H12)). Qed.
Ltac ne X Y := apply (sym_ne lp _ _ _ _ X Y); RA.neq.
Lemma Npl : pool <> la. Proof. ne Hp Hl. Qed.
Lemma Npf : pool <> fl. Proof. ne Hp Hf. Qed.
Lemma Nlf : la <> fl. Proof. ne Hl Hf. Qed.
Lemma Npb : pool <> bpg. Proof. ne Hp Hb. Qed.
Lemma Nlb : la <> bpg. Proof. ne Hl Hb. Qed.
Lemma Nfb : fl <> bpg. Proof. ne Hf Hb. Qed.
Lemma Npc : bco <> pool. Proof. ne Hco Hp. Qed.
Lemma Nlc : bco <> la. Proof. ne Hco Hl. Qed.
Lemma Nfc : bco <> fl. Proof. ne Hco Hf. Qed.
Lemma Nbc : bco <> bpg. Proof. ne Hco Hb. Qed.

Lemma is_fn_of : forall q id f, Linking.linkorder q lp -> (prog_defmap q) ! id = Some (Gfun (Internal f)) -> is_fn G id f.
Proof. intros q id f L D b fd S F. exact (fun_res lp q id f L D b fd S F). Qed.

(* ---- 1. spawn_object ---- *)
Theorem spawn_real : forall m rs fs pb po mdl bs o w t m' vr,
  rings m pool la = Some rs -> free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
  gfx_ok G pool m -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
  Mem.load Mint32 m bs (Ptrofs.unsigned o) = Some (Vint w) ->
  bhv_list w < 13 -> bhv_list w <> 4 -> bhv_list w <> 5 -> bhv_list w <> 10 ->
  (fs = [] -> AudioInv.AudioInv G m /\ Ple (Genv.genv_next G) (Mem.nextblock m)) ->
  eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pb po; Vint mdl; Vptr bs o] t m' vr ->
  exists m1 rs1 k fs', FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' /\ 0 <= k < NSLOT /\ vr = slot_v pool k
    /\ rings m' pool la = Some (upd rs1 (Z.to_nat (bhv_list w)) (nth (Z.to_nat (bhv_list w)) rs1 [] ++ [k]))
    /\ Mem.unchanged_on (fun b z => AKEEP pool la fl bpg b z /\ KP pool (k * OSZ) b z) m1 m'
    /\ Mem.load Mint32 m' pool (k * OSZ + O_CMD) = Some (Vptr bs o).
Proof.
  intros m rs fs pb po mdl bs o w t m' vr Hr Hfl Hnd Hg Hgo Hw Hi13 Hi4 Hi5 Hi10 HA H.
  pose proof (is_fn_of _ _ _ (linked12_LO_object_helpers lp H12) dm_soo) as F1.
  pose proof (is_fn_of _ _ _ (linked12_LO_object_helpers lp H12) dm_cpa) as F2.
  pose proof Hcs as Hcenv. fstart OH.f_spawn_object. stp. stp. stp. evs. callee F1 m1 E1. evs.
  destruct (origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs o w _ _ _
              Hr Hfl Hnd Hg Hgo Hw Hi13 Hi4 Hi5 Hi10 HA E1)
    as (mu & rsu & k & fs' & E & Hk & Ev & R & F & Gx & U & HF).
  subst. unfold slot_v. stp. stp. stp. evs. callee F2 m2 E2.
  destruct dm_gco as (gd & Hdm).
  destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (gB & HgB).
  destruct (cpa_ok G pool gB Hp HgB k Hk (cenv_of lp _ (linked12_LO_object_helpers lp H12))
              (fun b fd => fun_res lp _ _ _ (linked12_LO_object_helpers lp H12) dm_cp b fd)
              (fun b fd => fun_res lp _ _ _ (linked12_LO_object_helpers lp H12) dm_ca b fd)
              _ _ _ _ _ _ E2 HF) as (U7 & F7).
  stp. evs. unfold Post; evs. exists mu, rsu, k, fs'.
  split; [ exact E | split; [ exact Hk | split; [ reflexivity | split; [ | split ] ] ] ].
  - refine (rings_keep pool la _ (KP_rcell pool la fl bpg Npl Npf Nlf Npb Nlb Nfb k Hk) (fun i => or_introl (not_eq_sym Npl)) _ _ _ Npl U7 R).
  - refine (Mem.unchanged_on_trans _ _ _ _ U (Mem.unchanged_on_implies _ _ _ _ U7 (fun b z Hz _ => proj2 Hz))).
  - refine (F7 Mint32 O_CMD (SC (Vptr bs o)) _). unfold origin_facts, create_facts. destruct (_ =? 12); vm_compute; tauto.
Qed.

(* ---- 2. the sound ---- *)
Definition Qs : reg := fun b _ => LsContract.gblk G SndXc.ps_globals b.
Lemma ps_real : forall m va t m' vr, eval_funcall function_entry2 G m (Internal AX.f_play_sound) va t m' vr -> fr Qs m m'.
Proof.
  intros m va t m' vr H.
  set (blks := flat_map (fun g => match Genv.find_symbol G g with Some b => [b] | None => [] end) SndXc.ps_globals).
  assert (HB : forall g b, CensusV2.mem_id g SndXc.ps_globals = true -> Genv.find_symbol G g = Some b -> In b blks).
  { intros g b Hm Hs. apply existsb_exists in Hm as (x & Ix & Ex). apply Pos.eqb_eq in Ex. subst x.
    apply in_flat_map. exists g. split; [ exact Ix | rewrite Hs; left; reflexivity ]. }
  destruct (AudioBodies.fp_body lp SndXc.ps_globals blks HB m AX.f_play_sound eq_refl SndXc.ps_walk _ _ _ _ H) as (U & N & _).
  split; [ rewrite N; apply Ple_refl | ]. apply (Mem.unchanged_on_implies _ _ _ _ U).
  intros b z (_ & K) _ (I & _). apply K. apply in_flat_map in I as (g & Ig & I).
  destruct (Genv.find_symbol G g) as [b'|] eqn:S; [ | destruct I ]. destruct I as [<- | []]. exists g. split; assumption.
Qed.
Lemma snd_real : forall oo, 0 <= oo /\ oo + 608 <= 4294967295 -> forall va m v m',
  Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo)) ->
  calls G OB._cur_obj_play_sound_2 va m v m' -> fr Qs m m'.
Proof.
  intros oo Hoo va m v m' Lc (b & fd & t & S & F & H).
  rewrite (is_fn_of _ _ _ (linked12_LO_spawn_sound lp H12) dm_cps _ _ S F) in H.
  pose proof (is_fn_of _ _ _ (linked12_LO_audio_external lp H12) dm_ps) as F1. pose proof Hcs as Hcenv.
  destruct va as [| v1 [| v2 va]]; [ inv H; match goal with K : function_entry2 _ _ _ _ _ _ _ |- _ => inv K; discriminate end | |
    inv H; match goal with K : function_entry2 _ _ _ _ _ _ _ |- _ => inv K; discriminate end ].
  assert (Hco' : Genv.find_symbol G SS._gCurrentObject = Some bco) by exact Hco.
  fstart SS.f_cur_obj_play_sound_2. go.
  apply cond_any; go. 2:{ apply Mem.unchanged_on_refl. }
  intros o' bf. unfold drf, cst. destruct bf; cbn [access_mode tarray tptr]; [ | intros w; destruct w ]; try unfold tptr; cbv iota beta; intros.
  all: try (cbn [isp sint tarray orb]; intros).
  all: match goal with K : calls _ _ _ _ _ _ |- _ => destruct K as (b1 & fd1 & t1 & S1 & F2 & H1) end.
  all: rewrite (F1 _ _ S1 F2) in H1; unfold Post; evs; exact (ps_real _ _ _ _ _ H1).
Qed.
End REAL.
