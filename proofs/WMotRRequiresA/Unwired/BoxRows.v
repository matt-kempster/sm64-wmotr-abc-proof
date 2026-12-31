(* BoxRows.v -- the statements BoxSpawnRow.act_j asks of each call of the box's two spawning actions (row_of), and the facts all of them use. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 SpawnInit WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjStep ObjLoop ClearKeep BhvStep SurfXf BoxUpd PollKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require BoxTurn.
From SM64.Generated Require spawn_sound.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module OH := object_helpers.
Import SurfXf.
Section S.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (bm bc : block) (oc0 : ptrofs) (SafeB : block -> Prop).
Hypothesis Hsyms : SafeB_syms_ok lp SafeB.
Hypothesis Hbm : Genv.find_symbol G level_update._gMarioStates = Some bm.
Hypothesis Hbc : Genv.find_symbol G mario._gControllers = Some bc.
Hypothesis Hoc0 : oc0 = Ptrofs.zero.
Notation A := (ClearKeep.Pobjc lp bm bc oc0 SafeB).
Variables pool la : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Notation XK k0 m0 := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Section C.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst).
Notation oo := (k0 * OW.OSZ).
Notation XKx := (XK k0 m0).
Notation JT := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 XKx).
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr pool (Ptrofs.repr oo))).
Definition J_ (m : mem) : Prop := JT m /\ exists st, In st vm_tab /\ BhvStep.vmc G bcc pool oo m st.
Definition a5_ (m : mem) : Prop := exists a, Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr a)) /\ 0 <= a <= 5.
(* the box's own cells a call must keep *)
Definition Kb (a b : mem) : Prop := (cur a -> cur b)
  /\ forall ch d v, 116 <= d /\ d + size_chunk ch <= 140 \/ 144 <= d /\ d + size_chunk ch <= 392 -> Mem.load ch a pool (oo + d) = Some v -> Mem.load ch b pool (oo + d) = Some v.
Record BX (rs : list (list Z)) : Prop := {
  b_co : Genv.find_symbol G behavior_script._gCurrentObject = Some bco;
  b_cc : Genv.find_symbol G behavior_script._gCurBhvCommand = Some bcc;
  b_k : 0 <= k0 < OW.NSLOT; b_r : OW.rings m0 pool la = Some rs; b_i : In k0 (nth 9 rs []);
  b_I : exists s, s = st0 /\ In s vm_tab; b_E : v_s st0 = OW.BOXS; b_A : A m0; b_T : OW.tsa G m0 = false }.
Definition crow (f : function) (P : mem -> list val -> Prop) : Prop := forall rs, BX rs ->
  forall m va t m' vr, P m va -> J_ m -> a5_ m -> eval_funcall function_entry2 G m (Internal f) va t m' vr -> J_ m' /\ Kb m m'.
End C.
(* OPEN: the calls of actions 1 and 4 keep the ghost and the box's own cells *)
Definition row_of (f : function) (P : block -> Z -> mem -> list val -> Prop) : Prop := forall bco bcc k0 m0 st0, crow bco bcc k0 m0 st0 f (P bco k0).
Definition mark_row : Prop := row_of OH.f_spawn_object (fun bco k0 m va => exists i rb, va = [Vptr pool (Ptrofs.repr (k0 * OW.OSZ)); Vint i; Vptr rb Ptrofs.zero] /\ Genv.find_symbol G BA._bhvRotatingExclamationMark = Some rb).
Definition model_row : Prop := row_of OH.f_cur_obj_set_model (fun _ _ _ va => exists v, va = [v]).
Definition con_row : Prop := row_of BA.f_exclamation_box_spawn_contents (fun bco k0 m va => exists tb p v, va = [Vptr tb Ptrofs.zero; v] /\ Genv.find_symbol G BA._sExclamationBoxContents = Some tb
  /\ (exists y, Mem.load Mfloat32 m pool (k0 * OW.OSZ + 164) = Some (Vsingle y) /\ OW.low_ok OW.H1SP y = true)
  /\ Mem.load Mint32 m pool (k0 * OW.OSZ + 324) = Some p /\ Cop.sem_cast p (Tint I32 Signed noattr) (Tint I8 Unsigned noattr) m = Some v).
Definition mist_row : Prop := row_of BA.f_spawn_mist_particles_variable (fun _ _ _ va => exists v1 v2 v3, va = [v1; v2; v3]).
Definition tri_row : Prop := row_of BA.f_spawn_triangle_break_particles (fun _ _ _ va => exists v1 i v3 v4, va = [v1; Vint i; v3; v4] /\ forall b o, v4 <> Vptr b o).
Definition snd_row : Prop := row_of spawn_sound.f_create_sound_spawner (fun _ _ _ va => exists i, va = [Vint i]).

Section D.
Variables (bco bcc : block) (k0 : Z) (m0 : mem) (st0 : vst) (rs : list (list Z)).
Hypothesis B : BX bco bcc k0 m0 st0 rs.
Notation oo := (k0 * OW.OSZ).
Notation XK := (ObjStep.XN lp (ObjStep.XT lp bm ObjLoop.ter_ls m0) (ObjLoop.head_v la 9) pool k0).
Notation JT := (BoxTurn.JT lp bm bc oc0 SafeB bco pool bcc k0 m0 st0 XK).
Let Hco := b_co _ _ _ _ _ _ B.
Let Hcc := b_cc _ _ _ _ _ _ B.
Let Hk0 := b_k _ _ _ _ _ _ B.
Let E0 := b_E _ _ _ _ _ _ B.
Lemma Hst : (List.length (v_k st0) <= 8)%nat.
Proof using B. destruct (b_I _ _ _ _ _ _ B) as (s & <- & I). pose proof (PollKeep.vm_depth s I). lia. Qed.
Lemma sy_ne : forall i j x y, Genv.find_symbol G i = Some x -> Genv.find_symbol G j = Some y -> Pos.eqb i j = false -> x <> y.
Proof using. intros i j x y P Q N ->. rewrite (Genv.genv_vars_inj _ _ _ P Q), Pos.eqb_refl in N. discriminate N. Qed.
Lemma sy_v : forall m id b, JT m -> Genv.find_symbol G id = Some b -> Mem.valid_block m b.
Proof using.
  intros m id b (_ & _ & g & (Pg & _) & U & _) S. exact (Plt_Ple_trans _ _ _ (ObjInv.sym_valid lp bm bc oc0 SafeB g id b Pg S) (Mem.unchanged_on_nextblock _ _ _ U)).
Qed.

Lemma vmc_fr : forall P m m' st, Mem.valid_block m pool -> fr (BoxUpd.Rg pool oo P) m m' -> (forall d, P d -> 0 <= d < 460) -> In st vm_tab -> BhvStep.vmc G bcc pool oo m st -> BhvStep.vmc G bcc pool oo m' st.
Proof using All.
  intros P m m' st Vb F HP I ((b & Sb & Lc) & Li & Lk). split; [ exists b; split; [ exact Sb | ] | split ].
  - apply (fr_keep _ _ _ _ _ _ _ F Lc). intros i _ (E & _). exact (sy_ne _ _ _ _ Hcc Hp eq_refl E).
  - apply (fr_keep _ _ _ _ _ _ _ F Li). unfold OW.O_SIDX. cbn [size_chunk]. intros i Hi (_ & D). apply HP in D. lia.
  - intros n f E. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite E; discriminate)) as Ln. specialize (Lk n f E).
    rewrite (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 F) Vb); [ exact Lk | ]. intros i Hi. split; [ exact Vb | ]. intros (_ & D). apply HP in D.
    unfold BhvStep.OW.O_STK, OW.O_STK in Hi. cbn [size_chunk] in Hi. lia.
Qed.
End D.
End S.
Arguments b_co {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_cc {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_k {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_r {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_i {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_I {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_E {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_A {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
Arguments b_T {lp bm bc oc0 SafeB pool la bco bcc k0 m0 st0 rs} _.
