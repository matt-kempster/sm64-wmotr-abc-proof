(* ======================================================================= *)
(* MarioKeep.v -- OtherKeep.view_same and hold_same for Mario's own slot:    *)
(* the running slot is km, and the step keeps his object's x and z (DM; all  *)
(* the view reads of it).  dk_dm: LidUpd.Dk, all but raw 22 and 27, is more. *)
(*   hold_same_m   H through such a step                                    *)
(* All of NonTerWalk.H5: NonTerTurn.keep_h5 takes ring 0 too (its L4).      *)
(* The copy of his state (raw 6..11, 15..20, 35..37) is not of this shape:   *)
(* CopyHold.                                                                *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require save_file object_list_processor level_update camera.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing.
From SM64.Proofs.WMotRRequiresA Require UnloadObj LsContract ObjLoop LinkWalk CollWalk.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPlace LidUpd SurfMore OtherKeep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.
Module LU := LidUpd.
Module LP := LidPlace.
Local Opaque CM.load.

(* his cells the view reads: his object's x and z *)
Definition DM (d : Z) : Prop := 160 <= d < 164 \/ 168 <= d < 172.
Lemma dk_dm : forall pool km m m', LU.KDg pool km LU.Dk m m' -> LU.KDg pool km DM m m'.
Proof. intros pool km m m' K ch d x W L. apply (K ch d x); [ | exact L ]. intros i Hi. pose proof (W i Hi) as Q. unfold DM in Q. unfold LU.Dk. lia. Qed.

Section MK.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables pool la gmo PB : block.
Variables no so : ptrofs.
Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
Hypothesis Hmo : Genv.find_symbol G OLP._gMarioObject = Some gmo.
Hypothesis Gl : forall id b, Genv.find_symbol G id = Some b -> b <> PB.
Variables (rs : list (list Z)) (km : Z).
Notation KD := (LU.KDg pool).
Notation Hk := (OtherKeep.Hk lp pool la PB no so rs km).
Notation rd_c := OtherKeep.rd_c.
Notation g_ok := OtherKeep.g_ok.
Variable m : mem.
Hypothesis Vr : rings m pool la = Some rs.
Hypothesis Vc : forall j, In j (nth 9 rs []) \/ In j (nth 4 rs []) -> exists b o, Mem.load Mint32 m pool (j * OSZ + O_CMD) = Some (Vptr b o).
Hypothesis Mi : In km (nth 0 rs []).
Hypothesis Ml : Mem.load Mint32 m gmo 0 = Some (slot_v pool km).
Hypothesis Vk : cam_ok lp PB no so m.
Hypothesis N9 : ~ In km (nth 9 rs []).
Hypothesis Nl : runs G pool m km LIDS = false.
Hypothesis Nb : runs G pool m km BUDS = false.
Notation same_scr := (OtherKeep.same_scr pool km m).
Let rsame := OtherKeep.ringr_same lp pool la PB no so rs km m Vr Vc.
Let rin := OtherKeep.ringr_in lp pool la rs m Vr.
Let hk9 := OtherKeep.hk9 lp pool la PB no so rs km.
Let hk_gl' := OtherKeep.hk_gl lp pool la PB no so Gl rs km.
Let vlid := OtherKeep.view_lid lp pool la Hp Hl rs km m Vr Nl Nb.
Notation SDk := (OtherKeep.SDk lp pool km).
Ltac le_ := vm_compute; reflexivity.
Tactic Notation "one" hyp(P) hyp(H) constr(f) constr(ch) constr(O) := match type of H with
  | match ?A with Some _ => _ | None => None end = Some _ =>
    let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
    rewrite (opt_keep f _ _ _ eq_refl (fun x => P ch O x ltac:(vm_compute; reflexivity)) E) end.
Tactic Notation "glo" hyp(GK) hyp(H) constr(f) constr(ch) constr(id) constr(z) := match type of H with
  | match ?A with Some _ => _ | None => None end = Some _ =>
    let E := fresh "E" in destruct A eqn:E; [ | discriminate H ];
    rewrite (opt_keep f _ _ _ eq_refl (fun x => GK ch id z x ltac:(vm_compute; reflexivity)) E) end.
Theorem view_same_m : forall m' v, Hk m m' -> KD km DM m m' -> same_scr m' -> rd_view G m = Some v -> rd_view G m' = Some v.
Proof.
  intros m' v K KO S H.
  assert (GK : forall ch id z x, g_ok ch id z = true -> gl G m ch id z = Some x -> gl G m' ch id z = Some x)
    by (intros ch id z x; exact (hk_gl' m m' ch id z x K)).
  pose proof (OtherKeep.trk_rng pool la rs m Vr 0%nat km ltac:(auto) Mi) as Rkm.
  assert (KM : forall ch d x, ((d =? 160) || (d =? 168)) && (size_chunk ch =? 4) = true -> CM.load ch m pool (km * OSZ + d) = Some x -> CM.load ch m' pool (km * OSZ + d) = Some x).
  { intros ch d x D L. apply andb_prop in D as (D & Z4). apply Z.eqb_eq in Z4. rewrite CM.load_eq in L |- *. apply (KO ch d x); [ | exact L ]. intros i Hi. unfold DM. apply orb_prop in D as [D | D]; apply Z.eqb_eq in D; lia. }
  unfold rd_view in H |- *. rewrite Hp, Hl in H |- *.
  destruct (rd_unl G m) as [u|] eqn:Eu; [ | discriminate H ].
  assert (Eu' : rd_unl G m' = Some u).
  { unfold rd_unl in Eu |- *. glo GK Eu zs Mint16signed save_file._gCurrSaveFileNum 0. glo GK Eu zs Mint16signed save_file._gCurrCourseNum 0.
    glo GK Eu zu Mint8unsigned save_file._gSaveBuffer (S_FILE * (z - 1) + S_STARS + z0). exact Eu. }
  rewrite Eu'.
  glo GK H zu Mint32 level_update._gMarioStates M_ACT. glo GK H zu Mint16unsigned level_update._gMarioStates M_ST.
  glo GK H fs Mfloat32 level_update._gMarioStates M_PX. glo GK H fs Mfloat32 level_update._gMarioStates M_PZ.
  assert (GM : gl G m Mint32 OLP._gMarioObject 0 = Some (slot_v pool km)) by (unfold gl; rewrite Hmo, CM.load_eq; exact Ml).
  rewrite (GK Mint32 OLP._gMarioObject 0 _ ltac:(vm_compute; reflexivity) GM). rewrite GM in H. unfold slot_v in H |- *.
  rewrite Ptrofs.unsigned_repr in H |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  one KM H fs Mfloat32 O_POSX. one KM H fs Mfloat32 O_POSZ.
  glo GK H zu Mint32 OLP._gTimeStopState 0.
  destruct (rd_cut G m) as [cut|] eqn:Ec; [ | discriminate H ].
  assert (Ec' : rd_cut G m' = Some cut).
  { unfold rd_cut in Ec |- *. destruct (gl G m Mint32 CA._gCamera 0) as [w|] eqn:Eg; [ | discriminate Ec ].
    rewrite (GK Mint32 CA._gCamera 0 _ ltac:(vm_compute; reflexivity) Eg). destruct w as [| | | | | b o]; try exact Ec.
    refine (opt_keep zu _ _ _ eq_refl _ Ec). intros x. rewrite !CM.load_eq. destruct (Vk b o Eg) as (N1 & N2). apply (OtherKeep.hk_g _ _ _ _ _ _ _ _ _ _ K _ b _ x (fun '(ex_intro _ g (conj _ Sg)) => N1 g Sg)).
    cbn [size_chunk]. intros i Hi. replace i with (Ptrofs.unsigned o + C_CUT) by lia. split; [ exact N2 | intros [(g & lo & hi & _ & Sg & _) | (g & _ & Sg)]; exact (N1 g Sg) ].
    intros Sg. destruct (N1 _ Sg). right. intros _. exists o. exact Eg. }
  rewrite Ec'.
  glo GK H zs Mint16signed CA._gCutsceneTimer 0. glo GK H zs Mint16signed CA._sCutsceneShot 0.
  glo GK H zu Mint8unsigned CA._sObjectCutscene 0. glo GK H zu Mint8unsigned CA._gRecentCutscene 0.
  rewrite (rsame m' 9 LIDS K S ltac:(auto)), (rsame m' 4 BUDS K S ltac:(auto)).
  destruct (ring_runs G m pool la 9 LIDS) as [lk|] eqn:Rl; [ | discriminate H ].
  destruct (ring_runs G m pool la 4 BUDS) as [bk|] eqn:Rb; [ | discriminate H ].
  destruct (all_some (map (rd_lid m pool) lk)) as [ls|] eqn:El; [ | discriminate H ].
  destruct (all_some (map (rd_bud m pool) bk)) as [bs|] eqn:Eb; [ | discriminate H ].
  rewrite (OtherKeep.all_kd (rd_lid m pool) (rd_lid m' pool) lk ls), (OtherKeep.all_kd (rd_bud m pool) (rd_bud m' pool) bk bs); [ exact H | | exact Eb | | exact El ].
  - intros j x Ij. destruct (rin 4 _ _ j ltac:(auto) Rb Ij) as (I4 & R). apply OtherKeep.rd_bud_kd. apply (hk9 _ _ 4%nat j K ltac:(auto) I4). intros ->. congruence.
  - intros j x Ij. destruct (rin 9 _ _ j ltac:(auto) Rl Ij) as (I9 & R). apply OtherKeep.rd_lid_kd. apply (hk9 _ _ 9%nat j K ltac:(auto) I9). intros ->. congruence.
Qed.
Theorem hold_same_m : forall m', Hk m m' -> KD km DM m m' -> same_scr m' -> SDk m m' ->
  LP.holdp G m -> LP.holdp G m'.
Proof.
  intros m' K KO S (D' & O' & _) ((D & v & p1 & Rv & Sp1 & Hv & U1) & (p2 & la2 & lk & bk & Sp2 & Sl2 & RL & RB & HL & HB)).
  rewrite Hp in Sp1, Sp2. injection Sp1 as <-. injection Sp2 as <-. rewrite Hl in Sl2. injection Sl2 as <-. split.
  - split; [ exact (D' D) | exists v, pool ]. split; [ exact (view_same_m m' v K KO S Rv) | split; [ exact Hp | split; [ exact Hv | ] ] ].
    intros l I2 Un Hd. destruct (vlid v l Rv I2) as (B & N). exact (O' _ B N (U1 l I2 Un Hd)).
  - exists pool, la, lk, bk. rewrite !(rsame m' 9 _ K S ltac:(auto)). repeat (split; [ assumption | ]). split; intros j Ij.
    + destruct (rin 9 _ _ j ltac:(auto) RL Ij) as (I9 & R). apply (OtherKeep.lid_kd pool m m' j); [ | exact (HL j Ij) ].
      apply (hk9 _ _ 9%nat j K ltac:(auto) I9). intros ->. congruence.
    + destruct (rin 9 _ _ j ltac:(auto) RB Ij) as (I9 & R). apply (OtherKeep.box_kd pool m m' j); [ | exact (HB j Ij) ].
      apply (hk9 _ _ 9%nat j K ltac:(auto) I9). intros ->. exact (N9 I9).
Qed.
End MK.
