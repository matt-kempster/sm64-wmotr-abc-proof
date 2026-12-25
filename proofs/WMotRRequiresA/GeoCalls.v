(* ======================================================================= *)
(* GeoCalls (GOAL 2, 2026-12-24): what the callees of                       *)
(* update_mario_geometry_inputs may write, from their generated bodies, in  *)
(* one relation, and what find_floor / vec3f_find_ceil report.              *)
(*                                                                          *)
(* Stp ws m m': m' is m except on find_floor's three static cells and the  *)
(* byte ranges ws of Mario's state (blocks new in m' are not constrained:   *)
(* they are the callee's freed locals), and no permission of m changed.     *)
(* So every surface, list and partition cell of m reads the same in m'      *)
(* (stp_wff), and a floor / ceiling hit seen in m' is one of m (fp_back,    *)
(* cp_back).                                                                *)
(*   wall_stp   f32_find_wall_collision on &m->pos[0..2]: ws = pos          *)
(*   ff_stp     find_floor(.., &m->floor): ws = floor; the floor is NULL or *)
(*              hit at the s16 (x, z) of the arguments, at the result       *)
(*   vfc_stp    vec3f_find_ceil(m->pos, .., &m->ceil): ws = ceil; the same  *)
(*              for the ceiling at m->pos's (x, z), or NULL with 20000      *)
(*   cp_stp     vec3f_copy(m->pos, ..): ws = pos                            *)
(*   gas_stp    find_poison_gas_level: ws = none                            *)
(*   slip_memid mario_floor_is_slippery: memory unchanged                   *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clight ClightBigstep Ctypesdefs.
From SM64.Generated Require mario math_util surface_collision.
From SM64.Proofs Require Import MarioModel.AudioBodies MarioModel.MathGeomGated
  MarioModel.RealFrameValue WMotRRequiresA.FloorList WMotRRequiresA.FloorHeight
  WMotRRequiresA.CeilList WMotRRequiresA.CeilPair WMotRRequiresA.CeilFind
  WMotRRequiresA.WallFind WMotRRequiresA.FloorExec WMotRRequiresA.FpWalk
  WMotRRequiresA.BodyFrame WMotRRequiresA.UmiFoot WMotRRequiresA.TerrainSound.
From SM64.Proofs Require MarioModel.MathGeomBodies MarioModel.MarioStepSurface.
From SM64.Proofs.WMotRRequiresA Require CeilHeight FfWorld AnimKeep RenderAnim ObjGeo ProRows.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.

Module SC := SM64.Generated.surface_collision.
Module RA := RenderAnim.

Section GC.
Variable ge : genv.
Variable bm : block.
Variable gp : meminj.
Variable rl : list (option val).

(* the statics' and Mario's blocks are among the regions *)
Hypothesis Hsr : forall b, is_static ge b -> rblk rl b.
Hypothesis Hbr : rblk rl bm.
Hypothesis Nbm : ~ is_static ge bm.

(* over whole-block regions (AnimKeep.ff_rlB: no animation buffer) *)
Local Notation WF := (fun m => AnimKeep.WffB ge m gp rl).

(* ---------------------------------------------------------------------- *)
(* 1. The relation.                                                        *)
(* ---------------------------------------------------------------------- *)

Definition Kp (ws : list (Z * Z)) (b : block) (z : Z) : Prop :=
  ~ is_static ge b /\ (b = bm -> forall d s, In (d, s) ws -> ~ d <= z < d + s).

Definition Stp (ws : list (Z * Z)) (m m' : mem) : Prop :=
  Mem.unchanged_on (Kp ws) m m'
  /\ (forall b i k p, Mem.valid_block m b -> (Mem.perm m b i k p <-> Mem.perm m' b i k p)).

Lemma stp_refl : forall ws m, Stp ws m m.
Proof. intros. split; [apply Mem.unchanged_on_refl | tauto]. Qed.

Lemma stp_mono : forall w1 w2 m m', incl w1 w2 -> Stp w1 m m' -> Stp w2 m m'.
Proof.
  intros w1 w2 m m' I (U & P). split; [| exact P].
  eapply Mem.unchanged_on_implies; [exact U |].
  intros b z (A & B) _. split; [exact A |]. intros E d s Hin. exact (B E d s (I _ Hin)).
Qed.

Lemma stp_valid : forall ws m m' b, Stp ws m m' -> Mem.valid_block m b -> Mem.valid_block m' b.
Proof.
  intros ws m m' b (U & _) V. unfold Mem.valid_block in *.
  exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ U)).
Qed.

Lemma stp_trans : forall ws m1 m2 m3, Stp ws m1 m2 -> Stp ws m2 m3 -> Stp ws m1 m3.
Proof.
  intros ws m1 m2 m3 H1 H2. pose proof H1 as (U1 & P1). pose proof H2 as (U2 & P2).
  split; [exact (Mem.unchanged_on_trans _ _ _ _ U1 U2) |].
  intros b i k p V. rewrite (P1 b i k p V). exact (P2 b i k p (stp_valid _ _ _ _ H1 V)).
Qed.

(* a further step that keeps the old blocks' kept cells *)
Lemma stp_ext : forall ws m m1 m2, Stp ws m m1 ->
  Mem.unchanged_on (fun b z => Mem.valid_block m b /\ Kp ws b z) m1 m2 ->
  (forall b i k p, Mem.valid_block m b -> (Mem.perm m1 b i k p <-> Mem.perm m2 b i k p)) ->
  Stp ws m m2.
Proof.
  intros ws m m1 m2 (U1 & P1) U2 P2. split.
  - assert (U1' : Mem.unchanged_on (fun b z => Mem.valid_block m b /\ Kp ws b z) m m1)
      by (eapply Mem.unchanged_on_implies; [exact U1 | intros b z (_ & K) _; exact K]).
    eapply Mem.unchanged_on_implies; [exact (Mem.unchanged_on_trans _ _ _ _ U1' U2) |].
    intros b z K V. exact (conj V K).
  - intros b i k p V. rewrite (P1 b i k p V). exact (P2 b i k p V).
Qed.

Lemma stp_ld : forall ws m m' ch b z, Stp ws m m' -> Mem.valid_block m b ->
  (forall i, z <= i < z + size_chunk ch -> Kp ws b i) -> Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros ws m m' ch b z (U & _) V K. eapply Mem.load_unchanged_on_1; eassumption. Qed.

(* Mario's cells off ws *)
Definition off (ws : list (Z * Z)) (d s : Z) : bool :=
  forallb (fun c => (d + s <=? fst c) || (fst c + snd c <=? d)) ws.

Lemma stp_bm : forall ws m m' ch d, Stp ws m m' -> Mem.valid_block m bm ->
  off ws d (size_chunk ch) = true -> Mem.load ch m' bm d = Mem.load ch m bm d.
Proof.
  intros ws m m' ch d H V O. apply (stp_ld ws m m' ch bm d H V).
  intros i Hi. split; [exact Nbm |]. intros _ d' s' Hin Hr.
  unfold off in O. rewrite forallb_forall in O. specialize (O _ Hin). cbn [fst snd] in O.
  apply orb_true_iff in O as [O | O]; apply Z.leb_le in O; lia.
Qed.

Lemma nr_kp : forall ws b z, ~ rblk rl b -> Kp ws b z.
Proof.
  intros ws b z N. split; [intros S; exact (N (Hsr b S)) |].
  intros ->. exfalso. exact (N Hbr).
Qed.

Lemma stp_nr : forall ws m m' ch b z, Stp ws m m' -> Plt b (Mem.nextblock m) -> ~ rblk rl b ->
  Mem.load ch m' b z = Mem.load ch m b z.
Proof. intros ws m m' ch b z H V N. apply (stp_ld ws m m' ch b z H V). intros i _. exact (nr_kp ws b i N). Qed.

Lemma stp_nb : forall ws m m', Stp ws m m' -> Ple (Mem.nextblock m) (Mem.nextblock m').
Proof. intros ws m m' (U & _). exact (Mem.unchanged_on_nextblock _ _ _ U). Qed.

Lemma stp_wff : forall ws m m', Stp ws m m' -> WF m -> WF m'.
Proof.
  intros ws m m' H (Hp & W). pose proof H as (_ & P). split; [exact Hp |].
  apply (FfWorld.Wff_keep2 ge m m' rl (stp_nb _ _ _ H)
           (fun b o k p V => proj1 (P b o k p V))
           (fun ch b z V N => stp_nr ws m m' ch b z H V (FfWorld.allptr_nblk _ _ _ _ Hp N)) gp gp (fun b E => E) W).
Qed.

(* ... and over any region list in which each of them is a region of its own
   block (FfWorld.ff_rl_of, the buffer included) *)
Lemma stp_wffR : forall ws m m' rl' gp', (forall b, is_static ge b -> wreg rl' b) -> wreg rl' bm ->
  Stp ws m m' -> Wff ge m gp' FfWorld.SZ_SURFACE rl' -> Wff ge m' gp' FfWorld.SZ_SURFACE rl'.
Proof.
  intros ws m m' rl' gp' Hs' Hb' H W. pose proof H as (_ & P).
  apply (FfWorld.Wff_keep2 ge m m' rl' (stp_nb _ _ _ H)
           (fun b o k p V => proj1 (P b o k p V))); [| exact (fun b E => E) | exact W].
  intros ch b z V N. apply (stp_ld ws m m' ch b z H V). intros i _. split.
  - intros S. exact (wreg_off _ _ _ _ N (Hs' b S)).
  - intros ->. exfalso. exact (wreg_off _ _ _ _ N Hb').
Qed.

(* UmiFoot's footprint walk is a Stp *)
Lemma fpx_stp : forall cells m m', forallb (fun c => (0 <=? fst c) && (fst c <=? 4096)) cells = true ->
  fpx ge bm cells [] m m' -> Stp cells m m'.
Proof.
  intros cells m m' R (U & _ & P). split.
  - eapply Mem.unchanged_on_implies; [exact U |].
    intros b z (_ & K) _. split; [| intros (x & [] & _)].
    intros (-> & d & s & Hin & Hr).
    rewrite forallb_forall in R. pose proof (R _ Hin) as Rd. cbn [fst] in Rd.
    apply andb_true_iff in Rd as (R0 & R1). apply Z.leb_le in R0, R1.
    rewrite cbase0 in Hr by lia. exact (K eq_refl d s Hin Hr).
  - intros b i k p _. exact (iff_sym (P b i k p)).
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. What Wff gives the callee contracts.                                *)
(* ---------------------------------------------------------------------- *)

Lemma w_static : forall m b, WF m -> is_static ge b -> Mem.valid_block m b.
Proof.
  intros m b (_ & W1 & _) (id & Hin & Hs).
  assert (E : exists sz, In (id, sz) w_cells /\ 0 < sz).
  { unfold ff_statics in Hin. unfold w_cells. cbn [In] in Hin |- *.
    destruct Hin as [<- | [<- | [<- | []]]]; eexists; (split; [auto | lia]). }
  destruct E as (sz & Hw & Hp). destruct (W1 id sz Hw) as (b' & Hs' & R).
  rewrite Hs in Hs'. injection Hs' as <-.
  exact (Mem.perm_valid_block _ _ _ _ _ (R 0 ltac:(lia))).
Qed.

Lemma w_part : forall m id bp, WF m -> In id part_ids -> Genv.find_symbol ge id = Some bp ->
  Mem.valid_block m bp /\ ~ rblk rl bp.
Proof. intros m id bp (_ & _ & W2 & _) Hi Hs. destruct (W2 id bp Hi Hs) as (A & B & _). exact (conj A B). Qed.

Lemma w_wf : forall m hd, WF m -> part_head ge m hd -> wf_list m (rblk rl) hd.
Proof.
  intros m hd (Hp & _ & _ & W3 & _) Hh. exact (FfWorld.wf_off_ptr m rl hd Hp (W3 hd Hh)).
Qed.

Lemma w_on : forall m hd s, WF m -> part_head ge m hd -> on_list m hd s ->
  exists b o, s = Vptr b o /\ Mem.valid_block m b /\ ~ rblk rl b.
Proof.
  intros m hd s (Hp & _ & _ & _ & W4 & _) Hh Ho.
  destruct (W4 hd s Hh Ho) as (b & o & E & V & _ & N & _). exists b, o.
  exact (conj E (conj V (FfWorld.allptr_nblk _ _ _ _ Hp N))).
Qed.

(* ---- a hit reported at an s16 (x, z), and its transport back ---- *)
Definition FP (m : mem) (f xv zv : val) (h : float32) : Prop :=
  exists hd, floor_head ge m hd /\ on_list m hd f /\ ffl_hit16 m f xv zv h.
Definition CP (m : mem) (f xv zv : val) (h : float32) : Prop :=
  exists hd, ceil_head ge m hd /\ on_list m hd f /\ fcl_hit16 m f xv zv h.

Lemma ol_bk : forall ws m m' hd s, Stp ws m m' -> WF m -> part_head ge m hd ->
  on_list m' hd s -> on_list m hd s.
Proof.
  intros ws m m' hd s H W Hh Ho.
  apply (FfWorld.ol_transfer_v m (rblk rl) hd (w_wf m hd W Hh) m' s); [| exact Ho].
  intros b z N V. exact (stp_nr ws m m' Mint32 b z H V N).
Qed.

Lemma fp_back : forall ws m m' f xv zv h, Stp ws m m' -> WF m -> FP m' f xv zv h -> FP m f xv zv h.
Proof.
  intros ws m m' f xv zv h H W (hd & (id & bp & z & x & Hin & Hs & Hz & Hx & Hl) & Ho & Hh).
  destruct (w_part m id bp W Hin Hs) as (V & N).
  assert (Hf : floor_head ge m hd).
  { exists id, bp, z, x. do 4 (split; [assumption |]). cbn [Mem.loadv] in *.
    rewrite <- (stp_nr ws m m' _ _ _ H V N). exact Hl. }
  pose proof (floor_head_part _ _ _ Hf) as Hp.
  pose proof (ol_bk ws m m' hd f H W Hp Ho) as Ho0.
  destruct (w_on m hd f W Hp Ho0) as (b & o & -> & Vb & Nb).
  exists hd. split; [exact Hf |]. split; [exact Ho0 |].
  apply (hit16_transfer m' m b o); [| exact Hh].
  intros ch z0. exact (stp_nr ws m m' ch b z0 H Vb Nb).
Qed.

Lemma cp_back : forall ws m m' f xv zv h, Stp ws m m' -> WF m -> CP m' f xv zv h -> CP m f xv zv h.
Proof.
  intros ws m m' f xv zv h H W (hd & (id & bp & z & x & Hin & Hs & Hz & Hx & Hl) & Ho & Hh).
  destruct (w_part m id bp W Hin Hs) as (V & N).
  assert (Hf : ceil_head ge m hd).
  { exists id, bp, z, x. do 4 (split; [assumption |]). cbn [Mem.loadv] in *.
    rewrite <- (stp_nr ws m m' _ _ _ H V N). exact Hl. }
  pose proof (ceil_head_part _ _ _ Hf) as Hp.
  pose proof (ol_bk ws m m' hd f H W Hp Ho) as Ho0.
  destruct (w_on m hd f W Hp Ho0) as (b & o & -> & Vb & Nb).
  exists hd. split; [exact Hf |]. split; [exact Ho0 |].
  apply (fcl_hit_transfer m' m b o); [| exact Hh].
  intros ch z0. exact (stp_nr ws m m' ch b z0 H Vb Nb).
Qed.

(* ---------------------------------------------------------------------- *)
(* 3. Locals: alloc, store, free.                                         *)
(* ---------------------------------------------------------------------- *)

Lemma alloc_stp : forall ws m lo hi mA b1, Mem.alloc m lo hi = (mA, b1) -> Stp ws m mA.
Proof.
  intros ws m lo hi mA b1 HA. split; [exact (Mem.alloc_unchanged_on _ _ _ _ _ _ HA) |].
  intros b i k p V. split; intros H.
  - exact (Mem.perm_alloc_1 _ _ _ _ _ HA _ _ _ _ H).
  - apply (Mem.perm_alloc_4 _ _ _ _ _ HA _ _ _ _ H).
    intros ->. exact (Mem.fresh_block_alloc _ _ _ _ _ HA V).
Qed.

Lemma free_stp : forall ws m m1 b1 lo hi m2, Stp ws m m1 -> ~ Mem.valid_block m b1 ->
  Mem.free m1 b1 lo hi = Some m2 -> Stp ws m m2.
Proof.
  intros ws m m1 b1 lo hi m2 H N F. apply (stp_ext ws m m1 m2 H).
  - eapply Mem.free_unchanged_on; [exact F |]. intros i _ (V & _). exact (N V).
  - intros b i k p V. split; intros HH.
    + apply (Mem.perm_free_1 _ _ _ _ _ F); [left; intros ->; exact (N V) | exact HH].
    + exact (Mem.perm_free_3 _ _ _ _ _ F _ _ _ _ HH).
Qed.

(* an assignment into a block that m does not have *)
Lemma al_stp : forall ws m m1 ty loc ofs bf v m2, Stp ws m m1 -> ~ Mem.valid_block m loc ->
  assign_loc ge ty m1 loc ofs bf v m2 -> Stp ws m m2.
Proof.
  intros ws m m1 ty loc ofs bf v m2 H N A.
  destruct (al_gen _ _ _ _ _ _ _ _ A) as (U & _ & P).
  apply (stp_ext ws m m1 m2 H).
  - eapply Mem.unchanged_on_implies; [exact U |]. intros b z (V & _) _ ->. exact (N V).
  - intros b i k p _. exact (iff_sym (P b i k p)).
Qed.

(* a store into ws *)
Lemma st_stp : forall ws m m1 ch d v m2, Stp ws m m1 ->
  existsb (fun c => (fst c <=? d) && (d + size_chunk ch <=? fst c + snd c)) ws = true ->
  Mem.store ch m1 bm d v = Some m2 -> Stp ws m m2.
Proof.
  intros ws m m1 ch d v m2 H I S. apply (stp_ext ws m m1 m2 H).
  - eapply Mem.store_unchanged_on; [exact S |]. intros i Hi (_ & (_ & K)).
    apply existsb_exists in I as ((d' & s') & Hin & R). cbn [fst snd] in R.
    apply andb_true_iff in R as (R1 & R2). apply Z.leb_le in R1, R2.
    exact (K eq_refl d' s' Hin ltac:(lia)).
  - intros b i k p _. destruct (st_gen _ _ _ _ _ _ S) as (_ & P). exact (iff_sym (P b i k p)).
Qed.

(* ---------------------------------------------------------------------- *)
(* 4. find_floor(x, y, z, &m->floor).                                     *)
(* ---------------------------------------------------------------------- *)
Hypothesis HC : cenv_has ge.
Hypothesis Hffl : ffl_pinned ge.
Hypothesis Hfcl : fcl_pinned ge.

Lemma stc_st : forall b, is_static_c ge b -> is_static ge b.
Proof.
  intros b (id & [<- | []] & Hs). exists SC._gNumCalls. split; [| exact Hs].
  unfold ff_statics. cbn [In]. auto.
Qed.

Theorem ff_stp : forall m xv yv zv d t m' vres, WF m -> Mem.valid_block m bm ->
  0 <= d <= 4096 ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_floor)
    [xv; yv; zv; Vptr bm (Ptrofs.repr d)] t m' vres ->
  Stp [(d, 4)] m m'
  /\ exists h, vres = Vsingle h
     /\ forall f, Mem.load Mint32 m' bm d = Some f -> nn f \/ FP m f (ycast xv) (ycast zv) h.
Proof.
  intros m xv yv zv d t m' vres W V Hd H.
  assert (Ed : Ptrofs.unsigned (Ptrofs.repr d) = d)
    by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  assert (Hst : forall b, is_static ge b -> rblk rl b /\ b <> bm)
    by (intros b S; split; [exact (Hsr b S) | intros ->; exact (Nbm S)]).
  split.
  - destruct (ff_value_contract ge (rblk rl) HC Hffl m xv yv zv bm (Ptrofs.repr d) t m' vres
                Hbr V Hst (fun id bp Hi Hs => w_part m id bp W Hi Hs)
                (fun hd Hh => w_wf m hd W Hh) H) as (_ & _ & _ & (U & P) & _ & _).
    split; [| exact P].
    eapply Mem.unchanged_on_implies; [exact U |].
    intros b z (Ns & K) Vb. split; [exact Vb |].
    intros [(-> & R) | (id & sz & Hin & Hs & _)].
    + rewrite Ed in R. exact (K eq_refl d 4 (or_introl eq_refl) R).
    + apply Ns. exists id. split; [| exact Hs].
      unfold ff_cells in Hin. unfold ff_statics. cbn [In] in Hin |- *.
      destruct Hin as [E | [E | [E | []]]]; injection E as <- _; auto.
  - destruct (ff_pair ge HC Hffl m xv yv zv bm (Ptrofs.repr d) t m' vres V
                (fun id b Hi Hs => w_static m b W (ex_intro _ id (conj Hi Hs)))
                (fun id bp Hi Hs => let W2 := w_part m id bp W Hi Hs in
                   conj (proj1 W2) (conj (fun S => proj2 W2 (Hsr bp S))
                                         (fun E => proj2 W2 (eq_ind_r (rblk rl) Hbr E))))
                ltac:(intros hd Hh; apply (wf_weaken m _ _ hd (w_wf m hd W Hh));
                      intros b _ N [S | ->]; [exact (N (Hsr b S)) | exact (N Hbr)])
                ltac:(intros hd s Hh Ho; destruct (w_on m hd s W Hh Ho) as (b & o & E & Vb & Nb);
                      exists b, o; split; [exact E |]; split; [exact Vb |];
                      split; [intros S; exact (Nb (Hsr b S)) | intros ->; exact (Nb Hbr)])
                (fun id b Hi Hs E => Nbm (eq_ind b (is_static ge) (ex_intro _ id (conj Hi Hs)) bm E))
                H) as (h & E & _ & F).
    exists h. split; [exact E |].
    intros f L. rewrite <- Ed in L. destruct (F f L) as [N | (hd & A & B & C)]; [left; exact N | right].
    exists hd. auto.
Qed.

(* ---------------------------------------------------------------------- *)
(* 5. find_ceil(x, y, z, &m->ceil), and vec3f_find_ceil around it.        *)
(* ---------------------------------------------------------------------- *)

Lemma fc_stp : forall m xv yv zv d t m' vres, WF m -> Mem.valid_block m bm ->
  0 <= d <= 4096 ->
  eval_funcall function_entry2 ge m (Internal SC.f_find_ceil)
    [xv; yv; zv; Vptr bm (Ptrofs.repr d)] t m' vres ->
  Stp [(d, 4)] m m'
  /\ exists h, vres = Vsingle h
     /\ exists f, Mem.load Mint32 m' bm d = Some f
          /\ ((f = Vint Int.zero /\ h = CeilHeight.c20000) \/ CP m f (ycast xv) (ycast zv) h).
Proof.
  intros m xv yv zv d t m' vres W V Hd H.
  assert (Ed : Ptrofs.unsigned (Ptrofs.repr d) = d)
    by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
  destruct (fc_value_contract ge (rblk rl) HC Hfcl m xv yv zv bm (Ptrofs.repr d) t m' vres
                Hbr V (fun b S => conj (Hsr b (stc_st b S))
                                       (fun E => Nbm (eq_ind b (is_static ge) (stc_st b S) bm E)))
                (fun id bp Hi Hs => w_part m id bp W Hi Hs)
                (fun hd Hh => w_wf m hd W Hh) H) as (h0 & _ & Lf & (U & P) & _ & _).
  split.
  - split; [| exact P].
    eapply Mem.unchanged_on_implies; [exact U |].
    intros b z (Ns & K) Vb. split; [exact Vb |].
    intros [(-> & R) | (id & lo & hi & Hin & Hs & _)].
    + rewrite Ed in R. exact (K eq_refl d 4 (or_introl eq_refl) R).
    + apply Ns, stc_st. exists id. split; [| exact Hs].
      unfold fc_cells in Hin. unfold fc_statics. cbn [In] in Hin |- *.
      destruct Hin as [E | []]; injection E as <- _ _; auto.
  - destruct (fc_pair ge HC Hfcl m xv yv zv bm (Ptrofs.repr d) t m' vres V
                ltac:(intros b Hs;
                      assert (S : is_static ge b) by (apply stc_st; exists SC._gNumCalls; split; [left; reflexivity | exact Hs]);
                      split; [exact (w_static m b W S) | intros ->; exact (Nbm S)])
                (fun id bp Hi Hs => let W2 := w_part m id bp W Hi Hs in
                   conj (proj1 W2) (conj (fun S => proj2 W2 (Hsr bp (stc_st bp S)))
                                         (fun E => proj2 W2 (eq_ind_r (rblk rl) Hbr E))))
                ltac:(intros hd Hh; apply (wf_weaken m _ _ hd (w_wf m hd W Hh));
                      intros b _ N [S | ->]; [exact (N (Hsr b (stc_st b S))) | exact (N Hbr)])
                ltac:(intros hd s Hh Ho; destruct (w_on m hd s W Hh Ho) as (b & o & E & Vb & Nb);
                      exists b, o; split; [exact E |]; split; [exact Vb |];
                      split; [intros S; exact (Nb (Hsr b (stc_st b S))) | intros ->; exact (Nb Hbr)])
                H) as (h & E & F).
    exists h. split; [exact E |]. cbn [Mem.loadv] in Lf.
    pose proof (F _ Lf) as Ff. rewrite Ed in Lf. eexists. split; [exact Lf |].
    destruct Ff as [N | (hd & A & B & C)]; [left; exact N | right]. exists hd. auto.
Qed.

(* *(p + i), p an f32 pointer temp *)
Lemma ev_idx : forall e le m x b o i v, le ! x = Some (Vptr b o) ->
  eval_expr ge e le m
    (Ederef (Ebinop Oadd (Etempvar x (tptr tfloat)) (Econst_int (Int.repr i) tint) (tptr tfloat)) tfloat) v ->
  Mem.loadv Mfloat32 m (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr i))))) = Some v.
Proof.
  intros e le m x b o i v Hx H.
  apply eval_expr_Ederef_load in H as (loc & ofs & bf & L & D).
  destruct (vec_elem_lvalue ge e le m x tfloat b o (Int.repr i) loc ofs bf Hx (or_introl eq_refl) L)
    as (-> & -> & ->).
  inv D; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
  match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end. assumption.
Qed.

Hypothesis Rfc : resolves_to ge mario._find_ceil SC.f_find_ceil.

Lemma m_filler_blocks : forall b,
  blocks_of_env ge (PTree.set mario._filler (b, tarray tuchar 4) empty_env)
    = [(b, 0, sizeof ge (tarray tuchar 4))].
Proof.
  intros b. unfold blocks_of_env.
  replace (PTree.elements (PTree.set mario._filler (b, tarray tuchar 4) empty_env))
    with ((mario._filler, (b, tarray tuchar 4)) :: (@nil (positive * (block * type))))
    by (vm_compute; reflexivity).
  reflexivity.
Qed.

Theorem vfc_stp : forall m hv t m' vres, WF m -> Mem.valid_block m bm ->
  eval_funcall function_entry2 ge m (Internal mario.f_vec3f_find_ceil)
    [Vptr bm (Ptrofs.repr 60); hv; Vptr bm (Ptrofs.repr 100)] t m' vres ->
  Stp [(100, 4)] m m'
  /\ exists xv zv h, Mem.load Mfloat32 m bm 60 = Some xv /\ Mem.load Mfloat32 m bm 68 = Some zv
     /\ vres = Vsingle h
     /\ exists f, Mem.load Mint32 m' bm 100 = Some f
          /\ ((f = Vint Int.zero /\ h = CeilHeight.c20000) \/ CP m f (ycast xv) (ycast zv) h).
Proof.
  intros m hv t m' vres W V H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [mario.f_vec3f_find_ceil fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  pose proof (alloc_stp [(100, 4)] _ _ _ _ _ HA) as SA.
  pose proof (stp_wff _ _ _ SA W) as WA. pose proof (stp_valid _ _ _ _ SA V) as VA.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps mario.f_vec3f_find_ceil fn_params] in Hb; injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename Hx into X0 end.
  match goal with Ho : outcome_result_value _ _ _ _ |- _ => rename Ho into Hres end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
  cbn [fn_body mario.f_vec3f_find_ceil] in X0.
  apply RA.seq_inv in X0 as [(q1 & qe1 & qm1 & q2 & X1 & X2) | (X1 & Xn)];
    [| exfalso; exact (Xn (strt_normal _ _ _ _ _ _ _ _ _ X1 eq_refl))].
  apply RA.seq_inv in X1 as [(q3 & qe3 & qm3 & q4 & X3 & X4) | (_ & Xn)]; [| congruence].
  apply RA.set_inv in X3 as (xv & Ex & -> & -> & _).
  apply RA.seq_inv in X4 as [(q5 & qe5 & qm5 & q6 & X5 & X6) | (_ & Xn)]; [| congruence].
  apply RA.set_inv in X5 as (zv & Ez & -> & -> & _).
  assert (Lx : Mem.load Mfloat32 mA bm 60 = Some xv).
  { refine (ev_idx _ _ _ _ bm (Ptrofs.repr 60) _ _ _ Ex).
    rewrite PTree.gso by (intros HH; discriminate HH). rewrite PTree.gso by (intros HH; discriminate HH).
    apply PTree.gss. }
  assert (Lz : Mem.load Mfloat32 mA bm 68 = Some zv).
  { refine (ev_idx _ _ _ _ bm (Ptrofs.repr 60) _ _ _ Ez).
    rewrite PTree.gso by (intros HH; discriminate HH). rewrite PTree.gso by (intros HH; discriminate HH).
    rewrite PTree.gso by (intros HH; discriminate HH). apply PTree.gss. }
  apply RA.call_inv in X6 as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
  cbn in Hcf. injection Hcf as <- <- <-.
  assert (He0 : (PTree.set mario._filler (bF, tarray tuchar 4) empty_env) ! mario._find_ceil = None)
    by (rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty).
  apply RA.ev_fun in Evf as (bf & Hsf & ->); [| exact He0 | reflexivity].
  rewrite (find_funct_res _ _ _ _ _ Rfc Hsf Hff) in Hcall.
  repeat match goal with Hl : eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inv Hl end.
  match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
  repeat match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
    apply eval_expr_Etempvar_val in He end.
  match goal with Hc : _ ! mario._ceil = Some ?v |- _ =>
    rewrite !PTree.gso in Hc by (intros HH; discriminate HH); rewrite PTree.gss in Hc; injection Hc as <- end.
  match goal with Hc : _ ! mario._t'2 = Some ?v |- _ =>
    rewrite PTree.gso in Hc by (intros HH; discriminate HH); rewrite PTree.gss in Hc; injection Hc as <- end.
  match goal with Hc : _ ! mario._t'3 = Some ?v |- _ => rewrite PTree.gss in Hc; injection Hc as <- end.
  match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
  assert (Cx : forall v w, sem_cast v tfloat tfloat mA = Some w -> w = v)
    by (intros v w Hc; destruct v; cbn in Hc; try discriminate Hc; injection Hc as <-; reflexivity).
  match goal with Hc : sem_cast xv _ _ _ = Some _ |- _ => apply Cx in Hc; subst end.
  match goal with Hc : sem_cast zv _ _ _ = Some _ |- _ => apply Cx in Hc; subst end.
  destruct (fc_stp mA _ _ _ 100 _ _ _ WA VA ltac:(lia) Hcall) as (SC1 & h & -> & f & L & F).
  apply RA.ret_inv in X2 as (-> & v & Ev & ->).
  apply eval_expr_Etempvar_val in Ev. cbn [set_opttemp] in Ev. rewrite PTree.gss in Ev. injection Ev as <-.
  cbn in Hres. destruct Hres as (_ & Hres). injection Hres as <-.
  rewrite m_filler_blocks in HF. cbn [Mem.free_list] in HF.
  match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
    destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
  injection HF as <-.
  pose proof (stp_trans _ _ _ _ SA SC1) as S1.
  assert (NbF : bF <> bm) by (intros ->; exact (NF V)).
  split; [exact (free_stp _ _ _ _ _ _ _ S1 NF F1) |].
  exists xv, zv, h.
  split; [rewrite <- Lx; symmetry; exact (stp_bm _ _ _ Mfloat32 60 SA V eq_refl) |].
  split; [rewrite <- Lz; symmetry; exact (stp_bm _ _ _ Mfloat32 68 SA V eq_refl) |].
  split; [reflexivity |].
  exists f. split; [rewrite (Mem.load_free _ _ _ _ _ F1) by (left; exact (not_eq_sym NbF)); exact L |].
  destruct F as [N | C]; [left; exact N | right; exact (cp_back _ _ _ _ _ _ _ SA W C)].
Qed.

(* ---------------------------------------------------------------------- *)
(* 6. vec3f_copy, find_poison_gas_level, mario_floor_is_slippery.         *)
(* ---------------------------------------------------------------------- *)

Theorem cp_stp : forall m vs t m' vr, Mem.valid_block m bm ->
  eval_funcall function_entry2 ge m (Internal math_util.f_vec3f_copy)
    (Vptr bm (Ptrofs.repr 60) :: vs) t m' vr -> Stp [(60, 12)] m m'.
Proof.
  intros m vs t m' vr V H.
  destruct (ObjGeo.v3c_frame ge math_util.f_vec3f_copy m bm (Ptrofs.repr 60) vs t m' vr (or_intror eq_refl)
              H V ltac:(vm_compute; discriminate)) as (U & _ & P & _).
  split.
  - eapply Mem.unchanged_on_implies; [exact U |].
    intros b z (_ & K) _ (-> & R). change (Ptrofs.unsigned (Ptrofs.repr 60)) with 60 in R.
    exact (K eq_refl 60 12 (or_introl eq_refl) R).
  - intros b i k p Vb. exact (iff_sym (P b i k p Vb)).
Qed.

Theorem gas_stp : forall m vargs t m' vr,
  eval_funcall function_entry2 ge m (Internal SC.f_find_poison_gas_level) vargs t m' vr -> Stp [] m m'.
Proof.
  intros m vargs t m' vr H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_find_poison_gas_level fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ =>
    apply MarioStepSurface.pure_walk in Hx; [subst | exact MathGeomBodies.find_poison_pure_chk] end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
  rewrite MathGeomBodies.blocks_of_env_sc_filler in HF. cbn [Mem.free_list] in HF.
  match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
    destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
  injection HF as <-.
  exact (free_stp _ _ _ _ _ _ _ (alloc_stp [] _ _ _ _ _ HA) (Mem.fresh_block_alloc _ _ _ _ _ HA) F1).
Qed.

Hypothesis Rcl : resolves_to ge mario._mario_get_floor_class mario.f_mario_get_floor_class.

Lemma cls_nc : nc_chk (fn_body mario.f_mario_get_floor_class) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cls_memid : forall m vargs t m' vr,
  eval_funcall function_entry2 ge m (Internal mario.f_mario_get_floor_class) vargs t m' vr -> m' = m.
Proof.
  intros m vargs t m' vr H.
  destruct (ProRows.fc_entry ge m mario.f_mario_get_floor_class _ _ _ _ eq_refl H) as (le & le' & t' & out & _ & X).
  exact (nc_walk _ _ _ _ _ _ _ _ _ X cls_nc).
Qed.

Theorem slip_memid : forall m vargs t m' vr,
  eval_funcall function_entry2 ge m (Internal mario.f_mario_floor_is_slippery) vargs t m' vr -> m' = m.
Proof.
  intros m vargs t m' vr H.
  apply (lw_body_frame ge (fun mm => mm = m) mario.f_mario_floor_is_slippery (fun _ => True)
           (fun _ _ => true) (fun _ _ => false)
           (fun _ a _ => match a with Evar f (Tfunction _ _ _) => Pos.eqb f mario._mario_get_floor_class | _ => false end)
           eq_refl ltac:(vm_compute; reflexivity)
           (fun _ _ _ _ _ _ _ _ _ => I)
           (fun _ _ _ _ _ _ _ _ E => False_ind _ (diff_false_true E))
           ltac:(intros optid a al le m0 t0 le' m0' out Hok _ X ->;
                 destruct a as [| | | | f ty | | | | | | | | |]; try discriminate Hok;
                 destruct ty; try discriminate Hok; apply Pos.eqb_eq in Hok; subst f;
                 destruct (scall_evar_inv2 _ _ _ _ _ _ _ _ _ _ _ _ X (PTree.gempty _ _) eq_refl)
                   as (b & fd & tyargs & tyres & cc' & va & vres & Hs & Hf & _ & _ & Hev);
                 rewrite (find_funct_res _ _ _ _ _ Rcl Hs Hf) in Hev;
                 split; [exact (cls_memid _ _ _ _ _ Hev) | exact I])
           m vargs t m' vr H (fun _ _ => I) eq_refl).
Qed.

(* ---------------------------------------------------------------------- *)
(* 7. f32_find_wall_collision(&m->pos[0], &m->pos[1], &m->pos[2], ..).    *)
(*    Its stores: the local WallCollisionData, and the three pointers.    *)
(* ---------------------------------------------------------------------- *)
Hypothesis Rfw : resolves_to ge SC._find_wall_collisions SC.f_find_wall_collisions.
Hypothesis Rwl : wfl_pinned ge.

Definition XT : list ident := [SC._xPtr; SC._yPtr; SC._zPtr].
Definition wset (id : ident) (_ : expr) : bool := negb (existsb (Pos.eqb id) XT).
Definition wsto (lv _ : expr) : bool :=
  match lv with
  | Efield (Evar x (Tstruct _ _)) _ _ => Pos.eqb x SC._collision
  | Ederef (Etempvar x _) (Tfloat F32 (mk_attr false None)) => existsb (Pos.eqb x) XT
  | _ => false
  end.
Definition wcal (o : option ident) (a : expr) (al : list expr) : bool :=
  match o, a, al with
  | Some t, Evar f (Tfunction [Tpointer _ _] _ _), [Eaddrof (Evar x _) (Tpointer _ _)] =>
      negb (existsb (Pos.eqb t) XT) && Pos.eqb f SC._find_wall_collisions && Pos.eqb x SC._collision
  | _, _, _ => false
  end.
Lemma wall_chk : lw_chk wset wsto wcal (fn_body SC.f_f32_find_wall_collision) = true.
Proof. vm_compute. reflexivity. Qed.

Definition PW (le : temp_env) : Prop :=
  forall x, In x XT -> exists d, le ! x = Some (Vptr bm (Ptrofs.repr d)) /\ (d = 60 \/ d = 64 \/ d = 68).

Lemma pw_set : forall x v le, existsb (Pos.eqb x) XT = false -> PW le -> PW (PTree.set x v le).
Proof.
  intros x v le N P y Hy. rewrite PTree.gso; [exact (P y Hy) |].
  intros ->. assert (T : existsb (Pos.eqb x) XT = true)
    by (apply existsb_exists; exists x; split; [exact Hy | apply Pos.eqb_refl]). congruence.
Qed.

Theorem wall_stp : forall m o r t m' vr, WF m -> Mem.valid_block m bm ->
  eval_funcall function_entry2 ge m (Internal SC.f_f32_find_wall_collision)
    [Vptr bm (Ptrofs.repr 60); Vptr bm (Ptrofs.repr 64); Vptr bm (Ptrofs.repr 68); o; r] t m' vr ->
  Stp [(60, 12)] m m'.
Proof.
  intros m o r t m' vr W V H. inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ =>
    cbn [SC.f_f32_find_wall_collision fn_vars] in Ha; inv Ha end.
  match goal with Ha : alloc_variables _ _ _ [] _ _ |- _ => inv Ha end.
  match goal with A1 : Mem.alloc m 0 _ = (?M1, ?b1) |- _ => rename b1 into bF, A1 into HA, M1 into mA end.
  assert (NF : ~ Mem.valid_block m bF) by exact (Mem.fresh_block_alloc _ _ _ _ _ HA).
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps SC.f_f32_find_wall_collision fn_params] in Hb; injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ ?E ?L _ _ _ _ _ _ |- _ =>
    rename Hx into X0; set (e := E) in *; set (le0 := L) in * end.
  match goal with Hf : Mem.free_list _ _ = Some _ |- _ => rename Hf into HF end.
  assert (He : e ! SC._collision = Some (bF, Tstruct SC._WallCollisionData noattr)) by apply PTree.gss.
  assert (P0 : PW le0).
  { intros x [<- | [<- | [<- | []]]]; subst le0;
      eexists; (split; [repeat first [rewrite PTree.gss; reflexivity
                                     | rewrite PTree.gso by (intros HH; discriminate HH)] | auto]). }
  assert (Q : Stp [(60, 12)] m m2).
  { refine (proj1 (lw_walk ge e (fun mm => Stp [(60, 12)] m mm) PW wset wsto wcal _ _ _
              _ _ _ _ _ _ _ _ X0 eq_refl wall_chk P0 (alloc_stp _ _ _ _ _ _ HA))).
    - (* set *)
      intros id a le mm v Hs P _ _. unfold wset in Hs. apply negb_true_iff in Hs. exact (pw_set _ _ _ Hs P).
    - (* store *)
      intros lv rhs le mm t0 le' mm' out0 Hs P X S.
      apply RA.assign_inv in X as (b & ofs & bf & v2 & v & L & _ & _ & A & _ & _).
      unfold wsto in Hs.
      destruct lv as [| | | | | | lb lty | | | | | lb lf lty | |]; try discriminate Hs.
      + destruct lb as [| | | | | x tx | | | | | | | |]; try discriminate Hs.
        destruct lty as [| | | [] [[] [|]] | | | | |]; try discriminate Hs.
        apply existsb_exists in Hs as (y & Hy & E). apply Pos.eqb_eq in E. subst y.
        destruct (P x Hy) as (d & Lx & Hd).
        inv L. match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
          apply eval_expr_Etempvar_val in Ht; rewrite Lx in Ht; injection Ht as <- <- end.
        cbn [typeof] in A.
        assert (St : Mem.store Mfloat32 mm bm (Ptrofs.unsigned (Ptrofs.repr d)) v = Some mm')
          by (inv A; match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end;
              match goal with Hm : By_value _ = By_value _ |- _ => injection Hm as <- end; assumption).
        replace (Ptrofs.unsigned (Ptrofs.repr d)) with d in St
          by (destruct Hd as [-> | [-> | ->]]; reflexivity).
        refine (st_stp _ _ _ _ _ _ _ S _ St). destruct Hd as [-> | [-> | ->]]; reflexivity.
      + destruct lb as [| | | | x tx | | | | | | | | |]; try discriminate Hs.
        destruct tx as [| | | | | | | sid sa |]; try discriminate Hs. apply Pos.eqb_eq in Hs. subst x.
        destruct (eval_lvalue_Efield_base _ _ _ _ _ _ _ _ _ _ L) as (o0 & Hb).
        inv Hb.
        match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
          [| rewrite He in *; discriminate].
        match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
        match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
          match goal with Hm : access_mode _ = _ |- _ => cbn in Hm; try discriminate Hm end.
        exact (al_stp _ _ _ _ _ _ _ _ _ S NF A).
    - (* the call *)
      intros optid a al le mm t0 le' mm' out0 Hs P X S.
      unfold wcal in Hs.
      repeat match type of Hs with
        | match ?x with _ => _ end = true => destruct x; try discriminate Hs
        end.
      apply andb_true_iff in Hs as (Hs & E3). apply andb_true_iff in Hs as (E1 & E2).
      apply Pos.eqb_eq in E2, E3. subst. apply negb_true_iff in E1.
      apply RA.call_inv in X as (tya & tyr & cc & vf & vargs & fd & vr1 & Hcf & Evf & Eal & Hff & _ & Hcall & -> & _).
      cbn in Hcf. injection Hcf as <- <- <-.
      apply RA.ev_fun in Evf as (bf & Hsf & ->);
        [| subst e; rewrite PTree.gso by (intros HH; discriminate HH); apply PTree.gempty | reflexivity].
      rewrite (find_funct_res _ _ _ _ _ Rfw Hsf Hff) in Hcall.
      split; [| exact (pw_set _ _ _ E1 P)].
      inv Eal. match goal with Hl : eval_exprlist _ _ _ _ [] _ _ |- _ => inv Hl end.
      match goal with Ea : eval_expr _ _ _ _ (Eaddrof _ _) _ |- _ => inv Ea end;
        [| match goal with Hl : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hl end].
      match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end;
        [| rewrite He in *; discriminate].
      match goal with Hx : e ! _ = Some (?l, _) |- _ => rewrite He in Hx; injection Hx as <- _ end.
      match goal with Hc : sem_cast (Vptr _ _) _ _ _ = Some _ |- _ => cbn in Hc; injection Hc as <- end.
      pose proof (stp_wff _ _ _ S W) as Wm.
      assert (NbF : bF <> bm) by (intros ->; exact (NF V)).
      assert (Pt : forall id bp, In id part_ids -> Genv.find_symbol ge id = Some bp ->
                Mem.valid_block mm bp /\ ~ (rblk rl bp \/ bp = bF)).
      { intros id bp Hi Hs. destruct (w_part m id bp W Hi Hs) as (Vb & Nb).
        split; [exact (stp_valid _ _ _ _ S Vb) |]. intros [R | ->]; [exact (Nb R) | exact (NF Vb)]. }
      destruct (fwc_contract ge (fun b => rblk rl b \/ b = bF) mm bF Ptrofs.zero HC Rwl
                  (or_intror eq_refl) ltac:(vm_compute; discriminate)
                  ltac:(intros b Hs;
                        assert (Sb : is_static ge b) by (apply stc_st; exists SC._gNumCalls; split; [left; reflexivity | exact Hs]);
                        split; [left; exact (Hsr b Sb) | intros ->; exact (NF (w_static m bF W Sb))])
                  Pt
                  ltac:(intros hd (id & bp & o0 & Hi & Hs & Hl);
                        destruct (w_part m id bp W Hi Hs) as (Vb & Nb);
                        assert (Hp : part_head ge m hd)
                          by (exists id, bp, o0; split; [exact Hi |]; split; [exact Hs |];
                              cbn [Mem.loadv] in Hl |- *; rewrite <- (stp_nr _ _ _ _ _ _ S Vb Nb); exact Hl);
                        assert (Wm0 : wf_list m (fun b => rblk rl b \/ b = bF) hd)
                          by (apply (wf_weaken m _ _ hd (w_wf m hd W Hp)); intros b Hv N [R | ->];
                              [exact (N R) | exact (NF Hv)]);
                        refine (FfWorld.wf_fwd2 m mm rl (stp_nb _ _ _ S)
                                  (fun ch b z Hv N => stp_nr _ _ _ ch b z S Hv N) _ hd _ Wm0);
                        intros b N R; exact (N (or_introl R)))
                  _ _ _ Hcall) as (_ & _ & _ & (U & Pm) & _).
      apply (stp_ext _ _ _ _ S).
      + eapply Mem.unchanged_on_implies; [exact U |].
        intros b z (Vb & (Ns & _)) Vb'. split; [exact Vb' |].
        intros [(-> & _) | (Hs & _)]; [exact (NF Vb) |].
        apply Ns, stc_st. exists SC._gNumCalls. split; [left; reflexivity | exact Hs].
      + intros b9 i9 k9 p9 Vb. exact (Pm b9 i9 k9 p9 (stp_valid _ _ _ _ S Vb)). }
  (* the local is freed *)
  change (blocks_of_env ge e) with [(bF, 0, sizeof ge (Tstruct SC._WallCollisionData noattr))] in HF.
  cbn [Mem.free_list] in HF.
  match type of HF with match Mem.free ?a ?b ?c ?d with _ => _ end = _ =>
    destruct (Mem.free a b c d) as [m3 |] eqn:F1; [| discriminate HF] end.
  injection HF as <-.
  exact (free_stp _ _ _ _ _ _ _ Q NF F1).
Qed.

End GC.
