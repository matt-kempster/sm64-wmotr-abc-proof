(* FloorSame.v -- find_floor on a memory that reads the partitions and every dynamic block as a ghost with ffw reads them. *)
From Coq Require Import ZArith List Lia Reals.
From compcert Require Import Coqlib Maps AST Integers Floats Values Events Memory Globalenvs Ctypes Cop Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight FloorExec.
From SM64.Proofs.WMotRRequiresA Require OutVals MplatKeep RegRange FfWorld AirMatch FloorLow NvTab BhvStep MarioSplice.
Import ListNotations.
Local Open Scope Z_scope.
Module SC := SM64.Generated.surface_collision.
Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Definition partb (b : block) : Prop := exists id, In id part_ids /\ Genv.find_symbol G id = Some b.
Definition rdb (b : block) : Prop := Ple (Genv.genv_next G) b \/ partb b.
Variable bm : block.
Variables g m : mem.
Hypothesis W : FfWorld.ffw G bm g.
Hypothesis Vg : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block g b.
Hypothesis N : Ple (Mem.nextblock g) (Mem.nextblock m).
Hypothesis A : forall b, Mem.valid_block g b -> rdb b -> forall ch z, Mem.load ch m b z = Mem.load ch g b z.
Definition av (b : block) : Prop := ~ rdb b \/ ~ Mem.valid_block g b.

Lemma ph_g : forall hd, part_head G m hd -> part_head G g hd.
Proof. intros hd (id & bp & o & I & S & L). exists id, bp, o. split; [ exact I | split; [ exact S | ] ]. cbn [Mem.loadv] in *. rewrite <- (A bp (Vg _ _ S) (or_intror (ex_intro _ id (conj I S)))). exact L. Qed.
Lemma fh_g : forall hd, floor_head G m hd -> floor_head G g hd.
Proof. intros hd (id & bp & z & x & I & S & Hz & Hx & L). exists id, bp, z, x. split; [ exact I | split; [ exact S | split; [ exact Hz | split; [ exact Hx | ] ] ] ].
  cbn [Mem.loadv] in *. rewrite <- (A bp (Vg _ _ S) (or_intror (ex_intro _ id (conj I S)))). exact L. Qed.
Lemma dyn : forall hd, part_head G g hd -> dyn_list G g hd.
Proof. destruct W as (_ & (d & F) & _). pose proof (FfWorld.ff_W _ _ _ _ F) as (_ & _ & _ & _ & _ & W6 & _). exact W6. Qed.
Lemma sv : forall hd s, part_head G g hd -> on_list g hd s -> exists b o, s = Vptr b o /\ Mem.valid_block g b /\ Ple (Genv.genv_next G) b.
Proof.
  intros hd s P O. pose proof (proj2 (dyn hd P)) as D. destruct W as (_ & (d & F) & _). pose proof (FfWorld.ff_W _ _ _ _ F) as (_ & _ & _ & W4 & _).
  destruct (W4 hd s P O) as (b & o & -> & V & _). exists b, o. split; [ reflexivity | split; [ exact V | exact (D b o O) ] ].
Qed.
Lemma wl : forall hd, wf_list g (fun b => Plt b (Genv.genv_next G)) hd -> wf_list m av hd /\ forall s, on_list m hd s -> on_list g hd s.
Proof.
  intros hd H. induction H as [| bn on nx Hv Ha Hl H (IH1 & IH2)]; [ split; [ constructor | intros s O; inv O ] | ].
  assert (R : rdb bn) by (left; destruct (plt bn (Genv.genv_next G)) as [P | P]; [ destruct (Ha P) | unfold Plt, Ple in *; lia ]).
  assert (Hl' : Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx) by (cbn [Mem.loadv] in *; rewrite (A bn Hv R); exact Hl).
  split.
  - apply wf_cons with nx; [ exact (Plt_Ple_trans _ _ _ Hv N) | intros [Q | Q]; [ exact (Q R) | exact (Q Hv) ] | exact Hl' | exact IH1 ].
  - intros s O. inv O.
    + apply ol_here. cbn [Mem.loadv] in *. rewrite <- (A bn Hv R). assumption.
    + match goal with X : Mem.loadv Mint32 m _ = Some ?n1, Y : on_list m ?n1 s |- _ => rewrite Hl' in X; injection X as <-; exact (ol_next g bn on nx s Hl (IH2 s Y)) end.
Qed.
Lemma ol_g : forall hd s, part_head G m hd -> on_list m hd s -> part_head G g hd /\ on_list g hd s.
Proof. intros hd s P O. pose proof (ph_g hd P) as P1. split; [ exact P1 | exact (proj2 (wl hd (proj1 (dyn hd P1))) s O) ]. Qed.
Lemma st_rd : forall b, is_static G b -> ~ rdb b.
Proof.
  intros b (id & I & S) [L | (id2 & I2 & S2)]; [ exact (dyn_not_static G b L (ex_intro _ id (conj I S))) | ].
  assert (id <> id2) by (unfold ff_statics, part_ids in *; cbn [In] in I, I2; destruct I as [<- | [<- | [<- | []]]]; destruct I2 as [<- | [<- | []]]; discriminate).
  exact (Genv.global_addresses_distinct G H S S2 eq_refl).
Qed.
Lemma hit_g : forall h, Hit_at G m h -> Hit_at G g h.
Proof.
  intros h (hd & s & xv & zv & F & O & Hh). destruct (ol_g hd s (floor_head_part _ _ _ F) O) as (P1 & O1).
  exists hd, s, xv, zv. split; [ exact (fh_g hd F) | split; [ exact O1 | ] ]. destruct (sv hd s P1 O1) as (b & o & -> & V & L).
  refine (RegRange.hit16_same m g b o xv zv h _ Hh). intros ch q _ _. exact (A b V (or_introl L) ch _).
Qed.
Lemma part_gsv : forall id, In id part_ids -> CensusV2.mem_id id NvTab.gsv = true.
Proof. intros id [<- | [<- | []]]; vm_compute; reflexivity. Qed.
Lemma ol_pv : forall S hd s, NvTab.LC lp m S -> BhvStep.pvok S hd -> on_list m hd s -> BhvStep.pvok S s.
Proof.
  intros S hd s (_ & _ & _ & C) H O. induction O as [bn on s L | bn on nx s L O IH].
  - destruct s; try exact I. exact (C bn _ _ _ H L).
  - apply IH. destruct nx; try exact I. exact (C bn _ _ _ H L).
Qed.
Lemma fl_pv : forall fl, FL G m fl -> BhvStep.pvok (NvTab.PVr lp m) fl.
Proof.
  intros fl [-> | (hd & P & O)]; [ exact I | ]. destruct fl as [| | | | | b o]; try exact I. intros S HS. refine (ol_pv S hd (Vptr b o) HS _ O).
  destruct P as (id & bp & z & J & Sy & L). destruct hd; try exact I. pose proof HS as (C1 & _ & _ & C). exact (C bp z _ _ (C1 id bp (part_gsv id J) Sy) L).
Qed.
Notation evf := (eval_funcall function_entry2 G).
Theorem ff_same : forall xv yv zv bf t m' vr, Mem.valid_block m bf -> av bf -> ~ is_static G bf ->
  evf m (Internal SC.f_find_floor) [xv; yv; zv; Vptr bf Ptrofs.zero] t m' vr ->
  Mem.unchanged_on (fun b z => Mem.valid_block m b /\ ~ is_static G b /\ (b = bf -> ~ 0 <= z < 4)) m m' /\ BhvStep.nvB (NvTab.PVr lp m) m m'
  /\ exists h fl, vr = Vsingle h /\ Mem.load Mint32 m' bf 0 = Some fl /\ HPi (Hit_at G g) (ycast yv) h
     /\ (fl = Vint Int.zero \/ (exists b o, fl = Vptr b o /\ Mem.valid_block g b /\ Ple (Genv.genv_next G) b) /\ Hit_at G g h).
Proof.
  intros xv yv zv bf t m' vr Vb Ab Nb H.
  assert (Vm : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m b) by (intros id b S; exact (Plt_Ple_trans _ _ _ (Vg id b S) N)).
  assert (Pt : forall id bp, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.valid_block m bp /\ ~ av bp).
  { intros id bp I S. split; [ exact (Vm id bp S) | ]. intros [Q | Q]; [ exact (Q (or_intror (ex_intro _ id (conj I S)))) | exact (Q (Vg id bp S)) ]. }
  assert (Wl : forall hd, part_head G m hd -> wf_list m av hd) by (intros hd P; exact (proj1 (wl hd (proj1 (dyn hd (ph_g hd P)))))).
  assert (Sv : forall hd s, part_head G m hd -> on_list m hd s -> exists b o, s = Vptr b o /\ Mem.valid_block g b /\ Ple (Genv.genv_next G) b).
  { intros hd s P O. destruct (ol_g hd s P O) as (P1 & O1). exact (sv hd s P1 O1). }
  assert (Nav : forall b, Mem.valid_block g b -> Ple (Genv.genv_next G) b -> ~ av b) by (intros b V L [Q | Q]; [ exact (Q (or_introl L)) | exact (Q V) ]).
  destruct (ff_value_contract G av (MplatKeep.cenv_G lp H12) (MplatKeep.ffl_pin lp H12) m xv yv zv bf Ptrofs.zero t m' vr Ab Vb
     (fun b S => conj (or_introl (st_rd b S)) (fun E => Nb (eq_ind b (is_static G) S bf E))) Pt Wl H) as (fl & Hfl & L & (U1 & U2) & _ & _).
  destruct (ff_pair G (MplatKeep.cenv_G lp H12) (MplatKeep.ffl_pin lp H12) m xv yv zv bf Ptrofs.zero t m' vr Vb (fun id b _ S => Vm id b S)
     ltac:(intros id bp I S; destruct (Pt id bp I S) as (V & Q); split; [ exact V | split; [ intros Q2; exact (Q (or_introl (st_rd bp Q2))) | intros ->; exact (Q Ab) ] ])
     ltac:(intros hd P; refine (wf_list_mono _ _ _ hd _ (Wl hd P)); intros b [Q | ->]; [ exact (or_introl (st_rd b Q)) | exact Ab ])
     ltac:(intros hd s P O; destruct (Sv hd s P O) as (b & o & -> & V & Q); exists b, o; split; [ reflexivity | split; [ exact (Plt_Ple_trans _ _ _ V N) | split; [ exact (dyn_not_static G b Q) | intros ->; exact (Nav _ V Q Ab) ] ] ])
     (fun id b I S E => Nb (eq_ind b (is_static G) (ex_intro _ id (conj I S)) bf E)) H) as (h & -> & HP & Pr).
  assert (L1 : Mem.load Mint32 m' bf 0 = Some fl).
  { cbn [Mem.loadv] in L. change (Ptrofs.unsigned Ptrofs.zero) with 0 in L. rewrite L. destruct Hfl as [-> | (hd & P & O)]; [ reflexivity | ]. destruct (Sv hd fl P O) as (b & o & -> & _). reflexivity. }
  assert (K : Mem.unchanged_on (fun b z => Mem.valid_block m b /\ ~ is_static G b /\ (b = bf -> ~ 0 <= z < 4)) m m').
  { refine (Mem.unchanged_on_implies _ _ _ _ U1 _). intros b z (V & Q1 & Q2) _. split; [ exact V | ]. intros [(-> & R) | (id & sz & I & S & _)].
    - change (Ptrofs.unsigned Ptrofs.zero) with 0 in R. exact (Q2 eq_refl ltac:(lia)).
    - apply Q1. exists id. split; [ cbn in I |- *; destruct I as [E | [E | [E | []]]]; inv E; auto | exact S ]. }
  split; [ exact K | split ].
  - split; [ intros b o k p V; split; [ exact (proj2 (U2 b o k p V)) | exact (proj1 (U2 b o k p V)) ] | ]. intros b o V R D.
    destruct (peq b bf) as [-> | Nbf]; [ | exact (proj2 (OutVals.ff_out lp H12 (NvTab.PVr lp m) bf _ m _ _ _ _ _ _ H) b o Nbf V R D) ].
    destruct (zle 0 o) as [L0 | L0]; [ destruct (zlt o 4) as [L4 | L4] | ]; [ | exfalso; apply D; refine (Mem.unchanged_on_contents _ _ _ K _ _ _ _);
       [ split; [ exact V | split; [ exact Nb | intros _; lia ] ] | exact (proj2 (U2 _ _ _ _ V) R) ] .. ].
    assert (Vf : fl <> Vundef) by (destruct Hfl as [-> | (hd & P & O)]; [ discriminate | destruct (Sv hd fl P O) as (b & q & -> & _); discriminate ]).
    pose proof (eq_sym (Mem.load_result _ _ _ _ _ L1)) as Dv. change (size_chunk_nat Mint32) with 4%nat in Dv. cbn [Mem.getN] in Dv.
    refine (MarioSplice.dv_bytes (NvTab.PVr lp m) _ _ _ _ fl Dv Vf (fl_pv fl Hfl) _ _).
    assert (C : o = 0 \/ o = 0 + 1 \/ o = 0 + 1 + 1 \/ o = 0 + 1 + 1 + 1) by lia. cbn [In]. destruct C as [-> | [-> | [-> | ->]]]; auto.
  - exists h, fl. split; [ reflexivity | split; [ exact L1 | split; [ exact (HPi_mono _ _ _ _ hit_g HP) | ] ] ].
    destruct Hfl as [-> | (hd & P & O)]; [ left; reflexivity | right ]. destruct (Sv hd fl P O) as (b & o & -> & V & Q). split; [ exists b, o; auto | ].
    destruct (Pr _ L) as [[E | E] | (hd1 & F1 & O1 & Hh)]; [ discriminate E | discriminate E | ]. apply hit_g. exists hd1, (Vptr b o), (ycast xv), (ycast zv). auto.
Qed.
(* the heights: finite, at the death plane or above *)
Lemma hit_low : forall h, Hit_at G g h -> Flocq.IEEE754.Binary.is_finite 24 128 h = true /\ (Rabs (Flocq.IEEE754.Binary.B2R 24 128 h) <= 16384)%R /\ (-8192 <= Flocq.IEEE754.Binary.B2R 24 128 h)%R.
Proof. intros h Hh. destruct (FfWorld.ffw_floor G bm g W h Hh) as (F & R & L). split; [ exact F | split; [ exact R | exact (FloorLow.wmotr_floor_dp _ L) ] ]. Qed.
End S.
