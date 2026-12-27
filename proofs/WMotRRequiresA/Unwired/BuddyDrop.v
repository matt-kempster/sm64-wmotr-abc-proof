(* ======================================================================= *)
(* BuddyDrop.v -- the cannon buddy's script word 6, DROP_TO_FLOOR: the       *)
(* height find_floor_height returns at his place.                            *)
(*   dpw         the static floors, from FfWorld.ffw: the death plane is     *)
(*               under every cell, no static floor is intangible, every hit   *)
(*               is at -11000 or higher                                      *)
(*   drop_real   200 above his level position a floor is found, and it is    *)
(*               at -2738 (BuddyGeo.top)                                     *)
(* Not used by a capstone yet.                                               *)
(* ======================================================================= *)
From Coq Require Import ZArith Reals Lra Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera mario surface_collision.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing FloorList FloorHeight FfComplete FpuValue.
From SM64.Proofs.WMotRRequiresA Require MplatKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfRead.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView BuddyRange BuddyPlace BuddyReal BuddyFeet BuddyStand.
From SM64.Proofs.WMotRRequiresA Require BhvStep.
Import ListNotations.
Local Open Scope Z_scope.
Module SC := surface_collision.
Local Notation F32 := (Binary.is_finite 24 128).
Local Notation R2 := (Binary.B2R 24 128).

Record dpw (ge : genv) (m : mem) : Prop := {
  dw_dp : dp_lists ge m;
  dw_ty : forall hd b o, floor_head ge m hd -> on_list m hd (Vptr b o) -> exists ty, Mem.load Mint16signed m b (Ptrofs.unsigned o) = Some (Vint ty) /\ Int.signed ty <> 18;
  dw_lo : forall h, Hit_at ge m h -> Float32.cmp Cgt c11000 h = false }.
Lemma dm_ffh : (prog_defmap SC.prog) ! SC._find_floor = Some (Gfun (Internal SC.f_find_floor)). Proof. vm_compute. reflexivity. Qed.
Lemma ycs : ycast (Vsingle (fi 3684)) = Vint (Int.repr 3684) /\ ycast (Vsingle (fi 4660)) = Vint (Int.repr 4660)
  /\ ycast (Vsingle (Float32.add f_hi BhvStep.c200)) = Vint (Int.repr (-2512)).
Proof. vm_compute. auto. Qed.

Section DROP.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Notation evf := (eval_funcall function_entry2 G).
Let HC : cenv_has G := MplatKeep.cenv_G lp H12.
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := Hcs lp H12.
Variables pool la bco gmo bms bmp : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Context {PL : Prop}.
Hypothesis E : entq (PL := PL) lp pool la bco gmo bms bmp m0 k0 v0 b0 rs.
Notation WB := (WB lp pool bms k0).
Hypothesis DW : dpw G m0.

(* the static floors, in every later memory of the run *)
Lemma dpw_fr : forall m, fr WB m0 m -> dpw G m.
Proof.
  intros m F. destruct DW as [D1 D2 D3].
  destruct (k_surf lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m F) as (P & KP & H).
  destruct (sfs lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E) as (P1 & NS & _ & K).
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b S; eapply gv; eassumption).
  assert (FB : forall hd, floor_head G m hd -> floor_head G m0 hd /\ forall s, on_list m hd s -> on_list m0 hd s /\ exists os, s = Vptr P os /\ Mem.valid_block m0 P).
  { intros hd (id & bp & zz & xx & I & S & Rz & Rx & L). destruct (H id bp _ hd I S L) as (L0 & Hs). split; [ exists id, bp, zz, xx; auto 10 | exact Hs ]. }
  constructor.
  - apply (dp_lists_keep G m0 m (fun b => exists z, WB b z)); [ | | | | exact D1 ].
    + intros ch b z V N. apply (fr_load _ m0 m ch b z F V). intros i _ W. exact (N (ex_intro _ i W)).
    + intros bp S (z & W). exact (wb_gl lp pool bms Hp Hms k0 _ bp z S ltac:(vm_compute; reflexivity) W).
    + intros hd (id & bp & o & I & S & L). apply (proj1 (K m0 (fr_refl _ _) id bp _ hd I S L)). intros (z & W). destruct (wb_sym lp pool bms Hp Hms k0 _ _ W) as (id' & S'); exact (NS _ S').
    + intros hd b o (id & bp & o1 & I & S & L) O (z & W). destruct (proj2 (K m0 (fr_refl _ _) id bp _ hd I S L) _ O) as (o' & Eq & _). injection Eq as -> _.
      destruct (wb_sym lp pool bms Hp Hms k0 _ _ W) as (id' & S'); exact (NS _ S').
  - intros hd b o Fh O. destruct (FB hd Fh) as (Fh0 & Hs). destruct (Hs _ O) as (O0 & os & Eq & V). injection Eq as -> ->.
    destruct (D2 hd _ _ Fh0 O0) as (ty & L & N). exists ty. split; [ rewrite KP by exact V; exact L | exact N ].
  - intros h (hd & s & xv & zv & Fh & O & Hh & X1 & X2). destruct (FB hd Fh) as (Fh0 & Hs). destruct (Hs _ O) as (O0 & os & Eq & V).
    apply D3. exists hd, s, xv, zv. split; [ exact Fh0 | split; [ exact O0 | split; [ | auto ] ] ]. subst s.
    unfold ffl_hit in *. cbn [Mem.loadv] in *. repeat (match type of Hh with exists _, _ => destruct Hh as [? Hh] end).
    destruct Hh as (Eh & Hh). injection Eh as <- <-. rewrite !(fun ch z => KP ch z V) in Hh.
    repeat (match goal with |- exists _, _ => eexists end). split; [ reflexivity | exact Hh ].
Qed.

Theorem drop_real : forall m t m' h, fr WB m0 m ->
  evf m (Internal SC.f_find_floor_height) [Vsingle (fi 3684); Vsingle (Float32.add f_hi BhvStep.c200); Vsingle (fi 4660)] t m' (Vsingle h) ->
  h = BuddyRange.f_flr0.
Proof.
  intros m t m' h F H.
  pose (Q := fun (v : val) (_ : mem) => forall h, v = Vsingle h -> h = BuddyRange.f_flr0).
  enough (Q (Vsingle h) m') as X by exact (X h eq_refl).
  refine (fn_wpv G SC.f_find_floor_height _ m t m' _ Q H _). clear H h.
  intros e m1 Al. unfold SC.f_find_floor_height in Al |- *. cbn [fn_vars fn_body fn_params fn_return] in Al |- *. inv Al.
  match goal with X : alloc_variables _ _ _ [] _ _ |- _ => inv X end. match goal with X : Mem.alloc m 0 _ = (?mm, ?bb) |- _ => rename X into A; rename bb into db; rename mm into m1 end.
  pose proof (Mem.fresh_block_alloc _ _ _ _ _ A) as Nv.
  assert (N0 : ~ Mem.valid_block m0 db) by (intros V; apply Nv; exact (fr_valid _ _ _ _ F V)).
  assert (F1 : fr WB m0 m1) by (eapply fr_trans; [ exact F | eapply fr_alloc; exact A ]).
  assert (Vs : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b) by (intros id b S; eapply gv; eassumption).
  assert (Ng : forall id b, Genv.find_symbol G id = Some b -> b <> db) by (intros id b S ->; exact (N0 (Vs _ _ S))).
  assert (Ff : is_fn G SC._find_floor SC.f_find_floor) by exact (is_fn_of lp _ _ _ (linked12_LO_surf lp H12) dm_ffh).
  match goal with |- wp _ _ _ ?q _ _ => set (Post := q) end. evs. stp. stp. stp. repeat first [ pcast | o1 | progress evs ]. callee Ff m2 EV.
  destruct (dpw_fr m1 F1) as [D1 D2 D3]. destruct ycs as (Yx & Yz & Yy).
  destruct (sfs lp pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E) as (P1 & NS & KP1 & K).
  assert (Old : exists id bp z hd s, In id part_ids /\ Genv.find_symbol G id = Some bp /\ Mem.load Mint32 m0 bp z = Some hd /\ on_list m0 hd s).
  { destruct (dw_dp _ _ DW 0 0 ltac:(lia) ltac:(lia)) as (bp & hd & S & L & (s & O & _) & _). cbn [Mem.loadv] in L.
    exists SC._gStaticSurfacePartition, bp. do 3 eexists. split; [ left; reflexivity | split; [ exact S | split; [ exact L | exact O ] ] ]. }
  assert (NP : db <> P1).
  { intros ->. destruct Old as (id & bp & z & hd & s & I & S & L & O). destruct (proj2 (K m0 (fr_refl _ _) id bp z hd I S L) s O) as (o & _ & V). exact (N0 V). }
  assert (Fl : forall hd, floor_head G m1 hd -> exists id bp z, In id part_ids /\ Genv.find_symbol G id = Some bp /\ Mem.load Mint32 m1 bp z = Some hd).
  { intros hd (id & bp & zz & xx & I & S & _ & _ & L). cbn [Mem.loadv] in L. exists id, bp. eexists. split; [ exact I | split; [ exact S | exact L ] ]. }
  assert (Wf : forall hd, floor_head G m1 hd -> wf_list m1 (fun b => b = db) hd).
  { intros hd Fh. destruct (Fl hd Fh) as (id & bp & z & I & S & L). exact (proj1 (K m1 F1 id bp z hd I S L) _ (fun X => NP (eq_sym X))). }
  assert (Sf : forall hd b o, floor_head G m1 hd -> on_list m1 hd (Vptr b o) -> Mem.valid_block m1 b /\ b <> db
    /\ exists ty, Mem.load Mint16signed m1 b (Ptrofs.unsigned o) = Some (Vint ty) /\ Int.signed ty <> 18).
  { intros hd b1 o Fh O. destruct (Fl hd Fh) as (id & bp & z & I & S & L). destruct (proj2 (K m1 F1 id bp z hd I S L) _ O) as (o' & Eq & V). injection Eq as -> ->.
    split; [ exact (fr_valid _ _ _ _ F1 V) | split; [ exact (fun X => NP (eq_sym X)) | exact (D2 hd _ _ Fh O) ] ]. }
  assert (Cm : exists fl, Mem.loadv Mint32 m2 (Vptr db Ptrofs.zero) = Some fl /\ fl <> Vint Int.zero).
  { eapply (ff_complete G HC (MplatKeep.ffl_pin lp H12) m1); [ exact Yx | exact Yy | exact Yz | vm_compute; split; reflexivity | vm_compute; split; discriminate | vm_compute; split; reflexivity
      | exact (Mem.valid_new_block _ _ _ _ _ A) | intros id b _ S; exact (conj (fr_valid _ _ _ _ F1 (Vs _ _ S)) (Ng _ _ S)) | exact D1 | intros bp S; exact (Ng _ _ S) | exact Wf | exact Sf | exact D3 | exact EV ]. }
  destruct Cm as (fl & Lfl & Nfl).
  destruct (ff_core lp H12 pool la bco gmo bms bmp Hp Hms m0 k0 v0 b0 rs E m1 _ db _ m2 _ F1 (ex_intro _ _ (conj Yy (or_intror (or_introl eq_refl)))) (Mem.valid_new_block _ _ _ _ _ A) (fun id b _ S => Ng _ _ S) (or_intror (conj N0 Old)) EV)
    as (_ & h & -> & [Ln | (P & o & nx & nz & _ & _ & _ & _ & R)]).
  { exfalso. cbn [Mem.loadv] in Lfl. change (Ptrofs.unsigned Ptrofs.zero) with 0 in Lfl. rewrite Ln in Lfl. injection Lfl as <-. exact (Nfl eq_refl). }
  evs. stp. evs. stp. evs. unfold Post, retQ. evs.
  intros v1 Ev. change (Some (Vsingle h) = Some v1) in Ev. injection Ev as <-. intros mf _ h' Eh. injection Eh as <-. exact R.
Qed.
End DROP.
