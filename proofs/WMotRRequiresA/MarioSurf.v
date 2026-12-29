(* ======================================================================= *)
(* MarioSurf.v -- the two surface clauses of ObjWorld.ow_core and m->floor  *)
(* after Mario's action, from the lists' *)
(* frame HoldSame.SF: a surface on a list after was on it before with the   *)
(* same cells, the slot it names is in ring 9 (HoldFrame.S1), so not his.   *)
(*   surf_rest   surf_obj_ok and cls_surf_at at m'                          *)
(*   floor_rest  msurf_ok from the frame world at m'                        *)
(*   mario_row   row 4 of the slot table: his oPosY kept, his hitbox from   *)
(*               the frame world at m'                                      *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Clight Memory Globalenvs.
From SM64.Generated Require object_list_processor surface_load behavior_data level_update.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require Import LidHold.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvVM PollKeep LidHold HoldFrame HoldSame SurfSo PoolData FfWorld.
From SM64.Proofs.WMotRRequiresA Require Import MarioSplice.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.
Set Default Timeout 120.
Ltac ks := unfold ObjWorld.O_BHV, ObjWorld.O_CMD, ObjWorld.O_SIDX, ObjWorld.O_STK, ObjWorld.O_ACTION, ObjWorld.O_HSCOUNT, ObjWorld.O_BP2, ObjWorld.O_FLAGS, ObjWorld.OSZ,
  O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, HITBOX_H_OFF, ObjWorld.O_OFLAGS, ObjWorld.O_INTSTAT, RAW_OFF in *; cbn [size_chunk] in *; lia.

Section SURF.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (pool la : block) (k0 : Z).

Lemma sw_in : forall P no m f v l s, ObjWorld.swalk P no m f v = Some l -> In s l -> on_list m v s.
Proof.
  intros P no m f. induction f as [ | f IH ]; intros v l s H I; [ discriminate H | ]. cbn [ObjWorld.swalk] in H.
  destruct v as [ | i | | | | b o ]; try discriminate H.
  - destruct (Int.eq i Int.zero); [ injection H as <-; destruct I | discriminate H ].
  - destruct (Pos.eqb b P && ObjWorld.in_np no (u o)); [ | discriminate H ]. rewrite !ObjWorld.CM.load_eq in H.
    destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_SURF)))) as [s1|] eqn:L1; [ | discriminate H ].
    destruct (Mem.load Mint32 m b (u (Ptrofs.add o (Ptrofs.repr SN_NEXT)))) as [nx|] eqn:L2; [ | discriminate H ].
    destruct (ObjWorld.swalk P no m f nx) as [l1|] eqn:E; [ | discriminate H ]. injection H as <-.
    destruct I as [<- | I]; [ exact (ol_here m b o s1 L1) | exact (ol_next m b o nx s L2 (IH nx l1 s E I)) ].
Qed.

Section TWO.
Variables m0 m' : mem.
Hypothesis Sf : HoldSame.SF lp m0 m'.
Hypothesis So' : SurfSo.SO lp m'.
Hypothesis O0 : ObjWorld.surf_obj_ok G pool m0.
Hypothesis C0 : ObjWorld.cls_surf_at G pool m0 m0.
Hypothesis S1 : HoldFrame.S1 lp pool la m0.
Hypothesis N9 : forall rs k, ObjWorld.rings m0 pool la = Some rs -> In k (nth 9 rs []) -> k <> k0.
Hypothesis Kp : forall id b ch z, In id [surface_load._sSurfacePool; surface_load._sSurfaceNodePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition] ->
  Genv.find_symbol G id = Some b -> Mem.load ch m' b z = Mem.load ch m0 b z.
Hypothesis Ko : forall k d ch, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> 0 <= d -> d + size_chunk ch <= 608 -> d + size_chunk ch <= 308 \/ 312 <= d ->
  Mem.load ch m' pool (k * ObjWorld.OSZ + d) = Mem.load ch m0 pool (k * ObjWorld.OSZ + d).

Lemma sp_o : forall k, 0 <= k < ObjWorld.NSLOT -> k <> k0 -> ObjWorld.sp_vm G pool m0 k -> ObjWorld.sp_vm G pool m' k.
Proof.
  intros k R N (st & Is & Ss & V). exists st. split; [ exact Is | split; [ exact Ss | ] ]. destruct V as ((b & Hs & L1) & L2 & F). pose proof (PollKeep.vm_depth st Is) as Dp.
  split; [ exists b; rewrite (Ko k _ _ R N) by (ks); exact (conj Hs L1)
         | split; [ rewrite (Ko k _ _ R N) by (ks); exact L2 | ] ].
  intros n f Hn. pose proof (F n f Hn) as Fn. assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
  unfold ObjWorld.stk_cell in *. rewrite <- Z.add_assoc in *. rewrite (Ko k _ _ R N) by (ks). exact Fn.
Qed.

Lemma kpart : forall id bp z, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m' bp z = Mem.load Mint32 m0 bp z.
Proof. intros id bp z I S. apply (Kp id bp Mint32 z); [ | exact S ]. destruct I as [<- | [<- | []]]; [ right; right; left; reflexivity | right; right; right; left; reflexivity ]. Qed.

(* a listed surface after: listed before; the cell that names its object, and that slot is not his *)
Lemma s_bk : forall P no so id bp z hd l o, Ple (Genv.genv_next G) P ->
  ObjWorld.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m0 -> ObjWorld.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m0 ->
  In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m0 bp z = Some hd -> ObjWorld.swalk P no m' ObjWorld.SFUEL hd = Some l -> In (Vptr P o) l ->
  (exists l0, ObjWorld.swalk P no m0 ObjWorld.SFUEL hd = Some l0 /\ In (Vptr P o) l0)
  /\ (ObjWorld.in_sp so (u o) = true -> Mem.load Mint32 m' P (u o + ObjWorld.S_OBJ) = Mem.load Mint32 m0 P (u o + ObjWorld.S_OBJ)
      /\ forall k, 0 <= k < ObjWorld.NSLOT -> Mem.load Mint32 m0 P (u o + ObjWorld.S_OBJ) = Some (ObjWorld.slot_v pool k) -> k <> k0).
Proof.
  intros P no so id bp z hd l o Np Gs Gn I S L W Is.
  pose proof (sw_in P no m' _ hd l _ W Is) as On. rewrite <- (kpart id bp z I S) in L.
  destruct (HoldSame.sf_t _ _ _ Sf id bp z hd _ I S L On) as (L0 & On0).
  destruct O0 as (P1 & no1 & so1 & _ & Gs1 & Gn1 & _ & W0).
  assert (E : P1 = P /\ no1 = no /\ so1 = so).
  { destruct Gs as (b1 & X1 & Y1), Gs1 as (b2 & X2 & Y2), Gn as (b3 & X3 & Y3), Gn1 as (b4 & X4 & Y4).
    rewrite X1 in X2. injection X2 as <-. rewrite X3 in X4. injection X4 as <-. rewrite Y1 in Y2. injection Y2 as <- <-. rewrite Y3 in Y4. injection Y4 as <-. auto. }
  destruct E as (-> & -> & ->). destruct (W0 id bp z hd I S L0) as (l0 & Wl & _). pose proof (ObjWorld.swalk_on_list P no m0 hd _ On0 _ l0 Wl) as I0.
  split; [ exists l0; exact (conj Wl I0) | ]. intros Sp.
  assert (Sm : u o + 48 <= Ptrofs.max_unsigned).
  { unfold ObjWorld.in_sp, ObjWorld.in_slot in Sp. rewrite !andb_true_iff, !Z.leb_le in Sp. unfold ObjWorld.SURF_SZ in Sp. lia. }
  pose proof (Ptrofs.unsigned_range o) as Ro.
  assert (Ad : forall d, 0 <= d < 48 -> u (Ptrofs.add o (Ptrofs.repr d)) = u o + d) by (intros d D; apply ObjWorld.uadd_small; lia).
  assert (Pt : on_part G m' (Vptr P o) -> Mem.load Mint32 m' P (u o + 44) = Mem.load Mint32 m0 P (u o + 44) /\ on_part G m0 (Vptr P o)).
  { intros Op. destruct (HoldSame.sf_s _ _ _ Sf _ Op) as (Op0 & P2 & o2 & E & K). injection E as <- <-. split; [ | exact Op0 ].
    pose proof (K Mint32 44 ltac:(lia) ltac:(cbn [size_chunk]; lia)) as X. cbn [Mem.loadv] in X. rewrite (Ad 44 ltac:(lia)) in X. exact X. }
  assert (Zb : 0 <= z <= Ptrofs.max_unsigned) by (apply (proj1 C0 id bp z I S); rewrite L0; discriminate).
  destruct Pt as (E & Op0).
  { exists hd. split; [ | exact On ]. exists id, bp, (Ptrofs.repr z). split; [ exact I | split; [ exact S | ] ]. cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by exact Zb. exact L. }
  change ObjWorld.S_OBJ with 44. split; [ exact E | ]. intros k R Lk ->.
  assert (Sj : LidHold.sobj m0 (Vptr P o) = Some (ObjWorld.slot_v pool k0)) by (cbn [LidHold.sobj Mem.loadv]; rewrite (Ad 44 ltac:(lia)); exact Lk).
  destruct (S1 _ _ Op0 Sj) as [X | (j & Rj & Ej & (rs & Vr & Ij) & _)]; [ discriminate X | ].
  apply (N9 rs j Vr Ij). symmetry. exact (ObjWorld.slot_v_inj pool k0 j R Rj Ej).
Qed.

Theorem surf_rest : ObjWorld.surf_obj_ok G pool m' /\ ObjWorld.cls_surf_at G pool m' m'.
Proof.
  destruct O0 as (P & no & so & Np & Gs & Gn & LY & W0).
  assert (Gk : forall id v, In id [surface_load._sSurfacePool; surface_load._sSurfaceNodePool] -> ObjWorld.gcell G id Mint32 v m' <-> ObjWorld.gcell G id Mint32 v m0).
  { intros id v I. assert (I' : In id [surface_load._sSurfacePool; surface_load._sSurfaceNodePool; surface_load._gStaticSurfacePartition; surface_load._gDynamicSurfacePartition])
      by (destruct I as [<- | [<- | []]]; [ left; reflexivity | right; left; reflexivity ]).
    split; intros (b & S & L); exists b; (split; [ exact S | ]); [ rewrite <- (Kp id b Mint32 0 I' S) | rewrite (Kp id b Mint32 0 I' S) ]; exact L. }
  split.
  - exists P, no, so. split; [ exact Np | split; [ apply Gk; [ left; reflexivity | exact Gs ] | split; [ apply Gk; [ right; left; reflexivity | exact Gn ] | split; [ exact LY | ] ] ] ].
    intros id bp z hd I S L. pose proof L as L0. rewrite (kpart id bp z I S) in L0.
    destruct So' as (P1 & no1 & so1 & _ & Gs1 & Gn1 & _ & W1).
    apply (Gk _ _ (or_introl eq_refl)) in Gs1. apply (Gk _ _ (or_intror (or_introl eq_refl))) in Gn1.
    assert (E : P1 = P /\ no1 = no /\ so1 = so).
    { destruct Gs as (b1 & X1 & Y1), Gs1 as (b2 & X2 & Y2), Gn as (b3 & X3 & Y3), Gn1 as (b4 & X4 & Y4).
      rewrite X1 in X2. injection X2 as <-. rewrite X3 in X4. injection X4 as <-. rewrite Y1 in Y2. injection Y2 as <- <-. rewrite Y3 in Y4. injection Y4 as <-. auto. }
    destruct E as (-> & -> & ->). destruct (W1 id bp z hd I S L) as (l & Wl & Fl). exists l. split; [ exact Wl | ].
    apply Forall_forall. intros s Is. destruct (proj1 (Forall_forall _ _) Fl s Is) as (o & -> & Sp & _).
    destruct (s_bk P no so id bp z hd l o Np Gs Gn I S L0 Wl Is) as ((l0 & Wl0 & I0) & Q). destruct (Q Sp) as (E & Nk).
    destruct (W0 id bp z hd I S L0) as (l1 & Wl1 & Fl1). rewrite Wl0 in Wl1. injection Wl1 as <-.
    destruct (proj1 (Forall_forall _ _) Fl1 _ I0) as (o1 & Eo & _ & Ob). injection Eo as <-.
    exists o. split; [ reflexivity | split; [ exact Sp | ] ]. rewrite E. destruct Ob as [Ob | (k & R & Lk & A)]; [ left; exact Ob | right ].
    exists k. split; [ exact R | split; [ exact Lk | ] ]. intros j Ij. rewrite <- Z.add_assoc.
    rewrite (Ko k _ _ R (Nk k R Lk)); [ rewrite Z.add_assoc; exact (A j Ij) | .. ];
      unfold ObjWorld.ANGV in Ij; cbn [In] in Ij; unfold RAW_OFF; cbn [size_chunk]; repeat (destruct Ij as [<- | Ij]; [ lia | ]); destruct Ij.
  - split.
    + intros id bp z I S L. apply (proj1 C0 id bp z I S). rewrite <- (kpart id bp z I S). exact L.
    + intros P1 no1 so1 id bp z hd l o k Np1 Gs1 Gn1 I S L Wl Is Sp R Lk.
      apply (Gk _ _ (or_introl eq_refl)) in Gs1. apply (Gk _ _ (or_intror (or_introl eq_refl))) in Gn1. rewrite (kpart id bp z I S) in L.
      destruct (s_bk P1 no1 so1 id bp z hd l o Np1 Gs1 Gn1 I S L Wl Is) as ((l0 & Wl0 & I0) & Q). destruct (Q Sp) as (E & Nk).
      rewrite E in Lk. apply (sp_o k R (Nk k R Lk)). exact (proj2 C0 P1 no1 so1 id bp z hd l0 o k Np1 Gs1 Gn1 I S L Wl0 I0 Sp R Lk).
Qed.
End TWO.

(* m': where the frame world is known; x: the same but some of his own raw words and his script's cells *)
Section ONE.
Variables (bm : block) (m' x : mem).
Hypothesis Fw : FfWorld.ffw G bm m'.
Hypothesis Kb : forall ch z, Mem.load ch x bm z = Mem.load ch m' bm z.
Hypothesis Kx : forall id b ch z, id <> object_list_processor._gObjectPool -> Genv.find_symbol G id = Some b -> Mem.load ch x b z = Mem.load ch m' b z.

Theorem floor_rest : ObjWorld.surf_obj_ok G pool x -> ObjWorld.msurf_ok G bm x.
Proof.
  intros (P & no & so & _ & (b1 & S1 & L1) & _ & (_ & Lay) & _) z v I Lv. destruct I as [<- | []]. rewrite Kb in Lv.
  pose proof L1 as L1'. rewrite (Kx surface_load._sSurfacePool b1 Mint32 0 ltac:(discriminate) S1) in L1'.
  destruct Fw as (_ & (d & F) & _). pose proof (FfWorld.ff_Lf _ _ _ _ F) as Lf. change FfWorld.FFW_FLOOR with 104 in Lf. change FLOOR_OFF with 104 in Lv. rewrite Lf in Lv. injection Lv as <-.
  destruct (FfWorld.ff_Wf _ _ _ _ F) as [(b & o & E & _) | E]; [ right | left; exact E ]. exists b, o. split; [ exact E | ].
  intros P1 so1 (b2 & S2 & L2). rewrite S1 in S2. injection S2 as <-. rewrite L1 in L2. injection L2 as <- <-.
  destruct (FfWorld.ff_Slot _ _ _ _ F b1 P so b o S1 L1') as (-> & i & Ri & Eo); [ change PoolData.PD_FLOOR with 104; rewrite Lf, E; reflexivity | right ].
  unfold ObjWorld.in_sp, ObjWorld.in_slot. unfold PoolData.SURFS in Ri. change ObjWorld.SP_SPAN with (2300 * 48) in *. unfold ObjWorld.SURF_SZ. rewrite Eo.
  rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt, Z.eqb_eq. split; [ split; [ lia | ] | lia ].
  replace (u so + 48 * i - u so) with (i * 48) by lia. apply Z.mod_mul. lia.
Qed.

(* his own row of the slot table *)
Theorem mario_row : 0 <= k0 < ObjWorld.NSLOT -> Mem.load Mint32 m' bm MARIOOBJ_OFF = Some (Vptr pool (Ptrofs.repr (k0 * ObjWorld.OSZ))) ->
  Mem.load Mfloat32 x pool (k0 * ObjWorld.OSZ + HITBOX_DOWN_OFF) = Mem.load Mfloat32 m' pool (k0 * ObjWorld.OSZ + HITBOX_DOWN_OFF) ->
  Mem.load Mfloat32 x pool (k0 * ObjWorld.OSZ + HITBOX_H_OFF) = Mem.load Mfloat32 m' pool (k0 * ObjWorld.OSZ + HITBOX_H_OFF) ->
  (exists y, Mem.load Mfloat32 x pool (k0 * ObjWorld.OSZ + O_POSY) = Some (Vsingle y) /\ Yok y) ->
  forall o, ObjWorld.my_chk o (ObjWorld.rd_cells x pool (k0 * ObjWorld.OSZ) ObjWorld.my_cells) = true.
Proof.
  intros Rk Lo Kd Kh (y & Ly & Y1 & Y2 & Y3) o.
  destruct Fw as (_ & (d & F) & _). pose proof (FfWorld.ff_Lo _ _ _ _ F) as Lo1. change FfWorld.FFW_OBJ with MARIOOBJ_OFF in Lo1. rewrite Lo in Lo1. injection Lo1 as Eb Eo.
  pose proof (FfWorld.ff_HD _ _ _ _ F) as HD. destruct (FfWorld.ff_HH _ _ _ _ F) as (h & HH & Hv). rewrite <- Eb, <- Eo in HD, HH.
  assert (U : u (Ptrofs.repr (k0 * ObjWorld.OSZ)) = k0 * ObjWorld.OSZ) by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; unfold ObjWorld.NSLOT, ObjWorld.OSZ in *; lia).
  rewrite U in HD, HH. change FfWorld.FFW_HD with HITBOX_DOWN_OFF in HD. change FfWorld.FFW_HH with HITBOX_H_OFF in HH.
  unfold ObjWorld.rd_cells, ObjWorld.my_cells. cbn [map fst snd]. rewrite !ObjWorld.CM.load_eq, Ly, Kd, Kh, HD, HH.
  unfold ObjWorld.my_chk. rewrite Y1, Y2, Y3. destruct Hv as [-> | ->]; vm_compute; reflexivity.
Qed.
End ONE.
End SURF.
