(* spine-root: GOAL-2 coverage -- a real entry leaves old castle data in the object slots that no list holds; obj_w holds whatever that data is. *)
(* clear_objects (object_list_processor.c) resets only a slot's header.gfx, its free-list link and activeFlags.
   refs_ok: what obj_w still asks, that nothing it follows leads to such a slot.  True of a real entry:
     rf_surf  clear_objects empties the dynamic partition (gTimeStopState is 0), alloc_surface sets object = NULL;
     rf_form  no bhvCoinFormationSpawn exists before the first objects phase;
     rf_coin  a red coin is a macro object: spawn_macro_objects sets parentObj to the coin itself;
     rf_mario allocate_object sets Mario's numCollidedObjs to 0. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor behavior_data behavior_script debug surface_load area.
From SM64.Proofs Require Interp.CMem.
From SM64.Proofs.WMotRRequiresA Require Import WMotRLevel WMotRWorld ObjWorld.
From SM64.Proofs.WMotRRequiresA Require FloorList BhvVM FieldWin.
Import ListNotations.
Local Open Scope Z_scope.
Module CM := Interp.CMem.

Record refs_ok (ge : genv) (pool gmo : block) (m : mem) (rs : list (list Z)) : Prop := {
  rf_surf : forall P no so id bp z hd l o k,
    Ple (Genv.genv_next ge) P ->
    gcell ge surface_load._sSurfacePool Mint32 (Vptr P so) m ->
    gcell ge surface_load._sSurfaceNodePool Mint32 (Vptr P no) m ->
    In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
    Mem.load Mint32 m bp z = Some hd -> swalk P no m SFUEL hd = Some l ->
    In (Vptr P o) l -> in_sp so (Ptrofs.unsigned o) = true -> 0 <= k < NSLOT ->
    Mem.load Mint32 m P (Ptrofs.unsigned o + S_OBJ) = Some (slot_v pool k) -> In k (concat rs);
  rf_form : forall k j, In k (concat rs) -> runs ge pool m k COINFS = true -> 0 <= j < NSLOT ->
    Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (slot_v pool j) -> In j (concat rs);
  rf_coin : forall k j, In k (concat rs) -> runs ge pool m k REDS = true -> 0 <= j < NSLOT ->
    Mem.load Mint32 m pool (k * OSZ + O_PARENT) = Some (slot_v pool j) -> In j (concat rs);
  rf_mario : forall k i j, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) ->
    0 <= i < 4 -> coll_in pool m k i -> 0 <= j < NSLOT ->
    Mem.load Mint32 m pool (k * OSZ + O_COLLS + 4 * i) = Some (slot_v pool j) -> In j (concat rs)
}.

(* m' is m but for the cells of unlisted slots past the header, activeFlags apart *)
Record residue (pool : block) (rs : list (list Z)) (m m' : mem) : Prop := {
  re_off : forall b ch z, b <> pool -> Mem.load ch m' b z = Mem.load ch m b z;
  re_list : forall k, In k (concat rs) -> forall ch off, 0 <= off -> off + size_chunk ch <= OSZ ->
    Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off);
  re_head : forall k ch off, 0 <= k < NSLOT -> 0 <= off -> off + size_chunk ch <= 104 ->
    Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off);
  re_flag : forall k, 0 <= k < NSLOT ->
    Mem.load Mint16signed m' pool (k * OSZ + O_FLAGS) = Mem.load Mint16signed m pool (k * OSZ + O_FLAGS)
}.

Lemma slot_of_eq : forall o k, slot_of o = Some k -> o = k * OSZ /\ 0 <= k < NSLOT.
Proof.
  intros o k H. unfold slot_of in H.
  destruct ((0 <=? o) && (o <? NSLOT * OSZ) && (o mod OSZ =? 0)) eqn:E; [ | discriminate H ].
  injection H as <-. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Z.eqb_eq in E3.
  pose proof (Z.div_mod o OSZ ltac:(discriminate)) as D. rewrite E3 in D. unfold NSLOT, OSZ in *. lia.
Qed.

Lemma ring_from_rng : forall m pool hb ho n prev cur l, ring_from m pool hb ho prev cur n = Some l ->
  forall k, In k l -> 0 <= k < NSLOT.
Proof.
  intros m pool hb ho n. induction n as [| n IH]; intros prev cur l H k Hk; cbn [ring_from] in H; [ discriminate H | ].
  destruct cur; try discriminate H.
  destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned i) ho).
  { destruct (veqb _ prev); [ injection H as <-; destruct Hk | discriminate H ]. }
  destruct (eq_block b pool); [ | discriminate H ].
  destruct (slot_of (Ptrofs.unsigned i)) eqn:E; [ | discriminate H ].
  destruct (ld32 m pool (Ptrofs.unsigned i + O_PREV)); [ | discriminate H ].
  destruct (ld32 m pool (Ptrofs.unsigned i + O_NEXT)); [ | discriminate H ].
  destruct (veqb v prev); [ | discriminate H ].
  destruct (ring_from m pool hb ho (Vptr b i) v0 n) eqn:R; [ | discriminate H ].
  injection H as <-. destruct Hk as [<- | Hk]; [ exact (proj2 (slot_of_eq _ _ E)) | exact (IH _ _ _ R k Hk) ].
Qed.

Lemma all_some_in : forall A (l : list (option A)) r x, all_some l = Some r -> In x r -> In (Some x) l.
Proof.
  induction l as [| [a|] l IH]; intros r x H Hx; cbn in H; [ injection H as <-; destruct Hx | | discriminate H ].
  destruct (all_some l) eqn:E; [ | discriminate H ]. injection H as <-.
  destruct Hx as [<- | Hx]; [ left; reflexivity | right; exact (IH _ x eq_refl Hx) ].
Qed.

Lemma rings_rng : forall m pool la rs, rings m pool la = Some rs -> forall k, In k (concat rs) -> 0 <= k < NSLOT.
Proof.
  intros m pool la rs H k Hk. apply in_concat in Hk as (l & Hl & Hk).
  apply (all_some_in _ _ _ l H) in Hl. apply in_map_iff in Hl as (i & E & _). unfold ring_i in E.
  destruct (ld32 m la _); [ exact (ring_from_rng _ _ _ _ _ _ _ _ E k Hk) | discriminate E ].
Qed.

Lemma free_from_rng : forall m pool n cur l, free_from m pool cur n = Some l -> forall k, In k l -> 0 <= k < NSLOT.
Proof.
  intros m pool n. induction n as [| n IH]; intros cur l H k Hk; cbn [free_from] in H; [ discriminate H | ].
  destruct (veqb cur Vnullptr); [ injection H as <-; destruct Hk | ]. destruct cur as [| | | | | b o]; try discriminate H.
  destruct (eq_block b pool); [ | discriminate H ].
  destruct (slot_of (Ptrofs.unsigned o)) as [j|] eqn:E; [ | discriminate H ].
  destruct (ld32 m pool (Ptrofs.unsigned o + O_NEXT)) as [nx|]; [ | discriminate H ].
  destruct (free_from m pool nx n) eqn:F; [ | discriminate H ].
  injection H as <-. destruct Hk as [<- | Hk]; [ exact (proj2 (slot_of_eq _ _ E)) | exact (IH _ _ F k Hk) ].
Qed.
Lemma free_rng : forall m pool fl fs, free_list m pool fl = Some fs -> forall k, In k fs -> 0 <= k < NSLOT.
Proof. intros m pool fl fs. unfold free_list. destruct (ld32 m fl O_NEXT); [ apply free_from_rng | discriminate ]. Qed.

Lemma in_nth_concat : forall (rs : list (list Z)) i k, In k (nth i rs []) -> In k (concat rs).
Proof.
  intros rs i k H. apply in_concat. exists (nth i rs []). split; [ | exact H ].
  destruct (Nat.lt_ge_cases i (length rs)) as [L | L]; [ apply nth_In; exact L | ].
  rewrite nth_overflow in H by exact L. destruct H.
Qed.

Local Ltac sl := unfold OSZ, O_NEXT, O_PREV, O_FLAGS, O_CMD, O_BHV, O_SIDX, O_STK, O_ACTION, O_HSCOUNT, O_BP2, O_BPARAMS, O_COLL,
  O_TIMER, O_PREVACT, O_HOMEX, O_HOMEY, O_HOMEZ, O_RTYPE, O_RINFO, G_PREV, G_NEXT, G_PAR, O_PARENT, O_NCOLL, O_COLLS, O_INTSTAT,
  O_OFLAGS, O_SCALEY, O_INTERACT_TYPE, O_POSX, O_POSY, O_POSZ, HITBOX_DOWN_OFF, HITBOX_H_OFF, RAW_OFF; cbn [size_chunk]; lia.

Lemma vm_tab_depth : forallb (fun st => (List.length (BhvVM.v_k st) <=? 8)%nat) BhvVM.vm_tab = true.
Proof. vm_compute. reflexivity. Qed.
Lemma vm_depth : forall st, In st BhvVM.vm_tab -> (List.length (BhvVM.v_k st) <= 8)%nat.
Proof. intros st H. exact (proj1 (Nat.leb_le _ _) (proj1 (forallb_forall _ _) vm_tab_depth st H)). Qed.

Section RES.
Variable ge : genv.
Variables pool : block.
Variable rs : list (list Z).
Variables m m' : mem.
Hypothesis Hpool : Genv.find_symbol ge object_list_processor._gObjectPool = Some pool.
Hypothesis R : residue pool rs m m'.
Hypothesis Rng : forall k, In k (concat rs) -> 0 <= k < NSLOT.

(* a named block other than the pool *)
Lemma sym_same : forall id b, Pos.eqb id object_list_processor._gObjectPool = false -> Genv.find_symbol ge id = Some b ->
  forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros id b N Hs ch z. apply (re_off _ _ _ _ R). intros ->. apply Pos.eqb_neq in N.
  exact (Genv.global_addresses_distinct ge N Hs Hpool eq_refl).
Qed.
Lemma sym_in : forall l, existsb (Pos.eqb object_list_processor._gObjectPool) l = false ->
  forall id b, In id l -> Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z.
Proof.
  intros l E id b Hin. apply sym_same. apply Pos.eqb_neq. intros ->.
  rewrite (proj2 (existsb_exists _ _)) in E; [ discriminate E | ].
  exists object_list_processor._gObjectPool. exact (conj Hin (Pos.eqb_refl _)).
Qed.
Lemma dyn_same : forall P, Ple (Genv.genv_next ge) P -> forall ch z, Mem.load ch m' P z = Mem.load ch m P z.
Proof.
  intros P HP ch z. apply (re_off _ _ _ _ R). intros ->.
  exact (Plt_strict _ (Plt_Ple_trans _ _ _ (Genv.genv_symb_range ge _ Hpool) HP)).
Qed.
Lemma gcell_same : forall id ch v, Pos.eqb id object_list_processor._gObjectPool = false ->
  gcell ge id ch v m' <-> gcell ge id ch v m.
Proof.
  intros id ch v N. split; intros (b & Hs & L); exists b; (split; [ exact Hs | ]);
    [ rewrite <- (sym_same id b N Hs) | rewrite (sym_same id b N Hs) ]; exact L.
Qed.

Lemma ld32_same : forall b, (forall ch z, Mem.load ch m' b z = Mem.load ch m b z) -> forall z, ld32 m' b z = ld32 m b z.
Proof. intros b H z. unfold ld32. rewrite !CM.load_eq. apply H. Qed.
Lemma ld32_head : forall k off, 0 <= k < NSLOT -> 0 <= off -> off + 4 <= 104 -> ld32 m' pool (k * OSZ + off) = ld32 m pool (k * OSZ + off).
Proof. intros k off Hk H1 H2. unfold ld32. rewrite !CM.load_eq. exact (re_head _ _ _ _ R k Mint32 off Hk H1 H2). Qed.

Lemma ring_from_same : forall hb, (forall z, ld32 m' hb z = ld32 m hb z) ->
  forall n ho prev cur, ring_from m' pool hb ho prev cur n = ring_from m pool hb ho prev cur n.
Proof.
  intros hb Kl n. induction n as [| n IH]; intros ho prev cur; cbn [ring_from]; [ reflexivity | ].
  destruct cur as [| | | | | b o]; try reflexivity.
  destruct (eq_block b hb && Z.eqb (Ptrofs.unsigned o) ho); [ rewrite Kl; reflexivity | ].
  destruct (eq_block b pool); [ | reflexivity ].
  destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:E; [ | reflexivity ].
  destruct (slot_of_eq _ _ E) as (Eo & Hk). rewrite Eo.
  rewrite (ld32_head k O_PREV Hk) by sl. rewrite (ld32_head k O_NEXT Hk) by sl.
  destruct (ld32 m pool (k * OSZ + O_PREV)) as [p|]; [ | reflexivity ].
  destruct (ld32 m pool (k * OSZ + O_NEXT)) as [nx|]; [ | reflexivity ].
  destruct (veqb p prev); [ rewrite IH; reflexivity | reflexivity ].
Qed.
Lemma rings_same : forall la, (forall z, ld32 m' la z = ld32 m la z) -> rings m' pool la = rings m pool la.
Proof.
  intros la Kl. unfold rings.
  assert (E : map (ring_i m' pool la) (seq 0 NLIST) = map (ring_i m pool la) (seq 0 NLIST)).
  { apply map_ext. intros i. unfold ring_i. rewrite Kl. destruct (ld32 m la (Z.of_nat i * NODESZ + O_NEXT)); [ | reflexivity ].
    apply ring_from_same. exact Kl. }
  rewrite E. reflexivity.
Qed.
Lemma free_from_same : forall n cur, free_from m' pool cur n = free_from m pool cur n.
Proof.
  intros n. induction n as [| n IH]; intros cur; cbn [free_from]; [ reflexivity | ].
  destruct (veqb cur Vnullptr); [ reflexivity | ]. destruct cur as [| | | | | b o]; try reflexivity.
  destruct (eq_block b pool); [ | reflexivity ].
  destruct (slot_of (Ptrofs.unsigned o)) as [k|] eqn:E; [ | reflexivity ].
  destruct (slot_of_eq _ _ E) as (Eo & Hk). rewrite Eo, (ld32_head k O_NEXT Hk) by sl.
  destruct (ld32 m pool (k * OSZ + O_NEXT)); [ rewrite IH; reflexivity | reflexivity ].
Qed.
Lemma free_same : forall fl, (forall z, ld32 m' fl z = ld32 m fl z) -> free_list m' pool fl = free_list m pool fl.
Proof. intros fl Kl. unfold free_list. rewrite Kl. destruct (ld32 m fl O_NEXT); [ apply free_from_same | reflexivity ]. Qed.

Section SLOT.
Variable k : Z.
Hypothesis Hk : In k (concat rs).
Lemma S : forall ch off, 0 <= off -> off + size_chunk ch <= OSZ -> Mem.load ch m' pool (k * OSZ + off) = Mem.load ch m pool (k * OSZ + off).
Proof. exact (re_list _ _ _ _ R k Hk). Qed.

Lemma runs_l : forall id, runs ge pool m' k id = runs ge pool m k id.
Proof. intros id. unfold runs, ld32. rewrite !CM.load_eq, S by sl. reflexivity. Qed.
Lemma cmd_l : ld32 m' pool (k * OSZ + O_CMD) = ld32 m pool (k * OSZ + O_CMD).
Proof. unfold ld32. rewrite !CM.load_eq. apply S; sl. Qed.
Lemma isb_l : forall id, is_bhv ge pool m' k id <-> is_bhv ge pool m k id.
Proof. intros id. unfold is_bhv. rewrite S by sl. reflexivity. Qed.
Lemma isbb_l : forall id, is_bhv_b ge pool m' id k = is_bhv_b ge pool m id k.
Proof. intros id. unfold is_bhv_b, ld32. rewrite !CM.load_eq, S by sl. reflexivity. Qed.
Lemma sdyn_l : sdyn ge pool m' k = sdyn ge pool m k.
Proof. unfold sdyn. rewrite !runs_l. reflexivity. Qed.
Lemma vm_l : forall st, In st BhvVM.vm_tab -> vm_at ge pool m k st -> vm_at ge pool m' k st.
Proof.
  intros st Hin ((b & Hs & L1) & L2 & F). pose proof (vm_depth st Hin) as Dp.
  split; [ exists b; rewrite S by sl; exact (conj Hs L1) | split ].
  - rewrite S by sl. exact L2.
  - intros n f Hn. pose proof (F n f Hn) as Fn.
    assert (Hlt : (n < List.length (BhvVM.v_k st))%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    unfold stk_cell in Fn |- *. rewrite <- Z.add_assoc in Fn |- *. rewrite S; [ exact Fn | sl | sl ].
Qed.
Lemma sp_l : sp_vm ge pool m k -> sp_vm ge pool m' k.
Proof. intros (st & Hin & Hsp & V). exists st. exact (conj Hin (conj Hsp (vm_l st Hin V))). Qed.
Lemma kind_l : kind_ok pool m k -> kind_ok pool m' k.
Proof.
  intros (t & Lt & Hin & Hp & Hc & Hpx & Hcx). exists t.
  split; [ rewrite S by sl; exact Lt | split; [ exact Hin | split; [ | split; [ | split ] ] ] ].
  - intros E. destruct (Hp E) as (base & top & Hb & L1 & L2 & L3).
    exists base, top. rewrite !S by sl. exact (conj Hb (conj L1 (conj L2 L3))).
  - intros E. destruct (Hc E) as (y & Hy & L). exists y. rewrite S by sl. exact (conj Hy L).
  - intros E. destruct (Hpx E) as (x & z & base & top & Hb & L1 & L2 & L3).
    exists x, z, base, top. rewrite !S by sl. exact (conj Hb (conj L1 (conj L2 L3))).
  - intros E. destruct (Hcx E) as (x & z & y & dj & Hy & Hdj & L1 & L2 & L3).
    exists x, z, y, dj. rewrite !S by sl. exact (conj Hy (conj Hdj (conj L1 (conj L2 L3)))).
Qed.
Lemma pin_l : pin_at ge pool m k -> pin_at ge pool m' k.
Proof.
  apply (pin_at_eq' ge pool m m' k (fun id _ => runs_l id)); [ | exact cmd_l ].
  intros ch off Hoff Hch. assert (Hs : size_chunk ch = 4) by (destruct Hch as [-> | ->]; reflexivity).
  unfold pin_offs in Hoff. cbn [In] in Hoff.
  apply S; [ | rewrite Hs ]; repeat (destruct Hoff as [<- | Hoff]; [ sl | ]); destruct Hoff.
Qed.
Lemma flg_l : flg_at ge pool m k -> flg_at ge pool m' k.
Proof.
  apply (flg_at_ext ge pool m m' k); [ intros s _ H; rewrite runs_l in H; exact H | apply S; sl | ].
  intros s _ _. split; apply S; sl.
Qed.
Lemma sink_l : sink_at ge pool m k -> sink_at ge pool m' k.
Proof.
  apply (sink_at_ext ge pool m m' k); [ intros s _; exact (runs_l s) | ].
  intros s _ _. split; [ | split ]; apply S; sl.
Qed.
End SLOT.

Lemma slot_is : forall gmo k j, Mem.load Mint32 m gmo 0 = Some (slot_v pool k) -> 0 <= k < NSLOT ->
  In k (concat rs) -> 0 <= j < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool j) -> In j (concat rs).
Proof. intros gmo k j L Hk Hin Hj L'. rewrite L in L'. rewrite <- (slot_v_inj pool k j Hk Hj (f_equal (fun o => match o with Some v => v | None => Vundef end) L')). exact Hin. Qed.

Lemma part_same : forall id bp, In id FloorList.part_ids -> Genv.find_symbol ge id = Some bp ->
  forall ch z, Mem.load ch m' bp z = Mem.load ch m bp z.
Proof. apply sym_in. vm_compute. reflexivity. Qed.

Theorem refs_keep : forall gmo, gmo <> pool ->
  (forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) -> In k (concat rs)) ->
  refs_ok ge pool gmo m rs -> refs_ok ge pool gmo m' rs.
Proof.
  intros gmo Ng Hm [A B C D]. constructor.
  - intros P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo.
    rewrite gcell_same in G1, G2 by reflexivity. rewrite (part_same id bp Hin Hs) in L.
    rewrite (swalk_ext P no m m' (fun ch z _ _ => dyn_same P HP ch z)) in Hw. rewrite (dyn_same P HP) in Lo.
    exact (A P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo).
  - intros k j Hk Rk Hj L. rewrite (runs_l k Hk) in Rk. rewrite (re_list _ _ _ _ R k Hk) in L by sl. exact (B k j Hk Rk Hj L).
  - intros k j Hk Rk Hj L. rewrite (runs_l k Hk) in Rk. rewrite (re_list _ _ _ _ R k Hk) in L by sl. exact (C k j Hk Rk Hj L).
  - intros k i j Hk Lg Hi Hn Hj L. rewrite (re_off _ _ _ _ R gmo _ _ Ng) in Lg. pose proof (Hm k Hk Lg) as Hin.
    rewrite <- Z.add_assoc, (re_list _ _ _ _ R k Hin), Z.add_assoc in L by sl.
    exact (D k i j Hk Lg Hi (coll_in_eq pool m m' k i (re_list _ _ _ _ R k Hin Mint16signed O_NCOLL ltac:(sl) ltac:(sl)) Hn) Hj L).
Qed.

Lemma surf_keep : forall gmo, refs_ok ge pool gmo m rs -> surf_obj_ok ge pool m -> surf_obj_ok ge pool m'.
Proof.
  intros gmo [A _ _ _] (P & no & so & HP & G1 & G2 & Lay & W). exists P, no, so.
  split; [ exact HP | split; [ apply gcell_same; [ reflexivity | exact G1 ] | split; [ apply gcell_same; [ reflexivity | exact G2 ] | split; [ exact Lay | ] ] ] ].
  intros id bp z hd Hin Hs L. rewrite (part_same id bp Hin Hs) in L.
  destruct (W id bp z hd Hin Hs L) as (l & Hw & F). exists l.
  rewrite (swalk_ext P no m m' (fun ch z _ _ => dyn_same P HP ch z)). split; [ exact Hw | ].
  rewrite Forall_forall in F |- *. intros s Hs1. destruct (F s Hs1) as (o & -> & Ho & D). exists o.
  split; [ reflexivity | split; [ exact Ho | ] ]. rewrite (dyn_same P HP).
  destruct D as [D | (k & Hk & Lo & Ang)]; [ left; exact D | right ]. exists k. split; [ exact Hk | split; [ exact Lo | ] ].
  pose proof (A P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Hs1 Ho Hk Lo) as Hl.
  intros j Hj. rewrite <- (Ang j Hj), <- !Z.add_assoc. apply (re_list _ _ _ _ R k Hl);
    unfold ANGV in Hj; cbn [In] in Hj; destruct Hj as [<- | [<- | [<- | []]]]; sl.
Qed.

Lemma cls_keep : forall gmo, refs_ok ge pool gmo m rs -> cls_ok ge pool m rs -> cls_ok ge pool m' rs.
Proof.
  intros gmo [A _ _ _] (T1 & T2). split.
  - intros k t Hk L Ht. rewrite (re_list _ _ _ _ R k Hk) in L by sl. exact (sp_l k Hk (T1 k t Hk L Ht)).
  - destruct T2 as (Bd & T2). split.
    + intros id bp z Hin Hs L. rewrite (part_same id bp Hin Hs) in L. exact (Bd id bp z Hin Hs L).
    + intros P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo.
      rewrite gcell_same in G1, G2 by reflexivity. rewrite (part_same id bp Hin Hs) in L.
      rewrite (swalk_ext P no m m' (fun ch z _ _ => dyn_same P HP ch z)) in Hw. rewrite (dyn_same P HP) in Lo.
      exact (sp_l k (A P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo)
               (T2 P no so id bp z hd l o k HP G1 G2 Hin Hs L Hw Ho N Hk Lo)).
Qed.

Lemma mc2_res : forall gmo, gmo <> pool ->
  (forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) -> In k (concat rs)) ->
  refs_ok ge pool gmo m rs -> mc2_ok ge pool gmo m -> mc2_ok ge pool gmo m'.
Proof.
  intros gmo Ng Hm [_ _ _ D] C k i j Hk Lg Hi Hn Hj L.
  rewrite (re_off _ _ _ _ R gmo _ _ Ng) in Lg. pose proof (Hm k Hk Lg) as Hin.
  rewrite <- Z.add_assoc, (re_list _ _ _ _ R k Hin), Z.add_assoc in L by sl.
  apply (coll_in_eq pool m m' k i (re_list _ _ _ _ R k Hin Mint16signed O_NCOLL ltac:(sl) ltac:(sl))) in Hn.
  pose proof (D k i j Hk Lg Hi Hn Hj L) as Hl. pose proof (re_list _ _ _ _ R j Hl) as S.
  destruct (C k i j Hk Lg Hi Hn Hj L) as (N1 & N2 & N3). split; [ | split ].
  - intros E. rewrite (runs_l j Hl) in E. rewrite S by sl. exact (N1 E).
  - unfold pty, off0. rewrite !S by sl. exact N2.
  - intros E. rewrite (runs_l j Hl) in E. rewrite S by sl. exact (N3 E).
Qed.

Lemma fix_keep : forall gmo, refs_ok ge pool gmo m rs -> fix_ok ge pool m rs -> fix_ok ge pool m' rs.
Proof.
  intros gmo [_ B C _] (F & SP1 & SP2). split; [ | split ].
  - intros k Hk. destruct (F k Hk) as (F1 & F2 & F3 & F4 & F5). pose proof (re_list _ _ _ _ R k Hk) as S.
    unfold fix_at. rewrite !(runs_l k Hk). split; [ | split; [ | split; [ | split ] ] ].
    + intros H a Ha. rewrite <- (F1 H a Ha), <- !Z.add_assoc. apply S; unfold ANGV in Ha; cbn [In] in Ha;
        destruct Ha as [<- | [<- | [<- | []]]]; sl.
    + intros s Es H. rewrite (runs_l k Hk) in H. apply (isb_l k Hk). exact (F2 s Es H).
    + intros H j Hj L. rewrite S in L by sl. rewrite !(runs_l j (B k j Hk H Hj L)). exact (F3 H j Hj L).
    + intros H. rewrite S by sl. exact (F4 H).
    + exact (sink_l k Hk F5).
  - intros i j Hi Hj Ri Rj. rewrite (runs_l i Hi) in Ri. rewrite (runs_l j Hj) in Rj. exact (SP1 i j Hi Hj Ri Rj).
  - intros k j Hk Rk Hj L. rewrite (runs_l k Hk) in Rk. rewrite (re_list _ _ _ _ R k Hk) in L by sl.
    pose proof (C k j Hk Rk Hj L) as Hl. rewrite !(runs_l j Hl). exact (SP2 k j Hk Rk Hj L).
Qed.
End RES.

(* the object world with the ring lists named, and no way from it to a free slot *)
Definition obj_refs (ge : genv) (m : mem) : Prop := forall pool la gmo rs,
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  Genv.find_symbol ge object_list_processor._gMarioObject = Some gmo ->
  rings m pool la = Some rs -> refs_ok ge pool gmo m rs.
Definition obj_residue (ge : genv) (m m' : mem) : Prop := forall pool la rs,
  Genv.find_symbol ge object_list_processor._gObjectPool = Some pool ->
  Genv.find_symbol ge object_list_processor._gObjectListArray = Some la ->
  rings m pool la = Some rs -> residue pool rs m m'.

Theorem obj_w_residue : forall (ge : genv) bm m m',
  (forall pool, Genv.find_symbol ge object_list_processor._gObjectPool = Some pool -> bm <> pool) ->
  obj_refs ge m -> obj_residue ge m m' -> obj_w ge bm m -> obj_w ge bm m' /\ obj_refs ge m'.
Proof.
  intros ge bm m m' Nbm Q0 R0 (pool & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & S2 & S3 & S4 & S5 & S6 & S7 & C).
  pose proof (ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as Cr. pose proof (Q0 pool la gmo rs S1 S2 S5 Cr) as Q.
  pose proof (R0 pool la rs S1 S2 Cr) as R. pose proof (rings_rng m pool la rs Cr) as Rng. specialize (Nbm pool S1).
  assert (K : forall id b, Genv.find_symbol ge id = Some b -> Pos.eqb id object_list_processor._gObjectPool = false ->
    forall ch z, Mem.load ch m' b z = Mem.load ch m b z) by (intros id b Hs N; exact (sym_same ge pool rs m m' S1 R id b N Hs)).
  pose proof (re_list _ _ _ _ R) as S.
  assert (Kbm : forall ch z, Mem.load ch m' bm z = Mem.load ch m bm z) by (intros; exact (re_off _ _ _ _ R bm ch z Nbm)).
  assert (Km := K _ gmo S5 eq_refl).
  assert (Ng : gmo <> pool) by (eapply (Genv.global_addresses_distinct ge); [ | exact S5 | exact S1 ]; apply Pos.eqb_neq; reflexivity).
  assert (Er : rings m' pool la = rings m pool la) by exact (rings_same pool rs m m' R la (ld32_same m m' la (K _ la S2 eq_refl))).
  assert (Hm : forall k, 0 <= k < NSLOT -> Mem.load Mint32 m gmo 0 = Some (slot_v pool k) -> In k (concat rs)).
  { destruct (ow_mario _ _ _ _ _ _ _ _ _ _ _ _ C) as (k & Hk & Lg & _). apply in_nth_concat in Hk.
    intros j Hj L. exact (slot_is pool rs m gmo k j Lg (Rng k Hk) Hk Hj L). }
  assert (KI : forall l, existsb (Pos.eqb object_list_processor._gObjectPool) l = false -> forall id b, In id l ->
            Genv.find_symbol ge id = Some b -> forall ch z, Mem.load ch m' b z = Mem.load ch m b z) by exact (sym_in ge pool rs m m' S1 R).
  split.
  2: { intros pool' la' gmo' rs' S1' S2' S5' Cr'. rewrite S1 in S1'. injection S1' as <-. rewrite S2 in S2'. injection S2' as <-.
       rewrite S5 in S5'. injection S5' as <-. rewrite Er, Cr in Cr'. injection Cr' as <-.
       exact (refs_keep ge pool rs m m' S1 R gmo Ng Hm Q). }
  exists pool, la, fl, gol, gmo, sdp, gdi, rs, fs.
  refine (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 _))))))).
  assert (Kc : forall id ch v, Pos.eqb id object_list_processor._gObjectPool = false -> gcell ge id ch v m -> gcell ge id ch v m')
    by (intros id ch v N; exact (proj2 (gcell_same ge pool rs m m' S1 R id ch v N))).
  assert (Rn : forall k, In k (concat rs) -> forall id, runs ge pool m' k id = runs ge pool m k id) by exact (runs_l ge pool rs m m' R).
  destruct C as [Cg _ Cf Cp Cfo Cm Cs Ca Crd Cdb Cst Co Cd12 Cct Cvm Csp Cso Cco Cctr Cter Cscr Cmact Cresp Cgfx Cmsurf Cpar
                 Cmvm Canim Ccls Cdp Cnco Cmco Ctie Cpin Cc2 Cbh Cmc Cfl Cn24 Cpca Cfix].
  constructor.
  - rewrite (K _ gol S4 eq_refl). exact Cg.
  - rewrite Er. exact Cr.
  - rewrite (free_same pool rs m m' R fl (ld32_same m m' fl (K _ fl S3 eq_refl))). exact Cf.
  - exact Cp.
  - intros k Hk. destruct (Z_le_dec 0 k) as [H0 | H0]; [ destruct (Z_lt_dec k NSLOT) as [H1 | H1] | ].
    + rewrite (re_flag _ _ _ _ R k (conj H0 H1)). exact (Cfo k Hk).
    + exfalso. exact (H1 (proj2 (free_rng m pool fl fs Cf k Hk))).
    + exfalso. exact (H0 (proj1 (free_rng m pool fl fs Cf k Hk))).
  - destruct Cm as (k & Hk & Lg & Lb & Kd). exists k. split; [ exact Hk | split; [ rewrite Km; exact Lg | split; [ rewrite Kbm; exact Lb | ] ] ].
    intros j Hj Ne. exact (kind_l pool rs m m' R j Hj (Kd j Hj Ne)).
  - intros k Hk. destruct (Cs k Hk) as (id & b & o & Hin & Hs & L). exists id, b, o. rewrite (S k Hk) by sl. exact (conj Hin (conj Hs L)).
  - intros k Hk bh t Hin Hb. destruct (Ca k Hk bh t Hin (proj1 (isb_l ge pool rs m m' R k Hk bh) Hb)) as (a & La & Ra).
    exists a. rewrite (S k Hk) by sl. exact (conj La Ra).
  - intros k Hk. destruct (Crd k Hk) as (N & H). split.
    + intros B. exact (N (proj1 (isb_l ge pool rs m m' R k Hk _) B)).
    + intros B. destruct (H (proj1 (isb_l ge pool rs m m' R k Hk _) B)) as (c & Lc & Hc). exists c. rewrite (S k Hk) by sl. exact (conj Lc Hc).
  - destruct Cdb as (Cd1 & Cd2). split; [ rewrite (K _ sdp S6 eq_refl); exact Cd1 | ].
    apply (dflags_ok_ext ge m m'); [ | exact Cd2 ]. intros b Sb. exact (K _ b Sb eq_refl _ _).
  - intros z Hz. rewrite Kbm. exact (Cst z Hz).
  - destruct Co as (b & Sb & L). exists b. split; [ exact Sb | ]. intros j Hj. rewrite (K _ b Sb eq_refl). exact (L j Hj).
  - intros k Hk. pose proof (in_nth_concat _ _ _ Hk) as Hk'. destruct (Cd12 k Hk) as (id & b & o & Hin & Hs & L).
    exists id, b, o. rewrite (S k Hk') by sl. exact (conj Hin (conj Hs L)).
  - destruct Cct as (b & Sb & L). exists b. split; [ exact Sb | ]. intros j id Hj. rewrite (K _ b Sb eq_refl). exact (L j id Hj).
  - intros k Hk. destruct (proj1 (vm_ok_at ge pool m k) (Cvm k Hk)) as (st & Hin & V). apply vm_ok_at. exists st.
    exact (conj Hin (vm_l ge pool rs m m' R k Hk st Hin V)).
  - destruct Csp as (P & no & so & HP & G1 & G2 & G3 & G4 & G5). exists P, no, so. split; [ exact HP | ].
    repeat split; apply Kc; first [ reflexivity | assumption ].
  - exact (surf_keep ge pool rs m m' S1 R gmo Q Cso).
  - destruct Cco as (C1 & C2).
    assert (Ef : forall id, filter (is_bhv_b ge pool m' id) (concat rs) = filter (is_bhv_b ge pool m id) (concat rs))
      by (intros id; apply filter_ext_in; intros k Hk; exact (isbb_l ge pool rs m m' R k Hk id)).
    split; rewrite Ef; assumption.
  - destruct Cctr as (a & G & H). exists a. split; [ apply Kc; [ reflexivity | exact G ] | exact H ].
  - destruct Cter as (T1 & T2 & T3 & T4 & T5 & T6).
    assert (Kme : forall id l, Pos.eqb id object_list_processor._gObjectPool = false -> mesh_ok ge id l m -> mesh_ok ge id l m').
    { intros id l N (b & Hs & L). exists b. split; [ exact Hs | ]. intros j x Hj. rewrite (K id b Hs N). exact (L j x Hj). }
    split; [ | split; [ | split; [ | split; [ | split; apply Kme; first [ reflexivity | assumption ] ] ] ] ].
    + intros i k Hk. rewrite (sdyn_l ge pool rs m m' R k (in_nth_concat _ _ _ Hk)). exact (T1 i k Hk).
    + intros i k Hi Hk. rewrite !(Rn k (in_nth_concat _ _ _ Hk)). exact (T2 i k Hi Hk).
    + rewrite (map_ext_in _ (sdyn ge pool m)); [ exact T3 | ]. intros k Hk. exact (sdyn_l ge pool rs m m' R k (in_nth_concat _ _ _ Hk)).
    + intros k Hk. apply (coll_set_ext ge pool m m' k); [ apply (S k Hk); sl | apply (S k Hk); sl | exact (T4 k Hk) ].
  - apply (scr_ok_ext ge m m'); [ | exact Cscr ]. apply KI. vm_compute. reflexivity.
  - intros k Hk Lg. rewrite Km in Lg. pose proof (S k (Hm k Hk Lg)) as Sk.
    destruct (Cmact k Hk Lg) as ((f & Lf & Ef) & (b & Sb & (o & Lc) & Lst)).
    split; [ exists f; rewrite Sk by sl; exact (conj Lf Ef) | exists b; split; [ exact Sb | split ] ].
    + exists o. rewrite Sk by sl. exact Lc.
    + intros d n Ld Hn. rewrite Sk in Ld by sl. pose proof (Lst d n Ld Hn) as Hs. rewrite <- !Z.add_assoc in Hs |- *. rewrite !Sk by sl. exact Hs.
  - intros j Hj. destruct (Cresp j Hj) as (t & Lt & R1 & R2). exists t. rewrite !(S j Hj) by sl. split; [ exact Lt | split; [ | exact R2 ] ].
    intros Et. destruct (R1 Et) as (b & o & Lr & Hor). exists b, o. split; [ exact Lr | ].
    destruct Hor as [Hor | (no & Hg & Hin)]; [ left; exact Hor | right; exists no; split; [ apply Kc; [ reflexivity | exact Hg ] | exact Hin ] ].
  - intros bpg Hbpg. destruct (Cgfx bpg Hbpg) as (G1 & G2). split.
    + intros k Hk. rewrite !(re_head _ _ _ _ R k) by (try exact Hk; sl). exact (G1 k Hk).
    + rewrite !(K _ bpg Hbpg eq_refl). exact G2.
  - intros z v Hz L. rewrite Kbm in L. destruct (Cmsurf z v Hz L) as [E | (b & o & E & Hs)]; [ left; exact E | right ].
    exists b, o. split; [ exact E | ]. intros P so G. apply (Hs P so). revert G; apply (gcell_same ge pool rs m m' S1 R); reflexivity.
  - destruct Cpar as (P1 & P2). split.
    + intros k Hk. rewrite (S k Hk) by sl. exact (P1 k Hk).
    + intros k id Hk Hid Hr. rewrite (Rn k Hk) in Hr. rewrite (S k Hk) by sl. exact (P2 k id Hk Hid Hr).
  - intros k Hk Lg. rewrite Km in Lg. destruct (Cmvm k Hk Lg) as (st & Hin & Hs & V).
    exists st. exact (conj Hin (conj Hs (vm_l ge pool rs m m' R k (Hm k Hk Lg) st Hin V))).
  - apply (anim_ok_ext ge m m'); [ | exact Canim ]. apply KI. vm_compute. reflexivity.
  - exact (cls_keep ge pool rs m m' S1 R gmo Q Ccls).
  - apply (dp_ok_ext ge m m'); [ | exact Cdp ]. apply KI. vm_compute. reflexivity.
  - intros k Hk. rewrite (S k Hk) by sl. exact (Cnco k Hk).
  - intros k Hk Lg i Hi. rewrite Km in Lg. destruct (Cmco k Hk Lg i Hi) as (v & L & V). exists v. split; [ | exact V ].
    rewrite <- L, <- !Z.add_assoc. apply (S k (Hm k Hk Lg)); sl.
  - destruct Ctie as (T1 & T3). split.
    + intros k bh Hk Hb Hi. exact (sp_l ge pool rs m m' R k Hk (T1 k bh Hk Hb (proj1 (isb_l ge pool rs m m' R k Hk bh) Hi))).
    + intros a La Ha. rewrite Kbm in La. destruct (T3 a La Ha) as (k & Rk & Lu & Sk & Ik & Pk). exists k. rewrite Kbm.
      exact (conj Rk (conj Lu (conj (sp_l ge pool rs m m' R k Ik Sk) (conj Ik (pc_run_ext ge pool m m' k (fun id _ => Rn k Ik id) Pk))))).
  - intros k Hk. exact (pin_l ge pool rs m m' R k Hk (Cpin k Hk)).
  - apply (coin2_ok_ext ge pool m m' rs rs); [ | | | | exact Cc2 ].
    + intros c Hc Cc. split; [ exact Hc | ]. apply (coin2_at_ext ge pool m m' c); [ exact (Rn c Hc _) | apply (S c Hc); sl .. | exact Cc ].
    + intros RC j c Hj Rj Lj. rewrite (Rn j Hj) in Rj. rewrite (S j Hj) in Lj by sl.
      unfold rc_cnt. rewrite (filter_ext_in _ (rc_pend ge pool m j)); [ exact (RC j c Hj Rj Lj) | ].
      intros k Hk. apply rc_pend_ext; [ exact (Rn k Hk _) | apply (S k Hk); sl .. ].
    + apply rc_tie_ext. intros j Hj. split; [ exact Hj | split; [ exact (Rn j Hj _) | split; [ apply (S j Hj); sl | exact (fun H => H) ] ] ].
    + apply hsl_ok_ext.
      * intros j Hj Cj. pose proof (in_nth_concat _ _ _ Hj) as Hj'. split; [ exact Hj | ].
        apply (hsl_at_ext ge pool m m' j); [ exact (Rn j Hj' _) | apply (S j Hj'); sl .. | exact Cj ].
      * apply hs_tie_ext. intros j Hj. split; [ exact Hj | split; [ exact (Rn j Hj _) | apply (S j Hj); sl ] ].
  - apply (bhv_w_ext ge pool m m' rs rs); [ | | exact Cbh ].
    + intros j Hj. split; [ exact Hj | apply (S j Hj); sl ].
    + intros s b Hin Hs. apply (KI BH3 ltac:(vm_compute; reflexivity) s b Hin Hs).
  - exact (mc2_res ge pool rs m m' R gmo Ng Hm Q Cmc).
  - intros k Hk. exact (flg_l ge pool rs m m' R k Hk (Cfl k Hk)).
  - apply (node24_ext pool m m'); [ | exact Cn24 ]. intros k Hk. apply (re_head _ _ _ _ R k); [ exact Hk | lia | cbn [size_chunk]; lia ].
  - apply (pca_ok_ext ge pool m m' rs rs); [ | exact Cpca ]. intros k Hk P.
    split; [ exact Hk | split; [ exact (pc_run_ext ge pool m' m k (fun id _ => eq_sym (Rn k Hk id)) P) | apply (S k Hk); sl ] ].
  - exact (fix_keep ge pool rs m m' R gmo Q Cfix).
Qed.
