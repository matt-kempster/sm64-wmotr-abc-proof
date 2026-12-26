(* ======================================================================= *)
(* BuddyReal.v -- BuddyStep's state St over a real memory.                   *)
(*                                                                          *)
(* St m u act st ob rc b, relative to the native's entry memory m0:          *)
(*   m differs from m0 only in WB: the buddy's slot (not its links, not its  *)
(*   script pointer), Mario's state (not its position), the save buffer, the *)
(*   sound queue, the random seed and the camera's request cells;            *)
(*   and the cells of WB that H reads hold u, act, st, ob, rc, b.            *)
(* So rd_view m = vw v0 u act st ob rc b (st_view) and the surfaces are as   *)
(* at the entry (st_ds, st_off).                                            *)
(*                                                                          *)
(* THE ENTRY (ent m0): what the memory must satisfy.                         *)
(*   from hold: the view, ds, off_box;  from obj_w: the rings, Mario's slot, *)
(*   the surface pools (ent_ow);  and: the buddy k0 is gCurrentObject and    *)
(*   runs his script, gCamera's block is no global's (LidView.vst_ow asks    *)
(*   the same), gMarioState points at gMarioStates, sav_ok (LidView).        *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require obj_behaviors save_file object_list_processor level_update camera behavior_script mario.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld ObjWorld ObjRing ObjAlloc FloorList FloorHeight.
From SM64.Proofs.WMotRRequiresA Require RenderAnim SndXc UnloadObj LsContract ObjLoop BhvKeep.
From SM64.Proofs.WMotRRequiresA Require Import Unwired.WpKit Unwired.SurfLeaves Unwired.SurfXf.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold LidStep LidReal LidView BuddyStep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope opt_scope.
Local Opaque CM.load.

(* the buddy's run writes these and H does not read them *)
Definition BQ : list ident := SndXc.ps_globals ++ [behavior_script._gRandomSeed16; camera._gCutsceneFocus; camera._gObjCutsceneDone;
  camera._sCutsceneDialogID; save_file._gSaveFileModified].
(* the buddy's run writes these and H reads them *)
Definition BV : list ident := [save_file._gSaveBuffer; camera._sObjectCutscene; camera._gRecentCutscene].

(* his slot's offsets: written, and read by rd_bud *)
Definition ownb (d : Z) : Prop := 0 <= d < 608 /\ ~ (96 <= d < 104) /\ ~ (460 <= d < 464).
Definition rdc (d : Z) : Prop := 332 <= d < 336 \/ 252 <= d < 260 \/ 308 <= d < 312 \/ 160 <= d < 164 \/ 168 <= d < 172 \/ 184 <= d < 188 \/ 504 <= d < 508.

Lemma swalk_rev : forall P no m0 m, (forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z) ->
  forall f hd l s, swalk P no m0 f hd = Some l -> on_list m hd s -> on_list m0 hd s.
Proof.
  intros P no m0 m K. induction f as [| f IH]; intros hd l s W O; [ discriminate W | ]. cbn [swalk] in W.
  inversion O as [bn on s' Hl | bn on nx s' Hl Ho]; subst; (destruct (Pos.eqb bn P && in_np no (Ptrofs.unsigned on)) eqn:E; [ | discriminate W ]);
    apply andb_prop in E as (E & _); apply Pos.eqb_eq in E; subst bn; rewrite !CM.load_eq in W;
    (destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_SURF)))) as [sv|] eqn:E1; [ | discriminate W ]);
    (destruct (Mem.load Mint32 m0 P (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr SN_NEXT)))) as [nv|] eqn:E2; [ | discriminate W ]);
    pose proof (load_valid _ _ _ _ _ E1) as V; cbn [Mem.loadv] in Hl; rewrite (K _ _ V) in Hl.
  - apply ol_here. cbn [Mem.loadv]. exact Hl.
  - rewrite E2 in Hl. injection Hl as ->. destruct (swalk P no m0 f nx) as [l'|] eqn:Ew; [ | discriminate W ].
    eapply ol_next; [ cbn [Mem.loadv]; exact E2 | exact (IH _ _ _ Ew Ho) ].
Qed.

Lemma zs_inv : forall a x, zs a = Some x -> a = Some (Vint (Int.repr x)) /\ -2147483648 <= x <= 2147483647.
Proof. intros [[]|] x H; try discriminate H. injection H as <-. rewrite Int.repr_signed. split; [ reflexivity | apply Int.signed_range ]. Qed.
Lemma zu_inv : forall a x, zu a = Some x -> a = Some (Vint (Int.repr x)) /\ 0 <= x <= 4294967295.
Proof. intros [[]|] x H; try discriminate H. injection H as <-. rewrite Int.repr_unsigned. split; [ reflexivity | apply Int.unsigned_range_2 ]. Qed.
Lemma fs_inv : forall a x, fs a = Some x -> a = Some (Vsingle x).
Proof. intros [[]|] x H; try discriminate H. injection H as <-. reflexivity. Qed.
Lemma zs_of : forall x, -2147483648 <= x <= 2147483647 -> zs (Some (Vint (Int.repr x))) = Some x.
Proof. intros x H. cbn. rewrite Int.signed_repr by num. reflexivity. Qed.
Lemma zu_of : forall x, 0 <= x <= 4294967295 -> zu (Some (Vint (Int.repr x))) = Some x.
Proof. intros x H. cbn. rewrite Int.unsigned_repr by num. reflexivity. Qed.

Section REAL.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Variables pool la bco gmo bms bmp bob brc bsv : block.
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hl : Genv.find_symbol G object_list_processor._gObjectListArray = Some la.
Hypothesis Hco : Genv.find_symbol G obj_behaviors._gCurrentObject = Some bco.
Hypothesis Hmo : Genv.find_symbol G object_list_processor._gMarioObject = Some gmo.
Hypothesis Hms : Genv.find_symbol G level_update._gMarioStates = Some bms.
Hypothesis Hmp : Genv.find_symbol G mario._gMarioState = Some bmp.
Hypothesis Hob : Genv.find_symbol G camera._sObjectCutscene = Some bob.
Hypothesis Hrc : Genv.find_symbol G camera._gRecentCutscene = Some brc.
Hypothesis Hsv : Genv.find_symbol G save_file._gSaveBuffer = Some bsv.

Variables (m0 : mem) (k0 : Z) (v0 : view) (b0 : bud) (rs : list (list Z)).
Notation oo := (k0 * OSZ).

(* THE ENTRY *)
Record ent : Prop := {
  e_view : rd_view G m0 = Some v0;
  e_buds : v_buds v0 = [b0];
  e_ds : ds G m0;
  e_off : v_unl v0 = true -> held v0 = false -> forall l, In l (v_lids v0) -> off_box G pool m0 (l_k l);
  e_rings : rings m0 pool la = Some rs;
  e_nd : NoDup (concat rs);
  e_in : In k0 (nth 4 rs []);
  e_run : runs G pool m0 k0 BUDS = true;
  e_cur : Mem.load Mint32 m0 bco 0 = Some (slot_v pool k0);
  e_mar : exists km, In km (nth 0 rs []) /\ Mem.load Mint32 m0 gmo 0 = Some (slot_v pool km);
  e_ptr : Mem.load Mint32 m0 bmp 0 = Some (Vptr bms Ptrofs.zero);
  e_cam : forall b o, gl G m0 Mint32 camera._gCamera 0 = Some (Vptr b o) -> forall id, Genv.find_symbol G id <> Some b;
  e_surf : surf_obj_ok G pool m0;
  e_sav : sav_ok lp m0;
  e_nb : Ple (Genv.genv_next G) (Mem.nextblock m0) }.
Hypothesis E : ent.

(* ---- 1. the region ---- *)
Definition WB : reg := fun b z =>
  (b = pool /\ exists d, ownb d /\ z = oo + d) \/ LsContract.gblk G BQ b \/ LsContract.gblk G BV b \/ (b = bms /\ ~ (60 <= z < 72)).
(* the part H does not read *)
Definition WQ : reg := fun b z => (b = pool /\ exists d, ownb d /\ ~ rdc d /\ z = oo + d) \/ LsContract.gblk G BQ b.
Lemma wq_wb : forall b z, WQ b z -> WB b z.
Proof. intros b z [(-> & d & A & _ & B) | H]; [ left; split; [ reflexivity | exists d; split; assumption ] | right; left; exact H ]. Qed.
Lemma wb_sym : forall b z, WB b z -> exists id, Genv.find_symbol G id = Some b.
Proof. intros b z [(-> & _) | [(id & _ & S) | [(id & _ & S) | (-> & _)]]]; eauto. Qed.
Lemma gv : forall id b, Genv.find_symbol G id = Some b -> Mem.valid_block m0 b.
Proof. intros id b S. pose proof (Genv.genv_symb_range _ _ S) as R. pose proof (e_nb E). unfold Mem.valid_block. eapply Plt_Ple_trans; eassumption. Qed.
Lemma sne : forall x y b c, Genv.find_symbol G x = Some b -> Genv.find_symbol G y = Some c -> x <> y -> b <> c.
Proof. exact (sym_ne lp). Qed.

Lemma k0r : 0 <= k0 < NSLOT.
Proof. exact (ring_rng pool la m0 rs 4 k0 (e_rings E) ltac:(unfold NLIST; lia) (e_in E)). Qed.

(* a global off WB *)
Definition offid (id : ident) : bool := negb (existsb (Pos.eqb id) (BQ ++ BV ++ [object_list_processor._gObjectPool; level_update._gMarioStates])).
Lemma wb_gl : forall id b z, Genv.find_symbol G id = Some b -> offid id = true -> ~ WB b z.
Proof.
  intros id b z S N W. unfold offid in N. apply negb_true_iff in N. rewrite !existsb_app in N.
  apply orb_false_elim in N as (N1 & N). apply orb_false_elim in N as (N2 & N3). cbn [existsb] in N3.
  apply orb_false_elim in N3 as (N3 & N4). apply orb_false_elim in N4 as (N4 & _). apply Pos.eqb_neq in N3, N4.
  destruct W as [(-> & _) | [W | [W | (-> & _)]]].
  - exact (sne _ _ _ _ S Hp N3 eq_refl).
  - exact (UnloadObj.gblk_not G BQ id b S N1 W).
  - exact (UnloadObj.gblk_not G BV id b S N2 W).
  - exact (sne _ _ _ _ S Hms N4 eq_refl).
Qed.
Lemma pool_nq : ~ LsContract.gblk G BQ pool /\ ~ LsContract.gblk G BV pool /\ pool <> bms.
Proof.
  split; [ | split ]; [ exact (UnloadObj.gblk_not G BQ _ _ Hp ltac:(vm_compute; reflexivity)) | exact (UnloadObj.gblk_not G BV _ _ Hp ltac:(vm_compute; reflexivity)) | ].
  apply (sne _ _ _ _ Hp Hms). RenderAnim.neq.
Qed.
Lemma wb_pool : forall z, WB pool z -> exists d, ownb d /\ z = oo + d.
Proof. destruct pool_nq as (N1 & N2 & N3). intros z [(_ & H) | [H | [H | (H & _)]]]; [ exact H | contradiction.. ]. Qed.
(* another slot, and his own links and script pointer *)
Lemma wb_slot : forall j d z, 0 <= j < NSLOT -> 0 <= d < 608 -> z = j * OSZ + d -> j <> k0 \/ ~ ownb d -> ~ WB pool z.
Proof.
  intros j d z Hj Hd -> N W. apply wb_pool in W as (d' & O & Eq). pose proof k0r. destruct (Z.eq_dec j k0) as [-> | Nj].
  - destruct N as [N | N]; [ exact (N eq_refl) | ]. apply N. replace d with d' by lia. exact O.
  - destruct O as (O & _). unfold OSZ, NSLOT in *. nia.
Qed.
Lemma wb_wq : forall b z, WQ b z -> b = pool \/ LsContract.gblk G BQ b.
Proof. intros b z [(-> & _) | H]; auto. Qed.

(* ---- 2. the cells kept from the entry ---- *)
Section KEPT.
Variable m : mem.
Hypothesis F : fr WB m0 m.

Lemma k_ld : forall ch b z, Mem.valid_block m0 b -> (forall i, z <= i < z + size_chunk ch -> ~ WB b i) -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof. intros ch b z V N. exact (fr_load WB m0 m ch b z F V N). Qed.
Lemma k_gl : forall ch id z, offid id = true -> gl G m ch id z = gl G m0 ch id z.
Proof.
  intros ch id z N. unfold gl. destruct (Genv.find_symbol G id) as [b|] eqn:S; [ | reflexivity ].
  rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ S) | intros i _; exact (wb_gl id b i S N) ].
Qed.
Lemma k_ms : forall ch z, 60 <= z -> z + size_chunk ch <= 72 -> gl G m ch level_update._gMarioStates z = gl G m0 ch level_update._gMarioStates z.
Proof.
  intros ch z A B. unfold gl. rewrite Hms, !CM.load_eq. apply k_ld; [ exact (gv _ _ Hms) | ]. intros i Hi W.
  destruct W as [(W & _) | [W | [W | (_ & W)]]].
  - exact (proj2 (proj2 pool_nq) (eq_sym W)).
  - exact (UnloadObj.gblk_not G BQ _ _ Hms ltac:(vm_compute; reflexivity) W).
  - exact (UnloadObj.gblk_not G BV _ _ Hms ltac:(vm_compute; reflexivity) W).
  - apply W. lia.
Qed.
Lemma k_sl : forall ch j d, 0 <= j < NSLOT -> 0 <= d -> d + size_chunk ch <= 608 -> j <> k0 \/ (forall x, d <= x < d + size_chunk ch -> ~ ownb x) ->
  CM.load ch m pool (j * OSZ + d) = CM.load ch m0 pool (j * OSZ + d).
Proof.
  intros ch j d Hj D1 D2 N. rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ Hp) | ]. intros i Hi.
  apply (wb_slot j (i - j * OSZ)); [ exact Hj | lia | lia | ]. destruct N as [N | N]; [ left; exact N | right; apply N; lia ].
Qed.
Lemma k_ring : forall i, ring_i m pool la i = ring_i m0 pool la i.
Proof.
  intros i. unfold ring_i. cbv zeta.
  assert (Kl : forall z, ld32 m la z = ld32 m0 la z).
  { intros z. unfold ld32. rewrite !CM.load_eq. apply k_ld; [ exact (gv _ _ Hl) | intros x _; exact (wb_gl _ _ x Hl ltac:(vm_compute; reflexivity)) ]. }
  rewrite Kl. destruct (ld32 m0 la (Z.of_nat i * NODESZ + O_NEXT)); [ | reflexivity ].
  apply BhvKeep.ring_from_link; [ | exact Kl ]. intros k Hk. unfold ld32.
  split.
  - apply (k_sl Mint32 k O_PREV Hk); [ discriminate | discriminate | right; unfold O_PREV, ownb; cbn [size_chunk]; intros; lia ].
  - apply (k_sl Mint32 k O_NEXT Hk); [ discriminate | discriminate | right; unfold O_NEXT, ownb; cbn [size_chunk]; intros; lia ].
Qed.
Lemma k_runs : forall j id, 0 <= j < NSLOT -> runs G pool m j id = runs G pool m0 j id.
Proof.
  intros j id Hj. unfold runs, ld32.
  rewrite (k_sl Mint32 j O_CMD Hj); [ reflexivity | discriminate | discriminate | right; unfold O_CMD, ownb; cbn [size_chunk]; intros; lia ].
Qed.
Lemma k_rr : forall i id, (i < NLIST)%nat -> ring_runs G m pool la i id = ring_runs G m0 pool la i id.
Proof.
  intros i id Hi. unfold ring_runs. rewrite k_ring, (ObjLoop.rings_nth _ _ _ _ (e_rings E) i Hi). f_equal.
  apply filter_ext_in. intros j Ij. apply k_runs. exact (ring_rng pool la m0 rs i j (e_rings E) Hi Ij).
Qed.
Lemma k_lid : forall j, 0 <= j < NSLOT -> j <> k0 -> rd_lid m pool j = rd_lid m0 pool j.
Proof.
  intros j Hj N. unfold rd_lid, ld32. cbv zeta.
  rewrite (k_sl Mint32 j O_CMD Hj), (k_sl Mint16signed j O_FLAGS Hj), (k_sl Mint32 j O_ACTION Hj), (k_sl Mint32 j O_PREVACT Hj), (k_sl Mint32 j O_TIMER Hj);
    first [ reflexivity | left; exact N | discriminate ].
Qed.
Lemma k_cut : rd_cut G m = rd_cut G m0.
Proof.
  unfold rd_cut. rewrite (k_gl Mint32 camera._gCamera 0) by (vm_compute; reflexivity).
  destruct (gl G m0 Mint32 camera._gCamera 0) as [[]|] eqn:Eg; try reflexivity. rewrite !CM.load_eq.
  destruct (plt b (Mem.nextblock m0)) as [V | V].
  - f_equal. apply k_ld; [ exact V | ]. intros x _ W. apply wb_sym in W as (id & S). exact (e_cam E _ _ Eg id S).
  - (* not born at the entry: rd_view m0 read it *)
    exfalso. pose proof (e_view E) as R. unfold rd_view in R. rewrite Hp, Hl in R.
    repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
    match type of R with match ?w with Vptr _ _ => _ | _ => _ end = _ => destruct w; try discriminate R end.
    repeat (match type of R with match ?A with Some _ => _ | None => None end = _ => lazymatch A with rd_cut _ _ => fail | _ => destruct A; [ | discriminate R ] end end).
    destruct (rd_cut G m0) as [c|] eqn:C; [ | discriminate R ].
    unfold rd_cut in C. rewrite Eg, CM.load_eq in C. apply zu_inv in C as (C & _). exact (V (load_valid _ _ _ _ _ C)).
Qed.

(* the surfaces *)
Lemma k_surf : exists P, (forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z)
  /\ (forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp -> Mem.load Mint32 m bp z = Some hd ->
        Mem.load Mint32 m0 bp z = Some hd /\ forall s, on_list m hd s -> on_list m0 hd s /\ exists o, s = Vptr P o /\ Mem.valid_block m0 P).
Proof.
  destruct (e_surf E) as (P & no & so & NP & _ & _ & _ & H).
  assert (KP : forall ch z, Mem.valid_block m0 P -> Mem.load ch m P z = Mem.load ch m0 P z).
  { intros ch z V. apply k_ld; [ exact V | ]. intros i _ W. apply wb_sym in W as (id & S).
    pose proof (Genv.genv_symb_range _ _ S) as R. unfold Plt, Ple in *. lia. }
  exists P. split; [ exact KP | ]. intros id bp z hd I S L.
  rewrite k_ld in L by (first [ exact (gv _ _ S) | intros i _; destruct I as [<- | [<- | []]]; exact (wb_gl _ _ i S ltac:(vm_compute; reflexivity)) ]).
  split; [ exact L | ]. intros s O. destruct (H id bp z hd I S L) as (l & W & Fa). pose proof (swalk_rev P no m0 m KP _ _ _ _ W O) as O0.
  split; [ exact O0 | ]. destruct (proj1 (Forall_forall _ _) Fa s (swalk_on_list _ _ _ _ _ O0 _ _ W)) as (o & Es & _ & Lo).
  exists o. split; [ exact Es | ]. destruct Lo as [Lo | (k & _ & Lo & _)]; exact (load_valid _ _ _ _ _ Lo).
Qed.
Lemma k_at : forall P s o Q, (forall ch z, Mem.load ch m P z = Mem.load ch m0 P z) -> s = Vptr P o -> ds_at m0 Q s -> ds_at m Q s.
Proof.
  intros P s o Q K -> D b o' Eq N. injection Eq as <- <-. specialize (D P o eq_refl). unfold sobj, s16 in *. cbn [Mem.loadv] in *.
  rewrite K in N. destruct (D N) as (x1 & z1 & x2 & z2 & x3 & z3 & D'). exists x1, z1, x2, z2, x3, z3. rewrite !K. exact D'.
Qed.
Lemma k_ds : ds G m.
Proof.
  destruct k_surf as (P & KP & H). destruct (e_ds E) as (D1 & D2). split.
  - intros s (hd & (id & bp & o & I & S & L) & O). cbn [Mem.loadv] in L. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
    apply (k_at P s os _ (fun ch z => KP ch z V) Es). apply D1. exists hd. split; [ | exact O0 ]. exists id, bp, o. split; [ exact I | split; [ exact S | exact L0 ] ].
  - intros s (hd & (id & bp & z & x & I & S & Rz & Rx & L) & O). cbn [Mem.loadv] in L. destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
    apply (k_at P s os _ (fun ch z => KP ch z V) Es). apply D2. exists hd. split; [ | exact O0 ]. exists id, bp, z, x. repeat (split; [ assumption | ]). exact L0.
Qed.
Lemma k_off : forall k, off_box G pool m0 k -> off_box G pool m k.
Proof.
  intros k D s (hd & (id & bp & o & I & S & L) & O) So. destruct k_surf as (P & KP & H). cbn [Mem.loadv] in L.
  destruct (H id bp _ hd I S L) as (L0 & Hs). destruct (Hs s O) as (O0 & os & Es & V).
  apply (k_at P s os _ (fun ch z => KP ch z V) Es). apply D.
  - exists hd. split; [ | exact O0 ]. exists id, bp, o. split; [ exact I | split; [ exact S | exact L0 ] ].
  - subst s. unfold sobj in *. cbn [Mem.loadv] in *. rewrite KP in So by exact V. exact So.
Qed.
End KEPT.

(* ---- 3. the buddy's cells ---- *)
Definition budc (m : mem) (b : bud) : Prop :=
  Mem.load Mint32 m pool (oo + 332) = Some (Vint (Int.repr (b_a b))) /\ Mem.load Mint32 m pool (oo + 256) = Some (Vint (Int.repr (b_s b)))
  /\ Mem.load Mint32 m pool (oo + 308) = Some (Vint (Int.repr (b_i b))) /\ Mem.load Mint32 m pool (oo + 252) = Some (Vint (Int.repr (b_r b)))
  /\ Mem.load Mfloat32 m pool (oo + 160) = Some (Vsingle (b_x b)) /\ Mem.load Mfloat32 m pool (oo + 168) = Some (Vsingle (b_z b))
  /\ Mem.load Mfloat32 m pool (oo + 184) = Some (Vsingle (b_v b)) /\ Mem.load Mfloat32 m pool (oo + 504) = Some (Vsingle (b_h b))
  /\ -2147483648 <= b_a b <= 2147483647 /\ -2147483648 <= b_s b <= 2147483647 /\ 0 <= b_i b <= 4294967295 /\ -2147483648 <= b_r b <= 2147483647.
Lemma bud_iff : forall m b, rd_bud m pool k0 = Some b <-> budc m b.
Proof.
  intros m b. unfold rd_bud, budc. cbv zeta. rewrite !CM.load_eq.
  change O_ACTION with 332. change O_BSTAT with 256. change O_INTST with 308. change O_BROLE with 252. change O_POSX with 160. change O_POSZ with 168.
  change O_FVEL with 184. change O_HRAD with 504. split.
  - intros H. repeat match type of H with match ?f ?A with Some _ => _ | None => None end = Some _ =>
      let E := fresh "E" in destruct (f A) eqn:E; [ first [ apply zs_inv in E as (E & ?) | apply zu_inv in E as (E & ?) | apply fs_inv in E ] | discriminate H ] end.
    injection H as <-. cbn [b_a b_s b_i b_r b_x b_z b_v b_h]. repeat (split; [ assumption | ]). assumption.
  - intros (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & R1 & R2 & R3 & R4). rewrite L1, L2, L3, L4, L5, L6, L7, L8.
    rewrite !zs_of, zu_of by assumption. cbn [fs]. destruct b. reflexivity.
Qed.

(* ---- 4. THE STATE ---- *)
Record St (m : mem) (u : bool) (act st ob rc : Z) (b : bud) : Prop := {
  s_fr : fr WB m0 m;
  s_u : rd_unl G m = Some u;
  s_act : Mem.load Mint32 m bms 12 = Some (Vint (Int.repr act)) /\ 0 <= act <= 4294967295;
  s_st : Mem.load Mint16unsigned m bms 24 = Some (Vint (Int.repr st)) /\ 0 <= st <= 4294967295;
  s_ob : Mem.load Mint8unsigned m bob 0 = Some (Vint (Int.repr ob)) /\ 0 <= ob <= 4294967295;
  s_rc : Mem.load Mint8unsigned m brc 0 = Some (Vint (Int.repr rc)) /\ 0 <= rc <= 4294967295;
  s_bud : budc m b }.

Lemma gl_ld : forall m ch id b z, Genv.find_symbol G id = Some b -> gl G m ch id z = Mem.load ch m b z.
Proof. intros m ch id b z S. unfold gl. rewrite S, CM.load_eq. reflexivity. Qed.

(* the one entry of ring 4 that runs the script is the buddy *)
Lemma one_bud : forall j, OW.all_some (map (rd_bud m0 pool) j) = Some [b0] -> In k0 j -> j = [k0].
Proof.
  intros [| a [| c r]] H I; [ destruct I | destruct I as [<- | []]; reflexivity | ]. exfalso. cbn [map OW.all_some] in H.
  destruct (rd_bud m0 pool a); [ | discriminate H ]. destruct (rd_bud m0 pool c); [ | discriminate H ].
  destruct (OW.all_some (map (rd_bud m0 pool) r)); discriminate H.
Qed.
Ltac nxt R := match type of R with match ?A with Some _ => _ | None => None end = Some _ =>
  let E := fresh "E" in destruct A eqn:E; [ | discriminate R ] end.

Theorem st_view : forall m u act st ob rc b, St m u act st ob rc b -> rd_view G m = Some (vw v0 u act st ob rc b).
Proof.
  intros m u act st ob rc b [F Su (Sa & Ra) (Ss & Rs) (So & Ro) (Sr & Rr) Sb].
  pose proof (e_view E) as R. pose proof (e_buds E) as B. destruct (e_mar E) as (km & Ik & Lk).
  pose proof (ring_rng pool la m0 rs 0 km (e_rings E) ltac:(unfold NLIST; lia) Ik) as Rkm.
  assert (Nk : km <> k0) by (intros ->; exact (nodup_concat_disj rs 0 4 k0 (e_nd E) ltac:(discriminate) Ik (e_in E))).
  unfold rd_view in R |- *. rewrite Hp, Hl in R |- *. rewrite Su.
  rewrite (gl_ld m Mint32 _ _ M_ACT Hms), (gl_ld m Mint16unsigned _ _ M_ST Hms). change M_ACT with 12. change M_ST with 24. rewrite Sa, Ss, !zu_of by assumption.
  rewrite (k_ms m F Mfloat32 M_PX), (k_ms m F Mfloat32 M_PZ) by discriminate.
  rewrite (k_gl m F Mint32 object_list_processor._gMarioObject 0) by (vm_compute; reflexivity).
  assert (GM : gl G m0 Mint32 object_list_processor._gMarioObject 0 = Some (slot_v pool km)) by (rewrite (gl_ld _ _ _ _ _ Hmo); exact Lk).
  rewrite GM in R |- *. unfold slot_v in R |- *.
  rewrite Ptrofs.unsigned_repr in R |- * by (change Ptrofs.max_unsigned with 4294967295; unfold NSLOT, OSZ in *; lia).
  rewrite (k_sl m F Mfloat32 km O_POSX Rkm), (k_sl m F Mfloat32 km O_POSZ Rkm) by (first [ left; exact Nk | discriminate ]).
  rewrite (k_gl m F Mint32 object_list_processor._gTimeStopState 0), (k_cut m F), (k_gl m F Mint16signed CA._gCutsceneTimer 0), (k_gl m F Mint16signed CA._sCutsceneShot 0) by (vm_compute; reflexivity).
  rewrite (gl_ld m Mint8unsigned CA._sObjectCutscene _ 0 Hob), (gl_ld m Mint8unsigned CA._gRecentCutscene _ 0 Hrc), So, Sr, !zu_of by assumption.
  rewrite !(k_rr m F) by (unfold NLIST; lia).
  set (lk9 := filter (fun j => runs G pool m0 j LIDS) (nth 9 rs [])). set (lk4 := filter (fun j => runs G pool m0 j BUDS) (nth 4 rs [])).
  assert (R9 : ring_runs G m0 pool la 9 LIDS = Some lk9)
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings E) 9) by (unfold NLIST; lia); reflexivity).
  assert (R4 : ring_runs G m0 pool la 4 BUDS = Some lk4)
    by (unfold ring_runs; rewrite (ObjLoop.rings_nth _ _ _ _ (e_rings E) 4) by (unfold NLIST; lia); reflexivity).
  rewrite R9, R4 in R |- *. cbv beta iota in R |- *.
  assert (K9 : map (rd_lid m pool) lk9 = map (rd_lid m0 pool) lk9).
  { apply map_ext_in. intros j Ij. apply filter_In in Ij as (Ij & _).
    apply (k_lid m F); [ exact (ring_rng pool la m0 rs 9 j (e_rings E) ltac:(unfold NLIST; lia) Ij) | ].
    intros ->. exact (nodup_concat_disj rs 9 4 k0 (e_nd E) ltac:(discriminate) Ij (e_in E)). }
  rewrite K9.
  assert (I4 : In k0 lk4) by (apply filter_In; split; [ exact (e_in E) | exact (e_run E) ]).
  repeat nxt R. injection R as R. rewrite <- R in B. cbn [v_buds] in B.
  match goal with K : OW.all_some (map (rd_bud m0 pool) lk4) = Some _ |- _ => rewrite B in K; pose proof (one_bud _ K I4) as Elk end.
  rewrite Elk. cbn [map OW.all_some]. rewrite (proj2 (bud_iff m b) Sb). rewrite <- R. reflexivity.
Qed.
End REAL.
