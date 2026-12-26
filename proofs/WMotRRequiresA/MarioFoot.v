(* ======================================================================= *)
(* MarioFoot.v (GOAL 2) -- MF: the memory a call of Mario's action code     *)
(* keeps, for FrameSplit.seg_okR's conclusion.                              *)
(*                                                                          *)
(* MF is reflexive and transitive, and reads memory only.  It keeps:        *)
(*   mf_ids whole; the camera's cutscene byte; m->marioObj and its collided *)
(*   list; in every pool slot but Mario's the cells mf_cells; Mario's       *)
(*   hitbox radius; the surface partition's nodes and surfaces.             *)
(* It lets two cells move, and says how:                                    *)
(*   sObjectCutscene: kept, or CUTSCENE_READ_MESSAGE (act_reading_sign);    *)
(*   oInteractStatus of another slot: kept, or the slot is `touched` (in    *)
(*   Mario's collided list: the interaction handlers; or one of WMotR's     *)
(*   cannons: act_in_cannon).                                               *)
(* It says nothing of gTimeStopState, the dialog and sound globals, Mario's *)
(* state, or the rest of his object.                                        *)
(*   mf_off    MF from a walk's frame (KbRow's OFF and OBJ).  The camera is *)
(*             off the walk's regions by lvl_w (cam_pins + cam_w).          *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update camera save_file mario.
From SM64.Proofs Require Import WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation u := Ptrofs.unsigned.

Definition mf_ids : list ident :=
  [save_file._gCurrSaveFileNum; save_file._gCurrCourseNum; save_file._gSaveBuffer; camera._gCamera;
   camera._gCutsceneTimer; camera._sCutsceneShot; camera._gRecentCutscene;
   object_list_processor._gObjectListArray; object_list_processor._gMarioObject] ++ part_ids.
(* ring links, active flags, script cursor; raw 49 action, 65 previous action, 51 timer, 29 / 30 the
   buddy's role and status, 6 7 8 position, 12 forward speed; hitbox radius; raw 42 interact type, 66 subtype *)
Definition mf_cells : list (Z * memory_chunk) :=
  [(96, Mint32); (100, Mint32); (116, Mint16signed); (460, Mint32); (332, Mint32); (396, Mint32); (340, Mint32);
   (252, Mint32); (256, Mint32); (160, Mfloat32); (O_POSY, Mfloat32); (168, Mfloat32); (184, Mfloat32);
   (504, Mfloat32); (304, Mint32); (400, Mint32)].
Definition MF_IST : Z := 308.
Definition READ_MESSAGE : int := Int.repr 178.

Definition same (m m' : mem) (ch : memory_chunk) (b : block) (z : Z) : Prop := Mem.load ch m' b z = Mem.load ch m b z.

(* a node reached from a list head *)
Inductive node (m : mem) : val -> block -> ptrofs -> Prop :=
  | nd_here : forall b o, node m (Vptr b o) b o
  | nd_next : forall b o nx b' o', Mem.loadv Mint32 m (Vptr b (Ptrofs.add o (Ptrofs.repr SN_NEXT))) = Some nx ->
      node m nx b' o' -> node m (Vptr b o) b' o'.

Section MF.
Variable ge : genv.
Variable bm : block.

(* slot k of the pool, in Mario's collided list or a cannon of the level *)
Definition touched (m : mem) (pool : block) (mo : ptrofs) (k : Z) : Prop :=
  (exists n i, Mem.load Mint16signed m pool (u mo + NUMCOLL_OFF) = Some (Vint n) /\ 0 <= i < Int.signed n /\ i < 4
     /\ Mem.load Mint32 m pool (u mo + COLL_OFF + 4 * i) = Some (Vptr pool (Ptrofs.repr (k * 608))))
  \/ cannon_obj_ok m pool (k * 608).

(* slot k is a whole object away from Mario's: the consumer, who knows his slot, gets it from k <> his *)
Definition apart_mo (mo : ptrofs) (k : Z) : Prop := u mo + 608 <= k * 608 \/ k * 608 + 608 <= u mo.

Record MF (m m' : mem) : Prop := {
  mf_nb : Ple (Mem.nextblock m) (Mem.nextblock m');
  mf_gl : forall id b ch z, In id mf_ids -> Genv.find_symbol ge id = Some b -> same m m' ch b z;
  mf_cut : forall b, Genv.find_symbol ge camera._sObjectCutscene = Some b ->
    same m m' Mint8unsigned b 0 \/ Mem.load Mint8unsigned m' b 0 = Some (Vint READ_MESSAGE);
  mf_cam : forall bc b o, Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
    same m m' Mint8unsigned b (u o + 48);
  mf_mo : same m m' Mint32 bm MARIOOBJ_OFF;
  mf_num : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    same m m' Mint16signed pool (u mo + NUMCOLL_OFF);
  mf_coll : forall pool mo i, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= i < 4 ->
    same m m' Mint32 pool (u mo + COLL_OFF + 4 * i);
  mf_rad : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) ->
    same m m' Mfloat32 pool (u mo + 504);
  mf_pool : forall pool mo k d ch, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
    apart_mo mo k -> In (d, ch) mf_cells -> same m m' ch pool (k * 608 + d);
  mf_ist : forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
    apart_mo mo k -> same m m' Mint32 pool (k * 608 + MF_IST) \/ touched m pool mo k;
  mf_node : forall hd b o d, part_head ge m hd -> node m hd b o -> d = SN_NEXT \/ d = SN_SURF ->
    same m m' Mint32 b (u (Ptrofs.add o (Ptrofs.repr d)));
  mf_surf : forall hd b o ch d, part_head ge m hd -> on_list m hd (Vptr b o) -> 0 <= d -> d + size_chunk ch <= 48 ->
    same m m' ch b (u (Ptrofs.add o (Ptrofs.repr d))) }.

Lemma MF_refl : forall m, MF m m.
Proof. intros m. split; intros; try reflexivity; left; reflexivity. Qed.

(* ---- the lists read the same ---- *)
Section TWO.
Variables m m' : mem.
Hypothesis K : MF m m'.
Lemma part_iff : forall hd, part_head ge m' hd <-> part_head ge m hd.
Proof.
  intros hd. unfold part_head. split; intros (id & bp & o & I & S & L); exists id, bp, o; (split; [ exact I | split; [ exact S | ] ]);
    cbn [Mem.loadv] in *; pose proof (mf_gl _ _ K id bp Mint32 (u o) (in_or_app _ _ _ (or_intror I)) S) as E; unfold same in E; congruence.
Qed.
Lemma node_fw : forall hd b o, part_head ge m hd -> node m hd b o -> node m' hd b o.
Proof.
  intros hd b o P. pose proof (fun b o d => mf_node _ _ K hd b o d P) as C. clear P. intros N.
  induction N as [ b o | b o nx b' o' L N IH ]; [ constructor | ].
  apply nd_next with nx.
  - cbn [Mem.loadv] in *. rewrite (C b o SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
  - apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma on_fw : forall hd s, part_head ge m hd -> on_list m hd s -> on_list m' hd s.
Proof.
  intros hd s P. pose proof (fun b o d => mf_node _ _ K hd b o d P) as C. clear P. intros O.
  induction O as [ bn on s L | bn on nx s L O IH ].
  - apply ol_here. cbn [Mem.loadv] in *. rewrite (C bn on SN_SURF (nd_here _ _ _) (or_intror eq_refl)). exact L.
  - apply ol_next with nx.
    + cbn [Mem.loadv] in *. rewrite (C bn on SN_NEXT (nd_here _ _ _) (or_introl eq_refl)). exact L.
    + apply IH. intros b1 o1 d N1. apply C. exact (nd_next _ _ _ _ _ _ L N1).
Qed.
Lemma touched_bk : forall pool mo k, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> 0 <= k < 240 ->
  apart_mo mo k -> touched m' pool mo k -> touched m pool mo k.
Proof.
  intros pool mo k M R N [(n & i & Ln & Ri & R4 & Li) | (y & Iy & Ly)]; [ left | right ].
  - exists n, i. rewrite (mf_num _ _ K _ _ M) in Ln. rewrite (mf_coll _ _ K _ _ i M ltac:(lia)) in Li. auto.
  - exists y. split; [ exact Iy | ].
    rewrite (mf_pool _ _ K pool mo k O_POSY Mfloat32 M R N ltac:(unfold mf_cells; cbn [In]; auto 20)) in Ly. exact Ly.
Qed.
End TWO.

Lemma MF_trans : forall m1 m2 m3, MF m1 m2 -> MF m2 m3 -> MF m1 m3.
Proof.
  intros m1 m2 m3 A B.
  assert (MO : forall v, Mem.load Mint32 m1 bm MARIOOBJ_OFF = Some v -> Mem.load Mint32 m2 bm MARIOOBJ_OFF = Some v)
    by (intros v L; rewrite (mf_mo _ _ A); exact L).
  split.
  - exact (Ple_trans _ _ _ (mf_nb _ _ A) (mf_nb _ _ B)).
  - intros id b ch z I S. exact (eq_trans (mf_gl _ _ B id b ch z I S) (mf_gl _ _ A id b ch z I S)).
  - intros b S. destruct (mf_cut _ _ B b S) as [E | E]; [ | right; exact E ].
    destruct (mf_cut _ _ A b S) as [E1 | E1]; [ left; exact (eq_trans E E1) | right; exact (eq_trans E E1) ].
  - intros bc b o S L. refine (eq_trans (mf_cam _ _ B bc b o S _) (mf_cam _ _ A bc b o S L)).
    rewrite (mf_gl _ _ A camera._gCamera bc Mint32 0 ltac:(unfold mf_ids; cbn [In app]; auto 20) S). exact L.
  - exact (eq_trans (mf_mo _ _ B) (mf_mo _ _ A)).
  - intros pool mo M. exact (eq_trans (mf_num _ _ B _ _ (MO _ M)) (mf_num _ _ A _ _ M)).
  - intros pool mo i M I. exact (eq_trans (mf_coll _ _ B _ _ i (MO _ M) I) (mf_coll _ _ A _ _ i M I)).
  - intros pool mo M. exact (eq_trans (mf_rad _ _ B _ _ (MO _ M)) (mf_rad _ _ A _ _ M)).
  - intros pool mo k d ch M R N I.
    exact (eq_trans (mf_pool _ _ B _ _ _ _ _ (MO _ M) R N I) (mf_pool _ _ A _ _ _ _ _ M R N I)).
  - intros pool mo k M R N. destruct (mf_ist _ _ B _ _ k (MO _ M) R N) as [E | T].
    + destruct (mf_ist _ _ A _ _ k M R N) as [E1 | T]; [ left; exact (eq_trans E E1) | right; exact T ].
    + right. exact (touched_bk _ _ A _ _ _ M R N T).
  - intros hd b o d P N D.
    exact (eq_trans (mf_node _ _ B hd b o d (proj2 (part_iff _ _ A hd) P) (node_fw _ _ A hd b o P N) D) (mf_node _ _ A hd b o d P N D)).
  - intros hd b o ch d P O D1 D2.
    exact (eq_trans (mf_surf _ _ B hd b o ch d (proj2 (part_iff _ _ A hd) P) (on_fw _ _ A hd _ P O) D1 D2) (mf_surf _ _ A hd b o ch d P O D1 D2)).
Qed.

(* ---- from a walk's frame ---- *)
Hypothesis Hbm : Genv.find_symbol ge level_update._gMarioStates = Some bm.

Lemma not_rblk : forall rl b z n, ~ rblk rl b -> roff rl b z n.
Proof. intros rl b z n H b' o s I. left. intros ->. apply H. exists o. exact (regs_in _ _ _ _ I). Qed.

(* a global that is not one of the regions *)
Lemma sym_off : forall m d id b, ffw_facts ge bm m d ->
  existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = false ->
  Genv.find_symbol ge id = Some b -> ~ rblk (ff_rl_of bm d) b.
Proof.
  intros m d id b F N S R.
  assert (X : forall id', In id' (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) ->
              Genv.find_symbol ge id' = Some b -> False).
  { intros id' I S'. assert (E : id' = id) by (eapply Genv.genv_vars_inj; [ exact S' | exact S ]). subst id'.
    assert (Y : existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = true)
      by (apply existsb_exists; exists id; split; [ exact I | apply Pos.eqb_refl ]). congruence. }
  destruct (ffw_rl_cases ge bm m d b F R) as [-> | [-> | [-> | (id' & I' & S')]]].
  - exact (X _ (or_introl eq_refl) Hbm).
  - exact (X _ (or_intror (or_introl eq_refl)) (ff_Spool _ _ _ _ F)).
  - pose proof (Genv.genv_symb_range ge id S) as G. pose proof (ff_Dbt _ _ _ _ F). unfold Plt, Ple in *. lia.
  - exact (X _ (or_intror (or_intror I')) S').
Qed.

(* the camera's cutscene byte is off the regions (the animation buffer is the only one in its block) *)
Lemma cam_off : forall m d bc b o, ffw_facts ge bm m d -> lvl_w ge m ->
  Genv.find_symbol ge camera._gCamera = Some bc -> Mem.load Mint32 m bc 0 = Some (Vptr b o) ->
  Plt b (Mem.nextblock m) /\ roff (ff_rl_of bm d) b (u o + 48) 1.
Proof.
  intros m d bc b o F LV S L.
  destruct (lvl_w_cam _ _ LV) as (_ & CB & (PIN & _) & _).
  destruct (PIN bc S b o L) as (ga & bad & o1 & Sg & Lg & Lc).
  destruct (CB ga bad o1 Sg Lg) as (cb & co & Lc' & Pg & BT & (n & Ln & _) & _).
  rewrite Lc in Lc'. injection Lc' as <- <-.
  split.
  { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies; [ eapply Mem.load_valid_access; exact Ln | constructor ]. }
  assert (NS : forall id x, Genv.find_symbol ge id = Some x -> x <> b)
    by (intros id x Sx ->; pose proof (Genv.genv_symb_range ge id Sx); unfold Plt, Ple in *; lia).
  pose proof (BT _ _ _ (ff_S5 _ _ _ _ F) (ff_Lb _ _ _ _ F)) as BB.
  destruct (eq_block b (fw_bt d)) as [-> | Nb].
  - destruct BB as [BB | BB]; [ destruct (BB eq_refl) | ].
    intros b' o' s I. destruct (eq_block b' (fw_bt d)) as [-> | N']; [ right | left; exact N' ].
    pose proof (ff_S1 _ _ _ _ F). pose proof (ff_S2 _ _ _ _ F). pose proof (ff_S3 _ _ _ _ F). pose proof (ff_S5 _ _ _ _ F).
    pose proof (ff_S6 _ _ _ _ F). pose proof (ff_S7 _ _ _ _ F). pose proof (ff_S8 _ _ _ _ F). pose proof (ff_SL _ _ _ _ F).
    pose proof (ff_SP _ _ _ _ F). pose proof (ff_SR _ _ _ _ F). pose proof (ff_SRC _ _ _ _ F). pose proof (ff_SMS _ _ _ _ F).
    pose proof (ff_SBS _ _ _ _ F). pose proof (ff_SFA _ _ _ _ F). pose proof (ff_Spool _ _ _ _ F).
    unfold ff_rl_of, ff_rl in I. cbn [map rregs In] in I.
    repeat (destruct I as [I | I];
      [ first [ (injection I as E2 E3; rewrite <- E2, <- E3; change (Int.unsigned (Int.repr AnimData.BUFSZ)) with AnimData.BUFSZ; unfold CAM_SZ in BB; lia)
              | (exfalso; injection I as E1 E2 E3; match goal with Sx : Genv.find_symbol _ _ = Some ?x, E1 : ?x = fw_bt d |- _ => exact (NS _ _ Sx E1) end) ] | ]).
    destruct I.
  - apply not_rblk. intros R. destruct (ffw_rl_cases ge bm m d b F R) as [E | [E | [E | (id & _ & Sx)]]].
    + exact (NS _ _ Hbm (eq_sym E)).
    + exact (NS _ _ (ff_Spool _ _ _ _ F) (eq_sym E)).
    + exact (Nb E).
    + exact (NS _ _ Sx eq_refl).
Qed.

(* THE WALKS' FORM: KbRow / FfRow / AhwRow / LedgeRow / PoleRowT prove every
   premise but the radius (OFF, OBJ, and CO for the object's cells). *)
Theorem mf_off : forall m m' d, ffw ge bm m -> ffw_facts ge bm m d -> lvl_w ge m ->
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  keepR (ff_rl_of bm d) m m' ->
  (forall ch z, z + size_chunk ch <= u (fw_oo d) \/ u (fw_oo d) + SZ_OBJECT <= z -> same m m' ch (fw_bo d) z) ->
  same m m' Mint32 bm MARIOOBJ_OFF ->
  same m m' Mint16signed (fw_bo d) (u (fw_oo d) + NUMCOLL_OFF) ->
  (forall i, 0 <= i < 4 -> same m m' Mint32 (fw_bo d) (u (fw_oo d) + COLL_OFF + 4 * i)) ->
  same m m' Mfloat32 (fw_bo d) (u (fw_oo d) + 504) ->
  MF m m'.
Proof.
  intros m m' d (GN & _ & _) F LV NB OFF OBJ MO NC CC RAD.
  assert (MS : forall pool mo, Mem.load Mint32 m bm MARIOOBJ_OFF = Some (Vptr pool mo) -> pool = fw_bo d /\ mo = fw_oo d).
  { intros pool mo L. pose proof (ff_Lo _ _ _ _ F) as Lo. change FFW_OBJ with MARIOOBJ_OFF in Lo.
    rewrite Lo in L. injection L as <- <-. auto. }
  assert (GB : forall id b, Genv.find_symbol ge id = Some b -> Plt b (Mem.nextblock m))
    by (intros id b S; pose proof (Genv.genv_symb_range ge id S); unfold Plt, Ple in *; lia).
  assert (GK : forall id b ch z, existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids) = false ->
    Genv.find_symbol ge id = Some b -> same m m' ch b z)
    by (intros id b ch z N S; exact (OFF ch b z (GB id b S) (not_rblk _ _ _ _ (sym_off m d id b F N S)))).
  pose proof (ff_W _ _ _ _ F) as (_ & _ & W3 & W4 & _).
  split.
  - exact NB.
  - intros id b ch z I S. refine (GK id b ch z _ S). revert id I S. intros id I _.
    assert (E : forallb (fun id => negb (existsb (Pos.eqb id) (level_update._gMarioStates :: object_list_processor._gObjectPool :: ffw_reg_ids))) mf_ids = true)
      by (vm_compute; reflexivity).
    exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) E id I)).
  - intros b S. left. exact (GK camera._sObjectCutscene b _ _ ltac:(vm_compute; reflexivity) S).
  - intros bc b o S L. destruct (cam_off m d bc b o F LV S L) as (V & R). exact (OFF Mint8unsigned b _ V R).
  - exact MO.
  - intros pool mo L. destruct (MS _ _ L) as (-> & ->). exact NC.
  - intros pool mo i L I. destruct (MS _ _ L) as (-> & ->). exact (CC i I).
  - intros pool mo L. destruct (MS _ _ L) as (-> & ->). exact RAD.
  - intros pool mo k dd ch L R N I. destruct (MS _ _ L) as (-> & ->). apply OBJ. unfold apart_mo in N.
    assert (B : 0 <= dd /\ dd + size_chunk ch <= 608).
    { clear -I. unfold mf_cells in I. cbn [In] in I.
      repeat (destruct I as [I | I]; [ injection I as <- <-; vm_compute; split; discriminate | ]). destruct I. }
    unfold SZ_OBJECT. lia.
  - intros pool mo k L R N. destruct (MS _ _ L) as (-> & ->). left. apply OBJ. unfold apart_mo in N.
    unfold SZ_OBJECT, MF_IST. cbn [size_chunk]. lia.
  - intros hd b o dd P N D. pose proof (W3 hd P) as W. clear P. induction N as [ b o | b o nx b' o' L N IH ].
    + inversion W as [| bn on nx V O L W' ]; subst. apply OFF; [ exact V | exact (O dd D) ].
    + inversion W as [| bn on nx' V O L' W' ]; subst. rewrite L in L'. injection L' as <-. exact (IH W').
  - intros hd b o ch dd P O D1 D2. destruct (W4 hd _ P O) as (b' & o' & E & V & Oo & R & _). injection E as <- <-.
    apply OFF; [ exact V | ]. pose proof (size_chunk_pos ch) as Sz. pose proof (Ptrofs.unsigned_range o) as Uo.
    unfold SZ_SURFACE in *. assert (EM : Ptrofs.modulus = 4294967296) by reflexivity. assert (MU : Ptrofs.max_unsigned = 4294967295) by reflexivity.
    assert (X : u (Ptrofs.add o (Ptrofs.repr dd)) = u o + dd).
    { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr dd) by lia. apply Ptrofs.unsigned_repr. lia. }
    rewrite X. apply (roff_sub _ _ _ _ _ _ R); lia.
Qed.
End MF.
