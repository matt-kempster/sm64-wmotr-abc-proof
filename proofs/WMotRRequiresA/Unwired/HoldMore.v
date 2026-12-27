(* ======================================================================= *)
(* HoldMore.v -- five more clauses of H (LidHold, LidPlace), which Mario's   *)
(* own code needs (the GAPS of MarioHold's plan):                           *)
(*   bud_type   the buddy's interact type is 0 (not yet updated) or text,    *)
(*              and then his subtype has the NPC bit and not the SIGN bit;   *)
(*              and his hitboxDownOffset is +0 (nobody of his writes it)     *)
(*   walls_off  the two wall lists (static and dynamic) of the partition     *)
(*              cell of the strip beside the buddy hold only walls that      *)
(*              push no point of the strip, at any height, for a radius up   *)
(*              to 50; the same for the cell of the entry point, while a     *)
(*              lid of an unlocked level is still there and Mario is at the  *)
(*              entry; and those of the buddy's point, for a radius up to    *)
(*              100, his own (his_walls)                                    *)
(*   his_y      while he talks, or is at the entry and a lid of an unlocked  *)
(*              level is still there, Mario's y is in -8000 .. 8000 (over    *)
(*              the death plane)                                            *)
(*   dlg_ok     in WAIT or READ his state and his object stand beside the    *)
(*              buddy (FOUND: of the state alone the clause is not kept by   *)
(*              the platform move and the pole's push), his y is in          *)
(*              -8000 .. 8000, and READ's actionState is at most 23.  Over    *)
(*              a whole talk: WAIT is entered by interact_text beside him,    *)
(*              READ (state 0) by the buddy from WAIT; the state goes up to  *)
(*              8, waits there, 9 when the dialog closes, one up a frame to  *)
(*              23, and at 23 the action changes                             *)
(*   his_box    his hitbox: radius 0 .. 50, height 0 .. 160 (37 and 160     *)
(*              once his script has run, 50 and 100 as he is spawned)        *)
(* FOUND: "every dynamic wall is over 60 from the entry point" is false of   *)
(* a loaded exclamation box: the one at (-400, -120) loads at scale 2, so    *)
(* its side is the plane z = -68, 52 from z = -16.  50 is what the wall      *)
(* tests need, and the clause says just that.  And two static walls are not  *)
(* far as planes (x = 3607, 3811, the cannon's shaft): their edges reject.   *)
(* more_b checks it all; HoldMoreStart runs it at the real start.           *)
(* Not used by a capstone yet.                                              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Memory Globalenvs Clight.
From SM64.Generated Require object_list_processor level_update.
From SM64.Proofs.WMotRRequiresA Require Import WMotRWorld FloorList.
From SM64.Proofs.WMotRRequiresA Require ObjWorld SquishStart.
From SM64.Proofs.WMotRRequiresA.Unwired Require Import LidHold WallOff.
Import ListNotations.
Module SQ := SquishStart.
Local Open Scope Z_scope.
Local Notation F32 := (Binary.is_finite 24 128).

(* ---- 1. the clauses ---- *)
Definition O_SUBT : Z := raw 66.          (* oInteractionSubtype *)
Definition O_HHGT : Z := 508.             (* hitboxHeight *)
Definition M_PY : Z := 64.
Definition TEXT : int := Int.repr 8388608. (* INTERACT_TEXT = 1 << 23 *)
Definition NPC : int := Int.repr 16384.    (* INT_SUBTYPE_NPC *)
Definition SIGN : int := Int.repr 4096.    (* INT_SUBTYPE_SIGN *)

Definition bud_type (m : mem) (pool : block) (k : Z) : Prop :=
  (exists t, Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) = Some (Vint t)
    /\ (t = Int.zero \/ t = TEXT /\ exists s, Mem.load Mint32 m pool (k * OW.OSZ + O_SUBT) = Some (Vint s)
          /\ Int.eq (Int.and s NPC) Int.zero = false /\ Int.and s SIGN = Int.zero))
  /\ Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF) = Some (Vsingle Float32.zero).

(* the wall list head of a cell: word 0 of partition[z][x][2], 8 bytes each *)
Definition wcell (cz cx : Z) : Z := 8 * (3 * (16 * cz + cx) + 2).
Definition C_STRIP : Z := wcell 12 11.
Definition C_ENTRY : Z := wcell 7 7.
Definition wall_hd (ge : genv) (m : mem) (c : Z) (hd : val) : Prop :=
  exists id bp, In id part_ids /\ Genv.find_symbol ge id = Some bp /\ Mem.load Mint32 m bp c = Some hd.
Definition off_at (ge : genv) (m : mem) (c : Z) (at_ : float32 -> float32 -> float32 -> bool) : Prop :=
  forall hd s x y z r, wall_hd ge m c hd -> on_list m hd s -> at_ x y z = true -> F32 y = true ->
    F32 r = true -> Float32.cmp Cle r f50 = true -> smiss m s x y z r.
Definition at_entry (x z : float32) : bool := feq x (-67) && feq z (-16).
Definition at_strip (x _ z : float32) : bool := near x z.
(* 2026-12-27, REPAIRED: at every y this was FALSE once the wing cap box at
   (-400, 1960, -120) loads: its walls lie in the entry's cell.  They end
   below y 2431, and he is at 2669 there (WMotREntry.entry_y_val) *)
Definition at_gate (x y z : float32) : bool := at_entry x z && Float32.cmp Cge y (fi 2500).
(* no wall of his cell pushes the buddy's point (3684, 4660), radius to 100.
   A dynamic wall is at z >= 4970, x <= 3000 or z <= 2000 (LidHold.aside) *)
Definition f100 : float32 := fi 100.
Definition at_bud (x z : float32) : bool := btw 3684 3684 x && btw 4660 4660 z.
Definition his_walls (ge : genv) (m : mem) : Prop :=
  forall hd s x y z r, wall_hd ge m C_STRIP hd -> on_list m hd s -> at_bud x z = true -> F32 y = true ->
    F32 r = true -> Float32.cmp Cle r f100 = true -> smiss m s x y z r.
Definition walls_off (ge : genv) (m : mem) (v : view) : Prop :=
  off_at ge m C_STRIP at_strip
  /\ (v_unl v = true -> v_lids v <> [] -> entry v = true -> off_at ge m C_ENTRY at_gate)
  /\ his_walls ge m.

(* 2026-12-27, REPAIRED: the entry half asked nothing of the lids, and then a
   platform's push may move his y (HoldFrame.platv holds him still only at the
   gate): now as walls_off's second clause, unlocked with a lid *)
Definition at_y (v : view) : Prop := talk v = true \/ (v_unl v = true /\ v_lids v <> [] /\ entry v = true).
Definition his_y (ge : genv) (m : mem) (v : view) : Prop := at_y v ->
  exists b y, Genv.find_symbol ge level_update._gMarioStates = Some b
    /\ Mem.load Mfloat32 m b M_PY = Some (Vsingle y) /\ btw (-8000) 8000 y = true.
Definition is_dlg (x : Z) : Prop := x = A_WAIT \/ x = A_READ.
Definition dlg_ok (ge : genv) (m : mem) (v : view) : Prop := is_dlg (v_act v) ->
  near (v_sx v) (v_sz v) = true /\ near (v_ox v) (v_oz v) = true /\ (v_act v = A_READ -> v_st v <= 23)
  /\ exists b y, Genv.find_symbol ge level_update._gMarioStates = Some b
    /\ Mem.load Mfloat32 m b M_PY = Some (Vsingle y) /\ btw (-8000) 8000 y = true.
(* what dlg_ok reads of the view *)
Definition dlgv (v : view) := (v_act v, v_st v, (v_sx v, v_sz v), (v_ox v, v_oz v)).
Lemma dlg_mv : forall (ge : genv) m m' v w, dlgv w = dlgv v ->
  (forall b, Genv.find_symbol ge level_update._gMarioStates = Some b -> forall x, Mem.load Mfloat32 m b M_PY = Some x -> Mem.load Mfloat32 m' b M_PY = Some x) ->
  dlg_ok ge m v -> dlg_ok ge m' w.
Proof.
  intros ge m m' v w E K H D. unfold dlgv in E. injection E as E1 E2 E3 E4 E5 E6. rewrite E1 in D |- *. rewrite E2, E3, E4, E5, E6.
  destruct (H D) as (N1 & N2 & L & b & y & Sb & Ly & By). split; [ exact N1 | split; [ exact N2 | split; [ exact L | ] ] ].
  exists b, y. split; [ exact Sb | split; [ exact (K b Sb _ Ly) | exact By ] ].
Qed.
Definition his_box (ge : genv) (m : mem) : Prop :=
  exists bg b o r h, Genv.find_symbol ge object_list_processor._gMarioObject = Some bg
    /\ Mem.load Mint32 m bg 0 = Some (Vptr b o)
    /\ Mem.load Mfloat32 m b (Ptrofs.unsigned o + O_HRAD) = Some (Vsingle r) /\ btw 0 50 r = true
    /\ Mem.load Mfloat32 m b (Ptrofs.unsigned o + O_HHGT) = Some (Vsingle h) /\ btw 0 160 h = true.

Definition more (ge : genv) (m : mem) : Prop :=
  exists v pool la bk, rd_view ge m = Some v
    /\ Genv.find_symbol ge object_list_processor._gObjectPool = Some pool
    /\ Genv.find_symbol ge object_list_processor._gObjectListArray = Some la
    /\ ring_runs ge m pool la 4 BUDS = Some bk /\ (forall k, In k bk -> bud_type m pool k)
    /\ walls_off ge m v /\ his_y ge m v /\ his_box ge m /\ dlg_ok ge m v.

(* ---- 2. the check ---- *)
Definition bud_type_b (m : mem) (pool : block) (k : Z) : bool :=
  match CM.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF) with Some (Vsingle d) => if Float32.eq_dec d Float32.zero then true else false | _ => false end &&
  match CM.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE) with
  | Some (Vint t) => Int.eq t Int.zero || Int.eq t TEXT &&
      match CM.load Mint32 m pool (k * OW.OSZ + O_SUBT) with
      | Some (Vint s) => negb (Int.eq (Int.and s NPC) Int.zero) && Int.eq (Int.and s SIGN) Int.zero
      | _ => false end
  | _ => false end.
Lemma bud_type_ok : forall m pool k, bud_type_b m pool k = true -> bud_type m pool k.
Proof.
  intros m pool k H. unfold bud_type_b in H. apply andb_prop in H as (D & H). rewrite !CM.load_eq in *. unfold bud_type. split.
  2: { destruct (Mem.load Mfloat32 m pool (k * OW.OSZ + HITBOX_DOWN_OFF)) as [[ | | | | d | ]|]; try discriminate D. destruct (Float32.eq_dec d Float32.zero) as [-> |]; [ reflexivity | discriminate D ]. }
  destruct (Mem.load Mint32 m pool (k * OW.OSZ + O_INTERACT_TYPE)) as [[ | t | | | | ]|]; try discriminate H.
  exists t. split; [ reflexivity | ]. apply orb_prop in H as [H | H]; [ left; exact (Int.same_if_eq _ _ H) | right ].
  apply andb_prop in H as (A & H). split; [ exact (Int.same_if_eq _ _ A) | ].
  destruct (Mem.load Mint32 m pool (k * OW.OSZ + O_SUBT)) as [[ | s | | | | ]|]; try discriminate H.
  apply andb_prop in H as (B & C). apply negb_true_iff in B. exists s. split; [ reflexivity | ].
  split; [ exact B | exact (Int.same_if_eq _ _ C) ].
Qed.

Definition surf_off (x0 x1 z0 z1 : Z) (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o => (Ptrofs.unsigned o + 48 <=? Ptrofs.max_unsigned)
      && match rd_wf m b (Ptrofs.unsigned o) with Some w => off_b x0 x1 z0 z1 w | None => false end
  | _ => true end.
Definition cell_b (x0 x1 z0 z1 c : Z) (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
    | Some bp => match CM.load Mint32 m bp c with Some hd => SQ.lwalk (surf_off x0 x1 z0 z1 m) OW.SFUEL m hd | None => true end
    | None => true end) part_ids.
Lemma cell_ok : forall x0 x1 z0 z1 c ge m at_, Z.abs x0 <= 20000 -> Z.abs x1 <= 20000 -> Z.abs z0 <= 20000 -> Z.abs z1 <= 20000 ->
  (forall x y z, at_ x y z = true -> btw x0 x1 x = true /\ btw z0 z1 z = true) ->
  cell_b x0 x1 z0 z1 c ge m = true -> off_at ge m c at_.
Proof.
  intros x0 x1 z0 z1 c ge m at_ X0 X1 Z0 Z1 A H hd s x y z r (id & bp & I & Hs & L) O P Fy Fr Hr.
  unfold cell_b in H. rewrite forallb_forall in H. specialize (H id I). rewrite Hs, CM.load_eq, L in H.
  pose proof (SQ.lwalk_sound _ _ _ _ _ H O) as K. intros b o ->. cbn [surf_off] in K. apply andb_prop in K as (K1 & K).
  split; [ exact (proj1 (Z.leb_le _ _) K1) | ].
  destruct (rd_wf m b (Ptrofs.unsigned o)) as [w|]; [ | discriminate K ]. exists w. split; [ reflexivity | ].
  destruct (A _ _ _ P) as (Bx & Bz). exact (off_ok x0 x1 z0 z1 w x y z r X0 X1 Z0 Z1 K Bx Bz Fy Fr Hr).
Qed.

Definition wall_b (m : mem) (s : val) : bool :=
  match s with
  | Vptr b o => (Ptrofs.unsigned o + 48 <=? Ptrofs.max_unsigned)
      && match rd_wf m b (Ptrofs.unsigned o) with Some w => off_b_at 100 3684 3684 4660 4660 w | None => false end
  | _ => true end.
Definition walls_b (ge : genv) (m : mem) : bool :=
  forallb (fun id => match Genv.find_symbol ge id with
    | Some bp => match CM.load Mint32 m bp C_STRIP with Some hd => SQ.lwalk (wall_b m) OW.SFUEL m hd | None => true end
    | None => true end) part_ids.
Lemma walls_b_ok : forall ge m, walls_b ge m = true -> his_walls ge m.
Proof.
  intros ge m H hd s x y z r (id & bp & I & Hs & L) O P Fy Fr Hr.
  unfold walls_b in H. rewrite forallb_forall in H. specialize (H id I). rewrite Hs, CM.load_eq, L in H.
  pose proof (SQ.lwalk_sound _ _ _ _ _ H O) as K. intros b o ->. cbn [wall_b] in K. apply andb_prop in K as (K1 & K).
  split; [ exact (proj1 (Z.leb_le _ _) K1) | ].
  destruct (rd_wf m b (Ptrofs.unsigned o)) as [w|]; [ | discriminate K ]. exists w. split; [ reflexivity | ].
  unfold at_bud in P. apply andb_prop in P as (Bx & Bz).
  exact (off_ok_at 100 3684 3684 4660 4660 w x y z r ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) K Bx Bz Fy Fr Hr).
Qed.

Lemma ceq_cle : forall a b, Float32.cmp Ceq a b = true -> Float32.cmp Cle a b = true /\ Float32.cmp Cle b a = true.
Proof.
  intros a b H. split; [ rewrite Float32.cmp_le_lt_eq, H; apply orb_true_r | ].
  change Cle with (swap_comparison Cge). rewrite Float32.cmp_swap, Float32.cmp_ge_gt_eq, H. apply orb_true_r.
Qed.
Lemma feq_btw : forall f z, feq f z = true -> btw z z f = true.
Proof. intros f z H. unfold feq in H. destruct (ceq_cle _ _ H) as (A & B). unfold btw. rewrite A, B. reflexivity. Qed.

Definition y_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mfloat32 level_update._gMarioStates M_PY with Some (Vsingle y) => btw (-8000) 8000 y | _ => false end.
Lemma y_ok : forall ge m v, y_b ge m = true -> his_y ge m v.
Proof.
  intros ge m v H _. unfold y_b, gl in H. destruct (Genv.find_symbol ge level_update._gMarioStates) as [b|]; [ | discriminate H ].
  rewrite CM.load_eq in H. destruct (Mem.load Mfloat32 m b M_PY) as [[ | | | | y | ]|] eqn:L; try discriminate H. exists b, y. auto.
Qed.
Definition dlg_b (v : view) : bool :=
  negb (v_act v =? A_WAIT) && negb (v_act v =? A_READ) || near (v_sx v) (v_sz v) && near (v_ox v) (v_oz v) && (v_st v <=? 23).
Lemma dlg_b_ok : forall ge m v, dlg_b v = true -> y_b ge m = true -> dlg_ok ge m v.
Proof.
  intros ge m v H Y D. unfold dlg_b in H. apply orb_prop in H as [H | H].
  - exfalso. apply andb_prop in H as (H1 & H2). apply negb_true_iff, Z.eqb_neq in H1, H2. destruct D; contradiction.
  - apply andb_prop in H as (N & L). apply andb_prop in N as (N & No). apply Z.leb_le in L. split; [ exact N | split; [ exact No | ] ]. split; [ intros _; exact L | ].
    unfold y_b, gl in Y. destruct (Genv.find_symbol ge level_update._gMarioStates) as [b|]; [ | discriminate Y ].
    rewrite CM.load_eq in Y. destruct (Mem.load Mfloat32 m b M_PY) as [[ | | | | y | ]|] eqn:E; try discriminate Y. exists b, y. auto.
Qed.
Definition box_b (ge : genv) (m : mem) : bool :=
  match gl ge m Mint32 object_list_processor._gMarioObject 0 with
  | Some (Vptr b o) =>
      match CM.load Mfloat32 m b (Ptrofs.unsigned o + O_HRAD), CM.load Mfloat32 m b (Ptrofs.unsigned o + O_HHGT) with
      | Some (Vsingle r), Some (Vsingle h) => btw 0 50 r && btw 0 160 h
      | _, _ => false end
  | _ => false end.
Lemma box_ok : forall ge m, box_b ge m = true -> his_box ge m.
Proof.
  intros ge m H. unfold box_b, gl in H. destruct (Genv.find_symbol ge object_list_processor._gMarioObject) as [bg|] eqn:S; [ | discriminate H ].
  rewrite CM.load_eq in H. destruct (Mem.load Mint32 m bg 0) as [[ | | | | | b o ]|] eqn:L; try discriminate H. rewrite !CM.load_eq in H.
  destruct (Mem.load Mfloat32 m b (Ptrofs.unsigned o + O_HRAD)) as [[ | | | | r | ]|] eqn:Lr; try discriminate H.
  destruct (Mem.load Mfloat32 m b (Ptrofs.unsigned o + O_HHGT)) as [[ | | | | h | ]|] eqn:Lh; try discriminate H.
  apply andb_prop in H as (A & B). exists bg, b, o, r, h. auto 7.
Qed.

(* one buddy, and the strip's cell has a static wall (the check is not empty) *)
Definition some_wall (ge : genv) (m : mem) : bool :=
  existsb (fun id => match gl ge m Mint32 id C_STRIP with Some (Vptr _ _) => true | _ => false end) part_ids.
Definition more_b (ge : genv) (m : mem) : bool :=
  match rd_view ge m, Genv.find_symbol ge object_list_processor._gObjectPool, Genv.find_symbol ge object_list_processor._gObjectListArray with
  | Some v, Some pool, Some la =>
      match ring_runs ge m pool la 4 BUDS with
      | Some bk => Nat.eqb (List.length bk) 1 && some_wall ge m && forallb (bud_type_b m pool) bk
          && cell_b 3500 3870 4480 4840 C_STRIP ge m && cell_b (-67) (-67) (-16) (-16) C_ENTRY ge m && walls_b ge m && y_b ge m && box_b ge m && dlg_b v
      | None => false end
  | _, _, _ => false end.
Theorem more_ok : forall ge m, more_b ge m = true -> more ge m.
Proof.
  intros ge m H. unfold more_b in H. unfold more. destruct (rd_view ge m) as [v|]; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectPool) as [pool|]; [ | discriminate H ].
  destruct (Genv.find_symbol ge object_list_processor._gObjectListArray) as [la|]; [ | discriminate H ].
  destruct (ring_runs ge m pool la 4 BUDS) as [bk|] eqn:R; [ | discriminate H ].
  repeat match type of H with (?a && ?b)%bool = true => apply andb_prop in H as (H & ?) end.
  exists v, pool, la, bk. repeat (split; [ first [ reflexivity | exact R ] | ]).
  match goal with K : forallb _ bk = true |- _ => rewrite forallb_forall in K; rename K into B end.
  split; [ intros k I; exact (bud_type_ok _ _ _ (B k I)) | ].
  split; [ split | split; [ apply y_ok; assumption | split; [ apply box_ok; assumption | apply dlg_b_ok; assumption ] ] ].
  - apply (cell_ok 3500 3870 4480 4840); try lia; [ | assumption ].
    intros x y0 z N. unfold at_strip, near in N. apply andb_prop in N. exact N.
  - split; [ | apply walls_b_ok; assumption ]. intros _ _ _. apply (cell_ok (-67) (-67) (-16) (-16)); try lia; [ | assumption ].
    intros x y0 z N. unfold at_gate, at_entry in N. apply andb_prop in N as (N & _). apply andb_prop in N as (A & C). split; apply feq_btw; assumption.
Qed.
