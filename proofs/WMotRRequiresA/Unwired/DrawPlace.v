(* ======================================================================= *)
(* DrawPlace.v (unwired, docs/drawing-plan.md step 7) -- DrawStart from       *)
(* places and values.                                                        *)
(*   ND, TY   the nodes and their types, fixed: the 240 slots (24), the       *)
(*            global gObjParentGraphNode (10), all others in the main pool     *)
(*            block pb (static nodes, loaded with the level)                  *)
(*   Lay      no memory in it: where the nodes lie                            *)
(*   Al m     the allocations of the main pool in use: static nodes, camera,   *)
(*            surface pools, animation table and buffer, spawn infos           *)
(*   FR       none of them meets the free range [lo, hi)                       *)
(*   AP       none of the others meets a static node, and no two nodes meet    *)
(*   SRp      the bytes the drawing may write; no memory in it either          *)
(*   Val      the values: Slt (slots), Stc (static nodes), Glo (globals), MPv   *)
(*   place_start   Lay, FR, AP, Val -> DrawStart                              *)
(* One byte of a node is (offset, k): uq says which, and every separation      *)
(* between two kinds of node cells is a table fact about (type, k).           *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require rendering_graph_node memory game_init mario_misc mario behavior_actions envfx_snow camera level_update object_list_processor platform_displacement surface_load area level_geo.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawScene DrawList DrawLeaf DrawCall DrawNode DrawMenuKeep DrawRoot DrawStart.
From SM64.Proofs.WMotRRequiresA Require DrawHeap DrawEnvfx FootWalk FfWorld ObjWorld HoldRest.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module FF := FfWorld.
Module OW := ObjWorld.
Module HR := HoldRest.

(* the types and the sizes of their structs; 24 is a whole slot *)
Definition EXT : list (Z * Z) := [(1, 36); (2, 24); (4, 84); (10, 20); (11, 24); (21, 36); (22, 32); (23, 32); (24, 608); (25, 32); (26, 32); (27, 24); (28, 28);
  (40, 24); (41, 24); (47, 24); (259, 36); (268, 32); (276, 60); (298, 28); (300, 32); (302, 40)].
Definition ext (z : Z) : Z := match find (fun p => fst p =? z) EXT with Some (_, n) => n | None => 0 end.
Definition STRUCTS : list (Z * ident) := [(1, RGN._GraphNodeRoot); (2, RGN._GraphNodeOrthoProjection); (4, RGN._GraphNodeMasterList); (10, RGN._GraphNode); (11, RGN._GraphNodeLevelOfDetail);
  (21, RGN._GraphNodeTranslationRotation); (22, RGN._GraphNodeTranslation); (23, RGN._GraphNodeRotation); (24, RGN._Object); (25, RGN._GraphNodeAnimatedPart);
  (26, RGN._GraphNodeBillboard); (27, RGN._GraphNodeDisplayList); (28, RGN._GraphNodeScale); (40, RGN._GraphNodeShadow); (41, RGN._GraphNodeObjectParent); (47, RGN._GraphNodeCullingRadius);
  (259, RGN._GraphNodePerspective); (268, RGN._GraphNodeSwitchCase); (276, RGN._GraphNodeCamera); (298, RGN._GraphNodeGenerated); (300, RGN._GraphNodeBackground); (302, RGN._GraphNodeHeldObject)].
Lemma ext_ok : map (fun p => (fst p, match (prog_comp_env RGN.prog) ! (snd p) with Some c => co_sizeof c | None => 0 end)) STRUCTS = EXT.
Proof. vm_compute. reflexivity. Qed.

Definition TYS : list Z := map fst EXT.
Definition zm (z : Z) (l : list Z) : bool := existsb (Z.eqb z) l.
Definition PT : list Z := filter (fun z => negb (zm z [10; 24])) TYS.
Definition inr (a n k : Z) : bool := (a <=? k) && (k <? a + n).
Definition nw (n : Z) : Z := if n =? 0 then 4 else n.
(* the types base j of a callback's cell (j, d, n) can have *)
Definition alw (c : CB_.cb) (j : nat) (d n z : Z) : bool :=
  match j with
  | 0%nat => existsb (fun p => (fst p =? z) && Pos.eqb (snd p) (CB_.b_id c)) G_CB
  | 1%nat => if 24 <=? d then (if n =? 4 then z =? 28 else zm z [21; 22; 23]) else zm z PT
  | 2%nat => z =? 24
  | _ => false
  end.
Definition ents (P : CB_.cb -> nat -> Z -> Z -> Z -> bool) : bool :=
  forallb (fun c => forallb (fun e => forallb (fun z => negb (alw c (fst (fst e)) (snd (fst e)) (snd e) z) || P c (fst (fst e)) (snd (fst e)) (snd e) z) TYS) (CB_.b_W c)) CB_.ALL.

Definition cLk (z k : Z) : bool := inr 0 2 k || inr 8 4 k || inr 16 4 k || zm z LT && inr 20 4 k.
Definition cHd (z k : Z) : bool := (z =? 302) && inr 28 4 k || zm z LYT && inr 2 2 k.
Definition cTh (z k : Z) : bool := (z =? 24) && inr 80 4 k.
Definition cNW (z k : Z) : bool := negb (z =? 24) && inr 12 4 k || existsb (fun p => (z =? fst (fst p)) && inr (snd (fst p)) (snd p) k) NWT.
Definition cMn (z k : Z) : bool := (z =? 4) && inr 20 64 k.
Definition cJP (z k : Z) : bool := (z =? 302) && inr 24 4 k || (z =? 24) && inr 108 4 k.
Definition cEv (z k : Z) : bool := (z =? 298) && inr 24 4 k.
Definition cEW (z k : Z) : bool := (z =? 298) && (inr 2 2 k || inr 24 4 k).
Definition cW (z k : Z) : bool :=
  existsb (fun c => existsb (fun e => alw c (fst (fst e)) (snd (fst e)) (snd e) z && inr (snd (fst e)) (nw (snd e)) k) (CB_.b_W c)) CB_.ALL.
Definition cS (z k : Z) : bool := cTh z k || cNW z k || cMn z k || cEW z k || cW z k.

Definition ks (z : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat (ext z))).
Definition tdj (A B : Z -> Z -> bool) : bool := forallb (fun z => forallb (fun k => negb (A z k && B z k)) (ks z)) TYS.
Lemma ks_in : forall z k, 0 <= k < ext z -> In k (ks z).
Proof. intros z k H. unfold ks. apply in_map_iff. exists (Z.to_nat k). split; [ lia | apply in_seq; lia ]. Qed.
Lemma tdj_ok : forall A B, tdj A B = true -> forall z k, In z TYS -> 0 <= k < ext z -> A z k = true -> B z k = true -> False.
Proof.
  intros A B T z k I K HA HB. unfold tdj in T. rewrite forallb_forall in T. specialize (T _ I). rewrite forallb_forall in T.
  specialize (T _ (ks_in _ _ K)). rewrite HA, HB in T. discriminate T.
Qed.
Lemma zm_in : forall z l, In z l -> zm z l = true.
Proof. intros z l I. apply existsb_exists. exists z. split; [ exact I | apply Z.eqb_refl ]. Qed.
Lemma in_zm : forall z l, zm z l = true -> In z l.
Proof. intros z l H. apply existsb_exists in H as (x & I & E). apply Z.eqb_eq in E. subst x. exact I. Qed.
Lemma ents_ok : forall P, ents P = true -> forall c j d n z, In c CB_.ALL -> In (j, d, n) (CB_.b_W c) -> In z TYS -> alw c j d n z = true -> P c j d n z = true.
Proof.
  intros P H c j d n z Ic Iw Iz A. unfold ents in H. rewrite forallb_forall in H. specialize (H _ Ic). rewrite forallb_forall in H. specialize (H _ Iw).
  rewrite forallb_forall in H. specialize (H _ Iz). cbn [fst snd] in H. rewrite A in H. exact H.
Qed.
Lemma inr_i : forall a n k, a <= k < a + n -> inr a n k = true.
Proof. intros a n k H. unfold inr. apply andb_true_intro. split; [ apply Z.leb_le | apply Z.ltb_lt ]; lia. Qed.

(* the table facts *)
Lemma t_ext : forallb (fun z => 20 <=? ext z) TYS = true. Proof. vm_compute. reflexivity. Qed.
Lemma t_wr : tdj (fun z k => cTh z k || cNW z k) (fun z k => cLk z k || cHd z k || cMn z k || cJP z k || cEv z k) = true. Proof. vm_compute. reflexivity. Qed.
Lemma t_nt : tdj cNW cTh = true. Proof. vm_compute. reflexivity. Qed.
Lemma t_mn : tdj cMn (fun z k => cLk z k || cHd z k || cJP z k || cEv z k) = true. Proof. vm_compute. reflexivity. Qed.
Lemma t_w : tdj cW (fun z k => cLk z k || cTh z k || cMn z k || cJP z k || cEv z k) = true. Proof. vm_compute. reflexivity. Qed.
Lemma t_ew : tdj cEW (fun z k => cLk z k || cTh z k || cMn z k || cJP z k) = true. Proof. vm_compute. reflexivity. Qed.
Lemma e_fit : ents (fun c j d n z => (0 <=? d) && (0 <=? n) && (d + nw n <=? ext z)) = true. Proof. vm_compute. reflexivity. Qed.
Lemma e_far : ents (fun c j d n z => match j with 1%nat => negb (far c) || (d <? 24) | _ => true end) = true. Proof. vm_compute. reflexivity. Qed.
Lemma e_base : forallb (fun c => forallb (fun e => match fst (fst e) with 0%nat | 1%nat | 2%nat => true | 5%nat => negb (existsb (fun e' => CW.vcb (CB_.b_LK c) (fst (fst e')) (snd (fst e')) (snd e')) (CB_.b_W c)) | _ => false end) (CB_.b_W c)) CB_.ALL = true.
Proof. vm_compute. reflexivity. Qed.
Definition ovl (a n b l : Z) : bool := (a <? b + l) && (b <? a + n).
Lemma e_hd : ents (fun c j d n z => (negb (zm z LYT && ovl d (nw n) 2 2) || (d =? 2) && (n =? 2)) && (negb ((z =? 302) && ovl d (nw n) 28 4) || CW.vcb (CB_.b_LK c) j d n && (d =? 28))) = true.
Proof. vm_compute. reflexivity. Qed.
(* two cells of one callback in one node: the same, or apart *)
Lemma e_sep : ents (fun c j d n z => negb (CW.vcb (CB_.b_LK c) j d n) || forallb (fun e => negb (alw c (fst (fst e)) (snd (fst e)) (snd e) z) ||
  ((snd (fst e) =? d) && (snd e =? n) && CW.vcb (CB_.b_LK c) (fst (fst e)) (snd (fst e)) (snd e)) || (snd (fst e) + nw (snd e) <=? d) || (d + n <=? snd (fst e))) (CB_.b_W c)) = true.
Proof. vm_compute. reflexivity. Qed.

(* the globals this file separates: off the walk's own (G_WG, G_PG) *)
Definition NG : list ident := [level_update._gMarioStates; RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL; ME._sPoolListHeadR; RGN._gShowDebugText;
  RGN._gCurGraphNodeMasterList; RGN._gCurGraphNodeObject; RGN._gCurGraphNodeHeldObject; object_list_processor._gObjectPool; area._gObjParentGraphNode;
  behavior_actions._gMarioObject; envfx_snow._gEnvFxMode].
Lemma NG_ok : disj NG (G_WG ++ G_PG) = true. Proof. vm_compute. reflexivity. Qed.
(* the globals with bytes the drawing may write outside G_WG, and the pool's own *)
Definition SG_ : list ident := [RGN._gCurGraphNodeMasterList; RGN._gCurGraphNodeObject; RGN._gCurGraphNodeHeldObject; mario_misc._gBodyStates; object_list_processor._gObjectPool; area._gObjParentGraphNode].
Lemma PK_off : disj (RGN._gDisplayListHeap :: PKg) SG_ = true. Proof. vm_compute. reflexivity. Qed.
Lemma KP_off : disj (filter (fun g => negb (Pos.eqb g object_list_processor._gObjectPool)) G_kept) SG_ = true. Proof. vm_compute. reflexivity. Qed.
(* the bytes of a slot the drawing writes are off those the height proof reads *)
Lemma t_slot : forallb (fun p => forallb (fun k => negb (inr (fst p) (snd p - fst p) k && cS 24 k)) (ks 24)) ((276, 288) :: (400, 404) :: HR.slot_cells) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma t_slot_r : forallb (fun p => (0 <=? fst p) && (snd p <=? 608)) ((276, 288) :: (400, 404) :: HR.slot_cells) = true.
Proof. vm_compute. reflexivity. Qed.

Section PLACE.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables (bm bF bL bR bc pb bp bo : block) (lo hi : Z).
  Variable ND : block -> ptrofs -> Prop.
  Variable TY : block -> ptrofs -> Z.
  Notation u := Ptrofs.unsigned.
  Notation sym g b := (Genv.find_symbol ge g = Some b).
  Notation Nh := (hi - lo - 48).
  Notation slp k := (Ptrofs.repr (k * 608)).

  Record Lay : Prop := {
    y_bm : sym level_update._gMarioStates bm;
    y_bF : sym ME._sPoolFreeSpace bF;
    y_bL : sym ME._sPoolListHeadL bL;
    y_bR : sym ME._sPoolListHeadR bR;
    y_bc : sym RGN._gCurGraphNodeMasterList bc;
    y_bp : sym object_list_processor._gObjectPool bp;
    y_bo : sym area._gObjParentGraphNode bo;
    y_pb : forall g, Genv.find_symbol ge g <> Some pb;
    y_rng : 0 <= lo /\ lo + 64 <= hi /\ hi + 16 <= 4294967295 /\ hi - lo <= 2 ^ 30 /\ (hi - lo) mod 16 = 0;
    y_slot : forall k, 0 <= k < 240 -> ND bp (slp k);
    y_par : ND bo Ptrofs.zero;
    y_node : forall b o, ND b o -> (b = bp /\ TY b o = 24 /\ exists k, 0 <= k < 240 /\ u o = k * 608) \/ (b = bo /\ TY b o = 10 /\ u o = 0) \/
      (b = pb /\ In (TY b o) PT /\ u o + ext (TY b o) < Ptrofs.modulus) }.

  Inductive Al (m : mem) : block -> Z -> Z -> Prop :=
    | al_node : forall b o, ND b o -> b = pb -> Al m b (u o) (ext (TY b o))
    | al_cam : forall bg b o, sym camera._gCamera bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) -> Al m b (u o) FF.CAM_SZ
    | al_pool : forall id n bg b o, In (id, n) FF.cam_pools -> sym id bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) -> Al m b (u o) n
    | al_anim : forall d n bg b o, In (d, n) FF.ab_ptrs -> sym mario._gMarioAnimsBuf bg -> Mem.load Mint32 m bg d = Some (Vptr b o) -> Al m b (u o) n
    | al_si : forall bg b o, sym surface_load._sSurfaceNodePool bg -> Mem.load Mint32 m bg 0 = Some (Vptr b o) -> Al m b (u o - FF.SI_SPAN) FF.SI_SPAN.
  Definition FR (m : mem) : Prop := forall z n, Al m pb z n -> z + n <= lo \/ hi <= z.
  Record Pla (m : mem) : Prop := {
    p_fr : FR m;
    p_ap : forall o, ND pb o -> forall z n, Al m pb z n -> z = u o /\ n = ext (TY pb o) \/ z + n <= u o \/ u o + ext (TY pb o) <= z;
    p_ns : forall b z n, Al m b z n -> Mem.valid_block m b /\ forall g, Genv.find_symbol ge g <> Some b;
    p_pb : Mem.valid_block m pb;
    p_gl : forall g b, sym g b -> Mem.valid_block m b }.

  Definition slot_or0 (v : val) : Prop := v = Vint Int.zero \/ exists k, 0 <= k < 240 /\ v = Vptr bp (slp k).
  Definition stat_or0 (v : val) : Prop := v = Vint Int.zero \/ exists o, v = Vptr pb o /\ ND pb o.
  Record Slt (m : mem) : Prop := {
    s_tag : forall k, 0 <= k < 240 -> Mem.load Mint16signed m bp (k * 608) = Some (Vint (Int.repr 24));
    s_next : forall k v, 0 <= k < 240 -> Mem.load Mint32 m bp (k * 608 + 8) = Some v -> slot_or0 v;
    s_chd : forall k v, 0 <= k < 240 -> Mem.load Mint32 m bp (k * 608 + 16) = Some v -> v = Vint Int.zero;
    s_shc : forall k v, 0 <= k < 240 -> Mem.load Mint32 m bp (k * 608 + 20) = Some v -> stat_or0 v;
    s_mo : forall bG v, sym behavior_actions._gMarioObject bG -> Mem.load Mint32 m bG 0 = Some v -> forall b o, v = Vptr b o -> slot_or0 v;
    s_prev : forall bG k v, sym behavior_actions._gMarioObject bG -> 0 <= k < 240 -> Mem.load Mint32 m bG 0 = Some (Vptr bp (slp k)) ->
      Mem.load Mint32 m bp (k * 608 + 108) = Some v -> v = Vint Int.zero }.
  (* the static nodes: read in no other bytes than theirs *)
  Record Stc (m : mem) : Prop := {
    c_tag : forall o, ND pb o -> exists i, Mem.load Mint16signed m pb (u o) = Some (Vint i) /\ Int.unsigned i = TY pb o;
    c_link : forall o d v, ND pb o -> d = 8 \/ d = 16 -> Mem.load Mint32 m pb (u o + d) = Some v -> stat_or0 v;
    c_shc : forall o v, ND pb o -> TY pb o = 41 -> Mem.load Mint32 m pb (u o + 20) = Some v -> v = Vint Int.zero \/ v = Vptr bo Ptrofs.zero;
    c_fn : forall o v, ND pb o -> In (TY pb o) FT -> Mem.load Mint32 m pb (u o + 20) = Some v ->
      v = Vint Int.zero \/ exists id b', In (TY pb o, id) G_CB /\ sym id b' /\ v = Vptr b' Ptrofs.zero;
    c_lay : forall o i, ND pb o -> In (TY pb o) LYT -> Mem.load Mint16signed m pb (u o + 2) = Some (Vint i) -> 0 <= Int.signed i < 2048;
    c_objn : forall o v, ND pb o -> TY pb o = 302 -> Mem.load Mint32 m pb (u o + 28) = Some v -> slot_or0 v;
    c_par : forall o v, ND pb o -> TY pb o = 302 -> Mem.load Mint32 m pb (u o + 24) = Some v -> v = Vint Int.zero;
    c_env : forall o b, ND pb o -> TY pb o = 298 -> sym level_geo._geo_envfx_main b -> Mem.load Mint32 m pb (u o + 20) = Some (Vptr b Ptrofs.zero) -> DrawEnvfx.cell0 pb o m;
    c_one : forall o o' b, ND pb o -> ND pb o' -> TY pb o = 298 -> TY pb o' = 298 -> sym level_geo._geo_envfx_main b ->
      Mem.load Mint32 m pb (u o + 20) = Some (Vptr b Ptrofs.zero) -> Mem.load Mint32 m pb (u o' + 20) = Some (Vptr b Ptrofs.zero) -> o = o';
    (* the node behind a callback's, when the callback writes its rotation, translation or scale *)
    c_sib : forall c o b d n o', ND pb o -> In c CB_.ALL -> In (TY pb o, CB_.b_id c) G_CB -> sym (CB_.b_id c) b -> Mem.load Mint32 m pb (u o + 20) = Some (Vptr b Ptrofs.zero) ->
      In (1%nat, d, n) (CB_.b_W c) -> 24 <= d -> Mem.load Mint32 m pb (u o + 8) = Some (Vptr pb o') -> ND pb o' -> if n =? 4 then TY pb o' = 28 else In (TY pb o') [21; 22; 23] }.
  Record Glo (m : mem) : Prop := {
    (* gObjParentGraphNode: its type, and next (itself) *)
    g_ptag : Mem.load Mint16signed m bo 0 = Some (Vint (Int.repr 10));
    g_pnext : forall v, Mem.load Mint32 m bo 8 = Some v -> v = Vint Int.zero \/ v = Vptr bo Ptrofs.zero;
    g_pchd : forall v, Mem.load Mint32 m bo 16 = Some v -> slot_or0 v;
    g_obj : forall b v, sym RGN._gCurGraphNodeObject b -> Mem.load Mint32 m b 0 = Some v -> slot_or0 v;
    g_hobj : forall b v, sym RGN._gCurGraphNodeHeldObject b -> Mem.load Mint32 m b 0 = Some v -> v = Vint Int.zero \/ exists o, v = Vptr pb o /\ ND pb o /\ TY pb o = 302;
    g_cur : Mem.load Mint32 m bc 0 = Some (Vint Int.zero);
    g_pg : forall g b, In g G_PG -> sym g b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp G_WP v;
    g_dbg : forall b, sym RGN._gShowDebugText b -> Mem.load Mint8signed m b 0 = Some (Vint Int.zero);
    g_env : forall b v, sym envfx_snow._gEnvFxMode b -> Mem.load Mint8signed m b 0 = Some v -> v = Vundef \/ v = Vint Int.zero;
    g_bst : forall b o, Mem.load Mint32 m bm 152 = Some (Vptr b o) -> sym mario_misc._gBodyStates b;
    g_hld : forall v, Mem.load Mint32 m bm 124 = Some v -> slot_or0 v }.
  Record Val (m : mem) : Prop := { v_slt : Slt m; v_stc : Stc m; v_glo : Glo m; v_mp : DH.MP pb bF bL bR lo hi m }.

  Notation at_k b o k i := (ND b o /\ 0 <= k < ext (TY b o) /\ i = u o + k).
  Definition NC (A : Z -> Z -> bool) (b : block) (i : Z) : Prop := exists o k, at_k b o k i /\ A (TY b o) k = true.
  Definition SRp (b : block) (i : Z) : Prop :=
    b = bc \/ (b = pb /\ lo + 16 <= i < hi - 16) \/ TGc lp G_TG b i \/ sym mario_misc._gBodyStates b \/ NC cS b i.

  Hypothesis HY : Lay.
  Lemma ty_in : forall b o, ND b o -> In (TY b o) TYS.
  Proof.
    intros b o N. destruct (y_node HY _ _ N) as [ (_ & -> & _) | [ (_ & -> & _) | (_ & I & _) ] ]; [ vm_compute; tauto | vm_compute; tauto | ].
    unfold PT in I. apply filter_In in I. exact (proj1 I).
  Qed.
  Lemma ext20 : forall b o, ND b o -> 20 <= ext (TY b o).
  Proof. intros b o N. pose proof t_ext as T. rewrite forallb_forall in T. apply Z.leb_le. exact (T _ (ty_in _ _ N)). Qed.
  Lemma top_ : forall b o, ND b o -> u o + ext (TY b o) < Ptrofs.modulus.
  Proof.
    intros b o N. change Ptrofs.modulus with 4294967296. destruct (y_node HY _ _ N) as [ (_ & -> & k & K & ->) | [ (_ & -> & ->) | (_ & _ & H) ] ]; [ change (ext 24) with 608; lia | change (ext 10) with 20; lia | exact H ].
  Qed.
  Lemma plus_u : forall b o d, ND b o -> 0 <= d < ext (TY b o) -> u (Ptrofs.add o (Ptrofs.repr d)) = u o + d.
  Proof.
    intros b o d N H. pose proof (top_ _ _ N) as T. pose proof (Ptrofs.unsigned_range o) as R. change Ptrofs.modulus with 4294967296 in *.
    unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr d) by (change Ptrofs.max_unsigned with 4294967295; lia). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Lemma at_u : forall b o d, ND b o -> 0 <= d < ext (TY b o) -> at_ o d = u o + d.
  Proof. exact plus_u. Qed.
  Lemma slot_u : forall k, 0 <= k < 240 -> u (slp k) = k * 608.
  Proof. intros k K. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia. Qed.
  Ltac sy := exfalso; match goal with A : Genv.find_symbol _ ?x = Some ?b, B : Genv.find_symbol _ ?y = Some ?b |- _ =>
    let E := fresh in pose proof (Genv.genv_vars_inj _ _ _ A B) as E; vm_compute in E; discriminate E end.
  Lemma bp_bo : bp <> bo. Proof. intros E. pose proof (y_bp HY) as A. pose proof (y_bo HY) as B. rewrite <- E in B. sy. Qed.
  Lemma bp_pb : bp <> pb. Proof. intros E. pose proof (y_bp HY) as A. rewrite E in A. exact (y_pb HY _ A). Qed.
  Lemma bo_pb : bo <> pb. Proof. intros E. pose proof (y_bo HY) as A. rewrite E in A. exact (y_pb HY _ A). Qed.
  Lemma nd_bp : forall o, ND bp o -> TY bp o = 24 /\ exists k, 0 <= k < 240 /\ o = slp k.
  Proof.
    intros o N. destruct (y_node HY _ _ N) as [ (_ & T & k & K & E) | [ (E & _) | (E & _) ] ]; [ | destruct (bp_bo E) | destruct (bp_pb E) ].
    split; [ exact T | exists k; split; [ exact K | rewrite <- E; symmetry; apply Ptrofs.repr_unsigned ] ].
  Qed.
  Lemma nd_bo : forall o, ND bo o -> TY bo o = 10 /\ o = Ptrofs.zero.
  Proof.
    intros o N. destruct (y_node HY _ _ N) as [ (E & _) | [ (_ & T & E) | (E & _) ] ]; [ destruct (bp_bo (eq_sym E)) | | destruct (bo_pb E) ].
    split; [ exact T | rewrite <- (Ptrofs.repr_unsigned o), E; reflexivity ].
  Qed.
  Lemma nd_pb : forall o, ND pb o -> In (TY pb o) PT.
  Proof. intros o N. destruct (y_node HY _ _ N) as [ (E & _) | [ (E & _) | (_ & I & _) ] ]; [ destruct (bp_pb (eq_sym E)) | destruct (bo_pb (eq_sym E)) | exact I ]. Qed.
  Lemma nd_24 : forall b o, ND b o -> TY b o = 24 -> b = bp.
  Proof. intros b o N T. destruct (y_node HY _ _ N) as [ (E & _) | [ (_ & E & _) | (_ & I & _) ] ]; [ exact E | congruence | rewrite T in I; vm_compute in I; intuition discriminate ]. Qed.
  Lemma nd_st : forall b o, ND b o -> TY b o <> 24 -> TY b o <> 10 -> b = pb.
  Proof. intros b o N A B. destruct (y_node HY _ _ N) as [ (_ & E & _) | [ (_ & E & _) | (E & _) ] ]; [ contradiction | contradiction | exact E ]. Qed.

  Section AT.
  Variable m : mem.
  Hypothesis HP : Pla m.
  Lemma ap_ : forall b o o', ND b o -> ND b o' -> o = o' \/ u o + ext (TY b o) <= u o' \/ u o' + ext (TY b o') <= u o.
  Proof.
    intros b o o' N N'. destruct (y_node HY _ _ N) as [ (E & _) | [ (E & _) | (E & _) ] ]; subst b.
    - destruct (nd_bp _ N) as (-> & k & K & ->), (nd_bp _ N') as (-> & k' & K' & ->). rewrite !slot_u by assumption. change (ext 24) with 608.
      destruct (Z.eq_dec k k') as [ -> | X ]; [ left; reflexivity | right; lia ].
    - destruct (nd_bo _ N) as (_ & ->), (nd_bo _ N') as (_ & ->). left. reflexivity.
    - destruct (p_ap _ HP _ N _ _ (al_node m _ _ N' eq_refl)) as [ (E & _) | [ H | H ] ]; [ left | right; right; exact H | right; left; exact H ].
      rewrite <- (Ptrofs.repr_unsigned o), <- (Ptrofs.repr_unsigned o'), E. reflexivity.
  Qed.
  Lemma uq : forall b o k o' k' i, at_k b o k i -> at_k b o' k' i -> o = o' /\ k = k'.
  Proof.
    intros b o k o' k' i (N & K & E) (N' & K' & E'). destruct (ap_ _ _ _ N N') as [ -> | H ]; [ split; [ reflexivity | lia ] | lia ].
  Qed.
  Lemma nc_dj : forall A B b i, tdj A B = true -> NC A b i -> NC B b i -> False.
  Proof.
    intros A B b i T (o & k & At & HA) (o' & k' & At' & HB). destruct (uq _ _ _ _ _ _ At At') as (<- & <-).
    exact (tdj_ok _ _ T _ _ (ty_in _ _ (proj1 At)) (proj1 (proj2 At)) HA HB).
  Qed.
  Lemma nc_bk : forall A b i, NC A b i -> b = bp \/ b = bo \/ b = pb.
  Proof. intros A b i (o & k & (N & _) & _). destruct (y_node HY _ _ N) as [ (E & _) | [ (E & _) | (E & _) ] ]; auto. Qed.
  Lemma nc_im : forall (A B : Z -> Z -> bool) b i, (forall z k, A z k = true -> B z k = true) -> NC A b i -> NC B b i.
  Proof. intros A B b i H (o & k & X & Y). exists o, k. split; [ exact X | exact (H _ _ Y) ]. Qed.
  Lemma nc_v : forall A b i, NC A b i -> Mem.valid_block m b.
  Proof.
    intros A b i H. destruct (nc_bk _ _ _ H) as [ -> | [ -> | -> ] ]; [ exact (p_gl _ HP _ _ (y_bp HY)) | exact (p_gl _ HP _ _ (y_bo HY)) | exact (p_pb _ HP) ].
  Qed.
  (* off the walk's globals *)
  Lemma ng_ : forall g b, In g NG -> sym g b -> ~ HB lp G_WG m b /\ ~ PB lp G_PG b.
  Proof.
    intros g b I S. split.
    - intros [ (g' & I' & S') | V ]; [ exact (disj_ne lp _ _ _ _ _ NG_ok I (in_or_app _ _ _ (or_introl I')) S S') | exact (V (p_gl _ HP _ _ S)) ].
    - intros (g' & I' & S'). exact (disj_ne lp _ _ _ _ _ NG_ok I (in_or_app _ _ _ (or_intror I')) S S').
  Qed.
  Lemma ngb : forall g b, sym g b -> existsb (Pos.eqb g) NG = true -> ~ HB lp G_WG m b /\ ~ PB lp G_PG b.
  Proof. intros g b S E. apply existsb_exists in E as (x & I & E). apply Pos.eqb_eq in E. subst x. exact (ng_ _ _ I S). Qed.
  Lemma ng_pb : ~ HB lp G_WG m pb /\ ~ PB lp G_PG pb.
  Proof. split; [ intros [ (g & _ & S) | V ]; [ exact (y_pb HY _ S) | exact (V (p_pb _ HP)) ] | intros (g & _ & S); exact (y_pb HY _ S) ]. Qed.
  Lemma nc_ng : forall A b i, NC A b i -> ~ HB lp G_WG m b /\ ~ PB lp G_PG b.
  Proof.
    intros A b i H. destruct (nc_bk _ _ _ H) as [ -> | [ -> | -> ] ]; [ refine (ng_ _ _ _ (y_bp HY)); cbn; tauto | refine (ng_ _ _ _ (y_bo HY)); cbn; tauto | exact ng_pb ].
  Qed.
  (* the free range *)
  Lemma nc_fr : forall A i, NC A pb i -> ~ lo <= i < hi.
  Proof. intros A i (o & k & (N & K & E) & _). destruct (p_fr _ HP _ _ (al_node m _ _ N eq_refl)); lia. Qed.
  Section VAL.
  Hypothesis HV : Val m.
  Notation HS := (v_slt _ HV).
  Notation HC := (v_stc _ HV).
  Notation HG := (v_glo _ HV).
  Lemma tag_ : forall b o, ND b o -> tagv m b o (TY b o).
  Proof.
    intros b o N. unfold tagv. pose proof (ext20 _ _ N) as X. rewrite (at_u _ _ 0 N) by lia. rewrite Z.add_0_r. destruct (y_node HY _ _ N) as [ (E & _) | [ (E & _) | (E & _) ] ]; subst b.
    - destruct (nd_bp _ N) as (-> & k & K & ->). rewrite slot_u by exact K. eexists. split; [ exact (s_tag _ HS _ K) | reflexivity ].
    - destruct (nd_bo _ N) as (-> & ->). eexists. split; [ exact (g_ptag _ HG) | reflexivity ].
    - exact (c_tag _ HC _ N).
  Qed.
  Lemma tag_eq : forall b o z, ND b o -> tagv m b o z -> TY b o = z.
  Proof. intros b o z N (i & L & E). destruct (tag_ _ _ N) as (i' & L' & E'). congruence. Qed.
  Lemma slot_nd : forall v, slot_or0 v -> NTv m ND 24 v.
  Proof.
    intros v [ -> | (k & K & ->) ]; [ left; reflexivity | right ]. exists bp, (slp k). pose proof (y_slot HY _ K) as N. split; [ reflexivity | split; [ exact N | ] ].
    rewrite <- (proj1 (nd_bp _ N)). exact (tag_ _ _ N).
  Qed.
  Lemma nt_nd : forall z v, NTv m ND z v -> NDv ND v.
  Proof. intros z v [ -> | (b & o & -> & N & _) ]; [ left; reflexivity | right; exists b, o; auto ]. Qed.
  Lemma stat_nd : forall v, stat_or0 v -> NDv ND v.
  Proof. intros v [ -> | (o & -> & N) ]; [ left; reflexivity | right; exists pb, o; auto ]. Qed.
  Lemma lt24 : forall z, In z LT -> 24 <= ext z.
  Proof. assert (A : forallb (fun z => 24 <=? ext z) LT = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. intros z I. apply Z.leb_le. exact (A _ I). Qed.
  Lemma nc_mk : forall (A : Z -> Z -> bool) b o d n i, ND b o -> 0 <= d -> d + n <= ext (TY b o) -> at_ o d <= i < at_ o d + n -> (forall k, d <= k < d + n -> A (TY b o) k = true) -> NC A b i.
  Proof.
    intros A b o d n i N D F H X. destruct (Z_le_gt_dec n 0) as [ Y | Y ]; [ lia | ]. rewrite (at_u _ _ d N) in H by lia. exists o, (i - u o). split; [ split; [ exact N | split; lia ] | apply X; lia ].
  Qed.
  Lemma lk_c : forall b i, Lk m ND b i -> NC cLk b i.
  Proof.
    intros b i (o & d & n & N & I & H). pose proof (ext20 _ _ N) as X. destruct I as [ I | (-> & -> & z & T & I) ].
    - cbn [LK In] in I. destruct I as [ E | [ E | [ E | [] ] ] ]; injection E as <- <-; (eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cLk; rewrite (inr_i _ _ _ K), ?orb_true_r; reflexivity ]); lia.
    - apply (tag_eq _ _ _ N) in T. subst z. pose proof (lt24 _ I). eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cLk; rewrite (inr_i _ _ _ K), (zm_in _ _ I), ?orb_true_r; reflexivity ]; lia.
  Qed.
  Lemma hd_c : forall b i, Hd m ND b i -> NC cHd b i.
  Proof.
    intros b i (o & N & [ (T & H) | ((z & I & T) & H) ]); apply (tag_eq _ _ _ N) in T; pose proof (ext20 _ _ N) as X.
    - eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cHd; rewrite (inr_i _ _ _ K), T; reflexivity ]; [ lia | rewrite T; vm_compute; discriminate ].
    - subst z. eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cHd; rewrite (inr_i _ _ _ K), (zm_in _ _ I), orb_true_r; reflexivity ]; lia.
  Qed.
  Lemma shc_nd : forall b o, ShC m ND b o -> ND b o /\ TY b o <> 24.
  Proof.
    intros b o (b1 & o1 & z & N & T & Z_ & L). apply (tag_eq _ _ _ N) in T. assert (I : In z LT) by (destruct Z_ as [ -> | -> ]; cbn; tauto). pose proof (lt24 _ I) as X. rewrite (at_u _ _ 20 N) in L by (rewrite T; lia).
    assert (St : forall o', ND pb o' -> TY pb o' <> 24) by (intros o' N' E; exact (bp_pb (eq_sym (nd_24 _ _ N' E)))).
    destruct Z_ as [ -> | -> ].
    - pose proof (nd_24 _ _ N T). subst b1. destruct (nd_bp _ N) as (_ & k & K & ->). rewrite slot_u in L by exact K. destruct (s_shc _ HS _ _ K L) as [ E | (o' & E & N') ]; [ discriminate E | ].
      injection E as -> ->. split; [ exact N' | exact (St _ N') ].
    - assert (b1 = pb) by (apply (nd_st _ _ N); rewrite T; discriminate). subst b1. destruct (c_shc _ HC _ _ N T L) as [ E | E ]; [ discriminate E | ]. injection E as -> ->.
      pose proof (y_par HY) as N'. split; [ exact N' | rewrite (proj1 (nd_bo _ N')); discriminate ].
  Qed.
  Lemma th_c : forall b i, Th m ND b i -> NC cTh b i.
  Proof.
    intros b i (o & N & T & H). apply (tag_eq _ _ _ N) in T. eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cTh; rewrite T; exact (inr_i _ _ _ K) ]; [ discriminate | rewrite T; vm_compute; discriminate ].
  Qed.
  Lemma nw_c : forall b i, NW m ND b i -> NC cNW b i.
  Proof.
    intros b i [ (o & S & H) | (o & z & d & n & N & T & I & H) ].
    - destruct (shc_nd _ _ S) as (N & T). pose proof (ext20 _ _ N). eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cNW; rewrite (inr_i _ _ _ K); apply Z.eqb_neq in T; rewrite T; reflexivity ]; lia.
    - apply (tag_eq _ _ _ N) in T. pose proof (ext20 _ _ N) as X. rewrite (at_u _ _ 0 N) in H by lia. rewrite Z.add_0_r in H.
      assert (F : 0 <= d /\ 0 < n /\ d + n <= ext z) by (cbn [NWT In] in I; destruct I as [ E | [ E | [ E | [] ] ] ]; injection E as <- <- <-; vm_compute; intuition congruence).
      eapply (nc_mk _ _ _ d n); [ exact N | lia | rewrite T; lia | rewrite (at_u _ _ d N) by (rewrite T; lia); exact H | ].
      intros k K. unfold cNW. apply orb_true_iff. right. apply existsb_exists. exists (z, d, n). split; [ exact I | cbn [fst snd]; rewrite T, Z.eqb_refl; exact (inr_i _ _ _ K) ].
  Qed.
  Lemma wr_c : forall b i, Wr m ND b i -> NC (fun z k => cTh z k || cNW z k) b i.
  Proof. intros b i [ H | H ]; [ apply th_c in H | apply nw_c in H ]; (eapply nc_im; [ | exact H ]); cbn beta; intros z k ->; rewrite ?orb_true_r; reflexivity. Qed.
  Lemma mn_c : forall b i, Mn m ND b i -> NC cMn b i.
  Proof.
    intros b i (o & N & T & H). apply (tag_eq _ _ _ N) in T. pose proof (ext20 _ _ N) as X. rewrite (at_u _ _ 0 N) in H by lia.
    eapply (nc_mk _ _ _ 20 64); [ exact N | discriminate | rewrite T; vm_compute; discriminate | rewrite (at_u _ _ 20 N) by (rewrite T; change (ext 4) with 84; lia); lia | intros k K; unfold cMn; rewrite T; exact (inr_i _ _ _ K) ].
  Qed.
  Lemma jp_c : forall b i, JPc lp m ND b i -> NC cJP b i \/ b = bm \/ sym behavior_actions._gMarioObject b.
  Proof.
    intros b i [ (o & N & T & H) | [ (S & _) | [ (S & _) | (bG & o & S & L & H) ] ] ]; [ left | right; left | right; right; exact S | left ].
    - apply (tag_eq _ _ _ N) in T. eapply nc_mk; [ exact N | | | exact H | intros k K; unfold cJP; rewrite T, (inr_i _ _ _ K); reflexivity ]; [ discriminate | rewrite T; vm_compute; discriminate ].
    - pose proof (y_bm HY) as S'. change mario_misc._gMarioStates with level_update._gMarioStates in S. congruence.
    - destruct (s_mo _ HS _ _ S L _ _ eq_refl) as [ E | (k & K & E) ]; [ discriminate E | ]. injection E as -> ->. pose proof (y_slot HY _ K) as N. pose proof (proj1 (nd_bp _ N)) as T.
      eapply nc_mk; [ exact N | | | exact H | intros k' K'; unfold cJP; rewrite T, (inr_i _ _ _ K'); reflexivity ]; [ discriminate | rewrite T; vm_compute; discriminate ].
  Qed.
  Lemma ev_pb : forall b o, EvN lp m ND b o -> b = pb /\ ND pb o /\ TY pb o = 298 /\ exists f, sym level_geo._geo_envfx_main f /\ Mem.load Mint32 m pb (u o + 20) = Some (Vptr f Ptrofs.zero).
  Proof.
    intros b o (N & T & f & S & L). apply (tag_eq _ _ _ N) in T. assert (b = pb) by (apply (nd_st _ _ N); rewrite T; discriminate). subst b.
    rewrite (at_u _ _ 20 N) in L by (rewrite T; change (ext 298) with 28; lia). eauto 7.
  Qed.
  Lemma ev_c : forall b i, EvC lp m ND b i -> NC cEv b i \/ sym envfx_snow._gEnvFxMode b /\ i = 0.
  Proof.
    intros b i [ (o & E & H) | H ]; [ left | right; exact H ]. destruct (ev_pb _ _ E) as (-> & N & T & _).
    eapply (nc_mk _ _ _ 24 4); [ exact N | discriminate | rewrite T; vm_compute; discriminate | rewrite (at_u _ _ 24 N) by (rewrite T; change (ext 298) with 28; lia); lia | intros k K; unfold cEv; rewrite T; exact (inr_i _ _ _ K) ].
  Qed.
  (* a callback's node *)
  Lemma nm_pb : forall c nb no, Nm lp m ND c nb no -> nb = pb /\ ND pb no /\ In c CB_.ALL /\ In (TY pb no, CB_.b_id c) G_CB /\ exists f, sym (CB_.b_id c) f /\ Mem.load Mint32 m pb (u no + 20) = Some (Vptr f Ptrofs.zero).
  Proof.
    intros c nb no (Ic & N & z & f & I & T & S & L). apply (tag_eq _ _ _ N) in T. subst z.
    assert (A : forallb (fun p => zm (fst p) FT) G_CB = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. pose proof (in_zm _ _ (A _ I)) as A'. cbn [fst] in A'.
    assert (nb = pb) by (apply (nd_st _ _ N); intros E; rewrite E in A'; vm_compute in A'; intuition discriminate). subst nb.
    pose proof (lt24 _ (or_intror (or_intror A'))) as X. rewrite (at_u _ _ 20 N) in L by lia. eauto 9.
  Qed.
  Lemma next_pb : forall o b o', ND pb o -> Mem.load Mint32 m pb (at_ o 8) = Some (Vptr b o') -> b = pb /\ ND pb o'.
  Proof.
    intros o b o' N L. pose proof (ext20 _ _ N). rewrite (at_u _ _ 8 N) in L by lia. destruct (c_link _ HC _ 8 _ N (or_introl eq_refl) L) as [ E | (o2 & E & N') ]; [ discriminate E | injection E as -> ->; auto ].
  Qed.
  Lemma sib_pb : forall nb no b o, nb = pb -> ND pb no -> Sib m nb no b o -> b = pb /\ ND pb o.
  Proof. intros nb no b o -> N S. induction S as [ b o L | b o b' o' _ IH L ]; [ exact (next_pb _ _ _ N L) | destruct IH as (-> & N'); exact (next_pb _ _ _ N' L) ]. Qed.
  Lemma ent : forall c nb no j d n b o, Nm lp m ND c nb no -> In (j, d, n) (CB_.b_W c) -> Bs lp m ND c nb no j b o ->
    (j = 5%nat /\ sym mario_misc._gBodyStates b) \/ (ND b o /\ alw c j d n (TY b o) = true).
  Proof.
    intros c nb no j d n b o Hn Iw B. destruct (nm_pb _ _ _ Hn) as (-> & N & Ic & I & f & S & L).
    pose proof e_base as EB. rewrite forallb_forall in EB. specialize (EB _ Ic). rewrite forallb_forall in EB. specialize (EB _ Iw). cbn [fst snd] in EB.
    destruct j as [ | [ | [ | [ | [ | [ | j ] ] ] ] ] ]; try discriminate EB; cbn [Bs] in B.
    - destruct B as (-> & ->). right. split; [ exact N | ]. apply existsb_exists. eexists. split; [ exact I | ]. cbn [fst snd]. rewrite Z.eqb_refl, Pos.eqb_refl. reflexivity.
    - right. assert (Nx : b = pb /\ ND pb o) by (destruct B as [ B | (_ & B) ]; [ exact (next_pb _ _ _ N B) | exact (sib_pb _ _ _ _ eq_refl N B) ]). destruct Nx as (-> & N'). split; [ exact N' | ].
      cbn [alw]. destruct (24 <=? d) eqn:D; [ | exact (zm_in _ _ (nd_pb _ N')) ]. destruct B as [ B | (F & _) ].
      + rewrite (at_u _ _ 8 N) in B by (pose proof (ext20 _ _ N); lia). apply Z.leb_le in D. pose proof (c_sib _ HC _ _ _ _ _ _ N Ic I S L Iw D B N') as X. destruct (n =? 4); [ apply Z.eqb_eq; exact X | exact (zm_in _ _ X) ].
      + exfalso. pose proof (ents_ok _ e_far c 1%nat d n (if n =? 4 then 28 else 23) Ic Iw) as X. cbn beta iota in X. rewrite F in X. cbn [negb orb] in X. apply Z.leb_le in D.
        assert (Y : d < 24) by (apply Z.ltb_lt; apply X; [ destruct (n =? 4); vm_compute; tauto | cbn [alw]; apply Z.leb_le in D; rewrite D; destruct (n =? 4) eqn:E; reflexivity ]). lia.
    - right. destruct B as (N' & T). apply (tag_eq _ _ _ N') in T. split; [ exact N' | rewrite T; reflexivity ].
    - left. destruct B as (bM & S' & L'). pose proof (y_bm HY) as S2. change level_update._gMarioStates with mario_misc._gMarioStates in S2. rewrite S2 in S'. injection S' as <-. split; [ reflexivity | exact (g_bst _ HG _ _ L') ].
  Qed.
  Lemma ent_cell : forall c j d n b o, In c CB_.ALL -> In (j, d, n) (CB_.b_W c) -> ND b o -> alw c j d n (TY b o) = true ->
    0 <= d /\ 0 <= n /\ d + nw n <= ext (TY b o) /\ u (CW.plus o d) = u o + d.
  Proof.
    intros c j d n b o Ic Iw N A. pose proof (ents_ok _ e_fit _ _ _ _ _ Ic Iw (ty_in _ _ N) A) as X. apply andb_prop in X as (X & X3). apply andb_prop in X as (X1 & X2). apply Z.leb_le in X1, X2, X3.
    split; [ exact X1 | split; [ exact X2 | split; [ exact X3 | ] ] ]. apply (plus_u _ _ _ N). unfold nw in X3. destruct (n =? 0) eqn:E; [ lia | apply Z.eqb_neq in E; lia ].
  Qed.
  Lemma w_c : forall c nb no b i, Nm lp m ND c nb no -> CW.Wc (CB_.b_W c) (Bs lp m ND c nb no) b i -> sym mario_misc._gBodyStates b \/ NC cW b i.
  Proof.
    intros c nb no b i Hn (j & d & n & o & Iw & B & H). destruct (nm_pb _ _ _ Hn) as (_ & _ & Ic & _). destruct (ent _ _ _ _ _ _ _ _ Hn Iw B) as [ (_ & S) | (N & A) ]; [ left; exact S | right ].
    destruct (ent_cell _ _ _ _ _ _ Ic Iw N A) as (F1 & F2 & F3 & E). rewrite E in H. fold (nw n) in H. exists o, (i - u o). split; [ split; [ exact N | split; lia ] | ].
    apply existsb_exists. exists c. split; [ exact Ic | apply existsb_exists; exists (j, d, n); split; [ exact Iw | cbn [fst snd]; rewrite A; apply inr_i; lia ] ].
  Qed.
  Lemma ew_c : forall nb no b i, EvN lp m ND nb no -> CW.Wc DrawEnvfx.E_W2 (DrawEnvfx.nbase nb no) b i -> NC cEW b i.
  Proof.
    intros nb no b i E (j & d & n & o & Iw & (-> & -> & ->) & H). destruct (ev_pb _ _ E) as (-> & N & T & _). cbn [DrawEnvfx.E_W2 In] in Iw.
    assert (X : ext (TY pb no) = 28) by (rewrite T; reflexivity).
    destruct Iw as [ Q | [ Q | [] ] ]; injection Q as <- <-; unfold CW.plus in H; rewrite (plus_u _ _ _ N) in H by lia; cbn [Z.eqb] in H; (exists no, (i - u no); split; [ split; [ exact N | split; lia ] | ]);
      unfold cEW; rewrite T; [ rewrite (inr_i 2 2) by lia | rewrite (inr_i 24 4) by lia; rewrite orb_true_r ]; reflexivity.
  Qed.
  (* NC against a global, or the drawing heap *)
  Lemma nc_gl : forall A b i g, NC A b i -> sym g b -> Pos.eqb g object_list_processor._gObjectPool || Pos.eqb g area._gObjParentGraphNode = false -> False.
  Proof.
    intros A b i g H S E. apply orb_false_iff in E as (E1 & E2). apply Pos.eqb_neq in E1, E2. destruct (nc_bk _ _ _ H) as [ -> | [ -> | -> ] ].
    - exact (E1 (Genv.genv_vars_inj _ _ _ S (y_bp HY))).
    - exact (E2 (Genv.genv_vars_inj _ _ _ S (y_bo HY))).
    - exact (y_pb HY _ S).
  Qed.
  Ltac im := let z := fresh in let k := fresh in let E := fresh in intros z k E; cbn beta; try (unfold cS); rewrite E; rewrite ?orb_true_r; reflexivity.
  Ltac cf := repeat match goal with
    | H : Lk _ _ _ _ |- _ => apply lk_c in H
    | H : Hd _ _ _ _ |- _ => apply hd_c in H
    | H : Wr _ _ _ _ |- _ => apply wr_c in H
    | H : Th _ _ _ _ |- _ => apply th_c in H
    | H : Mn _ _ _ _ |- _ => apply mn_c in H end.
  Ltac dj T := exfalso; match goal with H1 : NC _ ?b ?i, H2 : NC _ ?b ?i |- _ => first
    [ refine (nc_dj _ _ _ _ T H1 (nc_im _ _ _ _ _ H2)); im | refine (nc_dj _ _ _ _ T H2 (nc_im _ _ _ _ _ H1)); im ] end.
  Ltac gl := exfalso; match goal with H : NC _ ?b _, S : Genv.find_symbol _ _ = Some ?b |- _ => exact (nc_gl _ _ _ _ H S eq_refl) end.
  Ltac nopb := exfalso; match goal with S : Genv.find_symbol _ ?g = Some pb |- _ => exact (y_pb HY _ S) end.
  Lemma tx_sym : forall b i, TGc lp G_TG b i -> sym RGN._gCurGraphNodeObject b \/ sym RGN._gCurGraphNodeHeldObject b.
  Proof. intros b i (g & z & I & S & _). destruct I as [ E | [ E | [] ] ]; injection E as <- <-; auto. Qed.
  Lemma ms_c : forall b i, Ms m ND bc pb (lo + 16) Nh b i -> b = bc \/ NC cMn b i \/ (b = pb /\ lo + 16 <= i < hi - 16).
  Proof. intros b i [ E | [ H | (E & H) ] ]; [ auto | right; left; exact (mn_c _ _ H) | right; right; split; [ exact E | lia ] ]. Qed.
  Ltac fr := exfalso; match goal with H : NC _ pb ?i |- _ => apply (nc_fr _ _ H); lia end.
  Ltac kl := repeat intro; cf; first [ gl | nopb | sy | fr | dj t_wr | dj t_mn | dj t_w | dj t_ew | dj t_nt ].

  Lemma off_w : forall b i, sym mario_misc._gBodyStates b \/ NC cW b i \/ NC cEW b i ->
    SRp b i /\ ~ Lk m ND b i /\ ~ Th m ND b i /\ ~ Ms m ND bc pb (lo + 16) Nh b i /\ (sym RGN._gDisplayListHeap b -> ~ 0 <= i < 4) /\ ~ TGc lp G_TG b i.
  Proof.
    pose proof (y_bc HY) as Sc. intros b i H. split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
    - destruct H as [ H | [ H | H ] ]; [ right; right; right; left; exact H | right; right; right; right; refine (nc_im _ _ _ _ _ H); im | right; right; right; right; refine (nc_im _ _ _ _ _ H); im ].
    - intros X. destruct H as [ H | [ H | H ] ]; kl.
    - intros X. destruct H as [ H | [ H | H ] ]; kl.
    - intros X. apply ms_c in X. destruct X as [ -> | [ X | (-> & R) ] ]; destruct H as [ H | [ H | H ] ]; kl.
    - intros S _. destruct H as [ H | [ H | H ] ]; kl.
    - intros X. apply tx_sym in X. destruct X as [ X | X ]; destruct H as [ H | [ H | H ] ]; kl.
  Qed.
  Lemma w_or : forall c nb no b i, Nm lp m ND c nb no -> CW.Wc (CB_.b_W c) (Bs lp m ND c nb no) b i -> sym mario_misc._gBodyStates b \/ NC cW b i \/ NC cEW b i.
  Proof. intros c nb no b i Hn H. destruct (w_c _ _ _ _ _ Hn H); auto. Qed.
  Lemma jp_no : forall b i, JPc lp m ND b i -> sym mario_misc._gBodyStates b \/ NC cW b i \/ NC cEW b i -> False.
  Proof. pose proof (y_bm HY) as Sm. intros b i J H. destruct (jp_c _ _ J) as [ K | [ -> | K ] ]; destruct H as [ H | [ H | H ] ]; kl. Qed.
  (* a cell of a callback against a layer or an objNode *)
  Lemma hd_cell : forall c j d n b o o' i, In c CB_.ALL -> In (j, d, n) (CB_.b_W c) -> ND b o -> alw c j d n (TY b o) = true -> u o + d <= i < u o + d + n -> ND b o' ->
    (forall z, In z LYT -> tagv m b o' z -> at_ o' 2 <= i < at_ o' 2 + 2 -> d = 2 /\ n = 2 /\ u o + d = at_ o' 2) /\
    (tagv m b o' 302 -> at_ o' 28 <= i < at_ o' 28 + 4 -> CW.vcb (CB_.b_LK c) j d n = true /\ d = 28 /\ u o + d = at_ o' 28).
  Proof.
    intros c j d n b o o' i Ic Iw N A Hi N'. destruct (ent_cell _ _ _ _ _ _ Ic Iw N A) as (F1 & F2 & F3 & _). assert (Nw : nw n = n) by (unfold nw; destruct (n =? 0) eqn:E; [ apply Z.eqb_eq in E; lia | reflexivity ]).
    pose proof (ents_ok _ e_hd _ _ _ _ _ Ic Iw (ty_in _ _ N) A) as X. cbn beta in X. rewrite Nw in X, F3. apply andb_prop in X as (X1 & X2). split.
    - intros z Iz T R. apply (tag_eq _ _ _ N') in T. pose proof (ext20 _ _ N'). rewrite (at_u _ _ 2 N') in * by lia.
      destruct (uq b o (i - u o) o' (i - u o') i) as (<- & _); [ split; [ exact N | split; lia ] | split; [ exact N' | split; lia ] | ]. rewrite T, (zm_in _ _ Iz) in X1.
      assert (V : ovl d n 2 2 = true) by (unfold ovl; apply andb_true_intro; split; apply Z.ltb_lt; lia). rewrite V in X1. apply andb_prop in X1 as (Y1 & Y2). apply Z.eqb_eq in Y1, Y2. subst d n. auto.
    - intros T R. apply (tag_eq _ _ _ N') in T. assert (X3 : ext (TY b o') = 40) by (rewrite T; reflexivity). rewrite (at_u _ _ 28 N') in * by lia.
      destruct (uq b o (i - u o) o' (i - u o') i) as (<- & _); [ split; [ exact N | split; lia ] | split; [ exact N' | split; lia ] | ]. rewrite T in X2.
      assert (V : ovl d n 28 4 = true) by (unfold ovl; apply andb_true_intro; split; apply Z.ltb_lt; lia). rewrite V in X2. apply andb_prop in X2 as (Y1 & Y2). apply Z.eqb_eq in Y2. subst d. auto.
  Qed.

  Lemma st_graph : Graph lp G_WG G_PG G_CB m SRp ND.
  Proof.
    constructor.
    - intros b i [ H | H ]; [ apply lk_c in H | apply hd_c in H ]; (split; [ exact (nc_v _ _ _ H) | exact (nc_ng _ _ _ H) ]).
    - intros b i H. apply wr_c in H. destruct (nc_ng _ _ _ H) as (A & B). split; [ exact (nc_v _ _ _ H) | split; [ exact A | split; [ exact B | split; [ | split; kl ] ] ] ].
      right. right. right. right. refine (nc_im _ _ _ _ _ H). unfold cS. intros z k ->. reflexivity.
    - intros b i H X. apply nw_c in H. kl.
    - intros b o z d n N T I. apply (tag_eq _ _ _ N) in T. pose proof (ext20 _ _ N). rewrite (at_u _ _ 0 N) by lia. pose proof (top_ _ _ N) as P.
      cbn [NWT In] in I. destruct I as [ E | [ E | [ E | [] ] ] ]; injection E as <- <- <-; rewrite T in P; [ change (ext 24) with 608 in P | change (ext 24) with 608 in P | change (ext 276) with 60 in P ]; lia.
    - intros b o d v N D L. pose proof (ext20 _ _ N). rewrite (at_u _ _ d N) in L by lia. destruct (y_node HY _ _ N) as [ (E & _) | [ (E & _) | (E & _) ] ]; subst b.
      + destruct (nd_bp _ N) as (_ & k & K & ->). rewrite slot_u in L by exact K. destruct D as [ -> | -> ]; [ exact (nt_nd _ _ (slot_nd _ (s_next _ HS _ _ K L))) | left; exact (s_chd _ HS _ _ K L) ].
      + destruct (nd_bo _ N) as (_ & ->). destruct D as [ -> | -> ]; [ | exact (nt_nd _ _ (slot_nd _ (g_pchd _ HG _ L))) ].
        destruct (g_pnext _ HG _ L) as [ -> | -> ]; [ left; reflexivity | right; exists bo, Ptrofs.zero; auto ].
      + exact (stat_nd _ (c_link _ HC _ _ _ N D L)).
    - intros b o z v N T Z_ L. apply (tag_eq _ _ _ N) in T. rewrite (at_u _ _ 20 N) in L by (rewrite T; destruct Z_ as [ -> | -> ]; vm_compute; intuition congruence). destruct Z_ as [ -> | -> ].
      + pose proof (nd_24 _ _ N T). subst b. destruct (nd_bp _ N) as (_ & k & K & ->). rewrite slot_u in L by exact K. exact (stat_nd _ (s_shc _ HS _ _ K L)).
      + assert (b = pb) by (apply (nd_st _ _ N); rewrite T; discriminate). subst b. destruct (c_shc _ HC _ _ N T L) as [ -> | -> ]; [ left; reflexivity | right; exists bo, Ptrofs.zero; split; [ reflexivity | exact (y_par HY) ] ].
    - intros b o z v N T I L. apply (tag_eq _ _ _ N) in T. subst z. pose proof (lt24 _ (or_intror (or_intror I))). rewrite (at_u _ _ 20 N) in L by lia.
      assert (b = pb) by (apply (nd_st _ _ N); intros E; rewrite E in I; vm_compute in I; intuition discriminate). subst b. exact (c_fn _ HC _ _ N I L).
    - intros b o o' N T N' T'. apply (tag_eq _ _ _ N) in T. apply (tag_eq _ _ _ N') in T'. unfold O_THR.
      rewrite (at_u _ _ 80 N), (at_u _ _ 80 N') by (rewrite ?T, ?T'; change (ext 24) with 608; lia). destruct (ap_ _ _ _ N N') as [ -> | H ]; [ left; reflexivity | rewrite T, T' in H; change (ext 24) with 608 in H; lia ].
  Qed.
  Lemma ms_ok : forall b i, Ms m ND bc pb (lo + 16) Nh b i -> Mem.valid_block m b /\ ~ HB lp G_WG m b /\ ~ PB lp G_PG b /\ SRp b i /\ ~ Lk m ND b i /\ ~ Hd m ND b i /\ ~ Wr m ND b i.
  Proof.
    pose proof (y_bc HY) as Sc. pose proof (y_rng HY) as R0. intros b i H. destruct (ms_c _ _ H) as [ -> | [ K | (-> & K) ] ].
    - destruct (ngb _ _ Sc eq_refl) as (A & B). split; [ exact (p_gl _ HP _ _ Sc) | split; [ exact A | split; [ exact B | split; [ left; reflexivity | repeat split; kl ] ] ] ].
    - destruct (nc_ng _ _ _ K) as (A & B). split; [ exact (nc_v _ _ _ K) | split; [ exact A | split; [ exact B | split; [ | repeat split; kl ] ] ] ].
      right. right. right. right. refine (nc_im _ _ _ _ _ K). im.
    - destruct ng_pb as (A & B). split; [ exact (p_pb _ HP) | split; [ exact A | split; [ exact B | split; [ right; left; auto | repeat split; kl ] ] ] ].
  Qed.
  Lemma st_lists : Lists lp m SRp ND bc pb (lo + 16) Nh.
  Proof.
    pose proof (y_bc HY) as Sc. pose proof (y_rng HY) as R0. constructor.
    - exact Sc.
    - change Ptrofs.modulus with 4294967296. lia.
    - exact ms_ok.
    - intros gb i S Hi. destruct (ngb _ _ S eq_refl) as (A & B). split; [ exact A | split; [ exact B | split; [ | kl ] ] ].
      intros X. apply ms_c in X. destruct X as [ -> | [ X | (-> & R) ] ]; kl.
    - intros b o N T. apply (tag_eq _ _ _ N) in T. pose proof (top_ _ _ N) as P. rewrite T in P. rewrite (at_u _ _ 0 N) by (rewrite T; vm_compute; intuition congruence). change (ext 4) with 84 in P. lia.
    - split; [ intros E; rewrite <- E in Sc; nopb | intros i X; kl ].
    - intros b i X (-> & H). kl.
  Qed.
  Lemma st_ev : EvS lp m ND bc pb (lo + 16) Nh.
  Proof.
    pose proof (y_bc HY) as Sc. constructor.
    - intros b i H. destruct (ev_c _ _ H) as [ K | (K & E) ].
      + split; [ exact (nc_v _ _ _ K) | split; [ exact (nc_ng _ _ _ K) | split; [ kl | intros X; apply ms_c in X; destruct X as [ -> | [ X | (-> & R) ] ]; kl ] ] ].
      + split; [ exact (p_gl _ HP _ _ K) | split; [ exact (ngb _ _ K eq_refl) | split; [ kl | intros X; apply ms_c in X; destruct X as [ -> | [ X | (-> & R) ] ]; kl ] ] ].
    - intros b o E. destruct (ev_pb _ _ E) as (-> & N & T & _). pose proof (top_ _ _ N) as P. rewrite T in P. change (ext 298) with 28 in P. split; [ lia | intros S; nopb ].
    - intros b o b' o' E E'. destruct (ev_pb _ _ E) as (-> & N & T & f & S & L), (ev_pb _ _ E') as (-> & N' & T' & f' & S' & L'). rewrite S in S'. injection S' as <-.
      split; [ reflexivity | exact (c_one _ HC _ _ _ N N' T T' S L L') ].
  Qed.
  Lemma st_node : NodeC lp m SRp ND bc pb (lo + 16) Nh.
  Proof.
    pose proof (y_bc HY) as Sc. pose proof (y_bm HY) as Sm. constructor.
    - intros b i J. destruct (jp_c _ _ J) as [ K | K ].
      + split; [ exact (nc_v _ _ _ K) | split; [ exact (nc_ng _ _ _ K) | split; [ kl | split; [ intros X; apply ms_c in X; destruct X as [ -> | [ X | (-> & R) ] ]; kl | intros X; apply tx_sym in X; destruct X; kl ] ] ] ].
      + assert (K' : exists g, sym g b /\ (g = level_update._gMarioStates \/ g = behavior_actions._gMarioObject)) by (destruct K as [ -> | K ]; eauto).
        destruct K' as (g & S & [ -> | -> ]); (split; [ exact (p_gl _ HP _ _ S) | split; [ exact (ngb _ _ S eq_refl) | split; [ kl | split;
          [ intros X; apply ms_c in X; destruct X as [ -> | [ X | (-> & R) ] ]; kl | intros X; apply tx_sym in X; destruct X; kl ] ] ] ]).
    - intros b o v N T L. apply (tag_eq _ _ _ N) in T. assert (b = pb) by (apply (nd_st _ _ N); rewrite T; discriminate). subst b.
      rewrite (at_u _ _ 24 N) in L by (rewrite T; vm_compute; intuition congruence). exact (c_par _ HC _ _ N T L).
    - intros bM v S L. change mario_misc._gMarioStates with level_update._gMarioStates in S. rewrite Sm in S. injection S as <-. exact (slot_nd _ (g_hld _ HG _ L)).
    - intros bG b o v S L Lv. destruct (s_mo _ HS _ _ S L _ _ eq_refl) as [ E | (k & K & E) ]; [ discriminate E | ]. injection E as -> ->. pose proof (y_slot HY _ K) as N.
      rewrite (at_u _ _ 108 N) in Lv by (rewrite (proj1 (nd_bp _ N)); vm_compute; intuition congruence). rewrite slot_u in Lv by exact K. exact (s_prev _ HS _ _ _ S K L Lv).
    - intros c nb no Hn b i H. exact (off_w _ _ (w_or _ _ _ _ _ Hn H)).
    - intros c nb no b i Hn H. split; [ | split; [ | intros J; exact (jp_no _ _ J (w_or _ _ _ _ _ Hn H)) ] ].
      + intros X. apply ev_c in X. destruct (w_c _ _ _ _ _ Hn H) as [ K | K ]; destruct X as [ X | (X & _) ]; kl.
      + destruct (w_c _ _ _ _ _ Hn H) as [ K | K ]; [ | exact (proj2 (nc_ng _ _ _ K)) ]. intros (g & I & S). assert (D : disj [mario_misc._gBodyStates] G_PG = true) by (vm_compute; reflexivity).
        exact (disj_ne lp _ _ _ _ _ D (or_introl eq_refl) I K S).
    - intros c nb no Hn j d n b o o' i Iw B Hi N'. destruct (nm_pb _ _ _ Hn) as (_ & _ & Ic & _). destruct (ent _ _ _ _ _ _ _ _ Hn Iw B) as [ (_ & S) | (N & A) ].
      + exfalso. assert (K : NC (fun _ _ => true) b (u o')) by (exists o', 0; pose proof (ext20 _ _ N'); split; [ split; [ exact N' | split; lia ] | reflexivity ]). gl.
      + destruct (ent_cell _ _ _ _ _ _ Ic Iw N A) as (_ & _ & _ & E). rewrite E in *. exact (hd_cell _ _ _ _ _ _ _ _ Ic Iw N A Hi N').
    - intros c nb no j d n b o Hn Iw V B. destruct (nm_pb _ _ _ Hn) as (_ & _ & Ic & _).
      assert (NA : ND b o /\ alw c j d n (TY b o) = true).
      { destruct (ent _ _ _ _ _ _ _ _ Hn Iw B) as [ (-> & _) | X ]; [ exfalso | exact X ]. apply vcb28 in V. destruct V as [ (-> & ->) | (E & _) ]; [ | discriminate E ].
        pose proof e_base as EB. rewrite forallb_forall in EB. specialize (EB _ Ic). rewrite forallb_forall in EB. specialize (EB _ Iw). cbn [fst snd] in EB. apply negb_true_iff in EB.
        enough (X : existsb (fun e' => CW.vcb (CB_.b_LK c) (fst (fst e')) (snd (fst e')) (snd e')) (CB_.b_W c) = true) by congruence. apply existsb_exists. eexists. split; [ exact Iw | apply vcb2 ]. }
      destruct NA as (N & A). destruct (ent_cell _ _ _ _ _ _ Ic Iw N A) as (F1 & F2 & F3 & E).
      assert (K : NC (fun _ _ => true) b (u o)) by (exists o, 0; pose proof (ext20 _ _ N); split; [ split; [ exact N | split; lia ] | reflexivity ]).
      split; [ exact (nc_v _ _ _ K) | split; [ exact (proj1 (nc_ng _ _ _ K)) | ] ]. intros j' d' n' o' Iw' B'.
      destruct (ent _ _ _ _ _ _ _ _ Hn Iw' B') as [ (_ & S) | (N' & A') ]; [ gl | ]. destruct (ent_cell _ _ _ _ _ _ Ic Iw' N' A') as (G1 & G2 & G3 & E'). rewrite E, E'. fold (nw n').
      assert (Nn : n <= nw n) by (unfold nw; destruct (n =? 0) eqn:Q; [ apply Z.eqb_eq in Q; lia | lia ]).
      destruct (ap_ _ _ _ N N') as [ <- | [ H | H ] ]; [ | right; right; lia | right; left; lia ].
      pose proof (ents_ok _ e_sep _ _ _ _ _ Ic Iw (ty_in _ _ N) A) as X. cbn beta in X. rewrite V in X. cbn [negb orb] in X. rewrite forallb_forall in X. specialize (X _ Iw'). cbn [fst snd] in X. rewrite A' in X. cbn [negb orb] in X.
      apply orb_prop in X as [ X | X ]; [ apply orb_prop in X as [ X | X ] | ].
      + left. apply andb_prop in X as (X & X3). apply andb_prop in X as (X1 & X2). apply Z.eqb_eq in X1, X2. subst d' n'. auto.
      + right. left. apply Z.leb_le in X. lia.
      + right. right. apply Z.leb_le in X. lia.
    - intros nb no E. split; [ | split ].
      + intros b i H. exact (off_w _ _ (or_intror (or_intror (ew_c _ _ _ _ E H)))).
      + intros b i H J. exact (jp_no _ _ J (or_intror (or_intror (ew_c _ _ _ _ E H)))).
      + intros j d n b o o' i Iw (-> & -> & ->) Hi N'. destruct (ev_pb _ _ E) as (-> & N & T & _). assert (X : ext (TY pb no) = 28) by (rewrite T; reflexivity).
        assert (Q : (d = 2 /\ n = 2) \/ (d = 24 /\ n = 4)) by (cbn [DrawEnvfx.E_W2 In] in Iw; destruct Iw as [ Q | [ Q | [] ] ]; injection Q as <- <-; auto).
        unfold CW.plus in *. rewrite (plus_u _ _ _ N) in * by lia. split.
        * intros z Iz T' R. pose proof (ext20 _ _ N'). rewrite (at_u _ _ 2 N') in * by lia. destruct (uq pb no (i - u no) o' (i - u o') i) as (<- & _); [ split; [ exact N | split; lia ] | split; [ exact N' | split; lia ] | ].
          destruct Q as [ (-> & ->) | (-> & ->) ]; [ auto | lia ].
        * intros T' R. apply (tag_eq _ _ _ N') in T'. assert (X' : ext (TY pb o') = 40) by (rewrite T'; reflexivity). rewrite (at_u _ _ 28 N') in * by lia.
          destruct (uq pb no (i - u no) o' (i - u o') i) as (<- & _); [ split; [ exact N | split; lia ] | split; [ exact N' | split; lia ] | ]. congruence.
  Qed.
  Lemma srp_gl : forall b i g, SRp b i -> sym g b -> existsb (Pos.eqb g) SG_ = false -> False.
  Proof.
    intros b i g H S E. assert (Q : forall g', sym g' b -> In g' SG_ -> False).
    { intros g' S' I. rewrite (Genv.genv_vars_inj _ _ _ S S') in E. enough (existsb (Pos.eqb g') SG_ = true) by congruence. apply existsb_exists. exists g'. split; [ exact I | apply Pos.eqb_refl ]. }
    destruct H as [ -> | [ (-> & _) | [ X | [ X | X ] ] ] ].
    - apply (Q _ (y_bc HY)). cbn. tauto.
    - exact (y_pb HY _ S).
    - destruct (tx_sym _ _ X) as [ Y | Y ]; apply (Q _ Y); cbn; tauto.
    - apply (Q _ X). cbn. tauto.
    - destruct (nc_bk _ _ _ X) as [ -> | [ -> | -> ] ]; [ apply (Q _ (y_bp HY)); cbn; tauto | apply (Q _ (y_bo HY)); cbn; tauto | exact (y_pb HY _ S) ].
  Qed.
  Lemma off_g : forall b i g, sym g b -> existsb (Pos.eqb g) [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL] = true ->
    ~ HB lp G_WG m b /\ ~ PB lp G_PG b /\ ~ Lk m ND b i /\ ~ Hd m ND b i /\ ~ Wr m ND b i /\ ~ JPc lp m ND b i /\ ~ EvC lp m ND b i /\ ~ TGc lp G_TG b i /\ b <> bc.
  Proof.
    pose proof (y_bc HY) as Sc. pose proof (y_bm HY) as Sm. intros b i g S E. apply existsb_exists in E as (x & I & E). apply Pos.eqb_eq in E. subst x.
    cbn [In] in I. destruct I as [ <- | [ <- | [ <- | [] ] ] ]; (destruct (ngb _ _ S eq_refl) as (A & B); split; [ exact A | split; [ exact B | repeat split; try kl ] ];
      [ intros X; destruct (jp_c _ _ X) as [ K | [ -> | K ] ]; kl | intros X; destruct (ev_c _ _ X) as [ K | (K & _) ]; kl | intros X; destruct (tx_sym _ _ X); kl | intros E; subst b; sy ]).
  Qed.
  Lemma off_pb : forall i, lo <= i < hi ->
    ~ HB lp G_WG m pb /\ ~ PB lp G_PG pb /\ ~ Lk m ND pb i /\ ~ Hd m ND pb i /\ ~ Wr m ND pb i /\ ~ JPc lp m ND pb i /\ ~ EvC lp m ND pb i /\ ~ TGc lp G_TG pb i /\ pb <> bc.
  Proof.
    pose proof (y_bc HY) as Sc. pose proof (y_bm HY) as Sm. intros i R. destruct ng_pb as (A & B). split; [ exact A | split; [ exact B | repeat split; try kl ] ].
    - intros X. destruct (jp_c _ _ X) as [ K | [ E | K ] ]; [ kl | rewrite <- E in Sm; nopb | nopb ].
    - intros X. destruct (ev_c _ _ X) as [ K | (K & _) ]; kl.
    - intros X. destruct (tx_sym _ _ X); nopb.
    - intros E. rewrite <- E in Sc. nopb.
  Qed.
  (* an allocation that is no node is off the bytes the drawing writes *)
  Lemma al_off : forall b z n i, Al m b z n -> existsb (Z.eqb n) (map ext TYS) = false -> z <= i < z + n -> ~ SRp b i.
  Proof.
    intros b z n i H E R X. destruct (p_ns _ HP _ _ _ H) as (_ & G). destruct X as [ -> | [ (-> & Y) | [ X | [ X | X ] ] ] ].
    - exact (G _ (y_bc HY)).
    - destruct (p_fr _ HP _ _ H); lia.
    - destruct (tx_sym _ _ X) as [ Y | Y ]; exact (G _ Y).
    - exact (G _ X).
    - destruct (nc_bk _ _ _ X) as [ -> | [ -> | -> ] ]; [ exact (G _ (y_bp HY)) | exact (G _ (y_bo HY)) | ]. destruct X as (o & k & (N & K & ->) & _).
      destruct (p_ap _ HP _ N _ _ H) as [ (_ & ->) | Q ]; [ | lia ].
      enough (Y : existsb (Z.eqb (ext (TY pb o))) (map ext TYS) = true) by congruence. apply existsb_exists. eexists. split; [ exact (in_map ext _ _ (ty_in _ _ N)) | apply Z.eqb_refl ].
  Qed.
  Lemma slot_off : forall k a b i, In (a, b) ((276, 288) :: (400, 404) :: HR.slot_cells) -> k * 608 + a <= i < k * 608 + b -> ~ SRp bp i.
  Proof.
    pose proof (y_bp HY) as Sp. pose proof (y_bc HY) as Sc. intros k a b i I R X. destruct X as [ E | [ (E & _) | [ X | [ X | (o & kk & (N & K & ->) & C) ] ] ] ].
    - rewrite <- E in Sc. sy.
    - exact (bp_pb E).
    - destruct (tx_sym _ _ X); sy.
    - sy.
    - pose proof t_slot_r as T. rewrite forallb_forall in T. specialize (T _ I). cbn [fst snd] in T. apply andb_prop in T as (T1 & T2). apply Z.leb_le in T1, T2.
      destruct (nd_bp _ N) as (Ty & k0 & K0 & ->). rewrite Ty in *. change (ext 24) with 608 in K. rewrite slot_u in R by exact K0. assert (k0 = k) by lia. subst k0.
      pose proof t_slot as T. rewrite forallb_forall in T. specialize (T _ I). rewrite forallb_forall in T. specialize (T kk (ks_in 24 kk K)). cbn [fst snd] in T.
      rewrite C, inr_i in T by lia. discriminate T.
  Qed.
  Lemma st_off : SOff lp bm m m (SRt lp bF bL pb lo hi SRp) ND.
  Proof.
    pose proof (y_bp HY) as Sp. pose proof (y_rng HY) as R0.
    (* PoolW apart from a global, and from an allocation *)
    assert (Pw : forall b i g, sym g b -> existsb (Pos.eqb g) [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL] = false -> ~ PoolW lp bF bL pb lo hi b i).
    { intros b i g S E W. assert (Q : forall g', sym g' b -> In g' [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL] -> False).
      { intros g' S' I. rewrite (Genv.genv_vars_inj _ _ _ S S') in E. match type of E with ?x = false => enough (x = true) by congruence end. apply existsb_exists. exists g'. split; [ exact I | apply Pos.eqb_refl ]. }
      destruct W as [ [ -> | [ -> | (-> & _) ] ] | W ]; [ apply (Q _ (y_bF HY)); cbn; tauto | apply (Q _ (y_bL HY)); cbn; tauto | exact (y_pb HY _ S) | apply (Q _ W); cbn; tauto ]. }
    assert (Ao : forall b z n i, Al m b z n -> existsb (Z.eqb n) (map ext TYS) = false -> z <= i < z + n -> ~ SRt lp bF bL pb lo hi SRp b i).
    { intros b z n i H E R [ X | W ]; [ exact (al_off _ _ _ _ H E R X) | ]. destruct (p_ns _ HP _ _ _ H) as (_ & G).
      destruct W as [ [ -> | [ -> | (-> & Y) ] ] | W ]; [ exact (G _ (y_bF HY)) | exact (G _ (y_bL HY)) | destruct (p_fr _ HP _ _ H); lia | exact (G _ W) ]. }
    assert (An : forall b z n, Al m b z n -> Mem.valid_block m b /\ DrawScene.no_static lp b).
    { intros b z n H. destruct (p_ns _ HP _ _ _ H) as (V & G). split; [ exact V | intros g _; apply G ]. }
    constructor.
    - exact (p_gl _ HP).
    - exact (y_bm HY).
    - apply Ple_refl.
    - intros g b z I N S. assert (A1 : existsb (Pos.eqb g) SG_ = false /\ existsb (Pos.eqb g) [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL] = false).
      { assert (T : forallb (fun g => Pos.eqb g object_list_processor._gObjectPool || negb (existsb (Pos.eqb g) SG_) && negb (existsb (Pos.eqb g) [RGN._gDisplayListHeap; ME._sPoolFreeSpace; ME._sPoolListHeadL])) G_kept = true)
          by (vm_compute; reflexivity).
        rewrite forallb_forall in T. specialize (T _ I). apply Pos.eqb_neq in N. change OLP._gObjectPool with object_list_processor._gObjectPool in N. rewrite N in T. cbn [orb] in T. apply andb_prop in T as (T1 & T2). apply negb_true_iff in T1, T2. auto. }
      destruct A1 as (A1 & A2). intros [ X | X ]; [ exact (srp_gl _ _ _ X S A1) | exact (Pw _ _ _ S A2 X) ].
    - intros pool k a b i S I R [ X | X ]; [ | exact (Pw _ _ _ S eq_refl X) ]. change OLP._gObjectPool with object_list_processor._gObjectPool in S. rewrite Sp in S. injection S as <-. exact (slot_off _ _ _ _ (or_intror I) R X).
    - intros pool k S. change OLP._gObjectPool with object_list_processor._gObjectPool in S. rewrite Sp in S. injection S as <-.
      destruct (Z_lt_le_dec k 0) as [ K | K ]; [ right | destruct (Z_lt_le_dec k 240) as [ K' | K' ]; [ left | right ] ].
      2:{ pose proof (y_slot HY k (conj K K')) as N. pose proof (proj1 (nd_bp _ N)) as T. exists (slp k). split; [ exact N | split; [ rewrite <- T; exact (tag_ _ _ N) | ] ]. unfold O_THR. rewrite (at_u _ _ 80 N) by (rewrite T; vm_compute; intuition congruence). rewrite slot_u by lia. reflexivity. }
      all: pose proof (y_bc HY) as Sc; intros i R [ X | X ]; [ | exact (Pw _ _ _ Sp eq_refl X) ]; destruct X as [ E | [ (E & _) | [ X | [ X | (o & kk & (N & Kk & ->) & _) ] ] ] ];
        [ rewrite <- E in Sc; sy | exact (bp_pb E) | destruct (tx_sym _ _ X); sy | sy | destruct (nd_bp _ N) as (Ty & k0 & K0 & ->); rewrite Ty in Kk; change (ext 24) with 608 in Kk; rewrite slot_u in R by exact K0; lia ].
    - intros bg b o S L. pose proof (al_cam m _ _ _ S L) as H. destruct (An _ _ _ H) as (V & G). split; [ exact V | split; [ exact G | apply (Ao _ _ _ _ H eq_refl); change FF.CAM_SZ with 108; lia ] ].
    - intros P no so (b1 & S1 & L1) (b2 & S2 & L2). pose proof (al_pool m surface_load._sSurfaceNodePool 56000 _ _ _ ltac:(cbn; tauto) S1 L1) as H1. pose proof (al_pool m surface_load._sSurfacePool 110400 _ _ _ ltac:(cbn; tauto) S2 L2) as H2.
      destruct (An _ _ _ H1) as (V & G). split; [ exact V | split; [ exact G | ] ]. intros ch z i [ Q | Q ] R; change OW.NP_SPAN with 56000 in Q; change OW.SP_SPAN with 110400 in Q; [ apply (Ao _ _ _ _ H1 eq_refl) | apply (Ao _ _ _ _ H2 eq_refl) ]; lia.
  Qed.

  Theorem place_start_ : DrawStart lp bm bF bL bR bc pb lo hi SRp ND m.
  Proof.
    pose proof (y_rng HY) as R0. pose proof (y_bc HY) as Sc. constructor.
    - exact st_graph.
    - exact st_lists.
    - exact st_ev.
    - exact st_node.
    - intros g z b I S. assert (X : sym RGN._gCurGraphNodeObject b \/ sym RGN._gCurGraphNodeHeldObject b) by (destruct I as [ E | [ E | [] ] ]; injection E as <- <-; auto).
      split; [ intros i Hi; right; right; left; exists g, z; auto | split; [ | intros ->; exact (y_pb HY _ S) ] ].
      intros o N. assert (K : NC (fun _ _ => true) b (u o)) by (exists o, 0; pose proof (ext20 _ _ N); split; [ split; [ exact N | split; lia ] | reflexivity ]). destruct X; gl.
    - split.
      + intros b o v N T L. apply (tag_eq _ _ _ N) in T. assert (b = pb) by (apply (nd_st _ _ N); rewrite T; discriminate). subst b.
        rewrite (at_u _ _ 28 N) in L by (rewrite T; vm_compute; intuition congruence). exact (slot_nd _ (c_objn _ HC _ _ N T L)).
      + intros b o z i N I T L. apply (tag_eq _ _ _ N) in T. subst z. assert (b = pb) by (apply (nd_st _ _ N); intros E; rewrite E in I; vm_compute in I; intuition discriminate). subst b.
        rewrite (at_u _ _ 2 N) in L by (pose proof (ext20 _ _ N); lia). exact (c_lay _ HC _ _ N I L).
    - split; [ | exact (g_env _ HG) ]. intros nb no E. destruct (ev_pb _ _ E) as (-> & N & T & f & S & L). exact (c_env _ HC _ _ N T S L).
    - intros g z b v I S L. destruct I as [ E | [ E | [] ] ]; injection E as <- <-; [ exact (slot_nd _ (g_obj _ HG _ _ S L)) | ].
      destruct (g_hobj _ HG _ _ S L) as [ -> | (o & -> & N & T) ]; [ left; reflexivity | right; exists pb, o; split; [ reflexivity | split; [ exact N | rewrite <- T; exact (tag_ _ _ N) ] ] ].
    - exact (g_cur _ HG).
    - exact (g_pg _ HG).
    - exact (g_dbg _ HG).
    - split; [ exact (y_bF HY) | split; [ exact (y_bL HY) | exact (y_bR HY) ] ].
    - exact R0.
    - exact (v_mp _ HV).
    - intros g _. apply (y_pb HY).
    - intros b i [ [ -> | [ -> | (-> & R) ] ] | S ]; [ exact (off_g _ _ _ (y_bF HY) eq_refl) | exact (off_g _ _ _ (y_bL HY) eq_refl) | apply off_pb; lia | exact (off_g _ _ _ S eq_refl) ].
    - intros b i [ (-> & R) | (g & I & S & _) ].
      + destruct ng_pb as (A & B). split; [ exact A | split; [ exact B | ] ]. intros X. destruct X as [ E | [ (_ & Y) | [ X | [ X | X ] ] ] ]; [ rewrite <- E in Sc; nopb | lia | destruct (tx_sym _ _ X); nopb | nopb | fr ].
      + cbn [PKg In] in I. destruct I as [ <- | [ <- | [ <- | [ <- | [] ] ] ] ]; (destruct (ngb _ _ S eq_refl) as (A & B); split; [ exact A | split; [ exact B | intros X; exact (srp_gl _ _ _ X S eq_refl) ] ]).
    - exact st_off.
    - intros pool k i S R X. pose proof (y_bp HY) as so_pool. rewrite so_pool in S. injection S as <-. destruct X as [ X | X ]; [ exact (slot_off k 276 288 i (or_introl eq_refl) R X) | ].
      destruct X as [ [ E | [ E | (E & _) ] ] | X ]; [ pose proof (y_bF HY) as Q; rewrite <- E in Q; sy | pose proof (y_bL HY) as Q; rewrite <- E in Q; sy | exact (bp_pb E) | sy ].
  Qed.
  End VAL.
  End AT.

  Theorem place_start : forall m, Pla m -> Val m -> DrawStart lp bm bF bL bR bc pb lo hi SRp ND m.
  Proof. intros m HP HV. exact (place_start_ m HP HV). Qed.
End PLACE.
