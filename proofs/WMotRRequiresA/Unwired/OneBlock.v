(* ====================================================================== *)
(* OneBlock: the layout clauses of GOAL 2's start condition hold TOGETHER *)
(* when the animation buffer, the DMA table, the Camera, the SpawnInfo    *)
(* cells, the node pool and the surface pool all lie in ONE block P, the  *)
(* main pool (TRUST 3.6), in the order the game allocates them.           *)
(*                                                                        *)
(* Not on the spine: a check of the clauses' statements.  It is not a     *)
(* start state: StartSat's witness still places the buffer and the table  *)
(* in blocks of their own (stand-in S7).                                  *)
(* ====================================================================== *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Clight.
From SM64.Generated Require mario surface_load surface_collision.
From SM64.Proofs Require Import RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import FloorList RegRange FloorExec FfWorld AnimData AnimWorld.
From SM64.Proofs.WMotRRequiresA Require ObjWorld UnloadSi.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Notation u := Ptrofs.unsigned.

Section OB.
Variable lp : Clight.program.
Notation G := (lp_ge lp).
Variables (m : mem) (pool P : block) (ot otab co no so : ptrofs).

(* the game's order: buffer, table, Camera, then the 320 bytes that end the
   level pool, then the node pool and the surface pool *)
Definition pool_order : Prop :=
  u ot + BUFSZ <= u otab /\ u otab + TABSZ <= u co /\ u co + CAM_SZ <= u no - SI_SPAN /\ OW.pool_lay no so.

Hypothesis HP : Ple (Genv.genv_next G) P.
Hypothesis HO : pool_order.
Hypothesis Gsp : OW.gcell G surface_load._sSurfacePool Mint32 (Vptr P so) m.
Hypothesis Gnp : OW.gcell G surface_load._sSurfaceNodePool Mint32 (Vptr P no) m.
Hypothesis Gab : forall ab, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
  Mem.load Mint32 m ab 0 = Some (Vptr P otab) /\ Mem.load Mint32 m ab 8 = Some (Vptr P ot).
(* the partition lists: slots of the two pools (surf_obj_ok, Wff) *)
Hypothesis HL : forall id bp z hd, In id part_ids -> Genv.find_symbol G id = Some bp ->
  Mem.load Mint32 m bp z = Some hd ->
  exists l, OW.swalk P no m OW.SFUEL hd = Some l /\ Forall (OW.surf_obj_at P so pool m) l.
Hypothesis HD : forall hd, part_head G m hd -> dyn_list G m hd.

Lemma cell_is : forall id v bs w, OW.gcell G id Mint32 v m -> Genv.find_symbol G id = Some bs ->
  Mem.load Mint32 m bs 0 = Some w -> w = v.
Proof. intros id v bs w (b & Hs & Hl) Hs' Hl'. congruence. Qed.

Lemma si_of : forall z n, z + n <= u no - SI_SPAN -> si_off G m P z n.
Proof.
  intros z n H bs bp op Hs Hl. pose proof (cell_is _ _ _ _ Gnp Hs Hl) as E. injection E as -> ->.
  right; left. exact H.
Qed.

(* regions that are other blocks, or the buffer's or the table's bytes *)
Definition pool_regs (vs : list (option val)) : Prop :=
  forall b o s, In (b, o, s) (rregs vs) ->
    b <> P \/ (o = ot /\ s = Some BUFSZ) \/ (o = otab /\ s = Some TABSZ).

Lemma regs_low : forall vs z n, pool_regs vs -> u co <= z -> roff vs P z n.
Proof.
  destruct HO as (O1 & O2 & O3 & O4 & _).
  assert (T0 : 0 <= TABSZ) by (vm_compute; discriminate).
  intros vs z n H Hz b o s Hin. destruct (H b o s Hin) as [N | [(-> & ->) | (-> & ->)]];
    [ left; exact N | right; left; lia | right; left; lia ].
Qed.

Lemma co_no : u co <= u no.
Proof. destruct HO as (_ & _ & O3 & _). unfold CAM_SZ, SI_SPAN in O3. lia. Qed.

(* the whole frame region list, with the buffer in P *)
Lemma ff_rl_regs : forall bm bo oo bfi bmiss bcalls ab biom bmq brm blk bpc bsr bsrc bsms bbs bfa,
  Forall (fun b => b <> P) [bm; bo; bfi; bmiss; bcalls; ab; biom; bmq; brm; blk; bpc; bsr; bsrc; bsms; bbs; bfa] ->
  pool_regs (ff_rl bm bo oo bfi bmiss bcalls ab P ot biom bmq brm blk bpc bsr bsrc bsms bbs bfa ++ treg P otab).
Proof.
  intros bm bo oo bfi bmiss bcalls ab biom bmq brm blk bpc bsr bsrc bsms bbs bfa F b o s Hin.
  rewrite Forall_forall in F.
  cbn [ff_rl treg map app rregs In] in Hin.
  repeat (destruct Hin as [E | Hin];
    [ injection E as <- <- <-;
      first [ left; apply F; cbn [In]; tauto
            | right; left; split; [ reflexivity | vm_compute; reflexivity ]
            | right; right; split; [ reflexivity | vm_compute; reflexivity ] ] | ]).
  destruct Hin.
Qed.

(* ALL THE LAYOUT CLAUSES, with every pool object in the one block P *)
Theorem one_block :
  (* anim_base, ff_D4, ff_Dbt: no global's block is the buffer's / table's *)
  (forall id b, Genv.find_symbol G id = Some b -> b <> P)
  (* anim_base: the table is off the buffer *)
  /\ (P <> P \/ u ot + BUFSZ <= u otab \/ u otab + TABSZ <= u ot)
  (* cam_w: the Camera is off the buffer, the two pools and the SI range *)
  /\ (forall ab bt o, Genv.find_symbol G mario._gMarioAnimsBuf = Some ab ->
        Mem.load Mint32 m ab 8 = Some (Vptr bt o) ->
        bt <> P \/ u o + BUFSZ <= u co \/ u co + CAM_SZ <= u o)
  /\ (forall id n bs bp op, In (id, n) cam_pools -> Genv.find_symbol G id = Some bs ->
        Mem.load Mint32 m bs 0 = Some (Vptr bp op) ->
        bp <> P \/ u op + n <= u co \/ u co + CAM_SZ <= u op)
  /\ cam_si G m P co
  (* cam_w: the table ends before the Camera *)
  /\ cam_tb G m P co
  (* cam_w: the buffer and the table are off the SI range and the two pools *)
  /\ buf_si G m
  (* Wff over the regions, tab_off: every node and surface of the partition
     is off the buffer's and the table's bytes *)
  /\ (forall vs, pool_regs vs -> part_off G m vs)
  /\ tab_off G m P otab
  (* ff_Wf: a floor in the surface pool is off the regions *)
  /\ (forall vs o, pool_regs vs -> OW.in_sp so (u o) = true -> roff vs P (u o) SURFB)
  (* resp_ok / si_row: a respawn cell is off the Camera, the buffer and the
     table, and below the node pool *)
  /\ (forall os, 4 <= u no - u os <= OW.SI_SPAN ->
        u co + CAM_SZ <= u os /\ u ot + BUFSZ <= u os /\ u otab + TABSZ <= u os /\ u os + 4 <= u no).
Proof.
  pose proof HO as (O1 & O2 & O3 & O4). pose proof co_no as CN. pose proof (proj1 O4) as O5.
  assert (T0 : 0 <= TABSZ) by (vm_compute; discriminate).
  assert (PO : forall vs, pool_regs vs -> part_off G m vs).
  { intros vs H. apply (UnloadSi.part_reg lp P pool no so m O4 HL).
    - intros z n Hz. apply (regs_low vs z n H). lia.
    - intros hd Hh. eexists. exact (proj1 (HD hd Hh)). }
  split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split; [ | split ] ] ] ] ] ] ] ] ].
  - intros id b Hs ->. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
  - right; left. exact O1.
  - intros ab bt o Sa La. rewrite (proj2 (Gab ab Sa)) in La. injection La as <- <-. right; left. lia.
  - intros id n bs bp op Hin Hs Hl. unfold CAM_SZ, SI_SPAN, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *.
    destruct Hin as [E | [E | []]]; injection E as <- <-.
    + pose proof (cell_is _ _ _ _ Gsp Hs Hl) as E. injection E as -> ->. right; right. lia.
    + pose proof (cell_is _ _ _ _ Gnp Hs Hl) as E. injection E as -> ->. right; right. lia.
  - apply si_of. exact O3.
  - intros ab bt o Sa La. rewrite (proj1 (Gab ab Sa)) in La. injection La as <- <-. right. lia.
  - intros ab z n b o Sa Hin La. destruct (Gab ab Sa) as (La0 & La8). unfold CAM_SZ in O3.
    destruct Hin as [E | [E | []]]; injection E as <- <-;
      [ rewrite La0 in La | rewrite La8 in La ]; injection La as <- <-; (split; [ apply si_of; lia | ]);
      intros id k bs bp op Hin Hs Hl; unfold CAM_SZ, SI_SPAN, OW.NP_SPAN, OW.NP_CAP, OW.SNODE_SZ in *; right; left;
      (destruct Hin as [E | [E | []]]; injection E as <- <-;
        [ pose proof (cell_is _ _ _ _ Gsp Hs Hl) as E | pose proof (cell_is _ _ _ _ Gnp Hs Hl) as E ]; injection E as -> ->; lia).
  - exact PO.
  - apply PO. intros b o s [E | []]. injection E as <- <- <-. right; right.
    split; [ reflexivity | vm_compute; reflexivity ].
  - intros vs o H N. apply (regs_low vs _ _ H). pose proof (UnloadSi.hi_sp0 no so o O4 N). lia.
  - intros os H. unfold CAM_SZ, SI_SPAN, OW.SI_SPAN in *. lia.
Qed.
End OB.

(* the order is met: the boot run's distances (StartTerrain: Camera at 2240,
   node pool at 2672, surface pool at 58688), moved up by the three
   allocations the game makes first (buffer 16384, table 1680, demo buffer
   2048, each with its 16-byte header) *)
Example pool_order_ex :
  pool_order (Ptrofs.repr 16) (Ptrofs.repr 16416) (Ptrofs.repr 22400) (Ptrofs.repr 22832) (Ptrofs.repr 78848).
Proof. unfold pool_order, OW.pool_lay. vm_compute. repeat split; discriminate. Qed.
