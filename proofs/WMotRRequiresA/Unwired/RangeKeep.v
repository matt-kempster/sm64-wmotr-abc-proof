(* ====================================================================== *)
(* RangeKeep (unwired, de-risks docs/anim-layout-plan.md): separation by  *)
(* byte range where FfWorld / FloorExec now ask for different blocks.      *)
(*                                                                        *)
(*  1. ld_m0_rng: the walk engine already keeps a cell that shares a      *)
(*     region's BLOCK, if it is off the region's RANGE (the range form of *)
(*     FloorExec.ld_m0; no engine change).                                 *)
(*  2. wf_rng / wf_rng_keep / wf_rng_back: FloorList.wf_list with nodes    *)
(*     off a list of ranges, kept by a change confined to those ranges.   *)
(*  3. tab_sizes_ok: all 209 sizes in the generated gMarioAnims table,    *)
(*     rounded as dma_read rounds them, fit the 0x4000-byte buffer, and   *)
(*     every (offset, size) lies inside gMarioAnims.                       *)
(* ====================================================================== *)
From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Ctypes Clight.
From SM64.Generated Require mario_anim_data.
From SM64.Proofs Require Import Interp.SymExec2.
From SM64.Proofs.WMotRRequiresA Require Import AnimData FloorList FloorExec.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- 1. the engine ---- *)
Section ENG.
Variable ge : genv.
Variable nbase : positive.
Variable R0 : list (positive * Z).
Variable gtab : list (ident * positive).
Variable kv : list (positive * Z * memory_chunk * sval).
Variable m0 : mem.
Variable uf : positive -> list (option val) -> Prop.
Variable gp : meminj.
Local Notation MM := (MMg ge nbase R0 gtab kv m0 uf gp).

Lemma ld_m0_rng : forall E m g b z ch, MM E m g -> Plt b (Mem.nextblock m0) ->
  (forall r, rng_disj R0 E r b z ch) -> Mem.load ch m b z = Mem.load ch m0 b z.
Proof.
  intros E m g b z ch MMh OLD NR.
  pose proof MMh as (EO & NB & ENT & FR & VP & NX & PC & LOC & LINJ).
  apply FR; [ exact OLD | | intros r _; exact (NR r) ].
  intros [[[r o] ch'] sv] I. cbn [skey cell_disj].
  destruct (ENT r o ch' sv I) as (IB & _).
  destruct (inb_spec _ _ _ _ _ _ IB) as [(_ & sz & S & Lo & Hi) | (_ & Il & _)].
  - specialize (NR r). unfold rng_disj in NR. rewrite S in NR. unfold addr.
    destruct NR as [N | [N | N]]; [ left; exact N | right; left; lia | right; right; lia ].
  - left. intros Eb. destruct (LOC r Il) as (_ & _ & _ & N & _). apply N. rewrite Eb. exact OLD.
Qed.
End ENG.

(* ---- 2. ranges of pool memory, and lists off them ---- *)
Definition rgn : Type := (block * Z * Z)%type.   (* block, first byte, size *)

Definition roff (rs : list rgn) (b : block) (z n : Z) : Prop :=
  forall b' lo sz, In (b', lo, sz) rs -> b' <> b \/ lo + sz <= z \/ z + n <= lo.

(* a change confined to the ranges, as every keeper gets it *)
Definition keepR (rs : list rgn) (m m' : mem) : Prop :=
  forall ch b z, Mem.valid_block m b -> roff rs b z (size_chunk ch) ->
    Mem.load ch m' b z = Mem.load ch m b z.

(* "different block" is a special case: what symbol / object facts give *)
Lemma roff_ne : forall rs b z n, (forall b' lo sz, In (b', lo, sz) rs -> b' <> b) -> roff rs b z n.
Proof. intros rs b z n H b' lo sz Hin. left. exact (H b' lo sz Hin). Qed.

Lemma roff_sub : forall rs b z n z' n', roff rs b z n -> z <= z' -> z' + n' <= z + n -> roff rs b z' n'.
Proof.
  intros rs b z n z' n' H L1 L2 b' lo sz Hin.
  destruct (H b' lo sz Hin) as [N | [N | N]]; [ left; exact N | right; left; lia | right; right; lia ].
Qed.

Inductive wf_rng (m : mem) (rs : list rgn) : val -> Prop :=
  | wr_nil : wf_rng m rs (Vint Int.zero)
  | wr_cons : forall bn on nx,
      Mem.valid_block m bn ->
      (forall d, d = SN_NEXT \/ d = SN_SURF ->
         roff rs bn (Ptrofs.unsigned (Ptrofs.add on (Ptrofs.repr d))) 4) ->
      Mem.loadv Mint32 m (Vptr bn (Ptrofs.add on (Ptrofs.repr SN_NEXT))) = Some nx ->
      wf_rng m rs nx -> wf_rng m rs (Vptr bn on).

Lemma wf_rng_keep : forall rs m m' hd, keepR rs m m' ->
  Ple (Mem.nextblock m) (Mem.nextblock m') -> wf_rng m rs hd -> wf_rng m' rs hd.
Proof.
  intros rs m m' hd K NB W. induction W as [| bn on nx Hv Ho Hl W IH]; [ constructor | ].
  apply wr_cons with nx; [ | exact Ho | | exact IH ].
  - unfold Mem.valid_block, Plt, Ple in *. lia.
  - cbn [Mem.loadv] in *. rewrite (K Mint32 bn _ Hv); [ exact Hl | ].
    cbn [size_chunk]. exact (Ho SN_NEXT (or_introl eq_refl)).
Qed.

(* the later memory's list is the old one (FloorList.on_list_back) *)
Lemma wf_rng_back : forall rs m m' hd s, keepR rs m m' -> wf_rng m rs hd ->
  on_list m' hd s -> on_list m hd s.
Proof.
  intros rs m m' hd s K W. induction W as [| bn on nx Hv Ho Hl W IH]; intros OL; inv OL.
  - apply ol_here. cbn [Mem.loadv] in *. rewrite <- (K Mint32 bn _ Hv); [ assumption | ].
    cbn [size_chunk]. exact (Ho SN_SURF (or_intror eq_refl)).
  - cbn [Mem.loadv] in *.
    match goal with Hn : Mem.load _ m' _ _ = Some ?nx' |- _ =>
      rewrite (K Mint32 bn _ Hv (Ho SN_NEXT (or_introl eq_refl))) in Hn;
      rewrite Hl in Hn; injection Hn as <- end.
    eapply ol_next; [ exact Hl | apply IH; assumption ].
Qed.

(* ---- 3. the DMA sizes, off the generated table ---- *)
Fixpoint tab_sizes (n : nat) (l : list init_data) : bool :=
  match n, l with
  | O, _ => true
  | S n', Init_int32 o :: Init_int32 s :: l' =>
      (Z.land (Int.unsigned s + 15) (Z.lnot 15) <=? 16384)
      && (Int.unsigned o + Int.unsigned s <=? GA_SIZE) && tab_sizes n' l'
  | _, _ => false
  end.

Lemma tab_sizes_ok :
  match gvar_init mario_anim_data.v_gMarioAnims with
  | Init_int32 c :: Init_int32 _ :: l =>
      (Int.unsigned c =? ANIM_COUNT) && tab_sizes (Z.to_nat ANIM_COUNT) l
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
