(* GhostSwap.v -- a native beside the script's ghost.  The ghost g and the memory m differ only at the script cursor (off Pfr).      *)
(* After a call m -> m1 that leaves the cursor alone, swap g m1 is m1 with g's cursor cells: it stands to m1 as g to m.             *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Memory Maps Memdata.
From SM64.Proofs.WMotRRequiresA Require ObjWorld BhvStep.
Local Open Scope Z_scope.
Set Default Timeout 60.
Module OW := ObjWorld.

Section S.
Variables (pool bcc : block) (oo : Z).
Hypothesis Ncp : bcc <> pool.
Notation Pfr := (BhvStep.Pfr pool oo bcc).
Definition cells (g m1 : mem) : PMap.t (ZMap.t memval) :=
  PMap.set bcc (Mem.mem_contents g) !! bcc
    (PMap.set pool (Mem.setN (Mem.getN 42 (oo + OW.O_CMD) (Mem.mem_contents g) !! pool) (oo + OW.O_CMD) (Mem.mem_contents m1) !! pool) (Mem.mem_contents m1)).
Program Definition swap (g m1 : mem) : mem :=
  Mem.mkmem (cells g m1) (Mem.mem_access m1) (Mem.nextblock m1) (Mem.access_max m1) (Mem.nextblock_noaccess m1) _.
Next Obligation.
  unfold cells. rewrite !PMap.gsspec. destruct (peq b bcc); [ apply Mem.contents_default | ].
  destruct (peq b pool); [ rewrite Mem.setN_default | ]; apply Mem.contents_default.
Qed.
Lemma sw_perm : forall g m1 b z k p, Mem.perm (swap g m1) b z k p <-> Mem.perm m1 b z k p.
Proof. intros. reflexivity. Qed.
Lemma getN_nth : forall n p c z, p <= z < p + Z.of_nat n -> forall d, nth (Z.to_nat (z - p)) (Mem.getN n p c) d = ZMap.get z c.
Proof.
  induction n as [| n IH]; intros p c z H d; [ lia | ]. cbn [Mem.getN]. destruct (zeq z p) as [-> | N].
  - rewrite Z.sub_diag. reflexivity.
  - replace (Z.to_nat (z - p)) with (S (Z.to_nat (z - (p + 1)))) by lia. cbn [nth]. apply IH. lia.
Qed.
Lemma setN_get : forall n p c c1 z, ZMap.get z (Mem.setN (Mem.getN n p c) p c1) = if zle p z && zlt z (p + Z.of_nat n) then ZMap.get z c else ZMap.get z c1.
Proof.
  induction n as [| n IH]; intros p c c1 z; cbn [Mem.getN Mem.setN].
  - destruct (zle p z); destruct (zlt z (p + Z.of_nat 0)); cbn [andb proj_sumbool]; try reflexivity. lia.
  - rewrite IH. destruct (zeq z p) as [-> | N].
    + destruct (zle (p + 1) p); [ lia | ]. destruct (zle p p); [ | lia ]. destruct (zlt p (p + Z.of_nat (S n))); [ | lia ]. cbn [andb proj_sumbool]. apply ZMap.gss.
    + rewrite ZMap.gso by exact N. destruct (zle (p + 1) z); destruct (zle p z); destruct (zlt z (p + 1 + Z.of_nat n)); destruct (zlt z (p + Z.of_nat (S n))); cbn [andb proj_sumbool]; try reflexivity; lia.
Qed.
Definition cur (b : block) (z : Z) : Prop := b = bcc \/ (b = pool /\ oo + OW.O_CMD <= z < oo + OW.O_CMD + 42).
Lemma cur_dec : forall b z, {cur b z} + {~ cur b z}.
Proof.
  intros b z. unfold cur. destruct (peq b bcc); [ left; auto | ]. destruct (peq b pool); [ | right; tauto ].
  destruct (zle (oo + OW.O_CMD) z); [ | right; intros [E | (_ & E)]; [ auto | lia ] ].
  destruct (zlt z (oo + OW.O_CMD + 42)); [ left; right; lia | right; intros [E | (_ & E)]; [ auto | lia ] ].
Defined.
Lemma pfr_cur : forall b z, Pfr b z <-> ~ cur b z.
Proof. intros b z. unfold BhvStep.Pfr, cur, OW.O_CMD, OW.O_STK in *. split; [ intros (A & B) [E | (E1 & E2)]; [ exact (A E) | apply B; lia ] | intros H; split; [ intros E; apply H; auto | intros (E & D); apply H; right; lia ] ]. Qed.
Lemma sw_get : forall g m1 b z, ZMap.get z (Mem.mem_contents (swap g m1)) !! b = if cur_dec b z then ZMap.get z (Mem.mem_contents g) !! b else ZMap.get z (Mem.mem_contents m1) !! b.
Proof using Ncp.
  intros g m1 b z. cbn [swap Mem.mem_contents]. unfold cells. rewrite !PMap.gsspec. destruct (cur_dec b z) as [C | C]; destruct (peq b bcc) as [-> | N]; try reflexivity.
  - destruct C as [C | (-> & C)]; [ destruct (N C) | ]. rewrite peq_true, setN_get. destruct (zle (oo + OW.O_CMD) z); [ | lia ]. destruct (zlt z (oo + OW.O_CMD + Z.of_nat 42)); [ reflexivity | lia ].
  - destruct C. left. reflexivity.
  - destruct (peq b pool) as [-> | N2]; [ | reflexivity ]. rewrite setN_get. destruct (zle (oo + OW.O_CMD) z); [ | reflexivity ].
    destruct (zlt z (oo + OW.O_CMD + Z.of_nat 42)); [ destruct C; right; split; [ reflexivity | lia ] | reflexivity ].
Qed.
(* the ghost after the call: the four links JT asks, and what the invariant is read from *)
Theorem swap_ok : forall P g m m1, Mem.unchanged_on Pfr g m -> BhvStep.nvB P g m -> Mem.unchanged_on cur m m1 -> BhvStep.pback m m1 ->
  Mem.valid_block g pool -> Mem.valid_block g bcc ->
  Mem.unchanged_on Pfr (swap g m1) m1 /\ BhvStep.nvB P (swap g m1) m1 /\ Mem.unchanged_on cur g (swap g m1) /\ Mem.nextblock (swap g m1) = Mem.nextblock m1.
Proof using Ncp.
  intros P g m m1 U (B & C) U1 B1 V1 V2. pose proof (Mem.unchanged_on_nextblock _ _ _ U) as L. pose proof (Mem.unchanged_on_nextblock _ _ _ U1) as L1.
  assert (Vc : forall b z, cur b z -> Plt b (Mem.nextblock g)) by (intros b z [-> | (-> & _)]; assumption).
  split; [ | split; [ | split; [ | reflexivity ] ] ].
  - constructor; [ apply Ple_refl | intros; reflexivity | ]. intros b z H _. rewrite sw_get. destruct (cur_dec b z) as [K | K]; [ destruct (proj1 (pfr_cur b z) H K) | reflexivity ].
  - split; [ intros b z k p _; reflexivity | ]. intros b z _ R N. rewrite sw_get in N. destruct (cur_dec b z) as [K | K]; [ | destruct (N eq_refl) ].
    pose proof (Vc b z K) as Vb. pose proof (proj1 (B1 b z _ _ (Plt_Ple_trans _ _ _ Vb L)) R) as Rm.
    rewrite (Mem.unchanged_on_contents _ _ _ U1 b z K Rm) in N |- *. exact (C b z Vb Rm N).
  - constructor; [ exact (Ple_trans _ _ _ L L1) | | ].
    + intros b z k p K V. change (Mem.perm g b z k p <-> Mem.perm m1 b z k p). rewrite (B1 b z k p (Plt_Ple_trans _ _ _ V L)). symmetry. exact (B b z k p V).
    + intros b z K _. rewrite sw_get. destruct (cur_dec b z) as [_ | N]; [ reflexivity | destruct (N K) ].
Qed.
End S.
