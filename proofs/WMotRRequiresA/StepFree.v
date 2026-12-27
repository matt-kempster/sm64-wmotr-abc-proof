(* ======================================================================= *)
(* StepFree.v -- what an object's step may assume about surfaces and         *)
(* gMarioPlatform (GOAL 2 objects).                                          *)
(*   nr9   no surface of a partition list names a slot outside ring 9, so    *)
(*         none names a freed slot (clause S1 of the lid rule, HoldFrame);   *)
(*   pl9   gMarioPlatform is NULL or names a slot of ring 9.                 *)
(* step_row_f / ter_row_f are ObjLoop's rows with such a fact assumed at the *)
(* step's start.  The row does not give the fact back: the walk that uses    *)
(* the row carries it by its own induction (HoldTerX, NonTerWalk).           *)
(* WHY: without nr9 a freed lid's slot is still named by its surfaces while  *)
(* time is stopped, and a spawn could take it (BhvStep.sc_free was false);   *)
(* without pl9 the box's spawn could take the slot Mario's platform names.   *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool.
From compcert Require Import Coqlib Integers Values AST Memory Globalenvs Events Maps Ctypes Clight ClightBigstep.
From SM64.Generated Require object_list_processor surface_load platform_displacement.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjLoop FloorList FloorExec FfWorld RenderKeep.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module OLP := object_list_processor.

(* a surface of a partition list (floors, ceilings, walls; static and dynamic)
   whose object pointer is slot k *)
Definition names (G : genv) (m : mem) (pool : block) (k : Z) : Prop := exists hd P o,
  FloorList.part_head G m hd /\ FloorList.on_list m hd (Vptr P o)
  /\ Mem.loadv Mint32 m (Vptr P (Ptrofs.add o (Ptrofs.repr OW.S_OBJ))) = Some (OW.slot_v pool k).

Definition nr9 (G : genv) (m : mem) : Prop := forall pool la rs k,
  Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> 0 <= k < OW.NSLOT -> ~ In k (nth 9 rs []) -> ~ names G m pool k.

Definition pl9 (G : genv) (m : mem) : Prop := forall b v,
  Genv.find_symbol G platform_displacement._gMarioPlatform = Some b -> Mem.load Mint32 m b 0 = Some v ->
  v = Vint Int.zero \/ exists pool la rs k, Genv.find_symbol G OLP._gObjectPool = Some pool
    /\ Genv.find_symbol G OLP._gObjectListArray = Some la /\ OW.rings m pool la = Some rs
    /\ 0 <= k < OW.NSLOT /\ v = OW.slot_v pool k /\ In k (nth 9 rs []).

(* ---- THE STORE LEMMA: what an object's own stores leave alone ----
   sfr: a partition list of m1 names no slot it did not name in m, and
   gMarioPlatform is unchanged.  The surfaces, their nodes and every other
   main-pool thing lie in blocks past the globals (FfWorld's ffw); so a
   store into the object pool, or into a global that is no partition array
   and not gMarioPlatform, has it (sfr_store).  Only blocks past the globals
   are asked unchanged: nothing here says two main-pool things are apart *)
Definition sfr (G : genv) (m m1 : mem) : Prop :=
  (forall pool k, names G m1 pool k -> names G m pool k)
  /\ (forall b, Genv.find_symbol G platform_displacement._gMarioPlatform = Some b ->
        Mem.load Mint32 m1 b 0 = Mem.load Mint32 m b 0).

Definition sfr_ids : list ident := platform_displacement._gMarioPlatform :: FloorList.part_ids.
Definition kb (G : genv) (b : block) : Prop :=
  Ple (Genv.genv_next G) b \/ exists id, In id sfr_ids /\ Genv.find_symbol G id = Some b.

Lemma sfr_refl : forall G m, sfr G m m.
Proof. intros G m. split; [ intros pool k H; exact H | intros b _; reflexivity ]. Qed.
Lemma sfr_trans : forall G a b c, sfr G a b -> sfr G b c -> sfr G a c.
Proof.
  intros G a b c (N1 & P1) (N2 & P2). split; [ intros pool k H; exact (N1 _ _ (N2 _ _ H)) | ].
  intros x Hx. rewrite (P2 x Hx). exact (P1 x Hx).
Qed.

Lemma sfr_ld : forall lp bm m m1, RenderKeep.phiw lp bm m ->
  (forall b z, Mem.valid_block m b -> kb (lp_ge lp) b -> Mem.load Mint32 m1 b z = Mem.load Mint32 m b z) ->
  sfr (lp_ge lp) m m1.
Proof.
  intros lp bm m m1 Hphi L. destruct Hphi as (_ & _ & _ & (Hn & (d & FWF) & _) & _).
  pose proof (FfWorld.ff_W _ _ _ _ FWF) as (_ & _ & _ & W4 & _ & W6 & _).
  assert (Vs : forall id b, Genv.find_symbol (lp_ge lp) id = Some b -> Mem.valid_block m b).
  { intros id b Hs. pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Mem.valid_block, Plt, Ple in *. lia. }
  assert (Ls : forall id b z, In id sfr_ids -> Genv.find_symbol (lp_ge lp) id = Some b ->
             Mem.load Mint32 m1 b z = Mem.load Mint32 m b z).
  { intros id b z Hi Hs. apply L; [ exact (Vs id b Hs) | right; exists id; exact (conj Hi Hs) ]. }
  split; [ | intros b Hb; exact (Ls _ b 0 (or_introl eq_refl) Hb) ].
  intros pool k (hd & P & o & (id & bp & z & Hi & Hs & Hl) & Ho & Hw). cbn [Mem.loadv] in Hl, Hw.
  rewrite (Ls id bp _ (or_intror Hi) Hs) in Hl.
  assert (Ph : FloorList.part_head (lp_ge lp) m hd) by (exists id, bp, z; exact (conj Hi (conj Hs Hl))).
  assert (O0 : FloorList.on_list m hd (Vptr P o)).
  { refine (FfWorld.ol_transfer_v m _ hd (proj1 (W6 hd Ph)) m1 (Vptr P o) _ Ho).
    intros b x Hb V. apply L; [ exact V | left; unfold Plt, Ple in *; lia ]. }
  exists hd, P, o. split; [ exact Ph | split; [ exact O0 | ] ]. cbn [Mem.loadv]. rewrite <- L; [ exact Hw | | left ].
  - destruct (W4 hd _ Ph O0) as (b & x & E & V & _). injection E as -> _. exact V.
  - exact (proj2 (W6 hd Ph) P o O0).
Qed.

Lemma sfr_unch : forall lp bm m m1 (Q : block -> Z -> Prop), RenderKeep.phiw lp bm m -> Mem.unchanged_on Q m m1 ->
  (forall b z, Mem.valid_block m b -> kb (lp_ge lp) b -> Q b z) -> sfr (lp_ge lp) m m1.
Proof.
  intros lp bm m m1 Q Hphi U HQ. apply (sfr_ld lp bm m m1 Hphi). intros b z V K.
  apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U V). intros i _. exact (HQ b i V K).
Qed.

(* a global off sfr_ids is none of those blocks *)
Lemma kb_ne : forall (G : genv) id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) sfr_ids = false ->
  forall x, kb G x -> x <> b.
Proof.
  intros G id b Hs Hi x K ->. destruct K as [K | (id' & Hin & Hs')].
  - pose proof (Genv.genv_symb_range _ _ Hs) as R. unfold Plt, Ple in *. lia.
  - pose proof (Genv.genv_vars_inj _ _ _ Hs Hs') as E. subst id'.
    assert (T : existsb (Pos.eqb id) sfr_ids = true) by (apply existsb_exists; exists id; exact (conj Hin (Pos.eqb_refl id))).
    rewrite T in Hi. discriminate Hi.
Qed.

Lemma sfr_store : forall lp bm m m1 ch id b z v, RenderKeep.phiw lp bm m ->
  Genv.find_symbol (lp_ge lp) id = Some b -> existsb (Pos.eqb id) sfr_ids = false ->
  Mem.store ch m b z v = Some m1 -> sfr (lp_ge lp) m m1.
Proof.
  intros lp bm m m1 ch id b z v Hphi Hs Hi S. apply (sfr_ld lp bm m m1 Hphi). intros x y _ K.
  exact (Mem.load_store_other _ _ _ _ _ _ S _ _ _ (or_introl (kb_ne _ id b Hs Hi x K))).
Qed.

(* the two facts carry along sfr, while ring 9 keeps its slots *)
Definition r9k (G : genv) (m m1 : mem) : Prop := forall pool la rs1, Genv.find_symbol G OLP._gObjectPool = Some pool ->
  Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m1 pool la = Some rs1 ->
  exists rs, OW.rings m pool la = Some rs /\ forall k, In k (nth 9 rs []) -> In k (nth 9 rs1 []).

Lemma nr9_sfr : forall G m m1, sfr G m m1 -> r9k G m m1 -> nr9 G m -> nr9 G m1.
Proof.
  intros G m m1 (N & _) R H pool la rs1 k Sp Sl R1 Hk Nk Hn. destruct (R pool la rs1 Sp Sl R1) as (rs & R0 & I).
  exact (H pool la rs k Sp Sl R0 Hk (fun J => Nk (I k J)) (N pool k Hn)).
Qed.

Lemma pl9_sfr : forall G m m1, sfr G m m1 -> r9k G m m1 ->
  (forall pool la, Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
     exists rs1, OW.rings m1 pool la = Some rs1) -> pl9 G m -> pl9 G m1.
Proof.
  intros G m m1 (_ & P) R E H b v Hb L. rewrite (P b Hb) in L.
  destruct (H b v Hb L) as [Z | (pool & la & rs & k & Sp & Sl & R0 & Hk & Ev & I)]; [ left; exact Z | right ].
  destruct (E pool la Sp Sl) as (rs1 & R1). destruct (R pool la rs1 Sp Sl R1) as (rs' & R0' & I').
  rewrite R0 in R0'. injection R0' as <-. exists pool, la, rs1, k.
  exact (conj Sp (conj Sl (conj R1 (conj Hk (conj Ev (I' k I)))))).
Qed.

(* so no surface names a free slot *)
Lemma nr9_free : forall G m pool la rs fs k, nr9 G m ->
  Genv.find_symbol G OLP._gObjectPool = Some pool -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
  OW.rings m pool la = Some rs -> NoDup (concat rs ++ fs) -> In k fs -> 0 <= k < OW.NSLOT -> ~ names G m pool k.
Proof.
  intros G m pool la rs fs k H Sp Sl R N I Hk. apply (H pool la rs k Sp Sl R Hk). intros I9.
  assert (Ic : In k (concat rs)).
  { destruct (Nat.lt_ge_cases 9 (length rs)) as [L | L]; [ | rewrite nth_overflow in I9 by exact L; destruct I9 ].
    apply in_concat. exists (nth 9 rs []). split; [ exact (nth_In rs [] L) | exact I9 ]. }
  revert N Ic. generalize (concat rs) as l. induction l as [| x l IH]; intros N Ic; [ destruct Ic | ].
  cbn [app] in N. inversion N as [| ? ? N1 N2]; subst. destruct Ic as [-> | Ic]; [ | exact (IH N2 Ic) ].
  exact (N1 (in_or_app l fs k (or_intror I))).
Qed.

(* ---- the step rows with a fact Q assumed at the step's start ---- *)
Definition step_row_f (G : genv) (Q P : mem -> Prop) (inr : mem -> val -> val -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> Q m -> inr m hd v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    P m' /\ inr m' hd v.

Definition ter_row_f (G : genv) (bm : block) (Q P : mem -> Prop) (f : function) : Prop :=
  forall hd v le m t le' m' out, P m -> Q m -> ObjLoop.in_ring_l G bm ObjLoop.ter_ls m hd v -> ObjLoop.vbud G m v ->
    le ! OLP._firstObj = Some v -> le ! OLP._objList = Some hd ->
    exec_stmt function_entry2 G empty_env le m (ObjLoop.app_seq (ObjLoop.loop_pre f) Sskip) t le' m' out ->
    P m' /\ ObjLoop.in_ring_l G bm ObjLoop.ter_ls m' hd v /\ ObjLoop.ter_post G m m' v.

(* the facts of the two stages: Mario's platform is known in the terrain stage only *)
Definition Qt (G : genv) (m : mem) : Prop := nr9 G m /\ pl9 G m.

(* today's rows are the stronger ones *)
Lemma step_row_f_of : forall G Q P inr f, ObjLoop.step_row G P inr f -> step_row_f G Q P inr f.
Proof. intros G Q P inr f H hd v le m t le' m' out HP _. exact (H hd v le m t le' m' out HP). Qed.
Lemma ter_row_f_of : forall G bm Q P f, ObjLoop.ter_row G bm P f -> ter_row_f G bm Q P f.
Proof. intros G bm Q P f H hd v le m t le' m' out HP _. exact (H hd v le m t le' m' out HP). Qed.
