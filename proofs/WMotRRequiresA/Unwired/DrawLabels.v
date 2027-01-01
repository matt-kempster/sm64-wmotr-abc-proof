(* ======================================================================= *)
(* DrawLabels.v (unwired: waits for the drawing calls in the frame,          *)
(* docs/drawing-plan.md) -- the invariant JX of the text labels that DrawWalk *)
(* and DrawKeep.draw_call take as a parameter, and SR, the bytes only the      *)
(* label functions write.                                                     *)
(*   pb, pa, N  gEffectsMemoryPool's block, offset and size; the block is the  *)
(*              main pool's, so everything about it is a byte range           *)
(*   JC         the pool, its labels and the count, at any moment; a label's   *)
(*              chunk is an 8-byte header and struct TextLabel, 68 bytes       *)
(* True when alloc_pool returns (one free chunk, count 0).  The other clients  *)
(* of the pool (envfx, paintings) free only what they allocated.              *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require hud print memory.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawHud DrawPool.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.

Fixpoint byts (l : list init_data) : list int :=
  match l with Init_int8 i :: r => i :: byts r | _ => [] end.
(* the HUD's string literals, with their real bytes *)
Definition LIT : list (ident * list int) := map (fun p => (fst p, byts (gvar_init (snd p)))) [
  (hud.___stringlit_1, hud.v___stringlit_1); (hud.___stringlit_2, hud.v___stringlit_2); (hud.___stringlit_3, hud.v___stringlit_3);
  (hud.___stringlit_4, hud.v___stringlit_4); (hud.___stringlit_5, hud.v___stringlit_5); (hud.___stringlit_6, hud.v___stringlit_6);
  (hud.___stringlit_7, hud.v___stringlit_7); (hud.___stringlit_8, hud.v___stringlit_8); (hud.___stringlit_9, hud.v___stringlit_9)].
Lemma LIT_len : forallb (fun p => Nat.leb 2 (length (snd p)) && Nat.leb (length (snd p)) 5 && Int.eq (last (snd p) Int.one) Int.zero) LIT = true.
Proof. vm_compute. reflexivity. Qed.
Definition own : list ident := print._gEffectsMemoryPool :: print._sTextLabels :: print._sTextLabelsCount :: map fst LIT.
Lemma own_ok : disj own (WG ++ PG) = true.
Proof. vm_compute. reflexivity. Qed.

Section LAB.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Variables (pb : block) (pa N : Z).
  Hypothesis Hr : 0 <= pa /\ 0 <= N /\ pa + 16 + N <= 4294967295.
  Definition SR (b : block) (z : Z) : Prop :=
    inp pb pa N b z \/ Genv.find_symbol ge print._sTextLabels = Some b \/ Genv.find_symbol ge print._sTextLabelsCount = Some b.
  (* live: the labels' chunks still handed out; L: what the slots of sTextLabels name, from slot 0; n: sTextLabelsCount.
     The three differ only inside the label functions. *)
  Record JC (m : mem) (live L : list (Z * Z)) (n : Z) : Prop := {
    c_pool : forall b, Genv.find_symbol ge print._gEffectsMemoryPool = Some b -> Mem.load Mint32 m b 0 = Some (Vptr pb (Ptrofs.repr pa));
    c_pst : exists free, PST pb pa N m free live;
    c_len : Forall (fun p => 68 <= snd p) live;
    c_cnt : forall b, Genv.find_symbol ge print._sTextLabelsCount = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr n));
    c_lab : forall b i p, Genv.find_symbol ge print._sTextLabels = Some b -> nth_error L i = Some p ->
      Mem.load Mint32 m b (4 * Z.of_nat i) = Some (Vptr pb (Ptrofs.repr (fst p + 8)));
    c_size : forall b, Genv.find_symbol ge print._sTextLabels = Some b -> Mem.valid_block m b /\ (forall z k p, Mem.perm m b z k p -> z < 208);
    c_lit : forall g bs b i c, In (g, bs) LIT -> Genv.find_symbol ge g = Some b -> nth_error bs i = Some c ->
      Mem.load Mint8unsigned m b (Z.of_nat i) = Some (Vint c) }.
  Definition JX (m : mem) : Prop := exists L, Z.of_nat (length L) <= 52 /\ JC m L L (Z.of_nat (length L)).

  Lemma ld_valid : forall ch m b z v, Mem.load ch m b z = Some v -> Mem.valid_block m b.
  Proof.
    intros ch m b z v L. apply (Mem.valid_access_valid_block _ ch _ z). apply Mem.valid_access_implies with Readable; [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ].
  Qed.
  Lemma pw_two : forall l p q, pw l -> In p l -> In q l -> p = q \/ dsj p q.
  Proof.
    induction l as [ | r l IH ]; intros p q W Ip Iq; [ destruct Ip | ]. destruct W as (W1 & W2). rewrite Forall_forall in W1.
    destruct Ip as [ -> | Ip ], Iq as [ -> | Iq ]; [ left; reflexivity | right; exact (W1 _ Iq) | right; apply dsj_sym; exact (W1 _ Ip) | exact (IH _ _ W2 Ip Iq) ].
  Qed.
  Lemma fl_in : forall m l z a s, fl pb m z l -> In (a, s) l -> (exists v, Mem.load Mint32 m pb a = Some v) /\ exists v, Mem.load Mint32 m pb (a + 4) = Some v.
  Proof.
    intros m. induction l as [ | (a0, s0) l IH ]; intros z a s F I; [ destruct I | ]. destruct F as (F1 & F2 & F3). destruct I as [ E | I ]; [ | exact (IH _ _ _ F3 I) ].
    injection E as -> ->. split; [ eexists; exact (fl_hd _ _ _ _ F3) | eexists; exact F2 ].
  Qed.
  (* the handed-out chunks' insides are nobody's business but their owner's *)
  Definition hdr (live : list (Z * Z)) (z : Z) : Prop := forall a s, In (a, s) live -> ~ (a + 8 <= z < a + s).
  Lemma PST_off : forall P m m' free live, Mem.unchanged_on P m m' -> (forall z, pa <= z < pa + 16 + N -> hdr live z -> P pb z) -> PST pb pa N m free live -> PST pb pa N m' free live.
  Proof.
    intros P m m' free live U HP (F & (W1 & W2) & H). rewrite Forall_forall in W1. unfold rng in W1.
    assert (K : forall x v, Mem.load Mint32 m pb x = Some v -> pa <= x -> x + 4 <= pa + 16 + N -> (forall a s, In (a, s) live -> x + 4 <= a + 8 \/ a + s <= x) -> Mem.load Mint32 m' pb x = Some v).
    { intros x v L A B C. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ | exact L ]. cbn [size_chunk]. intros i Hi. apply HP; [ lia | ]. intros a s I. specialize (C a s I). lia. }
    assert (Kh : forall a s, In (a, s) (live ++ free) -> forall x, x = a \/ x = a + 4 -> forall b t, In (b, t) live -> x + 4 <= b + 8 \/ b + t <= x).
    { intros a s I x X b t J. pose proof (W1 _ I) as R1. pose proof (W1 _ (in_or_app _ _ _ (or_introl J))) as R2. cbn [fst snd] in R1, R2.
      destruct (pw_two _ _ _ W2 I (in_or_app _ _ _ (or_introl J))) as [ E | D ]; [ injection E as -> ->; lia | unfold dsj in D; cbn [fst snd] in D; lia ]. }
    split; [ | split; [ split; [ apply Forall_forall; exact W1 | exact W2 ] | ] ].
    - apply (fl_k _ _ _ _ _ F).
      + pose proof (fl_hd _ _ _ _ F) as L. rewrite L. apply (K _ _ L); [ lia | lia | ]. intros a s I. pose proof (W1 _ (in_or_app _ _ _ (or_introl I))) as R. cbn [fst snd] in R. lia.
      + intros a s I. pose proof (in_or_app live _ _ (or_intror I)) as I'. pose proof (W1 _ I') as R. cbn [fst snd] in R. destruct (fl_in _ _ _ _ _ F I) as ((v1 & L1) & (v2 & L2)).
        rewrite L1, L2. split; [ apply (K _ _ L1); [ lia | lia | exact (Kh _ _ I' _ (or_introl eq_refl)) ] | apply (K _ _ L2); [ lia | lia | exact (Kh _ _ I' _ (or_intror eq_refl)) ] ].
    - rewrite Forall_forall in *. intros (a, s) I. pose proof (in_or_app _ free _ (or_introl I)) as I'. pose proof (W1 _ I') as R. cbn [fst snd] in *. apply (K _ _ (H _ I)); cbn [fst]; try lia.
      exact (Kh _ _ I' _ (or_intror eq_refl)).
  Qed.
  (* off the globals' own cells, JC is the pool's state *)
  Lemma JC_re : forall P m m' live live' L n, Mem.unchanged_on P m m' -> (forall g b z, In g own -> Genv.find_symbol ge g = Some b -> P b z) ->
    (exists free, PST pb pa N m' free live') -> Forall (fun p => 68 <= snd p) live' -> JC m live L n -> JC m' live' L n.
  Proof.
    intros P m m' live live' L n U Hg J2' J3' [ J1 _ _ J4 J5 J6 J7 ].
    assert (K : forall ch g b z v, In g own -> Genv.find_symbol ge g = Some b -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v).
    { intros ch g b z v I S Ld. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i _; exact (Hg _ _ _ I S) | exact Ld ]. }
    constructor; [ | exact J2' | exact J3' | | | | ].
    - intros b S. exact (K _ _ _ _ _ (or_introl eq_refl) S (J1 b S)).
    - intros b S. exact (K _ _ _ _ _ (or_intror (or_intror (or_introl eq_refl))) S (J4 b S)).
    - intros b i p S I. exact (K _ _ _ _ _ (or_intror (or_introl eq_refl)) S (J5 b i p S I)).
    - intros b S. destruct (J6 b S) as (V & Pm). split; [ exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ U)) | ].
      intros z k p H. apply (Pm z k p). exact (Mem.perm_unchanged_on_2 _ _ _ _ _ _ _ U (Hg _ _ z (or_intror (or_introl eq_refl)) S) V H).
    - intros g bs b i c I S Nt. refine (K _ g _ _ _ _ S (J7 g bs b i c I S Nt)). right; right; right. exact (in_map fst _ _ I).
  Qed.
  Lemma JC_off : forall P m m' live L n, Mem.unchanged_on P m m' -> (forall z, pa <= z < pa + 16 + N -> hdr live z -> P pb z) ->
    (forall g b z, In g own -> Genv.find_symbol ge g = Some b -> P b z) -> JC m live L n -> JC m' live L n.
  Proof.
    intros P m m' live L n U Hp Hg J. refine (JC_re _ _ _ _ _ _ _ U Hg _ (c_len _ _ _ _ J) J). destruct (c_pst _ _ _ _ J) as (free & F). exists free. exact (PST_off _ _ _ _ _ U Hp F).
  Qed.
  Theorem JC_walk : forall m0 m m' live L n, (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) -> Mem.valid_block m0 pb ->
    (forall g, In g (WG ++ PG) -> Genv.find_symbol ge g <> Some pb) -> Mem.unchanged_on (R lp WG PG m0) m m' -> JC m live L n -> JC m' live L n.
  Proof.
    intros m0 m m' live L n Hv Vp Np U. apply (JC_off _ _ _ _ _ _ U).
    - intros z _ _. split.
      + intros [ (g & G & S) | F ]; [ exact (Np g (in_or_app _ _ _ (or_introl G)) S) | exact (F Vp) ].
      + intros (g & G & S). exact (Np g (in_or_app _ _ _ (or_intror G)) S).
    - intros g b z G S. split.
      + intros [ (w & W & S') | F ]; [ exact (disj_ne lp _ _ _ _ _ own_ok G (in_or_app _ _ _ (or_introl W)) S S') | exact (F (Hv _ _ S)) ].
      + intros (w & W & S'). exact (disj_ne lp _ _ _ _ _ own_ok G (in_or_app _ _ _ (or_intror W)) S S').
  Qed.
  Theorem JX_walk : forall m0 m m', (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) -> Mem.valid_block m0 pb ->
    (forall g, In g (WG ++ PG) -> Genv.find_symbol ge g <> Some pb) -> Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Proof. intros m0 m m' Hv Vp Np U (L & B & J). exists L. split; [ exact B | exact (JC_walk _ _ _ _ _ _ Hv Vp Np U J) ]. Qed.
End LAB.
