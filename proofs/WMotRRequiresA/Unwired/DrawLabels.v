(* ======================================================================= *)
(* DrawLabels.v (unwired: waits for the drawing calls in the frame,          *)
(* docs/drawing-plan.md) -- the invariant JX of the text labels that DrawWalk *)
(* and DrawKeep.draw_call take as a parameter, and SR, the bytes only the      *)
(* label functions write.                                                     *)
(*   pb, pa, N  gEffectsMemoryPool's block, offset and size; the block is the  *)
(*              main pool's, so everything about it is a byte range           *)
(*   lab        the labels sTextLabels[0 .. sTextLabelsCount) hold; a chunk of *)
(*              68 bytes is the 8-byte header and struct TextLabel            *)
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
  Record JX (m : mem) : Prop := {
    j_pool : forall b, Genv.find_symbol ge print._gEffectsMemoryPool = Some b -> Mem.load Mint32 m b 0 = Some (Vptr pb (Ptrofs.repr pa));
    j_lab : exists free lab, PST pb pa N m free lab /\ Forall (fun p => 68 <= snd p) lab
      /\ (forall b, Genv.find_symbol ge print._sTextLabelsCount = Some b -> Mem.load Mint16signed m b 0 = Some (Vint (Int.repr (Z.of_nat (length lab)))))
      /\ (forall b i p, Genv.find_symbol ge print._sTextLabels = Some b -> nth_error lab i = Some p ->
            Mem.load Mint32 m b (4 * Z.of_nat i) = Some (Vptr pb (Ptrofs.repr (fst p + 8))));
    j_size : forall b, Genv.find_symbol ge print._sTextLabels = Some b -> Mem.valid_block m b /\ (forall z k p, Mem.perm m b z k p -> z < 208);
    j_lit : forall g bs b i c, In (g, bs) LIT -> Genv.find_symbol ge g = Some b -> nth_error bs i = Some c ->
      Mem.load Mint8unsigned m b (Z.of_nat i) = Some (Vint c) }.

  Lemma ld_valid : forall ch m b z v, Mem.load ch m b z = Some v -> Mem.valid_block m b.
  Proof.
    intros ch m b z v L. apply (Mem.valid_access_valid_block _ ch _ z). apply Mem.valid_access_implies with Readable; [ exact (Mem.load_valid_access _ _ _ _ _ L) | constructor ].
  Qed.
  Lemma JX_unch : forall P m m', Mem.unchanged_on P m m' -> (forall z, P pb z) ->
    (forall g b z, In g own -> Genv.find_symbol ge g = Some b -> P b z) -> JX m -> JX m'.
  Proof.
    intros P m m' U Hp Hg [ J1 (free & lab & J2 & J3 & J4 & J5) J6 J7 ].
    assert (K : forall ch g b z v, In g own -> Genv.find_symbol ge g = Some b -> Mem.load ch m b z = Some v -> Mem.load ch m' b z = Some v).
    { intros ch g b z v I S L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ U); [ intros i _; exact (Hg _ _ _ I S) | exact L ]. }
    constructor.
    - intros b S. exact (K _ _ _ _ _ (or_introl eq_refl) S (J1 b S)).
    - exists free, lab. split; [ | split; [ exact J3 | split ] ].
      + refine (PST_unch pb pa N Hr _ _ _ _ _ U _ (fun z _ => Hp z) J2). destruct J2 as (F & _). destruct free as [ | (a, s) r ]; [ exact (ld_valid _ _ _ _ _ F) | exact (ld_valid _ _ _ _ _ (proj1 F)) ].
      + intros b S. exact (K _ _ _ _ _ (or_intror (or_intror (or_introl eq_refl))) S (J4 b S)).
      + intros b i p S I. exact (K _ _ _ _ _ (or_intror (or_introl eq_refl)) S (J5 b i p S I)).
    - intros b S. destruct (J6 b S) as (V & Pm). split; [ exact (Plt_Ple_trans _ _ _ V (Mem.unchanged_on_nextblock _ _ _ U)) | ].
      intros z k p H. apply (Pm z k p). exact (Mem.perm_unchanged_on_2 _ _ _ _ _ _ _ U (Hg _ _ z (or_intror (or_introl eq_refl)) S) V H).
    - intros g bs b i c I S Nt. refine (K _ g _ _ _ _ S (J7 g bs b i c I S Nt)). right; right; right. exact (in_map fst _ _ I).
  Qed.
  (* draw_call's premise about JX: the walk's own stores leave it alone *)
  Theorem JX_walk : forall m0 m m', (forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m0 b) -> Mem.valid_block m0 pb ->
    (forall g, In g (WG ++ PG) -> Genv.find_symbol ge g <> Some pb) -> Mem.unchanged_on (R lp WG PG m0) m m' -> JX m -> JX m'.
  Proof.
    intros m0 m m' Hv Vp Np U. apply (JX_unch _ _ _ U).
    - intros z. split.
      + intros [ (g & G & S) | F ]; [ exact (Np g (in_or_app _ _ _ (or_introl G)) S) | exact (F Vp) ].
      + intros (g & G & S). exact (Np g (in_or_app _ _ _ (or_intror G)) S).
    - intros g b z G S. split.
      + intros [ (w & W & S') | F ]; [ exact (disj_ne lp _ _ _ _ _ own_ok G (in_or_app _ _ _ (or_introl W)) S S') | exact (F (Hv _ _ S)) ].
      + intros (w & W & S'). exact (disj_ne lp _ _ _ _ _ own_ok G (in_or_app _ _ _ (or_intror W)) S S').
  Qed.
End LAB.
