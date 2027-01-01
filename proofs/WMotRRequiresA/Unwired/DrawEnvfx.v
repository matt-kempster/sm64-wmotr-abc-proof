(* ======================================================================= *)
(* DrawEnvfx.v (unwired: the drawing calls are not in the frame yet,         *)
(* docs/drawing-plan.md step 7) -- the callback geo_envfx_main.               *)
(*   Its node's parameter word (byte 24) is the area counter and the mode;   *)
(*   the callback writes the counter back.  The mode is 0 (GEO_ASM(0, ..))    *)
(*   and stays 0: low0.  The walk stops where the mode is read and where the  *)
(*   word is written.                                                         *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require level_geo envfx_snow math_util memory ingame_menu libultra_guMtxF2L.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked CensusV2.
From SM64.Proofs.WMotRRequiresA Require PollFlank FootWalk.
From SM64.Proofs.WMotRRequiresA Require Import DrawWalk DrawGraph DrawCbWalk DrawCb DrawSky.
Import ListNotations.
Local Open Scope Z_scope.
Module LG := level_geo.
Set Default Timeout 60.

Definition E_LK : list (lsrc * memory_chunk * ccl) := [(DrawCbWalk.LG envfx_snow._gEnvFxMode, Mint8signed, CI Int.zero); (LF 0 24, Mint32, KAny)].
Definition E_W : list (nat * Z * Z) := [(0%nat, 2, 2)].
Definition E_W2 : list (nat * Z * Z) := [(0%nat, 2, 2); (0%nat, 24, 4)].
Definition E_T : list (ident * crow) := [
  adl;
  (ingame_menu._get_dialog_id, rw E_LK [] [] ingame_menu.f_get_dialog_id [] KAny);
  (envfx_snow._envfx_init_snow, rw E_LK [] [] envfx_snow.f_envfx_init_snow [CI Int.zero] (CI Int.zero));
  (envfx_snow._envfx_cleanup_snow, rw E_LK [] [] envfx_snow.f_envfx_cleanup_snow [KAny] KAny);
  (envfx_snow._envfx_update_particles, rw E_LK [] [(envfx_snow._envfx_init_snow, CI Int.zero)] envfx_snow.f_envfx_update_particles [CI Int.zero; KAny; KAny; KAny] KAny);
  (math_util._mtxf_to_mtx, rw [] [] [] math_util.f_mtxf_to_mtx [KGood; KAny] KAny);
  (libultra_guMtxF2L._guMtxF2L, rw [] [] [] libultra_guMtxF2L.f_guMtxF2L [KAny; KGood] KAny)].
Definition V3 : vrow := {| v_f := math_util.f_vec3f_to_vec3s; v_S := [math_util._t'4; math_util._t'7; math_util._t'10]; v_ty := tshort; v_s1 := 2; v_n := 1 |}.
Definition E_SP : list (ident * (list ccl * ccl)) := [(math_util._vec3f_to_vec3s, ([KGood; KAny], KAny)); (math_util._vec3s_copy, ([KGood; KAny], KAny))].
Lemma E_ok : cb_chk C_WG C_PG C_FO C_UO E_LK [] E_W E_SP E_T = true.
Proof. vm_compute. reflexivity. Qed.
Lemma v3_row : forall ge m v0 vs t m' r, eval_funcall function_entry2 ge m (Internal math_util.f_vec3f_to_vec3s) (v0 :: vs) t m' r ->
  Mem.unchanged_on (fun b i => Mem.valid_block m b /\ ~ VC 2 v0 b i) m m'.
Proof.
  intros ge m v0 vs t m' r E.
  eapply (vec_frame ge) with (d := math_util._dest) (S := [math_util._t'4; math_util._t'7; math_util._t'10]) (ty := tshort) (s1 := 2) (ch := Mint16signed); [ .. | exact E ]; try reflexivity.
  split; [ reflexivity | split; [ reflexivity | left; reflexivity ] ].
Qed.

(* the body, cut *)
Definition fst_s (s : statement) := match s with Ssequence a _ => a | _ => Sskip end.
Definition snd_s (s : statement) := match s with Ssequence _ b => b | _ => Sskip end.
Definition thn (s : statement) := match s with Sifthenelse _ a _ => a | _ => Sskip end.
Definition els (s : statement) := match s with Sifthenelse _ _ b => b | _ => Sskip end.
Definition cnd (s : statement) := match s with Sifthenelse c _ _ => c | _ => Econst_int Int.zero tint end.
Definition B0 := fn_body LG.f_geo_envfx_main.
Definition Bif := Eval vm_compute in snd_s (fst_s (snd_s B0)).
Definition Bth := Eval vm_compute in thn Bif.
Definition Bin := Eval vm_compute in thn (snd_s (snd_s (snd_s (snd_s Bth)))).
Definition Bmd := Eval vm_compute in snd_s (snd_s Bin).
(* the statements before the parameter word is written back *)
Fixpoint ini (n : nat) (s : statement) : statement := match n with O => Sskip | S k => Ssequence (fst_s s) (ini k (snd_s s)) end.
Fixpoint tl (n : nat) (s : statement) : statement := match n with O => s | S k => tl k (snd_s s) end.
Fixpoint app_s (n : nat) (s f : statement) : statement := match n with O => f | S k => Ssequence (fst_s s) (app_s k (snd_s s) f) end.
Definition Mid := Eval vm_compute in ini 5 Bmd.
Definition Fin := Eval vm_compute in tl 5 Bmd.
Definition nd0 : list (ident * ccl) := [(LG._callContext, CI Int.one); (LG._node, CP 0 0); (LG._execNode, CP 0 0); (LG._params, CP 0 24)].
Definition nd1 : list (ident * ccl) := (LG._snowMode, CI Int.zero) :: nd0.
Definition E_r : crow := {| c_f := LG.f_geo_envfx_main; c_cl := PAR; c_rs := KAny; c_nd := nd0 |}.
Definition E_fl : list ident := Eval vm_compute in fl_c C_WG C_PG C_FO C_UO [] E_W E_T E_r.
Definition E_lv : list ident := lvsF LG.f_geo_envfx_main.
Definition E_ck nd s := ck C_WG C_PG C_FO C_UO E_LK [] E_W E_SP E_T E_lv E_fl [] nd KAny s.
Definition Bmo := Ssequence (Sset LG._t'12 (Ederef (Etempvar LG._params (tptr tuint)) tuint))
       (Sset LG._snowMode (Ecast (Ebinop Oand (Etempvar LG._t'12 tuint) (Econst_int (Int.repr 65535) tint) tuint) tushort)).
Lemma cut_ok : B0 = Ssequence (fst_s B0) (Ssequence (Ssequence (fst_s (fst_s (snd_s B0))) (Sifthenelse (cnd Bif) Bth (els Bif))) (snd_s (snd_s B0)))
  /\ Bth = Ssequence (fst_s Bth) (Ssequence (fst_s (snd_s Bth)) (Ssequence (fst_s (tl 2 Bth)) (Ssequence (fst_s (tl 3 Bth)) (Sifthenelse (cnd (tl 4 Bth)) Bin Sskip))))
  /\ Bin = Ssequence (fst_s Bin) (Ssequence Bmo Bmd)
  /\ Bmd = app_s 5 Bmd Fin
  /\ Fin = Ssequence (Sset LG._t'7 (Ederef (Etempvar LG._params (tptr tuint)) tuint)) (Ssequence (Sset LG._t'8 (Evar LG._gAreaUpdateCounter tushort))
       (Sassign (Ederef (Etempvar LG._params (tptr tuint)) tuint) (Ebinop Oor (Ebinop Oand (Etempvar LG._t'7 tuint) (Econst_int (Int.repr 65535) tint) tuint)
         (Ebinop Oshl (Etempvar LG._t'8 tushort) (Econst_int (Int.repr 16) tint) tint) tuint)))
  /\ snd_s (snd_s B0) = Sreturn (Some (Etempvar LG._gfx (fn_return LG.f_geo_envfx_main))).
Proof. repeat split. Qed.
Lemma E_cks : forallb (E_ck nd0) [fst_s B0; fst_s (fst_s (snd_s B0)); els Bif; fst_s Bth; fst_s (snd_s Bth); fst_s (tl 2 Bth); fst_s (tl 3 Bth); fst_s Bin] && (E_ck nd0 Bmo && E_ck nd1 Mid)
  && par_c E_r E_fl [] nd0 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma seq_inv : forall ge e le m a b t le' m' out, exec_stmt function_entry2 ge e le m (Ssequence a b) t le' m' out ->
  exists t1 le1 m1 o1, exec_stmt function_entry2 ge e le m a t1 le1 m1 o1 /\
    ((exists t2, exec_stmt function_entry2 ge e le1 m1 b t2 le' m' out) \/ m' = m1).
Proof. intros. inv H; do 4 eexists; split; eauto. Qed.
Lemma app_inv : forall ge e f n s le m t le' m' out, exec_stmt function_entry2 ge e le m (app_s n s f) t le' m' out ->
  exists t1 le1 m1 o1, exec_stmt function_entry2 ge e le m (ini n s) t1 le1 m1 o1 /\ ((exists t2, exec_stmt function_entry2 ge e le1 m1 f t2 le' m' out) \/ m' = m1).
Proof.
  intros ge e f. induction n as [ | n IH ]; intros s le m t le' m' out H; cbn [app_s ini] in *.
  - exists E0, le, m, Out_normal. split; [ constructor | left; eauto ].
  - inv H.
    + destruct (IH _ _ _ _ _ _ _ ltac:(eassumption)) as (t3 & le3 & m3 & o3 & X & Y). exists (t1 ** t3), le3, m3, o3. split; [ eapply exec_Sseq_1; eassumption | exact Y ].
    + exists t, le', m', out. split; [ apply exec_Sseq_2; assumption | right; reflexivity ].
Qed.
Definition low0 (w : int) : Prop := Int.and w (Int.repr 65535) = Int.zero.
Lemma low0_put : forall w n, low0 w -> low0 (Int.or (Int.and w (Int.repr 65535)) (Int.shl n (Int.repr 16))).
Proof.
  intros w n H. unfold low0 in *. rewrite H, Int.or_commut, Int.or_zero. change (Int.repr 65535) with (Int.repr (two_p 16 - 1)). rewrite <- Int.zero_ext_and by lia.
  apply Int.same_bits_eq. intros i Hi. rewrite Int.bits_zero_ext, Int.bits_zero by lia. destruct (zlt i 16); [ | reflexivity ].
  rewrite Int.bits_shl by exact Hi. change (Int.unsigned (Int.repr 16)) with 16. rewrite zlt_true by lia. reflexivity.
Qed.

Section CALL.
  Variable lp : Clight.program.
  Notation ge := (lp_ge lp).
  Hypothesis Hcs : forall ce id co, In ce C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv ge) ! id = Some co.
  Hypothesis Huo : forall S f z co d bf, In (S, f, z) C_UO -> (genv_cenv ge) ! S = Some co -> union_field_offset (genv_cenv ge) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full.
  Hypothesis Hres : forall id f, In (id, f) ([(LG._geo_envfx_main, LG.f_geo_envfx_main); (math_util._vec3f_to_vec3s, math_util.f_vec3f_to_vec3s); (math_util._vec3s_copy, math_util.f_vec3s_copy)]
      ++ map (fun p => (fst p, c_f (snd p))) E_T) ->
    exists b, Genv.find_symbol ge id = Some b /\ Genv.find_funct ge (Vptr b Ptrofs.zero) = Some (Internal f).
  Variables (m : mem) (nb : block) (no : ptrofs) (w : int).
  Hypothesis Hg : forall g b, Genv.find_symbol ge g = Some b -> Mem.valid_block m b.
  Hypothesis Hp : forall g b, In g C_PG -> Genv.find_symbol ge g = Some b -> exists v, Mem.load Mint32 m b 0 = Some v /\ SPv lp C_WP v.
  (* the node is no global the callbacks write; its parameter's mode is 0; so is the running effect *)
  Hypothesis Nn : Mem.valid_block m nb /\ ~ HB lp C_WG m nb /\ ~ PB lp C_PG nb /\ Genv.find_symbol ge envfx_snow._gEnvFxMode <> Some nb.
  Hypothesis No : Ptrofs.unsigned no + 28 < Ptrofs.modulus.
  Hypothesis Hw : Mem.load Mint32 m nb (Ptrofs.unsigned no + 24) = Some (Vint w) /\ low0 w.
  Hypothesis Hm : forall b v, Genv.find_symbol ge envfx_snow._gEnvFxMode = Some b -> Mem.load Mint8signed m b 0 = Some v -> v = Vundef \/ v = Vint Int.zero.

  Definition nbase (j : nat) (b : block) (o : ptrofs) : Prop := j = 0%nat /\ b = nb /\ o = no.
  Notation J1 := (JL lp C_WG E_LK E_W m nbase).
  Notation I1 := (Inv lp C_WP C_PG [] m J1).
  Notation R1 := (Rel lp C_WP C_WG C_PG [] m (Wc E_W nbase) J1).
  (* the node's layer stays below 8 *)
  Definition FL (m1 : mem) : Prop := (forall v, Mem.load Mint16signed m nb (Ptrofs.unsigned no + 2) = Some v -> fok v) ->
    forall v, Mem.load Mint16signed m1 nb (Ptrofs.unsigned no + 2) = Some v -> fok v.
  Definition R2 : mem -> mem -> Prop := Rel lp C_WP C_WG C_PG [] m (Wc E_W2 nbase) FL.
  Definition cell0 (m' : mem) : Prop := exists w', Mem.load Mint32 m' nb (Ptrofs.unsigned no + 24) = Some (Vint w') /\ low0 w'.
  Notation S_ := (St lp C_WP C_WG m nbase E_fl []).

  Lemma pl24 : forall d, 0 <= d <= 28 -> Ptrofs.unsigned (plus no d) = Ptrofs.unsigned no + d.
  Proof.
    intros d Hd. unfold plus. pose proof (Ptrofs.unsigned_range no). rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr d) by (unfold Ptrofs.max_unsigned; lia).
    apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
  Qed.
  Lemma wc1 : forall b i, Wc E_W nbase b i -> b = nb /\ Ptrofs.unsigned no + 2 <= i < Ptrofs.unsigned no + 4.
  Proof. intros b i (j & d & n & o & [ X | [] ] & (_ & -> & ->) & H). injection X as <- <- <-. rewrite pl24 in H by lia. cbn in H. split; [ reflexivity | lia ]. Qed.
  Lemma wc2 : forall b i, Wc E_W2 nbase b i -> b = nb /\ (Ptrofs.unsigned no + 2 <= i < Ptrofs.unsigned no + 4 \/ Ptrofs.unsigned no + 24 <= i < Ptrofs.unsigned no + 28).
  Proof. intros b i (j & d & n & o & [ X | [ X | [] ] ] & (_ & -> & ->) & H); injection X as <- <- <-; rewrite pl24 in H by lia; cbn in H; (split; [ reflexivity | lia ]). Qed.
  Lemma wc12 : forall b i, Wc E_W nbase b i -> Wc E_W2 nbase b i.
  Proof. intros b i (j & d & n & o & [ X | [] ] & H). exists j, d, n, o. split; [ left; exact X | exact H ]. Qed.
  Lemma wpb : forall b i, Wc E_W nbase b i -> ~ PB lp C_PG b.
  Proof. intros b i X. destruct (wc1 _ _ X) as (-> & _). apply Nn. Qed.
  Lemma sep1 : forall j d n b o, In (j, d, n) E_W -> vcb E_LK j d n = true -> nbase j b o -> Mem.valid_block m b /\ ~ HB lp C_WG m b /\
    forall j' d' n' o', In (j', d', n') E_W -> nbase j' b o' -> (d' = d /\ n' = n /\ vcb E_LK j' d' n' = true /\ Ptrofs.unsigned (plus o' d') = Ptrofs.unsigned (plus o d)) \/
      Ptrofs.unsigned (plus o' d') + (if n' =? 0 then 4 else n') <= Ptrofs.unsigned (plus o d) \/ Ptrofs.unsigned (plus o d) + n <= Ptrofs.unsigned (plus o' d').
  Proof.
    intros j d n b o [ X | [] ] V (_ & -> & ->). split; [ apply Nn | split; [ apply Nn | ] ]. injection X as <- <- <-. intros j' d' n' o' [ X' | [] ] (_ & _ & ->). injection X' as <- <- <-. left. auto.
  Qed.
  Lemma ncu : forall j d, ~ In (j, d, 0) E_W.
  Proof. intros j d [ X | [] ]. discriminate X. Qed.
  Lemma off1 : forall s ch c b o i, In (s, ch, c) E_LK -> srcl lp nbase s b o -> Ptrofs.unsigned o <= i < Ptrofs.unsigned o + size_chunk ch ->
    Mem.valid_block m b /\ ~ HB lp C_WG m b /\ ~ PB lp C_PG b /\ ~ Wc E_W nbase b i.
  Proof.
    intros s ch c b o i [ X | [ X | [] ] ] S Hi; injection X as <- <- <-; cbn [srcl] in S.
    - destruct S as (S & ->). split; [ exact (Hg _ _ S) | split; [ | split ] ].
      + apply (glob_nHB lp C_WG m Hg [envfx_snow._gEnvFxMode] _ _ eq_refl ltac:(left; reflexivity) S).
      + intros (g & G & S'). exact (disj_ne lp [envfx_snow._gEnvFxMode] C_PG _ _ _ eq_refl ltac:(left; reflexivity) G S S').
      + intros X. destruct (wc1 _ _ X) as (-> & _). exact (proj2 (proj2 (proj2 Nn)) S).
    - destruct S as (o0 & (_ & -> & ->) & ->). destruct Nn as (A & B & C & _). split; [ exact A | split; [ exact B | split; [ exact C | ] ] ].
      intros X. destruct (wc1 _ _ X) as (_ & Y). rewrite pl24 in Hi by lia. lia.
  Qed.
  Lemma lk1 : forall s ch c b o v, In (s, ch, c) E_LK -> srcl lp nbase s b o -> Mem.load ch m b (Ptrofs.unsigned o) = Some v -> vcl lp C_WG m nbase c v.
  Proof.
    intros s ch c b o v [ X | [ X | [] ] ] S L; injection X as <- <- <-; cbn [srcl] in S; [ | exact Logic.I ].
    destruct S as (S & ->). exact (Hm _ _ S L).
  Qed.
  Lemma sp1 : forall fid cs c b fd m1 vs t m' v, In (fid, (cs, c)) E_SP -> Genv.find_symbol ge fid = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> I1 m1 -> Forall2 (vcl lp C_WG m nbase) cs vs -> eval_funcall function_entry2 ge m1 fd vs t m' v -> R1 m1 m' /\ vcl lp C_WG m nbase c v.
  Proof.
    assert (K : forall m1 m' v0, I1 m1 -> vcl lp C_WG m nbase KGood v0 -> Mem.unchanged_on (fun b i => Mem.valid_block m1 b /\ ~ VC 2 v0 b i) m1 m' -> R1 m1 m').
    { intros m1 m' v0 I V U. eapply rel_unch; [ exact Hg | reflexivity | exact off1 | exact wpb | exact sep1 | exact ncu | exact I | | ].
      - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (Vb & Nh & _) _. split; [ exact Vb | ]. intros (o & q & -> & _). exact (Nh (V _ _ eq_refl)).
      - eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (j & d & n & o1 & A1 & A2 & A3 & _) Vb. split; [ exact Vb | ]. intros (o & q & -> & _). exact (proj1 (proj2 (sep1 _ _ _ _ _ A1 A2 A3)) (V _ _ eq_refl)). }
    intros fid cs c b fd m1 vs t m' v [ X | [ X | [] ] ] S F I A E; injection X as <- <- <-; (split; [ | exact Logic.I ]); inv A.
    - destruct (Hres math_util._vec3f_to_vec3s math_util.f_vec3f_to_vec3s ltac:(right; left; reflexivity)) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
      exact (K _ _ _ I ltac:(eassumption) (v3_row _ _ _ _ _ _ _ E)).
    - destruct (Hres math_util._vec3s_copy math_util.f_vec3s_copy ltac:(right; right; left; reflexivity)) as (b' & S' & F'). rewrite S in S'. injection S' as <-. rewrite F in F'. injection F' as ->.
      exact (K _ _ _ I ltac:(eassumption) (vec_row _ _ ltac:(left; reflexivity) _ _ _ _ _ _ _ E)).
  Qed.

  Lemma seg : forall nd s e le m1 t le' m2 out, E_ck nd s = true -> exec_stmt function_entry2 ge e le m1 s t le' m2 out ->
    FootWalk.Env lp C_WG m E_lv e -> S_ nd le -> I1 m1 -> R1 m1 m2 /\ S_ nd le'.
  Proof.
    intros nd s e le m1 t le' m2 out C E HE HS HI.
    destruct (proj1 (walk_ok lp C_WP C_WG C_PG C_FO C_UO E_LK [] E_W E_SP E_T m nbase Hg eq_refl eq_refl (fo_ok lp Hcs) Huo E_ok
      (fun id r X => Hres id (c_f r) (or_intror (or_intror (or_intror (in_map (fun p => (fst p, c_f (snd p))) E_T _ X)))))
      sp1 lk1 off1 wpb (fun g j b X => match X with end) (fun j d b o X _ => match ncu j d X with end) sep1)
      _ _ _ _ _ _ _ _ E _ _ _ _ _ HE HS C HI) as (A & B & _). split; [ exact A | exact B ].
  Qed.
  Lemma rt : forall a b c, R1 a b -> R1 b c -> R1 a c.
  Proof. intros a b c. apply Rel_trans. Qed.
  (* the walked part leaves the word alone *)
  Lemma keep_w : forall m1, I1 m1 -> Mem.load Mint32 m1 nb (Ptrofs.unsigned no + 24) = Some (Vint w).
  Proof.
    intros m1 I. pose proof (proj2 (proj1 (i_jx _ _ _ _ _ _ _ I)) (LF 0 24) Mint32 KAny nb (plus no 24) ltac:(right; left; reflexivity) ltac:(exists no; repeat split)) as X.
    rewrite pl24 in X by lia. rewrite X. exact (proj1 Hw).
  Qed.
  Lemma fl1 : forall m1, J1 m1 -> FL m1.
  Proof.
    intros m1 (_ & _ & J) H v L. assert (P2 : Ptrofs.unsigned (plus no 2) = Ptrofs.unsigned no + 2).
    { unfold plus. rewrite Ptrofs.add_unsigned, (Ptrofs.unsigned_repr 2) by (change Ptrofs.max_unsigned with 4294967295; lia). pose proof (Ptrofs.unsigned_range no). apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with (Ptrofs.modulus - 1). lia. }
    specialize (J 0%nat 2 2 nb no (or_introl eq_refl) eq_refl ltac:(repeat split)). rewrite P2 in J. exact (J H v L).
  Qed.
  Lemma up : forall m1, R1 m m1 -> R2 m m1 /\ cell0 m1.
  Proof.
    intros m1 (I & U). split; [ | exists w; split; [ exact (keep_w _ I) | exact (proj2 Hw) ] ]. split; [ destruct I as [ A1 A2 A3 A4 ]; constructor; [ exact A1 | exact A2 | exact A3 | exact (fl1 _ A4) ] | ].
    eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (A & B & C) _. split; [ exact A | split; [ exact B | intros X; exact (C (wc12 _ _ X)) ] ].
  Qed.

  Lemma fin_ok : forall e le m1 t le' m2 out, exec_stmt function_entry2 ge e le m1 Fin t le' m2 out -> S_ nd1 le -> R1 m m1 -> R2 m m2 /\ cell0 m2.
  Proof.
    intros e le m1 t le' m2 out E HS HR. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 cut_ok))))) in E.
    assert (Pa : forall v, le ! LG._params = Some v -> v = Vundef \/ vcl lp C_WG m nbase (CP 0 24) v) by (intros v L; exact (proj2 HS LG._params (CP 0 24) v eq_refl L)).
    pose proof (keep_w _ (proj1 HR)) as Lw.
    Ltac nolv := match goal with L : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv L | L : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inv L
      | L : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv L | L : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv L end.
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ E) as (t1 & l1 & x1 & o1 & E1 & [ (t2 & E2) | -> ]); inv E1; [ | exact (up _ HR) ].
    destruct (seq_inv _ _ _ _ _ _ _ _ _ _ E2) as (t3 & l2 & x2 & o2 & E3 & [ (t4 & E4) | -> ]); inv E3; [ | exact (up _ HR) ].
    match goal with X : eval_expr _ _ _ _ (Ederef _ _) ?v |- _ => rename X into D7; rename v into v7 end.
    match goal with X : eval_expr _ _ _ _ (Evar _ _) ?v |- _ => rename X into D8; rename v into v8 end.
    assert (Q7 : v7 = Vint w).
    { inv D7. match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end. match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end.
      match goal with X : le ! _ = Some _ |- _ => destruct (Pa _ X) as [ Y | Y ]; [ discriminate Y | destruct (Y _ _ eq_refl) as (o0 & (_ & -> & ->) & ->) ] end.
      match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof access_mode] in *; try discriminate end.
      match goal with X : access_mode _ = By_value ?c |- _ => change (By_value Mint32 = By_value c) in X; injection X as <- end. match goal with X : Mem.loadv _ _ _ = _ |- _ => cbn [Mem.loadv] in X; rewrite pl24 in X by lia; congruence end. }
    subst v7. inv E4.
    match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end. match goal with X : eval_expr _ _ _ _ (Etempvar LG._params _) _ |- _ => inv X; [ | nolv ] end.
    match goal with X : _ ! LG._params = Some _ |- _ => rewrite !PTree.gso in X by discriminate; destruct (Pa _ X) as [ Y | Y ]; [ discriminate Y | destruct (Y _ _ eq_refl) as (o0 & (_ & -> & ->) & ->) ] end.
    repeat match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv X; [ | nolv ] end.
    repeat match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv ] end.
    repeat match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv ] end.
    repeat match goal with X : (PTree.set _ _ _) ! _ = Some _ |- _ => first [ rewrite PTree.gss in X; injection X as <- | rewrite PTree.gso in X by discriminate ] end.
    assert (V : exists n, v = Vint (Int.or (Int.and w (Int.repr 65535)) (Int.shl n (Int.repr 16)))).
    { repeat match goal with X : sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
      match goal with X : sem_binary_operation _ Oshl _ _ _ _ _ = Some _ |- _ => destruct v8; cbn in X; try discriminate X; injection X as <- end.
      match goal with X : sem_binary_operation _ Oor _ _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end.
      match goal with X : sem_cast _ _ _ _ = Some _ |- _ => cbn in X; injection X as <- end. eexists. reflexivity. }
    destruct V as (n & ->).
    match goal with A : assign_loc _ _ _ _ _ _ _ _ |- _ => rename A into As end. pose proof As as As'. inv As; cbn [typeof access_mode] in *; try discriminate.
    match goal with X : access_mode _ = By_value ?c |- _ => change (By_value Mint32 = By_value c) in X; injection X as <- end.
    match goal with X : Mem.storev _ _ _ _ = Some _ |- _ => cbn [Mem.storev] in X; rewrite pl24 in X by lia; rename X into Sr end.
    destruct (up _ HR) as (HR2 & _). split.
    - apply (Rel_trans _ _ _ _ _ _ _ _ _ _ _ HR2). destruct HR2 as (I2 & _). destruct Nn as (A & B & C & _).
      assert (U : Mem.unchanged_on (fun b i => ~ (b = nb /\ Ptrofs.unsigned no + 24 <= i < Ptrofs.unsigned no + 28)) x2 m2).
      { eapply Mem.store_unchanged_on; [ exact Sr | ]. intros i Hi N. apply N. cbn in Hi. split; [ reflexivity | lia ]. }
      split; [ constructor | ].
      + exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I2) (Mem.unchanged_on_nextblock _ _ _ U)).
      + intros g b G S. destruct (i_pg _ _ _ _ _ _ _ I2 g b G S) as (x & L & Sv). exists x. split; [ | exact Sv ].
        rewrite (Mem.load_store_other _ _ _ _ _ _ Sr); [ exact L | ]. left. intros ->. apply C. exists g. split; assumption.
      + intros g b x [].
      + intros H x L. apply (i_jx _ _ _ _ _ _ _ I2 H). rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ Sr). right. left. cbn. lia.
      + eapply Mem.unchanged_on_implies; [ exact U | ]. intros b i (_ & _ & N) _ (-> & Hi). apply N. exists 0%nat, 24, 4, no. split; [ right; left; reflexivity | split; [ repeat split | ] ].
        rewrite pl24 by lia. cbn. lia.
    - eexists. split; [ exact (Mem.load_store_same _ _ _ _ _ _ Sr) | ]. apply low0_put. exact (proj2 Hw).
  Qed.

  Lemma ck0 : forall s, In s [fst_s B0; fst_s (fst_s (snd_s B0)); els Bif; fst_s Bth; fst_s (snd_s Bth); fst_s (tl 2 Bth); fst_s (tl 3 Bth); fst_s Bin] -> E_ck nd0 s = true.
  Proof. intros s. pose proof E_cks as K. apply andb_prop in K as (K & _). apply andb_prop in K as (K & _). rewrite forallb_forall in K. exact (K s). Qed.
  (* the mode is read *)
  Lemma mode_ok : forall e le m1 t le' m2 out, exec_stmt function_entry2 ge e le m1 Bmo t le' m2 out ->
    FootWalk.Env lp C_WG m E_lv e -> S_ nd0 le -> I1 m1 -> m2 = m1 /\ S_ nd1 le'.
  Proof.
    intros e le m1 t le' m2 out E HE HS HI.
    assert (Kmo : E_ck nd0 Bmo = true) by (pose proof E_cks as K; apply andb_prop in K as (K & _); apply andb_prop in K as (_ & K); apply andb_prop in K as (K & _); exact K).
    destruct (seg nd0 _ _ _ _ _ _ _ _ Kmo E HE HS HI) as (_ & (P1 & P2)).
    pose proof (keep_w _ HI) as Lw. unfold Bmo in E.
    inv E; [ | match goal with X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ ?o, N : ?o <> Out_normal |- _ => inv X; destruct (N eq_refl) end ].
    repeat match goal with X : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv X end. split; [ reflexivity | ].
    split; [ exact P1 | ]. intros u c x G L. unfold nd1 in G. cbn [getc] in G. destruct (Pos.eqb_spec u LG._snowMode) as [ -> | N ]; [ | exact (P2 _ _ _ G L) ].
    injection G as <-. rewrite PTree.gss in L. injection L as <-.
    Ltac nolv2 := match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv L end.
    match goal with X : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inv X; [ | nolv2 ] end. match goal with X : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inv X; [ | nolv2 ] end.
    match goal with X : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv X; [ | nolv2 ] end. match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv2 ] end.
    match goal with X : (PTree.set _ ?a _) ! _ = Some ?b |- _ => rewrite PTree.gss in X; injection X as <- end.
    repeat match goal with X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X end.
    repeat match goal with X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X end.
    repeat match goal with X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X; [ | nolv2 ] end.
    repeat match goal with X : le ! LG._params = Some _ |- _ => destruct (proj2 HS LG._params (CP 0 24) _ eq_refl X) as [ Y | Y ]; [ discriminate Y | destruct (Y _ _ eq_refl) as (o0 & (_ & -> & ->) & ->); clear X ] end.
    repeat match goal with D : deref_loc _ _ _ _ _ _ |- _ => inv D; cbn [typeof access_mode] in *; try discriminate end.
    repeat match goal with X : access_mode _ = By_value ?c |- _ => change (By_value Mint32 = By_value c) in X; injection X as <- end.
    repeat match goal with X : Mem.loadv _ _ _ = Some ?y |- _ => cbn [Mem.loadv] in X; rewrite pl24 in X by lia; rewrite Lw in X; injection X as <- end.
    match goal with X : sem_binary_operation _ Oand _ _ _ _ _ = Some ?y |- _ => change (Some (Vint (Int.and w (Int.repr 65535))) = Some y) in X; rewrite (proj2 Hw) in X; injection X as <- end.
    match goal with X : sem_cast _ _ _ _ = Some ?y |- _ => change (Some (Vint (Int.zero_ext 16 Int.zero)) = Some y) in X; injection X as <- end.
    right. right. reflexivity.
  Qed.

  Theorem envfx_call : forall mt t m' v b fd, Genv.find_symbol ge LG._geo_envfx_main = Some b -> Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd ->
    eval_funcall function_entry2 ge m fd [Vint Int.one; Vptr nb no; mt] t m' v -> R2 m m' /\ cell0 m'.
  Proof.
    intros mt t m' v b fd Sy Fd E. destruct (Hres _ _ (or_introl eq_refl)) as (b' & S' & F'). rewrite Sy in S'. injection S' as <-. rewrite Fd in F'. injection F' as ->.
    inv E. match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => rename X into En end. match goal with X : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rename X into Ex end.
    match goal with X : Mem.free_list _ _ = Some _ |- _ => rename X into Fr end. match type of Ex with exec_stmt _ _ ?ee ?ll ?a _ _ _ ?z _ => rename ee into e; rename ll into le; rename a into ma; rename z into mz end.
    assert (I0 : I1 m).
    { constructor; [ apply Ple_refl | exact Hp | intros g b1 x [] | split; [ split; [ apply Ple_refl | reflexivity ] | split; [ intros j d b0 o x X; destruct (ncu _ _ X) | apply JF_refl ] ] ]. }
    pose proof E_cks as K. apply andb_prop in K as (K & Pc). apply andb_prop in K as (_ & Kmid). apply andb_prop in Kmid as (_ & Kmid).
    assert (Av : Forall2 (vcl lp C_WG m nbase) PAR [Vint Int.one; Vptr nb no; mt]).
    { constructor; [ right; reflexivity | constructor; [ | constructor; [ exact Logic.I | constructor ] ] ].
      intros b1 o1 X. injection X as <- <-. exists no. split; [ repeat split | unfold plus; symmetry; apply Ptrofs.add_zero ]. }
    destruct (entry_c lp C_WP C_WG C_PG E_LK E_W m nbase Hg eq_refl off1 wpb (fun j d b o X _ => match ncu j d X with end) sep1 E_r _ _ _ _ _ _ _ _ Pc I0
      Av
      (fun _ _ => Logic.I) En) as (HE & P0 & Ra).
    assert (G : R2 m mz /\ cell0 mz).
    { change (fn_body LG.f_geo_envfx_main) with B0 in Ex. rewrite (proj1 cut_ok) in Ex.
      Tactic Notation "stp" ident(E) ident(H) hyp(Hn) integer(n) := let t1 := fresh "t" in let l1 := fresh "l" in let x1 := fresh "x" in let o1 := fresh "o" in let EA := fresh "EA" in let t2 := fresh "t" in let EB := fresh "EB" in
        let R := fresh "R" in let Q := fresh "P" in
        let E0 := fresh "E" in rename E into E0; destruct (seq_inv _ _ _ _ _ _ _ _ _ _ E0) as (t1 & l1 & x1 & o1 & EA & EB); clear E0;
        match goal with Rp : Rel _ _ _ _ _ _ _ _ m ?x, Pp : St _ _ _ _ _ _ _ nd0 ?l |- _ =>
          destruct (seg nd0 _ _ _ _ _ _ _ _ (ck0 _ ltac:(do n right; left; reflexivity)) EA Hn Pp (proj1 Rp)) as (R & Q); pose proof (rt _ _ _ Rp R) as H; clear Rp R Pp EA end;
        destruct EB as [ (t2 & E) | -> ]; [ | exact (up _ H) ].
      stp Ex Rb HE 0.
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ Ex) as (ta & la & xa & oa & E3 & E4). assert (Z : mz = xa) by (destruct E4 as [ (tb & E4) | -> ]; [ rewrite (proj2 (proj2 (proj2 (proj2 (proj2 cut_ok))))) in E4; inv E4; reflexivity | reflexivity ]).
      subst xa. clear E4 Ex. stp E3 Rc HE 1.
      inv E3. match goal with X : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => rename X into E5; destruct q end.
      2: { match goal with Pp : St _ _ _ _ _ _ _ nd0 _ |- _ => destruct (seg nd0 _ _ _ _ _ _ _ _ (ck0 _ ltac:(do 2 right; left; reflexivity)) E5 HE Pp (proj1 Rc)) as (R & _) end. exact (up _ (rt _ _ _ Rc R)). }
      rewrite (proj1 (proj2 cut_ok)) in E5.
      stp E5 Rd HE 3. stp E5 Re HE 4. stp E5 Rf HE 5. stp E5 Rg HE 6.
      inv E5. match goal with X : exec_stmt _ _ _ _ _ (if ?q then _ else _) _ _ _ _ |- _ => rename X into E6; destruct q end.
      2: { inv E6. exact (up _ Rg). }
      rewrite (proj1 (proj2 (proj2 cut_ok))) in E6. stp E6 Rh HE 7.
      destruct (seq_inv _ _ _ _ _ _ _ _ _ _ E6) as (tq7 & lq7 & xq7 & oq7 & E7 & E8).
      match goal with Pp : St _ _ _ _ _ _ _ nd0 _ |- _ => destruct (mode_ok _ _ _ _ _ _ _ E7 HE Pp (proj1 Rh)) as (-> & P7) end.
      destruct E8 as [ (tq8 & E8) | -> ]; [ | exact (up _ Rh) ]. rewrite (proj1 (proj2 (proj2 (proj2 cut_ok)))) in E8.
      destruct (app_inv _ _ _ _ _ _ _ _ _ _ _ E8) as (tq9 & lq9 & xq9 & oq9 & E9 & E10). change (ini 5 Bmd) with Mid in E9.
      destruct (seg nd1 _ _ _ _ _ _ _ _ Kmid E9 HE P7 (proj1 Rh)) as (R9 & P9). pose proof (rt _ _ _ Rh R9) as Ri.
      destruct E10 as [ (tq10 & E10) | -> ]; [ | exact (up _ Ri) ]. exact (fin_ok _ _ _ _ _ _ _ E10 P9 Ri). }
    (* the locals are freed *)
    destruct G as ((I & U) & w' & Lw & Lo). destruct Nn as (A & B & C & _).
    assert (Uf : Mem.unchanged_on (fun b i => ~ HB lp C_WG m b) mz m').
    { apply (PollFlank.free_env_unch ge e mz _ _ Fr). intros x b0 ty Hx i N. exact (N (proj1 HE x b0 ty Hx)). }
    assert (V : forall b0, Mem.valid_block m b0 -> Mem.valid_block mz b0) by (intros b0; unfold Mem.valid_block; intros X; exact (Plt_Ple_trans _ _ _ X (i_nb _ _ _ _ _ _ _ I))).
    split; [ split; [ constructor | ] | ].
    - exact (Ple_trans _ _ _ (i_nb _ _ _ _ _ _ _ I) (Mem.unchanged_on_nextblock _ _ _ Uf)).
    - intros g b0 G S. destruct (i_pg _ _ _ _ _ _ _ I g b0 G S) as (x & L & Sv). exists x. split; [ | exact Sv ].
      apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Uf); [ intros i _; exact (glob_nHB lp C_WG m Hg C_PG _ _ eq_refl G S) | exact L ].
    - intros g b0 x [].
    - intros H x L. apply (i_jx _ _ _ _ _ _ _ I H). rewrite <- L. symmetry. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uf); [ exact (V _ A) | intros i _; exact B ].
    - apply (Mem.unchanged_on_trans _ _ _ _ U). eapply Mem.unchanged_on_implies; [ exact Uf | ]. intros b0 i (_ & (N & _) & _) _. exact N.
    - exists w'. split; [ | exact Lo ]. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Uf); [ intros i _; exact B | exact Lw ].
  Qed.
End CALL.

(* what DrawGraph asks of a callback, and the node's mode is still 0 after it *)
Theorem envfx_graph : forall lp,
  (forall ce id co, In ce C_CE -> (prog_comp_env ce) ! id = Some co -> (genv_cenv (lp_ge lp)) ! id = Some co) ->
  (forall S f z co d bf, In (S, f, z) C_UO -> (genv_cenv (lp_ge lp)) ! S = Some co -> union_field_offset (genv_cenv (lp_ge lp)) f (co_members co) = OK (d, bf) -> d = z /\ bf = Full) ->
  (forall id f, In (id, f) ([(LG._geo_envfx_main, LG.f_geo_envfx_main); (math_util._vec3f_to_vec3s, math_util.f_vec3f_to_vec3s); (math_util._vec3s_copy, math_util.f_vec3s_copy)]
      ++ map (fun p => (fst p, c_f (snd p))) E_T) ->
    exists b, Genv.find_symbol (lp_ge lp) id = Some b /\ Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some (Internal f)) ->
  forall WG m0 SR JZ ND m nb no w mt t m' v b fd, incl C_WG WG ->
  (forall g b, Genv.find_symbol (lp_ge lp) g = Some b -> Mem.valid_block m0 b) ->
  (forall b i, Lk m0 ND b i \/ Hd m0 ND b i \/ Th m0 ND b i -> Mem.valid_block m0 b /\ ~ HB lp WG m0 b /\ ~ PB lp C_PG b) ->
  (Mem.unchanged_on (fun b i => R lp WG C_PG m0 b i /\ ~ Wc E_W2 (nbase nb no) b i) m m' -> cell0 nb no m' -> JZ m -> JZ m') ->
  (* the node *)
  Mem.valid_block m nb -> ~ HB lp C_WG m nb -> ~ PB lp C_PG nb -> Genv.find_symbol (lp_ge lp) envfx_snow._gEnvFxMode <> Some nb -> Ptrofs.unsigned no + 28 < Ptrofs.modulus ->
  Mem.load Mint32 m nb (Ptrofs.unsigned no + 24) = Some (Vint w) -> low0 w ->
  (forall b v, Genv.find_symbol (lp_ge lp) envfx_snow._gEnvFxMode = Some b -> Mem.load Mint8signed m b 0 = Some v -> v = Vundef \/ v = Vint Int.zero) ->
  (forall b i, Wc E_W2 (nbase nb no) b i -> SR b i /\ ~ Lk m0 ND b i /\ ~ Th m0 ND b i) -> (forall b i, Wc E_W2 (nbase nb no) b i -> ~ Hd m0 ND b i) \/ HD m0 ND m' ->
  Genv.find_symbol (lp_ge lp) LG._geo_envfx_main = Some b -> Genv.find_funct (lp_ge lp) (Vptr b Ptrofs.zero) = Some fd ->
  Inv lp C_WP C_PG [] m0 (JX m0 JZ ND) m ->
  eval_funcall function_entry2 (lp_ge lp) m fd [Vint Int.one; Vptr nb no; mt] t m' v ->
  RG lp C_WP WG C_PG m0 SR JZ ND m m' /\ cell0 nb no m'.
Proof.
  intros lp Hcs Huo Hres WG m0 SR JZ ND m nb no w mt t m' v b fd Ig Hg Hl Hz N1 N2 N3 N4 No L Lo Hm Cw Ch Sy Fd I E.
  assert (Hg' : forall g b, Genv.find_symbol (lp_ge lp) g = Some b -> Mem.valid_block m b) by (intros g b0 S; exact (Plt_Ple_trans _ _ _ (Hg g b0 S) (i_nb _ _ _ _ _ _ _ I))).
  destruct (envfx_call lp Hcs Huo Hres m nb no w Hg' (i_pg _ _ _ _ _ _ _ I) (conj N1 (conj N2 (conj N3 N4))) No (conj L Lo) Hm _ _ _ _ _ _ Sy Fd E) as (X & Y).
  split; [ | exact Y ]. exact (rel_graph lp WG m0 SR JZ ND _ _ _ _ Ig Hl (fun U => Hz U Y) Cw Ch I X).
Qed.
