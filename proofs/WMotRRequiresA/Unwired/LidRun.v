(* LidRun.v -- the loader run by a live lid at LidPi.PI 10: its load (lst, grew, addsT) at the entry's counters; a call
   that returns early is a load of nothing.  buf_at: LidLoad.buf_pool from the entry to a ghost of PI 10's memory. *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require mario.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require Import ObjWorld LidHold LidStep LidReal LidView LidUpd.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfXf SurfVerts SurfTov SurfRead SurfObj SurfLocm SurfFull SurfPut SurfAdds LoadAdds.
From SM64.Proofs.WMotRRequiresA Require SlotUpd BhvStep LidPlace LidMove WMotRLevel FpuFloor FpuValue LsContract SurfRel SurfWhich SurfPut SurfAdds LidSurf SurfWind FfWorld ClearKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require LidPi LidEnt LoadTy LoadData LidLoad.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 60.
Notation LID := (shf (WMotRLevel.shorts WMotRLevel.lid_init)).

Section S.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Hypothesis Hsv : FpuValue.sqrtf_value.
Notation G := (lp_ge lp).
Variables (pool la fl bpg gol bco gmo PB : block) (no so : ptrofs) (bcc bnp bsp bna bsa bdp : block) (k0 : Z) (m0 : mem) (rs : list (list Z)) (fs : list Z) (v : view) (l : lid) (BL : block).
Hypothesis CT : LidEnt.CTX lp pool la fl bpg gol bco gmo PB no so bcc bnp bsp bna bsa bdp k0 m0 rs fs v l BL.
Notation oo := (k0 * OSZ).
Notation PI := (LidPi.PI lp pool la bco PB no so bcc bnp bsp bna bsa bdp k0 m0 rs v l BL).

Definition loaded (m m1 : mem) : Prop := exists lo n n' a a' c x y z Y, 2908 <= lo /\ lo <= n /\ n' <= NP_CAP /\ 0 <= a /\ a' <= SP_CAP /\ a' <= a + 2 /\ ctrv G m0 = a
  /\ In (x, y, z) cannon_lid_xyz /\ LidPlace.lidW x y z c /\ lst G PB no so bnp bsp bna bsa bdp lo m n a
  /\ grew G PB no so bnp bsp bna bsa bdp lo (Sl pool oo) m m1 n n' a a' (slot_v pool k0) c
  /\ LoadTy.addsT G PB no so bdp (TU c (YU LID 4 1 c Y) 2 (fun i => LID (2 + 3 * 4 + i))) m m1 a a'.

Theorem lid_run : tsa G m0 = false -> SurfRel.SEP G m0 -> forall m t m1 vr, PI 10 m ->
  eval_funcall function_entry2 G m (Internal SL.f_load_object_collision_model) [] t m1 vr -> pool_lay no so /\ loaded m m1.
Proof using All.
  destruct CT as [c_p c_l c_f c_b c_gl c_co c_Gl c_cc c_np c_sp c_na c_sa c_dp c_k c_v0 c_e0 c_sv c_lc c_rv c_hh c_rl c_lv c_bl c_mh c_9 c_kk c_vk c_ms].
  intros T0 Sep m t m1 vr ((R & K & M) & Nx & P0) H. pose proof (rend_rk lp pool la bco PB no so k0 m0 rs v l m R) as Rk.
  assert (Q : mesh_ok G LIDM (WMotRLevel.shorts WMotRLevel.lid_init) m /\ forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m b) by (eapply rk_next; eassumption).
  destruct Q as (Mm & GV). destruct K as (_ & LU).
  destruct c_9 as (x & y & z & E). pose proof (P0 x y z E) as (PL & SC & _ & _). pose proof E as (I9 & (LY & LD) & _).
  split; [ exact LY | ]. destruct (LidPlace.placed_xf _ _ _ _ (LidPlace.lidW_r x y z) PL) as (c & Wc & XF).
  destruct LD as (lo & n & a & (B1 & B1') & _ & (B3 & _) & Ls & Rm). destruct (Rm T0) as (Sn & B2 & B4). clear Rm.
  assert (FX : fr (fun b z => ~ LV lp pool bco PB bnp bsp bsa bdp k0 b z) m0 m) by (eapply lu_fr; eassumption).
  assert (AP : apart G PB (fun b z => ~ LV lp pool bco PB bnp bsp bsa bdp k0 b z)) by (eapply lv_ap; eassumption).
  assert (InX : forall g b i, In g LVX -> Genv.find_symbol G g = Some b -> LV lp pool bco PB bnp bsp bsa bdp k0 b i) by (intros g b i Ig Sg; unfold LV; do 7 right; exists g; exact (conj Ig Sg)).
  assert (Gv0 : forall g b, Genv.find_symbol G g = Some b -> Mem.valid_block m0 b) by (intros g b Sg; eapply gv; eassumption).
  assert (TS : tsa G m = false).
  { rewrite <- T0. unfold tsa. change surface_load._gTimeStopState with SL._gTimeStopState. destruct (Genv.find_symbol G SL._gTimeStopState) as [bt|] eqn:St; [ | reflexivity ].
    rewrite (fr_load _ _ _ _ _ _ FX (Gv0 _ _ St)); [ reflexivity | ]. intros i _ N. apply N. apply (InX SL._gTimeStopState); [ apply in_or_app; right; right; left; reflexivity | exact St ]. }
  assert (L1 : lst G PB no so bnp bsp bna bsa bdp lo m n a).
  { exact (proj1 (LidSurf.quiet_sd G PB no so LY bnp bsp bna bsa bdp c_na c_sa c_dp c_Gl lo c_np c_sp _ m0 m n a ltac:(unfold NP_CAP in *; lia) ltac:(unfold SP_CAP in *; lia) AP Ls FX)). }
  assert (Sep1 : SurfWhich.sep1 G PB no bdp m).
  { refine (SurfPut.ad_sep _ _ _ _ _ _ _ _ _ _ (SurfAdds.quiet_adds G PB no so LY bnp bsp bna bsa bdp lo (fun _ => False) _ m0 m n a AP Ls FX _)).
    exact (Sep bnp bdp PB no c_np c_dp (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ Ls)). }
  assert (Cv : ctrv G m0 = a).
  { unfold ctrv. change surface_load._gSurfacesAllocated with SL._gSurfacesAllocated. rewrite c_sa, (l_sa _ _ _ _ _ _ _ _ _ _ _ _ _ Ls). apply Int.signed_repr. unfold SP_CAP in *. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia. }
  destruct (LidMove.lid_rng _ _ _ I9) as (Rx & Ry & Rz).
  assert (EN : ent G PB no so bnp bsp bna bsa bdp bco lo pool oo BL (WMotRLevel.shorts WMotRLevel.lid_init) D_LID 1 m n a c).
  { constructor.
    - exact GV.
    - eapply rk_cur; eassumption.
    - exact M.
    - exact (mesh_dat _ _ _ _ _ Mm c_bl (proj2 meshes_s16)).
    - change D_LID with 2. lia.
    - change D_LID with 2. lia.
    - unfold LidPlace.lidW in Wc. split; [ apply cases3; lia | lia ].
    - intros _. split; [ exact L1 | split; [ exact SC | split; [ exact XF | ] ] ].
      apply (sine_keep _ _ _ _ FX); [ | exact Sn ]. intros b i Sb N. apply N. apply (InX MU._gSineTable); [ apply in_or_app; right; left; reflexivity | exact Sb ]. }
  destruct meshes_side as (_ & G1 & _ & M1 & _ & Z1).
  destruct (LoadTy.load_ty G (Hcs lp H12) (sq_real lp H12 Hsq) (sqv_real lp H12 Hsv) PB no so LY bnp bsp bna bsa bdp bco c_np c_sp c_na c_sa c_dp c_co c_Gl lo ltac:(lia)
    (fns_real lp H12) (fns2_real lp H12) pool oo c_p (slot_num k0 c_k) BL LIDM _ 4 2 1 c_bl G1 M1 ltac:(rewrite Z1; lia) ltac:(lia) m t m1 vr n a c EN (fun _ => Sep1) H)
    as [F | (_ & n' & a' & Y & Ha' & Gr & _ & Ad)].
  { assert (APl : apart G PB (Sl pool oo)).
    { assert (O : forall b q, Sl pool oo b q -> b = pool) by (intros b q [[(Q & _) | (Q & _)] | [(Q & _) | (Q & _)]]; exact Q).
      intros b q I. pose proof (O b q I) as ->. split; [ exact (c_Gl _ _ c_p) | ]. intros g Ig Sg. pose proof (Genv.genv_vars_inj G _ _ c_p Sg) as Q.
      cbn [ldr app FloorList.part_ids In] in Ig. repeat (destruct Ig as [<- | Ig]; [ vm_compute in Q; discriminate Q | ]). destruct Ig. }
    assert (F' : fr (Sl pool oo) m m1) by (apply (fr_impl _ _ _ _) with (2 := F); intros b q _ Q; left; exact Q).
    exists lo, n, n, a, a, c, x, y, z, (0, SurfWind.Trn Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0 Rdefinitions.R0). unfold NP_CAP, SP_CAP in *. repeat (split; [ first [ lia | assumption ] | ]). split.
    - exact (grew_quiet G PB no so LY bnp bsp bna bsa bdp c_np c_sp c_na c_sa c_dp lo (Sl pool oo) m m1 n a (slot_v pool k0) c ltac:(lia) APl L1 F').
    - split; [ exact (SurfAdds.quiet_adds G PB no so LY bnp bsp bna bsa bdp lo _ _ m m1 n a APl L1 F' Sep1) | intros i Hi; lia ]. }
  pose proof (g_n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Gn. pose proof (g_a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr) as Ga.
  exists lo, n, n', a, a', c, x, y, z, Y. unfold NP_CAP, SP_CAP in *. repeat (split; [ first [ lia | assumption ] | ]). exact Ad.
Qed.

Lemma buf_at : forall bm bc oc0 SafeB (pf : ClearKeep.PFlag) g m, ClearKeep.Pobjc lp bm bc oc0 SafeB m0 -> LidLoad.buf_pool G m0 -> PI 10 m ->
  (forall b, Genv.find_symbol G mario._gMarioAnimsBuf = Some b -> forall z, Mem.load Mint32 g b z = Mem.load Mint32 m b z) ->
  Mem.load Mint32 g bnp 0 = Some (Vptr PB no) -> Mem.load Mint32 g bsp 0 = Some (Vptr PB so) -> LidLoad.buf_pool G g.
Proof using All.
  destruct CT as [c_p c_l c_f c_b c_gl c_co c_Gl c_cc c_np c_sp c_na c_sa c_dp c_k c_v0 c_e0 c_sv c_lc c_rv c_hh c_rl c_lv c_bl c_mh c_9 c_kk c_vk c_ms].
  intros bm bc oc0 SafeB pf g m Pm B ((R & _) & _) E Ln Ls ab z n b o id k bs bp op Sa I L J Sb Lp.
  destruct c_9 as (x9 & y9 & z9 & (_ & (_ & (lo & n0 & a0 & _ & _ & _ & L0 & _)) & _)).
  destruct (rend_rk lp pool la bco PB no so k0 m0 rs v l m R) as ((q & K & _) & _).
  assert (V : exists w, Mem.load Mint32 m0 ab z = Some w).
  { destruct Pm as (_ & (_ & _ & _ & (_ & (d & F) & _) & _ & An & _) & _). destruct I as [I | [I | []]]; injection I as <- <-.
    - destruct An as (ab' & bga & bauc & btab & otab & bt & ot & mb & mo & (Sa' & _ & _ & L' & _) & _). rewrite Sa in Sa'. injection Sa' as <-. eexists; exact L'.
    - pose proof (FfWorld.ff_S5 _ _ _ _ F) as Sa'. rewrite Sa in Sa'. injection Sa' as ->. eexists; exact (FfWorld.ff_Lb _ _ _ _ F). }
  destruct V as (w & Lw). rewrite (E ab Sa z) in L.
  assert (Q : Mem.load Mint32 m ab z = Some w).
  { refine (K _ _ _ _ _ Lw). intros i _. apply (off_gl lp pool PB no so c_Gl _ _ _ _ _ _ Sa). vm_compute. reflexivity. }
  rewrite L in Q. injection Q as <-.
  refine (B ab z n b o id k bs bp op Sa I Lw J Sb _). destruct J as [J | [J | []]]; injection J as <- <-.
  - rewrite c_sp in Sb. injection Sb as <-. rewrite Ls in Lp. rewrite <- Lp. exact (l_sp _ _ _ _ _ _ _ _ _ _ _ _ _ L0).
  - rewrite c_np in Sb. injection Sb as <-. rewrite Ln in Lp. rewrite <- Lp. exact (l_np _ _ _ _ _ _ _ _ _ _ _ _ _ L0).
Qed.
End S.
