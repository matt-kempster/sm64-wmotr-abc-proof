(* CoinInit.v -- the calls bhv_yellow_coin_init (bhvYellowCoin@3) and bhv_coin_formation_spawn_loop (bhvCoinFormationSpawn@4) share:
   St m mx: from m to mx only FreeHole.Hz's cells and the allow_n globals changed, no foreign pointer was stored, oInteractType is
   the old value or INTERACT_COIN, oBehavior the old value or bhvYellowCoin *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors.
From SM64.Generated Require behavior_actions object_helpers obj_behaviors surface_collision behavior_data object_list_processor behavior_script.
From SM64.Proofs Require Import LinkedTwelve RealFrameLinked.
From SM64.Proofs Require FpuFloor SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import RenderKeep.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves SurfFloat SurfXf SurfVerts SurfTov SurfRead.
From SM64.Proofs.WMotRRequiresA Require Import LidHold LidPlace LidStep LidMove BoxUpd BoxAct2.
From SM64.Proofs.WMotRRequiresA Require BhvStep ObjSelf ObjFrame ObjWorld ObjAlloc LidReal BuddyNear SpawnNv PreKeep NvTab NativeVals ClearKeep.
From SM64.Proofs.WMotRRequiresA.Unwired Require RedRun RedVals RedRoom StarKeep FreeHole.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module BA := behavior_actions.
Module BD := behavior_data.
Module SC := surface_collision.
Module FR := FreeHole.
Module SK := StarKeep.

(* ---- 1. obj_set_hitbox: the interact type, and that oFlags held an integer ---- *)
Section HIT.
Variable ge : genv.
Hypothesis Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Hypothesis Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv ge) ! id = Some co.
Variables (Ob bco : block) (oo : Z).
Hypothesis Sco : Genv.find_symbol ge OH._gCurrentObject = Some bco.
Hypothesis Hoo : 0 <= oo /\ oo + 608 <= 4294967295.
Hypothesis Nco : bco <> Ob.
Notation cur m := (Mem.load Mint32 m bco 0 = Some (Vptr Ob (Ptrofs.repr oo))).
Notation RG := (Rg Ob oo).
Hypothesis Ftan : is_fn ge OH._cur_obj_become_tangible OH.f_cur_obj_become_tangible.
Import RedRun.
Ltac hit := match goal with |- wp _ _ (Sset _ (Efield _ OH._interactType _)) _ _ _ => eapply (wp_hit ge Hcoh); [ reflexivity | eassumption | evs ] end.
Ltac g2h := repeat (first [ hit | stp | progress (unfold vK at 1; evs) | gl | ldk | orr | ldu | fop | (split; [ reflexivity | ]) | stk2 | progress anyv | apply cond_any | glu | unk | sany ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem hit_ty : forall m bh t m' vr i0 f t0, cur m -> bh <> Ob -> Mem.load Mint32 m bh 0 = Some (Vint i0) ->
  Mem.load Mint32 m Ob (oo + 140) = Some (Vint f) -> Mem.load Mint32 m Ob (oo + 304) = Some (Vint t0) ->
  eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  fr (RG Pr) m m' /\ (Mem.load Mint32 m' Ob (oo + 304) = Some (Vint t0) \/ Mem.load Mint32 m' Ob (oo + 304) = Some (Vint i0)).
Proof.
  intros m bh t m' vr i0 f t0 Lc Nbh Li Lf Lt H. pose proof (fr_refl (RG Pr) m) as F. fstart OH.f_obj_set_hitbox. g2h.
  1: callee Ftan m1 EV1.
  1: match type of EV1 with eval_funcall _ _ ?mz _ _ _ _ _ => set (mz' := mz) in *;
    assert (Lm : cur mz') by assumption; assert (Fz : fr (RG Pr) m mz') by assumption;
    assert (Lz : Mem.load Mint32 mz' Ob (oo + 304) = Some (Vint i0)) by kept end.
  1: pose proof (tan_run ge Hcenv Ob bco oo Sco Hoo Nco _ _ _ _ Lm EV1) as Fg; pose proof (cur_fr _ _ _ Nco _ _ _ Fg Lm) as Lcg.
  1: assert (Fm : fr (RG Pr) m m1) by (eapply fr_trans; [ exact Fz | refine (fr_impl _ _ _ _ _ Fg); intros b' i' _ (E & K'); split; [ exact E | unfold Pr, Ptg in *; lia ] ]).
  1: assert (Lzg : Mem.load Mint32 m1 Ob (oo + 304) = Some (Vint i0)) by (apply (ld_fr Ob oo Ptg _ mz' m1 _ _ Fg); [ cbn [size_chunk]; unfold Ptg; intros; lia | exact Lz ]).
  1: clear Fz Fg EV1; evs.
  1: repeat match goal with K : Mem.load _ ?mz _ _ = _ |- _ => lazymatch mz with m1 => fail | _ => clear K end end.
  all: g2h.
  all: unfold Post; evs; (split; [ assumption | ]).
  all: first [ left; kept | right; kept ].
Qed.
Lemma hit_flag : forall m bh t m' vr, eval_funcall function_entry2 ge m (Internal OH.f_obj_set_hitbox) [Vptr Ob (Ptrofs.repr oo); Vptr bh (Ptrofs.repr 0)] t m' vr ->
  exists f, Mem.load Mint32 m Ob (oo + 140) = Some (Vint f).
Proof.
  intros m bh t m' vr H.
  destruct (Mem.load Mint32 m Ob (oo + 140)) as [v |] eqn:Lv; [ destruct v as [| i | | | |]; [ exfalso | exists i; reflexivity | exfalso .. ] | exfalso ].
  all: fstart OH.f_obj_set_hitbox; stp; stp; stp; rewrite ?add_repr; cbn [Z.add]; evs.
  6: intros w Lw; ofs Lw; match type of Lw with Mem.load _ _ _ ?z = _ => replace z with (oo + 140) in Lw by num end; congruence.
  all: ldk; stp; evs; intros v0 E0; apply shl_k in E0; [ subst v0 | reflexivity ].
  all: unfold bop; intros r Er; cbn in Er; discriminate Er.
Qed.
End HIT.

(* ---- 2. the tables: footprints that keep oInteractType and oBehavior, and stored values ---- *)
Definition XG : list (Z * Z) := [(0, 2); (4, 20); (96, 108); (118, 120); (276, 288); (304, 308); (460, 504); (524, 528); (536, 540); (604, 608)].
Definition w_ids : list ident := [OH._obj_mark_for_deletion; OH._bhv_init_room; OH._cur_obj_update_floor_height; OH._cur_obj_set_model;
  OH._is_item_in_array; SC._find_floor_from_list; SC._find_floor; SC._find_floor_height].
Definition w_tab : list ObjFrame.s_cand := Eval vm_compute in
  ObjFrame.s_rounds (Some ObjFrame.allow_n) XG 8 (filter (fun c => let '(f, _, _) := c in ObjSelf.mem_i f w_ids) ObjFrame.s_start).
Lemma w_tab_ok : forallb (ObjFrame.s_ent_ok (Some ObjFrame.allow_n) XG (ObjFrame.s_tab_of w_tab)) w_tab = true.
Proof. vm_compute. reflexivity. Qed.
Definition v_ext : list NvTab.nent := [(OH._cur_obj_set_model, 21%nat, true, false)].
Definition vtn := NvTab.vt_of NvTab.vt0 NativeVals.nat_tab.
Definition vtx := NvTab.vt_of vtn v_ext.
Lemma v_ext_ok : NvTab.tab_ok NvTab.gsv vtn v_ext = true.
Proof. vm_compute. reflexivity. Qed.
Lemma fh_c : forall d, 0 <= d < 608 -> ~ FR.FH d -> exists r, In r XG /\ fst r <= d < snd r.
Proof.
  intros d R N. unfold FR.FH in N.
  assert (C : 0 <= d < 2 \/ 4 <= d < 20 \/ 96 <= d < 108 \/ 118 <= d < 120 \/ 276 <= d < 288 \/ 460 <= d < 504 \/ 536 <= d < 540 \/ 604 <= d < 608) by lia.
  unfold XG. cbn [In]. destruct C as [C | [C | [C | [C | [C | [C | [C | C]]]]]]].
  - exists (0, 2). split; [ tauto | exact C ].
  - exists (4, 20). split; [ tauto | exact C ].
  - exists (96, 108). split; [ tauto | exact C ].
  - exists (118, 120). split; [ tauto | exact C ].
  - exists (276, 288). split; [ tauto | exact C ].
  - exists (460, 504). split; [ tauto | exact C ].
  - exists (536, 540). split; [ tauto | exact C ].
  - exists (604, 608). split; [ tauto | exact C ].
Qed.
Lemma in_mark : In (OH._obj_mark_for_deletion, 21%nat, [ObjSelf.KSelf]) w_tab. Proof. unfold w_tab. cbn [In]. tauto. Qed.
Lemma in_model : In (OH._cur_obj_set_model, 21%nat, [ObjSelf.KAny]) w_tab. Proof. unfold w_tab. cbn [In]. tauto. Qed.
Lemma in_room : In (OH._bhv_init_room, 21%nat, []) w_tab. Proof. unfold w_tab. cbn [In]. tauto. Qed.
Lemma in_flh : In (OH._cur_obj_update_floor_height, 21%nat, []) w_tab. Proof. unfold w_tab. cbn [In]. tauto. Qed.
Definition vh (f : ident) (p : bool) : bool := existsb (fun en => let '(f', _, p') := en in Pos.eqb f' f && Bool.eqb p' p) vtx.
Lemma vh_in : forall f p, vh f p = true -> exists r, In (f, r, p) vtx.
Proof.
  intros f p H. unfold vh in H. apply existsb_exists in H as ([[f' r] p'] & Hin & E). apply andb_prop in E as [E1 E2].
  apply Pos.eqb_eq in E1. apply Bool.eqb_prop in E2. subst f' p'. exists r. exact Hin.
Qed.
Lemma dm_hit : (prog_defmap OH.prog) ! OH._obj_set_hitbox = Some (Gfun (Internal OH.f_obj_set_hitbox)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_tan : (prog_defmap OH.prog) ! OH._cur_obj_become_tangible = Some (Gfun (Internal OH.f_cur_obj_become_tangible)).
Proof. vm_compute. reflexivity. Qed.
Lemma dm_sbh : (prog_defmap OH.prog) ! OH._cur_obj_set_behavior = Some (Gfun (Internal OH.f_cur_obj_set_behavior)).
Proof. vm_compute. reflexivity. Qed.

(* ---- 3. the running slot's calls ---- *)
Section RUN.
Variable lp : Clight.program.
Hypothesis H12 : linked12 lp.
Notation G := (lp_ge lp).
Hypothesis Hsq : FpuFloor.sqrtf_spec.
Let Hcenv : forall id co, (prog_comp_env SL.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := LidReal.Hcs lp H12.
Let Hcoh : forall id co, (prog_comp_env OH.prog) ! id = Some co -> (genv_cenv G) ! id = Some co := ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12).
Variables (pool go : block) (k : Z).
Hypothesis Hp : Genv.find_symbol G object_list_processor._gObjectPool = Some pool.
Hypothesis Hgo : Genv.find_symbol G behavior_script._gCurrentObject = Some go.
Hypothesis Hk : 0 <= k < OW.NSLOT.
Hypothesis Npg : go <> pool.
Notation oc := (k * OW.OSZ).
Notation AW := ObjFrame.allow_n.
Notation KA := (SK.KA lp AW pool (FR.Hz k)).
Notation cur m := (Mem.load Mint32 m go 0 = Some (Vptr pool (Ptrofs.repr oc))).
Variable m : mem.
Hypothesis Hc : cur m.
Hypothesis Vp : Mem.valid_block m pool.
Hypothesis HRC : forall S, NvTab.LC lp m S -> NvTab.RC3 lp S m.
Variable bh : block.
Hypothesis Sbh : Genv.find_symbol G BA._sYellowCoinHitbox = Some bh.
Variables (d0 h0 l0 ty0 : int).
Hypothesis Lbh : Mem.load Mint32 m bh 0 = Some (Vint (Int.repr 16)) /\ Mem.load Mint8signed m bh 5 = Some (Vint d0)
  /\ Mem.load Mint8signed m bh 6 = Some (Vint h0) /\ Mem.load Mint8signed m bh 7 = Some (Vint l0).
Hypothesis Lty : Mem.load Mint32 m pool (oc + 304) = Some (Vint ty0).

Record St (mx : mem) : Prop := {
  s_ka : Mem.unchanged_on KA m mx;
  s_nv : forall S, NvTab.LC lp m S -> SpawnNv.NI S m mx;
  s_ty : Mem.load Mint32 mx pool (oc + 304) = Some (Vint ty0) \/ Mem.load Mint32 mx pool (oc + 304) = Some (Vint (Int.repr 16));
  s_bh : Mem.load Mint32 mx pool (oc + 524) = Mem.load Mint32 m pool (oc + 524) \/ OW.is_bhv G pool mx k FR.YC }.
Lemma st0 : St m.
Proof. constructor; [ apply Mem.unchanged_on_refl | intros S _; apply SpawnNv.NI_refl | left; exact Lty | left; reflexivity ]. Qed.
Lemma aw_ne : forall id b, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) AW = false -> ~ rgb lp AW b.
Proof. exact (SK.ws_ne lp AW). Qed.
Lemma st_ld : forall mx, St mx -> forall id b ch z v, Genv.find_symbol G id = Some b -> existsb (Pos.eqb id) AW = false -> b <> pool ->
  Mem.load ch m b z = Some v -> Mem.load ch mx b z = Some v.
Proof.
  intros mx H id b ch z v S N Np L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ (s_ka _ H)); [ | exact L ].
  intros i _. right. exact (conj Np (aw_ne id b S N)).
Qed.
Lemma st_cur : forall mx, St mx -> cur mx.
Proof. intros mx H. exact (st_ld mx H _ go _ _ _ Hgo ltac:(vm_compute; reflexivity) Npg Hc). Qed.
Lemma ka_tr : forall mx my, Mem.unchanged_on KA m mx -> Mem.unchanged_on KA mx my -> Mem.unchanged_on KA m my.
Proof. intros mx my A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.

(* a call of the walk table *)
Lemma tab_call : forall f i ks r p args mx v m', In (f, i, ks) w_tab -> In (f, r, p) vtx -> St mx ->
  (forall nb, Forall2 (ObjSelf.karg (Some AW) XG G nb pool go (Ptrofs.repr oc) ObjFrame.OSZ) ks args) ->
  (p = false -> forall S, NvTab.LC lp m S -> Forall (SpawnBodies.safev S) args) ->
  calls G f args mx v m' -> St m'.
Proof.
  intros f i ks r p args mx v m' Hin Hv H Ka Kp (b & fd & t & S & Ff & Hev).
  assert (U : ObjSelf.SFR (Some AW) XG G (Mem.nextblock mx) pool go (Ptrofs.repr oc) ObjFrame.OSZ mx m').
  { refine (ObjFrame.obj_body_frame_x lp H12 Hsq pool go (Ptrofs.repr oc) Hp Hgo _
              (Some AW) XG (Mem.nextblock mx) w_tab w_tab_ok f i ks b fd mx args t m' v Hin S Ff Hev (Ka _) (st_cur mx H) _).
    - rewrite (PreKeep.Uj k Hk). unfold ObjFrame.OSZ, OW.NSLOT, OW.OSZ in *. change Ptrofs.max_unsigned with 4294967295. lia.
    - split; [ exact (Mem.valid_block_unchanged_on _ _ _ _ (s_ka _ H) Vp) | ].
      intros b0 [-> | (_ & L & _)]; [ exact (load_valid _ _ _ _ _ (st_cur mx H)) | exact L ]. }
  assert (Lk : forall off, off = 304 \/ off = 524 -> Mem.load Mint32 m' pool (oc + off) = Mem.load Mint32 mx pool (oc + off)).
  { intros off Ho. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (Mem.valid_block_unchanged_on _ _ _ _ (s_ka _ H) Vp)).
    intros z Hz. left. split; [ reflexivity | ]. unfold ObjSelf.own, ObjSelf.obad. rewrite (PreKeep.Uj k Hk). right. exists (off, off + 4).
    cbn [size_chunk] in Hz. split; [ destruct Ho as [-> | ->]; unfold XG; cbn [In Z.add]; tauto | cbn [fst snd]; lia ]. }
  constructor.
  - apply (ka_tr mx); [ exact (s_ka _ H) | ]. refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b0 z Hz V.
    destruct Hz as [(-> & Hz) | (Np & Nr)]; [ left; split; [ reflexivity | ] | right; right; exact (conj Np (conj V Nr)) ].
    unfold ObjSelf.own, ObjSelf.obad. rewrite (PreKeep.Uj k Hk).
    destruct (zle oc z) as [L1 | L1]; [ destruct (zlt z (oc + 608)) as [L2 | L2] | ]; [ right | left; unfold ObjFrame.OSZ; lia .. ].
    destruct (fh_c (z - oc) ltac:(lia) Hz) as (r0 & Hr & Rr). exists r0. split; [ exact Hr | lia ].
  - intros S0 HS. pose proof (NvTab.tab_sound lp H12 S0 NvTab.gsv (proj1 HS) NativeVals.nat_tab NvTab.vt0
                  (NvTab.vt0_good lp H12 Hsq S0) NativeVals.nat_tab_ok) as T0.
    pose proof (NvTab.tab_sound lp H12 S0 NvTab.gsv (proj1 HS) v_ext vtn T0 v_ext_ok) as T.
    exact (proj1 (T f r p Hv b fd S Ff m mx args t m' v Hev (fun E => Kp E S0 HS) (HRC S0 HS) (s_nv _ H S0 HS))).
  - rewrite (Lk 304 (or_introl eq_refl)). exact (s_ty _ H).
  - destruct (s_bh _ H) as [E | (b0 & S0 & L0)]; [ left; rewrite (Lk 524 (or_intror eq_refl)); exact E | right ].
    exists b0. split; [ exact S0 | ]. unfold OW.O_BHV in *. rewrite (Lk 524 (or_intror eq_refl)). exact L0.
Qed.
Lemma vtx_in : forall f p, vh f p = true -> exists r, In (f, r, p) vtx. Proof. exact vh_in. Qed.
Lemma room_call : forall mx v m', St mx -> calls G OH._bhv_init_room [] mx v m' -> St m'.
Proof.
  intros mx v m' H C. destruct (vh_in OH._bhv_init_room true ltac:(vm_compute; reflexivity)) as (r & I).
  exact (tab_call _ _ _ _ _ _ _ _ _ in_room I H (fun _ => Forall2_nil _) ltac:(discriminate) C).
Qed.
Lemma flh_call : forall mx v m', St mx -> calls G OH._cur_obj_update_floor_height [] mx v m' -> St m'.
Proof.
  intros mx v m' H C. destruct (vh_in OH._cur_obj_update_floor_height true ltac:(vm_compute; reflexivity)) as (r & I).
  exact (tab_call _ _ _ _ _ _ _ _ _ in_flh I H (fun _ => Forall2_nil _) ltac:(discriminate) C).
Qed.
Lemma model_call : forall mx i v m', St mx -> calls G OH._cur_obj_set_model [Vint i] mx v m' -> St m'.
Proof.
  intros mx i v m' H C. destruct (vh_in OH._cur_obj_set_model false ltac:(vm_compute; reflexivity)) as (r & I).
  refine (tab_call _ _ _ _ _ _ _ _ _ in_model I H _ _ C).
  - intros nb. constructor; [ exact Logic.I | constructor ].
  - intros _ S _. constructor; [ | constructor ]. intros b0 o0 E. discriminate E.
Qed.
Lemma mark_call : forall mx v m', St mx -> calls G OH._obj_mark_for_deletion [Vptr pool (Ptrofs.repr oc)] mx v m' -> St m'.
Proof.
  intros mx v m' H C. destruct (vh_in OH._obj_mark_for_deletion true ltac:(vm_compute; reflexivity)) as (r & I).
  refine (tab_call _ _ _ _ _ _ _ _ _ in_mark I H _ ltac:(discriminate) C).
  intros nb. constructor; [ | constructor ]. cbn [ObjSelf.karg ObjSelf.karg3]. intros b0 o0 E. injection E as <- <-. split; reflexivity.
Qed.
Lemma bh_np : bh <> pool.
Proof. intros ->. refine (Genv.global_addresses_distinct G _ Sbh Hp eq_refl). vm_compute. discriminate. Qed.
Lemma ro : 0 <= oc /\ oc + 608 <= 4294967295.
Proof. clear - Hk. unfold OW.NSLOT, OW.OSZ in *. lia. Qed.
(* a step that changes cells of the slot only, off oBehavior *)
Lemma st_step : forall (D : Z -> Prop) mx m', St mx -> fr (Rg pool oc D) mx m' -> (forall d, D d -> FR.FH d /\ (d < 524 \/ 528 <= d)) ->
  (forall S, NvTab.LC lp m S -> BhvStep.nvB S mx m') ->
  (Mem.load Mint32 m' pool (oc + 304) = Mem.load Mint32 mx pool (oc + 304) \/ Mem.load Mint32 m' pool (oc + 304) = Some (Vint (Int.repr 16))) -> St m'.
Proof.
  intros D mx m' H Fr HD NV Ty. constructor.
  - apply (ka_tr mx); [ exact (s_ka _ H) | ]. refine (Mem.unchanged_on_implies _ _ _ _ (proj2 Fr) _). intros b z Hz V. split; [ exact V | ].
    intros (-> & Hd). destruct Hz as [(_ & N) | (N & _)]; [ exact (N (proj1 (HD _ Hd))) | exact (N eq_refl) ].
  - intros S HS. destruct (s_nv _ H S HS) as ((L & C) & P). destruct (BhvStep.nvB_trans _ _ _ _ (conj P C) (NV S HS) L) as (P' & C').
    exact (conj (conj (Ple_trans _ _ _ L (proj1 Fr)) C') P').
  - destruct Ty as [E | E]; [ rewrite E; exact (s_ty _ H) | right; exact E ].
  - assert (E : Mem.load Mint32 m' pool (oc + 524) = Mem.load Mint32 mx pool (oc + 524)).
    { apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ (proj2 Fr) (Mem.valid_block_unchanged_on _ _ _ _ (s_ka _ H) Vp)).
      intros z Hz. split; [ exact (Mem.valid_block_unchanged_on _ _ _ _ (s_ka _ H) Vp) | ]. intros (_ & Hd). destruct (HD _ Hd) as (_ & N).
      cbn [size_chunk] in Hz. lia. }
    destruct (s_bh _ H) as [E1 | (b0 & S0 & L0)]; [ left; rewrite E; exact E1 | right ].
    exists b0. split; [ exact S0 | ]. unfold OW.O_BHV in *. rewrite E. exact L0.
Qed.
Lemma hit_call : forall mx v m', St mx -> calls G OH._obj_set_hitbox [Vptr pool (Ptrofs.repr oc); Vptr bh (Ptrofs.repr 0)] mx v m' -> St m'.
Proof.
  intros mx v m' H (bf & fd & t & S & Ff & Hev).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_hit _ _ S Ff) in Hev.
  pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_tan) as Ft.
  assert (Kb : forall ch z w, Mem.load ch m bh z = Some w -> Mem.load ch mx bh z = Some w)
    by (intros ch z w; exact (st_ld mx H _ bh ch z w Sbh ltac:(vm_compute; reflexivity) bh_np)).
  destruct Lbh as (L1 & L3 & L4 & L5). apply Kb in L1, L3, L4, L5.
  assert (Fg : exists f, Mem.load Mint32 mx pool (oc + 140) = Some (Vint f)) by (eapply hit_flag; first [ exact Hev | exact Hcenv | exact Hcoh | exact Hgo | exact ro | exact Npg | exact Ft ]).
  destruct Fg as (f & Lf).
  assert (Lt : exists t0, Mem.load Mint32 mx pool (oc + 304) = Some (Vint t0)) by (destruct (s_ty _ H) as [E | E]; eexists; exact E).
  destruct Lt as (t0 & Lt).
  destruct (hit_ty G Hcenv Hcoh pool go oc Hgo ro Npg Ft mx bh t m' v _ f t0 (st_cur mx H) bh_np L1 Lf Lt Hev) as (Fr & Ty).
  destruct (RedVals.hit_nv G Hcenv Hcoh pool go oc Hgo ro Npg Ft mx bh t m' v _ d0 h0 l0 f (st_cur mx H) bh_np L1 L3 L4 L5 Lf Hev) as (NV & _).
  refine (st_step _ mx m' H Fr _ _ _).
  - intros d Hd. unfold RedRun.Pr in Hd. unfold FR.FH. lia.
  - intros S0 _. refine (BhvStep.nvB_mono _ _ _ _ _ NV). intros b0 [].
  - rewrite Lt. exact Ty.
Qed.
Lemma sbh_call : forall mx v m' yb, St mx -> Genv.find_symbol G FR.YC = Some yb ->
  calls G OH._cur_obj_set_behavior [Vptr yb Ptrofs.zero] mx v m' -> St m'.
Proof.
  intros mx v m' yb H Sy (bf & fd & t & S & Ff & Hev).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_sbh _ _ S Ff) in Hev. clear S Ff bf fd.
  pose proof (st_cur mx H) as Lc. pose proof ro as Ro. assert (Sco : Genv.find_symbol G OH._gCurrentObject = Some go) by exact Hgo.
  assert (W : Mem.store Mint32 mx pool (oc + 524) (Vptr yb Ptrofs.zero) = Some m').
  { fstart OH.f_cur_obj_set_behavior.
    stp. stp. evs. intros v1 m1 C1. apply (BuddyNear.seg_real lp H12) in C1 as (-> & ->). stp. stp. unfold vK at 1. evs. gl. ldk. evs.
    stp. evs. split; [ reflexivity | ]. intros m2 S2. ofs S2. unfold Post. evs. exact S2. }
  pose proof ro as Ro'. constructor.
  - apply (ka_tr mx); [ exact (s_ka _ H) | ]. apply (Mem.store_unchanged_on _ _ _ _ _ _ _ W). intros i Hi [(_ & N) | (N & _)]; [ | exact (N eq_refl) ].
    apply N. unfold FR.Hz, FR.FH. cbn [size_chunk] in Hi. lia.
  - intros S HS. destruct (s_nv _ H S HS) as ((L & C) & P).
    assert (Sb : S yb) by (exact (proj1 HS FR.YC yb ltac:(vm_compute; reflexivity) Sy)).
    destruct (BhvStep.nvB_trans _ _ _ _ (conj P C) (BhvStep.nvB_store_c S _ _ _ _ _ _ W Sb) L) as (P' & C').
    refine (conj (conj _ C') P'). rewrite (Mem.nextblock_store _ _ _ _ _ _ W). exact L.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ W); [ exact (s_ty _ H) | right; cbn [size_chunk]; lia ].
  - right. exists yb. split; [ exact Sy | exact (Mem.load_store_same _ _ _ _ _ _ W) ].
Qed.
Lemma dm_abs : (prog_defmap OH.prog) ! OH._absf = Some (Gfun (Internal OH.f_absf)). Proof. vm_compute. reflexivity. Qed.
Lemma abs_call : forall x mx v m', St mx -> calls G OH._absf [x] mx v m' -> St m'.
Proof.
  intros x mx v m' H (bf & fd & t & S & Ff & Hev).
  rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) dm_abs _ _ S Ff) in Hev. clear S Ff.
  fstart OH.f_absf. repeat (first [ stp | progress anyv | apply cond_any | progress evs ]).
  all: unfold Post; evs; exact H.
Qed.
Ltac cas := let w := fresh "w" in let E := fresh "E" in intros w E; match type of E with sem_cast (Vptr _ _) (tarray _ _) _ _ = _ => cbn in E; injection E as <-; evs end.
Ltac gls := let b := fresh "bs" in let S := fresh "Sb" in intros b S; match type of S with Genv.find_symbol _ _ = Some _ => idtac end.
(* a call: the state after it *)
Ltac cal := match goal with
  | H : St ?mx |- forall v m', calls _ _ _ ?mx v m' -> _ => let v := fresh "v" in let m1 := fresh "mc" in let C := fresh "C" in let H1 := fresh "H" in
      intros v m1 C;
      assert (H1 : St m1) by (first [ exact (room_call _ _ _ H C) | exact (flh_call _ _ _ H C) | exact (model_call _ _ _ _ H C) | exact (mark_call _ _ _ H C)
        | exact (hit_call _ _ _ H C) | exact (abs_call _ _ _ _ H C) | eapply (sbh_call _ _ _ _ H); [ | exact C ]; eassumption ]);
      pose proof (st_cur _ H1); clear C; clear H end.
Ltac gn := repeat (first [ cal | stp | progress (unfold vK at 1; evs) | gl | ldk | ldu | (split; [ reflexivity | ]) | gls | cas | progress anyv | apply cond_any ]; rewrite ?add_repr; cbn [Z.add]; evs).
Theorem yellow_run : forall t m' vr, eval_funcall function_entry2 G m (Internal BA.f_bhv_yellow_coin_init) [] t m' vr -> St m'.
Proof.
  intros t m' vr Hev. pose proof st0 as H0. pose proof Hc as Lc. pose proof ro as Ro.
  assert (Sco : Genv.find_symbol G BA._gCurrentObject = Some go) by exact Hgo.
  fstart BA.f_bhv_yellow_coin_init.
  gn.
  all: unfold Post; evs; assumption.
Qed.
End RUN.
