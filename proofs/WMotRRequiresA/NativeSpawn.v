(* ======================================================================= *)
(* NativeSpawn.v -- a native of a calm script that calls spawn_object        *)
(* (GOAL 2 objects; the way to 37 of NativeSweep.open_sites).                *)
(*   spawn_full   spawn_object's real body: LidReal.spawn_real with the free *)
(*                list, the graph links and the child's facts too            *)
(*   JS           what native_res_on holds at each point of the native's     *)
(*                run: the ghost of ObjInv.INVk, the cursor, gCurrentObject   *)
(*   CH           slot k is listed, not the running one, and waits at word 0 *)
(*   spawn_step(_f) JS is kept by one call of spawn_object (free slot or     *)
(*                eviction); the result is a CH slot; older CH slots stay    *)
(*   fresh_of     the free list's head is named by no surface: from        *)
(*                StepFree.nr9, which ObjStep.nxq carries for every script   *)
(* FOUND 2026-12-27: without nxq native_res_on was FALSE at every site that  *)
(*   spawns (a surface naming the free slot breaks obj_w's ow_surf_obj).     *)
(* ======================================================================= *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Cop Clight
  ClightBigstep Clightdefs Memory Maps Globalenvs Events Errors Linking.
From SM64.Generated Require surface_load object_list_processor level_update mario area behavior_script object_helpers
  behavior_actions behavior_data spawn_object.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal HeightInvariant WMotRWorld.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjRing ObjAlloc ObjCreate ObjMake ObjOrigin ObjCopy PollKeep ClearKeep BhvStep
  ObjFamily ObjInv ObjRows ObjCensus ObjChild ObjDroplet SpawnOw SpawnNv SpawnPc FullPool UnloadObj AudioInv LsContract FfWorld UnloadRows SpawnRow StepFree FloorList.
From SM64.Proofs Require SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import WpKit SurfLeaves LidReal.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Module OW := ObjWorld.
Module OLP := object_list_processor.
Module BS := SM64.Generated.behavior_script.
Module OH := SM64.Generated.object_helpers.
Module SO := SM64.Generated.spawn_object.
Module SR := SpawnRow.

Lemma in_upd : forall (l : list (list Z)) i x j, In j (concat l) -> (In j (nth i l []) -> In j x) -> In j (concat (ObjRing.upd l i x)).
Proof.
  induction l as [| a l IH]; intros [| i] x j H K; cbn [ObjRing.upd concat nth] in *; try exact H;
    apply in_app_or in H as [H | H]; apply in_or_app.
  - left. exact (K H).
  - right. exact H.
  - left. exact H.
  - right. exact (IH i x j H K).
Qed.
Lemma in_upd_new : forall (l : list (list Z)) i x j, (i < List.length l)%nat -> In j x -> In j (concat (ObjRing.upd l i x)).
Proof.
  induction l as [| a l IH]; intros [| i] x j L H; cbn [ObjRing.upd concat List.length] in *; try lia; apply in_or_app.
  - left. exact H.
  - right. exact (IH i x j ltac:(lia) H).
Qed.

Section FULL.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variables pool la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Ltac ne X Y := apply (ObjAlloc.sym_ne lp _ _ _ _ X Y); RenderAnim.neq.

  Theorem spawn_full : forall m rs fs pb po mdl bs o w t m' vr,
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some fs -> NoDup (concat rs ++ fs) ->
    OW.gfx_ok G pool m -> Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero) ->
    Mem.load Mint32 m bs (Ptrofs.unsigned o) = Some (Vint w) ->
    ObjMake.bhv_list w < 13 -> ObjMake.bhv_list w <> 4 -> ObjMake.bhv_list w <> 5 -> ObjMake.bhv_list w <> 10 ->
    (fs = [] -> AudioInv.AudioInv G m /\ Ple (Genv.genv_next G) (Mem.nextblock m)) ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object) [Vptr pb po; Vint mdl; Vptr bs o] t m' vr ->
    exists m1 rs1 k fs', FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' /\ 0 <= k < OW.NSLOT /\ vr = OW.slot_v pool k
      /\ OW.rings m' pool la = Some (ObjRing.upd rs1 (Z.to_nat (ObjMake.bhv_list w)) (nth (Z.to_nat (ObjMake.bhv_list w)) rs1 [] ++ [k]))
      /\ OW.free_list m' pool fl = Some fs' /\ OW.gfx_ok G pool m'
      /\ Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z) m1 m'
      /\ ObjCreate.facts m' pool (k * OW.OSZ) (OW.slot_v pool k)
           (ObjCopy.cpa_facts (ObjOrigin.origin_facts (ObjMake.bhv_list w) (Vptr bs o) (Vptr pb po))).
  Proof.
    intros m rs fs pb po mdl bs o w t m' vr Hr Hfl Hnd Hg Hgo Hw Hi13 Hi4 Hi5 Hi10 HA H.
    assert (Npl : pool <> la) by (ne Hp Hl). assert (Npf : pool <> fl) by (ne Hp Hf). assert (Nlf : la <> fl) by (ne Hl Hf).
    assert (Npb : pool <> bpg) by (ne Hp Hb). assert (Nlb : la <> bpg) by (ne Hl Hb). assert (Nfb : fl <> bpg) by (ne Hf Hb).
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_soo) as F1.
    pose proof (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cpa) as F2.
    pose proof (LidReal.Hcs lp H12) as Hcenv. fstart OH.f_spawn_object. stp. stp. stp. evs. callee F1 m1 E1. evs.
    destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs o w _ _ _
                Hr Hfl Hnd Hg Hgo Hw Hi13 Hi4 Hi5 Hi10 HA E1)
      as (mu & rsu & k & fs' & E & Hk & Ev & R & Fl & Gx & U & HF).
    subst. unfold OW.slot_v. stp. stp. stp. evs. callee F2 m2 E2.
    destruct ObjCreate.dm_gco as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (gB & HgB).
    destruct (ObjCopy.cpa_ok G pool gB Hp HgB k Hk (ObjAlloc.cenv_of lp _ (linked12_LO_object_helpers lp H12))
                (fun b fd => ObjAlloc.fun_res lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_cp b fd)
                (fun b fd => ObjAlloc.fun_res lp _ _ _ (linked12_LO_object_helpers lp H12) ObjChild.dm_ca b fd)
                _ _ _ _ _ _ E2 HF) as (U7 & F7).
    stp. evs. unfold Post; evs. exists mu, rsu, k, fs'.
    pose proof (ObjCreate.KP_rcell pool la fl bpg Npl Npf Nlf Npb Nlb Nfb k Hk) as KR.
    split; [ exact E | split; [ exact Hk | split; [ reflexivity | split; [ | split; [ | split; [ | split; [ | exact F7 ] ] ] ] ] ] ].
    - exact (ObjAlloc.rings_keep pool la _ KR (fun i => or_introl (not_eq_sym Npl)) _ _ _ Npl U7 R).
    - exact (ObjAlloc.free_keep pool fl _ KR (fun i => or_introl (not_eq_sym Npf)) _ _ _ U7 Fl).
    - apply (proj2 (ObjAlloc.gfx_at_iff pool bpg Npb G m2 Hb)).
      exact (ObjAlloc.gfx_keep pool bpg _ _ m2 U7 (ObjCreate.KP_gcell pool la fl bpg Npl Npf Nlf Npb Nlb Nfb k Hk)
               (proj1 (ObjAlloc.gfx_at_iff pool bpg Npb G _ Hb) Gx)).
    - exact (Mem.unchanged_on_trans _ _ _ _ U (Mem.unchanged_on_implies _ _ _ _ U7 (fun b z Hz _ => proj2 Hz))).
  Qed.
End FULL.

(* kidc: a script a native may give a child: it is a script of the level's own
   children (SpawnRow.child_ok, for the list its first word names), and none
   of the scripts whose slots obj_w pins.  kidf also takes
   bhvCoinFormationSpawn, whose parent matters (spawn_step_g) *)
Definition kid_wordf (c : ident) (w : int) : bool :=
  let i := ObjMake.bhv_list w in (0 <=? i) && (i <? 13) && negb (i =? 4) && negb (i =? 5) && negb (i =? 10)
    && SR.child_okf c (Z.to_nat i) && negb (existsb (Pos.eqb c) BhvStep.sp_scripts) && negb (Pos.eqb c OW.COINF).
Definition kidf (c : ident) : bool :=
  match nth_error (BhvVM.words c) 0 with Some (Init_int32 w) => kid_wordf c w | _ => false end.
Lemma kidf_ok : forall c, kidf c = true -> exists w, nth_error (BhvVM.words c) 0 = Some (Init_int32 w)
  /\ 0 <= ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10
  /\ SR.child_okf c (Z.to_nat (ObjMake.bhv_list w)) = true
  /\ existsb (Pos.eqb c) BhvStep.sp_scripts = false /\ c <> OW.COINF.
Proof.
  intros c H. unfold kidf in H. destruct (nth_error (BhvVM.words c) 0) as [i |]; [ | discriminate H ].
  destruct i; try discriminate H. exists i. split; [ reflexivity | ]. unfold kid_wordf in H.
  repeat match goal with K : _ && _ = true |- _ => apply andb_prop in K as [? ?] end.
  repeat match goal with K : negb _ = true |- _ => apply negb_true_iff in K end.
  repeat match goal with K : (_ =? _) = false |- _ => apply Z.eqb_neq in K end.
  match goal with K : (_ <=? _) = true |- _ => apply Z.leb_le in K end.
  match goal with K : (_ <? _) = true |- _ => apply Z.ltb_lt in K end.
  match goal with K : Pos.eqb _ _ = false |- _ => apply Pos.eqb_neq in K end.
  repeat (split; [ first [ assumption | lia ] | ]). assumption.
Qed.
Definition kid_word (c : ident) (w : int) : bool :=
  let i := ObjMake.bhv_list w in (0 <=? i) && (i <? 13) && negb (i =? 4) && negb (i =? 5) && negb (i =? 10)
    && SR.child_ok c (Z.to_nat i) && negb (existsb (Pos.eqb c) BhvStep.sp_scripts) && negb (Pos.eqb c OW.COINF).
Definition kidc (c : ident) : bool :=
  match nth_error (BhvVM.words c) 0 with Some (Init_int32 w) => kid_word c w | _ => false end.
Lemma kidc_ok : forall c, kidc c = true -> exists w, nth_error (BhvVM.words c) 0 = Some (Init_int32 w)
  /\ 0 <= ObjMake.bhv_list w < 13 /\ ObjMake.bhv_list w <> 4 /\ ObjMake.bhv_list w <> 5 /\ ObjMake.bhv_list w <> 10
  /\ SR.child_ok c (Z.to_nat (ObjMake.bhv_list w)) = true
  /\ existsb (Pos.eqb c) BhvStep.sp_scripts = false /\ c <> OW.COINF.
Proof.
  intros c H. unfold kidc in H. destruct (nth_error (BhvVM.words c) 0) as [i |]; [ | discriminate H ].
  destruct i; try discriminate H. exists i. split; [ reflexivity | ]. unfold kid_word in H.
  repeat match goal with K : _ && _ = true |- _ => apply andb_prop in K as [? ?] end.
  repeat match goal with K : negb _ = true |- _ => apply negb_true_iff in K end.
  repeat match goal with K : (_ =? _) = false |- _ => apply Z.eqb_neq in K end.
  match goal with K : (_ <=? _) = true |- _ => apply Z.leb_le in K end.
  match goal with K : (_ <? _) = true |- _ => apply Z.ltb_lt in K end.
  match goal with K : Pos.eqb _ _ = false |- _ => apply Pos.eqb_neq in K end.
  repeat (split; [ first [ assumption | lia ] | ]). assumption.
Qed.
Lemma kidc_kidf : forall c, kidc c = true -> kidf c = true /\ c <> OW.COINFS.
Proof.
  intros c H. destruct (kidc_ok c H) as (w & Hw & _ & _ & _ & _ & Hch & _). split.
  - unfold kidc in H. unfold kidf. rewrite Hw in *. unfold kid_word in H. unfold kid_wordf.
    apply andb_prop in H as [H H1]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H H3].
    rewrite H, H1, H2, (SR.child_ok_okf c _ Hch). reflexivity.
  - intros ->. exact (proj1 (proj2 (proj2 (proj2 (SR.child_ok_cls _ _ Hch)))) (or_introl eq_refl)).
Qed.

Section FRESH.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Notation G := (lp_ge lp).
  (* a list walk's surface is on the list *)
  Lemma walk_on : forall P no m f hd l s, OW.swalk P no m f hd = Some l -> In s l -> FloorList.on_list m hd s.
  Proof.
    intros P no m. induction f as [| f IH]; intros hd l s W I; [ discriminate W | ]. cbn [OW.swalk] in W.
    destruct hd as [| i | | | | b o]; try discriminate W.
    { destruct (Int.eq i Int.zero); [ injection W as <-; destruct I | discriminate W ]. }
    destruct (Pos.eqb b P && OW.in_np no (Ptrofs.unsigned o)); [ | discriminate W ]. rewrite !OW.CM.load_eq in W.
    destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_SURF)))) as [s0 |] eqn:L1; [ | discriminate W ].
    destruct (Mem.load Mint32 m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr FloorList.SN_NEXT)))) as [nx |] eqn:L2; [ | discriminate W ].
    destruct (OW.swalk P no m f nx) as [l' |] eqn:W'; [ | discriminate W ]. cbn [option_map] in W. injection W as <-.
    destruct I as [<- | I]; [ exact (FloorList.ol_here m b o s0 L1) | exact (FloorList.ol_next m b o nx s L2 (IH nx l' s W' I)) ].
  Qed.

  Lemma no_surf_names : forall pool m k, OW.part_bd G m -> ~ StepFree.names G m pool k -> SpawnOw.no_surf_at G pool m k.
  Proof.
    intros pool m k Bd N P no so id bp z hd l o _ _ _ Hi Hs L W Hl Ho E. apply N. exists hd, P, o.
    split; [ | split; [ exact (walk_on P no m _ hd l _ W Hl) | ] ].
    - exists id, bp, (Ptrofs.repr z). split; [ exact Hi | split; [ exact Hs | ] ]. cbn [Mem.loadv].
      rewrite Ptrofs.unsigned_repr; [ exact L | apply (Bd id bp z Hi Hs); rewrite L; discriminate ].
    - cbn [Mem.loadv]. rewrite OW.uadd_small; [ exact E | unfold OW.S_OBJ; lia | ].
      pose proof (OW.in_sp_lim so _ Ho). unfold OW.S_OBJ, OW.SURF_SZ in *. lia.
  Qed.


  Variables (bm bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (pool bcc : block) (k : Z).
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  (* the free list's head is named by no surface *)
  Lemma fresh_of : forall g m la fl rs j fs', Pobjc g -> StepFree.nr9 G g ->
    Mem.unchanged_on (BhvStep.Pfr pool (k * OW.OSZ) bcc) g m ->
    Genv.find_symbol G OLP._gObjectListArray = Some la -> Genv.find_symbol G OLP._gFreeObjectList = Some fl ->
    OW.rings m pool la = Some rs -> OW.free_list m pool fl = Some (j :: fs') -> SpawnOw.fresh G pool m rs j.
  Proof.
    intros g m la fl rs j fs' HPg Nr U Sl Sf R Hfr. unfold SpawnOw.fresh.
    assert (F : StepFree.sfr G g m).
    { apply (StepFree.sfr_unch lp bm g m _ (proj1 (proj2 HPg)) U). intros b z _ Kb.
      split; [ exact (StepFree.kb_ne G _ bcc Hbcc eq_refl b Kb) | ].
      intros (E & _). exact (StepFree.kb_ne G _ pool Hp eq_refl b Kb E). }
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hx; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HPg Hx)).
    rewrite (SR.t_rings lp pool bcc la k Hp Hbcc Sl g m U VS) in R.
    rewrite (SR.t_free lp pool bcc fl k Hp Hbcc Sf g m U VS) in Hfr.
    assert (Rj : 0 <= j < OW.NSLOT).
    { pose proof (proj1 (ObjRing.free_list_iff pool g fl (j :: fs')) Hfr) as (_ & Hch & _). exact (proj1 Hch). }
    pose proof HPg as (_ & _ & _ & _ & _ & (pool' & la' & fl' & gol & gmo & sdp & gdi & rs' & fs & S1 & S2 & S3 & _ & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-. rewrite Sl in S2. injection S2 as <-. rewrite Sf in S3. injection S3 as <-.
    pose proof (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C) as R'. rewrite R in R'. injection R' as <-.
    pose proof (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C) as F'. rewrite Hfr in F'. injection F' as <-.
    assert (Bd : OW.part_bd G m).
    { intros id bp z Hin Hs L. apply (proj1 (proj2 (OW.ow_cls _ _ _ _ _ _ _ _ _ _ _ _ C)) id bp z Hin Hs).
      rewrite <- (Mem.load_unchanged_on_1 _ _ _ Mint32 bp z U (VS _ _ Hs)); [ exact L | ].
      intros i _. split; intros E;
        [ pose proof (Genv.genv_vars_inj G _ _ Hs ltac:(rewrite E; exact Hbcc)) as Q
        | destruct E as (E & _); pose proof (Genv.genv_vars_inj G _ _ Hs ltac:(rewrite E; exact Hp)) as Q ];
        rewrite Q in Hin; revert Hin; apply PollKeep.not_in_of_existsb; vm_compute; reflexivity. }
    apply (no_surf_names pool m j Bd).
    intros Nm. exact (StepFree.nr9_free G g pool la rs (j :: fs') j Nr Hp Sl R
      (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) (or_introl eq_refl) Rj (proj1 F pool j Nm)).
  Qed.
End FRESH.

Section STEP.
  Variable lp : Clight.program.
  Context {pf : ClearKeep.PFlag}.
  Hypothesis H12 : linked12 lp.
  Notation G := (lp_ge lp).
  Variable bm : block.
  Hypothesis Hbm_sym : Genv.find_symbol G level_update._gMarioStates = Some bm.
  Variables (bc0 : block) (oc0 : ptrofs) (SafeB : block -> Prop).
  Hypothesis Hbc_sym : Genv.find_symbol G mario._gControllers = Some bc0.
  Hypothesis HSafeB_scr : forall b, BhvStep.scr_b lp b -> SafeB b.
  Hypothesis HSafeB_gs : forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> SafeB b.
  Notation Pobjc := (ClearKeep.Pobjc lp bm bc0 oc0 SafeB).
  Variables (go pool bcc : block) (kc : Z).
  Hypothesis Hgo : Genv.find_symbol G BS._gCurrentObject = Some go.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis Hbcc : Genv.find_symbol G BS._gCurBhvCommand = Some bcc.
  Hypothesis Hkc : 0 <= kc < OW.NSLOT.
  Notation oc := (kc * OW.OSZ).
  Notation Vo := (BhvStep.Vo lp pool oc).
  Notation Pfr := (BhvStep.Pfr pool oc bcc).
  Variables (st0 : vst) (nb0 : block) (X : mem -> Prop) (st : vst).
  Hypothesis Hst' : exists s, s = st /\ In s vm_tab.
  Hypothesis HXs : SR.xsp lp bm bc0 oc0 SafeB pool kc X.
  Hypothesis HXr : forall g la rs, X g -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    OW.rings g pool la = Some rs -> In kc (concat rs).
  Hypothesis HVo : forall g g1, Mem.unchanged_on (fun b o => b = pool /\ oc + OW.O_CMD <= o < oc + OW.O_CMD + 40) g g1 ->
    Vo g st0 -> Vo g1 st0.
  (* the running script is none of the ring 12 scripts *)
  Hypothesis N12 : ~ In (v_s st0) ObjCensus.live12.

  Definition JS (m : mem) : Prop := Ple nb0 (Mem.nextblock m) /\ BhvStep.cur go pool oc m /\ BhvStep.vmc G bcc pool oc m st
    /\ exists g, (Pobjc g /\ Vo g st0 /\ X g) /\ Ple (Mem.nextblock g) nb0 /\ Mem.unchanged_on Pfr g m
       /\ BhvStep.nvB (BhvStep.scr_b lp) g m.
  Definition CH (k : Z) (m : mem) : Prop := 0 <= k < OW.NSLOT /\ k <> kc
    /\ (exists c b, kidf c = true /\ Genv.find_symbol G c = Some b
         /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr b Ptrofs.zero)
         /\ Mem.load Mint32 m pool (k * OW.OSZ + OW.O_SIDX) = Some (Vint Int.zero))
    /\ forall la rs, Genv.find_symbol G OLP._gObjectListArray = Some la -> OW.rings m pool la = Some rs -> In k (concat rs).

  (* no surface names a free slot (ObjStep.nxq, carried for every script) *)
  Hypothesis HXn : forall g, X g -> StepFree.nr9 G g.
  Lemma Fr : forall m la fl rs k fs', JS m -> Genv.find_symbol G OLP._gObjectListArray = Some la ->
    Genv.find_symbol G OLP._gFreeObjectList = Some fl -> OW.rings m pool la = Some rs ->
    OW.free_list m pool fl = Some (k :: fs') -> SpawnOw.fresh G pool m rs k.
  Proof using HXn Hp Hbcc.
    intros m la fl rs k fs' (_ & _ & _ & g & (HP & _ & HX) & _ & U & _) Sl Sf R F.
    exact (fresh_of lp bm bc0 oc0 SafeB pool bcc kc Hp Hbcc g m la fl rs k fs' HP (HXn g HX) U Sl Sf R F).
  Qed.

  Lemma Hst : In st vm_tab.
  Proof using Hst'. destruct Hst' as (s & <- & H). exact H. Qed.
  Lemma NE : forall id1 id2 b1 b2, Genv.find_symbol G id1 = Some b1 -> Genv.find_symbol G id2 = Some b2 ->
    Pos.eqb id1 id2 = false -> b1 <> b2.
  Proof using Type.
    intros id1 id2 b1 b2 H1 H2 N E. subst b2. apply Pos.eqb_neq in N. exact (N (Genv.genv_vars_inj _ _ _ H1 H2)).
  Qed.

  (* the running slot is not evicted: its script is no ring 12 script, or a
     slot is free (try_to_spawn_object's test; bhvSparkleSpawn is in ring 12) *)
  Definition noev (m : mem) : Prop := ~ In (v_s st0) ObjCensus.live12
    \/ forall fl, Genv.find_symbol G OLP._gFreeObjectList = Some fl -> OW.free_list m pool fl <> Some [].
  Theorem spawn_step_g : forall m kp mdl c bsc t m' vr, noev m -> JS m -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> kidf c = true ->
    (c = OW.COINFS -> kp = kc /\ v_s st0 <> OW.HSTARS /\ v_s st0 <> OW.MARIOS) ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    JS m' /\ exists k, vr = OW.slot_v pool k /\ CH k m' /\ (forall j, CH j m -> CH j m')
      /\ Mem.load Mint32 m' pool (k * OW.OSZ + OW.O_CMD) = Some (Vptr bsc Ptrofs.zero).
  Proof.
    clear N12. intros m kp mdl c bsc t m' vr Hne HJ Hkp Hbsc Kid Hfp Hev.
    destruct (kidf_ok c Kid) as (w & Hw & W13 & W4 & W5 & W10 & Hch & _).
    pose proof HJ as (Hn & Hcu & HV & g & (HP & HVg & HX) & Hgn & Ug & NV).
    pose proof HP as ((_ & _ & HM) & (_ & _ & _ & _ & _ & _ & Hlvl) & _ & _ & _ &
      (pool' & la & fl & gol & gmo & sdp & gdi & rs & fs & S1 & Hl & Hf & Hgl & _ & _ & _ & C)).
    rewrite Hp in S1. injection S1 as <-.
    destruct UnloadRows.dm_bpg as (gd & Hdm).
    destruct (linkorder_resolves_symbol lp SO.prog _ gd (linked12_LO_spawn_object lp H12) Hdm) as (bpg & Hb).
    assert (VS : forall id x, Genv.find_symbol G id = Some x -> Mem.valid_block g x)
      by (intros id x Hs; exact (ObjInv.sym_valid lp bm bc0 oc0 SafeB g id x HP Hs)).
    assert (LB : forall id x ch z v, Genv.find_symbol G id = Some x -> Pos.eqb id BS._gCurBhvCommand = false ->
              Pos.eqb id OLP._gObjectPool = false -> Mem.load ch g x z = Some v -> Mem.load ch m x z = Some v).
    { intros id x ch z v Hs E1 E2 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Ug); [ | exact L ]. intros i _.
      split; [ exact (NE _ _ _ _ Hs Hbcc E1) | intros (E & _); exact (NE _ _ _ _ Hs Hp E2 E) ]. }
    (* the lists, at m *)
    assert (Rm : OW.rings m pool la = Some rs)
      by (rewrite (SR.t_rings lp pool bcc la kc Hp Hbcc Hl g m Ug VS); exact (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (Fm : OW.free_list m pool fl = Some fs)
      by (rewrite (SR.t_free lp pool bcc fl kc Hp Hbcc Hf g m Ug VS); exact (OW.ow_free _ _ _ _ _ _ _ _ _ _ _ _ C)).
    pose proof (proj1 (OW.ow_part _ _ _ _ _ _ _ _ _ _ _ _ C)) as Nd.
    assert (Gm : OW.gfx_ok G pool m).
    { intros x Hx. destruct (OW.ow_gfx _ _ _ _ _ _ _ _ _ _ _ _ C x Hx) as (H1 & H2). split.
      - intros j Hj. pose proof (H1 j Hj) as H0.
        rewrite !(SR.tslot lp pool bcc kc Hp Hbcc g m Ug VS) by (unfold OW.G_PAR, OW.G_PREV, OW.G_NEXT; cbn [size_chunk]; lia). exact H0.
      - rewrite !(SR.tsym lp pool bcc kc Hp Hbcc g m Ug VS _ _ Hx eq_refl). exact H2. }
    assert (Glm : Mem.load Mint32 m gol 0 = Some (Vptr la Ptrofs.zero))
      by (apply (LB _ _ _ _ _ Hgl eq_refl eq_refl); exact (OW.ow_gol _ _ _ _ _ _ _ _ _ _ _ _ C)).
    (* the child script's first word *)
    assert (Hcv : In c (map BhvVM.v_s vm_tab)).
    { destruct (SR.child_okf_cls _ _ Hch) as (_ & _ & (s & Is & Es & _) & _). rewrite <- Es. exact (in_map _ _ _ Is). }
    assert (Hcb : Pos.eqb c BS._gCurBhvCommand = false /\ Pos.eqb c OLP._gObjectPool = false).
    { assert (T : forallb (fun s => negb (Pos.eqb s BS._gCurBhvCommand) && negb (Pos.eqb s OLP._gObjectPool)) (map BhvVM.v_s vm_tab) = true)
        by (vm_compute; reflexivity).
      pose proof (proj1 (forallb_forall _ _) T c Hcv) as E. apply andb_prop in E as [E1 E2].
      apply negb_true_iff in E1, E2. exact (conj E1 E2). }
    assert (Lw : Mem.load Mint32 m bsc (Ptrofs.unsigned Ptrofs.zero) = Some (Vint w)).
    { destruct (OW.ow_scr _ _ _ _ _ _ _ _ _ _ _ _ C c bsc 0%nat _ Hbsc Hcv Hw) as (v & L & Ev). cbn [OW.init_val] in Ev. subst v.
      exact (LB _ _ _ _ _ Hbsc (proj1 Hcb) (proj2 Hcb) L). }
    assert (Au : AudioInv.AudioInv G m).
    { intros b ch z b' o Hb' L. apply (proj1 (AudioInv.aud_w_eq G g) (FfWorld.lvl_w_aud G g Hlvl) b ch z b' o Hb'). rewrite <- L. symmetry.
      destruct Hb' as (id & Hid & Hs). apply (Mem.load_unchanged_on_1 _ _ _ ch b z Ug (VS id b Hs)).
      intros j _. split.
      + intros ->. assert (E : id = BS._gCurBhvCommand) by exact (Genv.genv_vars_inj _ _ _ Hs Hbcc). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid.
      + intros (-> & _). assert (E : id = OLP._gObjectPool) by exact (Genv.genv_vars_inj _ _ _ Hs Hp). subst id.
        vm_compute in Hid. repeat (destruct Hid as [E | Hid]; [ discriminate E | ]). exact Hid. }
    pose proof (Ple_trans _ _ _ (mwf_real_nextbound lp bm bc0 oc0 SafeB g HM) (Ple_trans _ _ _ Hgn Hn)) as Hge.
    destruct (spawn_full lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ mdl bsc Ptrofs.zero w t m' vr
                Rm Fm Nd Gm Glm Lw (proj2 W13) W4 W5 W10 (fun _ => conj Au Hge) Hev)
      as (m1 & rs1 & k & fs1 & Tk & Hk & Ev & R1 & F1 & G1 & U & HF).
    (* the running slot is listed, and not in ring 12 *)
    assert (Hin : In kc (concat rs)) by exact (HXr g la rs HX Hl (OW.ow_rings _ _ _ _ _ _ _ _ _ _ _ _ C)).
    assert (R12 : ~ In (v_s st0) ObjCensus.live12 -> ~ In kc (nth 12%nat rs [])).
    { intros N12 H. destruct (OW.ow_dry12 _ _ _ _ _ _ _ _ _ _ _ _ C kc H) as (id & b & o & Hid & Hs & L).
      destruct HVg as ((b' & Hb' & L') & _). rewrite L' in L. injection L as Eb _. subst b'.
      assert (E : v_s st0 = id) by exact (Genv.genv_vars_inj _ _ _ Hb' Hs). rewrite E in N12. exact (N12 Hid). }
    assert (Nk : k <> kc).
    { intros ->. destruct Tk as [(E & _) | (Ef & _ & (l & t0 & r0 & E & _))].
      - subst fs. exact (SpawnOw.old_ne rs fs1 kc Nd kc Hin eq_refl).
      - destruct Hne as [N12 | Hne]; [ | subst fs; exact (Hne fl Hf Fm) ].
        apply (R12 N12). rewrite E. left. reflexivity. }
    destruct (SR.cells_spawned m' pool k kp bsc _ Hkp (SR.sc_cells _ _ _) HF) as (Hsp & Hav).
    assert (Hcls : SpawnOw.child_at G pool g m' k c (Z.to_nat (ObjMake.bhv_list w))).
    { apply (SR.child_okf_at _ _ _ _ _ _ _ Hch). intros Ec j Hj _ L.
      rewrite (SR.cells_parent m' pool k kp bsc _ (SR.sc_cells _ _ _) HF) in L.
      pose proof (OW.slot_v_inj pool kp j Hkp Hj (SpawnOw.some_inj _ _ L)) as <-.
      destruct (Hfp Ec) as (-> & N1 & N2). destruct HVg as ((b' & Hb' & L') & _).
      split; unfold OW.runs, OW.ld32; rewrite OW.CM.load_eq, L'; unfold OW.sym_is;
        (match goal with |- context [Genv.find_symbol _ ?y] => destruct (Genv.find_symbol G y) as [x |] eqn:Ex end; [ | reflexivity ]);
        (destruct (Pos.eqb b' x) eqn:Eb; [ | reflexivity ]); apply Pos.eqb_eq in Eb; subst x; exfalso;
        [ exact (N1 (Genv.genv_vars_inj _ _ _ Hb' Ex)) | exact (N2 (Genv.genv_vars_inj _ _ _ Hb' Ex)) ]. }
    assert (Hws2 : SR.ws_ok2 SR.ws2 = true) by (vm_compute; reflexivity).
    assert (U' : Mem.unchanged_on (SR.KW lp pool la fl bpg SR.ws2 k) m1 m').
    { apply (Mem.unchanged_on_implies _ _ _ _ U). intros b z (A1 & A2 & _) _. exact (conj A1 A2). }
    assert (Hsc : exists b o, BhvStep.scr_b lp b /\ Mem.load Mint32 m bcc 0 = Some (Vptr b o)).
    { destruct HV as ((bs & Hbs & Lcur) & _). exists bs, (Ptrofs.repr (4 * Z.of_nat (v_i st))).
      split; [ exact (BhvStep.scr_b_st lp st bs Hst Hbs) | exact Lcur ]. }
    assert (HN : forall S : block -> Prop, (forall x b, mem_id x SpawnBodies.sb_gs = true -> Genv.find_symbol G x = Some b -> S b) ->
              (forall b, BhvStep.scr_b lp b -> S b) -> SpawnNv.RC lp S m -> SpawnNv.NI S m m').
    { intros S HS HSs HRC.
      destruct (linkorder_resolves_funct lp _ _ _ (linked12_LO_object_helpers lp H12) ObjDroplet.dm_so) as (bf & Sf & Ff).
      refine (proj1 (SpawnNv.s2_spawn lp H12 S HS bf _ Sf Ff m m _ t m' vr Hev _ HRC (SpawnNv.NI_refl S m))).
      constructor; [ | constructor; [ | constructor; [ | constructor ] ] ]; intros b o E; try discriminate E; injection E as <- _.
      - apply (proj2 (proj1 HRC) go Ptrofs.zero pool (Ptrofs.repr oc)); [ | exact Hcu ].
        exact (HS BS._gCurrentObject go ltac:(vm_compute; reflexivity) Hgo).
      - apply HSs. exists c. exact (conj Hcv Hbsc). }
    destruct (SR.took_ghost lp H12 bm Hbm_sym bc0 oc0 SafeB Hbc_sym HSafeB_scr HSafeB_gs pool bcc la fl bpg kc
                Hp Hbcc Hl Hf Hb Hkc SR.ws2 SpawnPc.ws2_ok Hws2 (or_introl eq_refl) ltac:(vm_compute; reflexivity)
                g m m1 m' HP (Ple_trans _ _ _ Hgn Hn) Ug NV Hsc HN
                rs fs rs1 k fs1 (Z.to_nat (ObjMake.bhv_list w)) c bsc Tk U' Rm Fm Nk Hk ltac:(change OW.NLIST with 13%nat; lia) Hcls Hbsc
                (fun E => Fr m la fl rs k fs1 HJ Hl Hf Rm (eq_trans Fm (f_equal Some E))) R1 F1 G1 Hsp Hav)
      as (g1 & HP1 & En & U1 & NV1 & Uw & KX).
    pose proof (FullPool.took_unch lp pool la fl bpg m rs fs m1 rs1 k fs1 Tk) as U0.
    assert (Uc : Mem.unchanged_on (fun b z => ObjAlloc.AKEEP pool la fl bpg b z /\ ObjCreate.KP pool (k * OW.OSZ) b z
                   /\ ~ LsContract.gblk G UnloadObj.ws_u b) m m').
    { refine (Mem.unchanged_on_trans _ _ _ _ (Mem.unchanged_on_implies _ _ _ _ U0 _) (Mem.unchanged_on_implies _ _ _ _ U _));
        intros b z (A1 & A2 & A4) _; [ exact (conj A1 (conj A2 A4)) | exact (conj A1 A2) ]. }
    (* cells of another slot *)
    assert (LE : forall ch j d, 0 <= j < OW.NSLOT -> j <> k -> 460 <= d -> d + size_chunk ch <= 524 ->
              Mem.load ch m' pool (j * OW.OSZ + d) = Mem.load ch m pool (j * OW.OSZ + d)).
    { intros ch j d Hj Njk D1 D2.
      assert (Vp : Mem.valid_block m pool) by exact (Plt_Ple_trans _ _ _ (VS _ _ Hp) (Ple_trans _ _ _ Hgn Hn)).
      apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ Uc Vp). intros i Hi.
      split; [ split | split ].
      - intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (NE _ _ _ _ Hp Hb eq_refl K) ]. unfold OW.G_PREV, OW.G_CHILD, OW.OSZ in *. lia.
      - intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (NE _ _ _ _ Hp Hl eq_refl K) | exact (NE _ _ _ _ Hp Hf eq_refl K) ].
        unfold OW.O_NEXT, OW.O_PREV, OW.OSZ in *. lia.
      - unfold ObjCreate.KP. unfold OW.OSZ in *. right. lia.
      - exact (UnloadObj.gblk_not G UnloadObj.ws_u _ pool Hp ltac:(vm_compute; reflexivity)). }
    assert (LS : forall ch j d v, 0 <= j < OW.NSLOT -> j <> k -> 460 <= d -> d + size_chunk ch <= 524 ->
              Mem.load ch m pool (j * OW.OSZ + d) = Some v -> Mem.load ch m' pool (j * OW.OSZ + d) = Some v)
      by (intros ch j d v Hj Njk D1 D2 L; rewrite (LE ch j d Hj Njk D1 D2); exact L).
    assert (LG : forall id x ch z v, Genv.find_symbol G id = Some x -> x <> pool -> x <> la -> x <> fl -> x <> bpg ->
              ~ LsContract.gblk G UnloadObj.ws_u x -> Mem.load ch m x z = Some v -> Mem.load ch m' x z = Some v).
    { intros id x ch z v Hs N1 N2 N3 N4 N5 L. apply (Mem.load_unchanged_on _ _ _ _ _ _ _ Uc); [ | exact L ]. intros i _.
      split; [ split | split; [ left; exact N1 | exact N5 ] ].
      - intros [(K & _) | (K & _)]; [ exact (N1 K) | exact (N4 K) ].
      - intros [(K & _) | [K | K]]; [ exact (N1 K) | exact (N2 K) | exact (N3 K) ]. }
    assert (Len : (Z.to_nat (ObjMake.bhv_list w) < List.length rs1)%nat).
    { pose proof (proj1 (proj1 (ObjRing.rings_iff pool m la rs (NE _ _ _ _ Hp Hl eq_refl)) Rm)) as E.
      assert (E1 : List.length rs1 = OW.NLIST).
      { destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & _ & -> & _))]; [ exact E | rewrite ObjRing.upd_length; exact E ]. }
      rewrite E1. change OW.NLIST with 13%nat. lia. }
    split.
    - split; [ exact (Ple_trans _ _ _ Hn (Mem.unchanged_on_nextblock _ _ _ Uc)) | split; [ | split ] ].
      + unfold BhvStep.cur in *.
        apply (LG _ go _ _ _ Hgo (NE _ _ _ _ Hgo Hp eq_refl) (NE _ _ _ _ Hgo Hl eq_refl) (NE _ _ _ _ Hgo Hf eq_refl) (NE _ _ _ _ Hgo Hb eq_refl)
                 (UnloadObj.gblk_not G UnloadObj.ws_u _ go Hgo ltac:(vm_compute; reflexivity)) Hcu).
      + destruct HV as ((b & Hbb & L) & L2 & K). split; [ | split ].
        * exists b. split; [ exact Hbb | ].
          apply (LG _ bcc _ _ _ Hbcc (NE _ _ _ _ Hbcc Hp eq_refl) (NE _ _ _ _ Hbcc Hl eq_refl) (NE _ _ _ _ Hbcc Hf eq_refl)
                   (NE _ _ _ _ Hbcc Hb eq_refl) (UnloadObj.gblk_not G UnloadObj.ws_u _ bcc Hbcc ltac:(vm_compute; reflexivity)) L).
        * apply (LS Mint32 kc OW.O_SIDX _ Hkc (fun E => Nk (eq_sym E))); [ .. | exact L2 ]; unfold OW.O_SIDX; cbn [size_chunk]; lia.
        * intros n f Hfn. specialize (K n f Hfn).
          pose proof (PollKeep.vm_depth st Hst) as D. pose proof (proj1 (nth_error_Some (v_k st) n) ltac:(rewrite Hfn; discriminate)) as D1.
          assert (Ez : Mem.load Mint32 m' pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))
                       = Mem.load Mint32 m pool (oc + OW.O_STK + 4 * (Z.of_nat (List.length (v_k st)) - 1 - Z.of_nat n))).
          { rewrite <- !Z.add_assoc. apply (LE Mint32 kc _ Hkc (fun E => Nk (eq_sym E))); unfold OW.O_STK; cbn [size_chunk]; lia. }
          rewrite Ez. exact K.
      + exists g1. split; [ | split; [ rewrite En; exact Hgn | exact (conj U1 NV1) ] ].
        split; [ exact HP1 | split; [ | exact (KX X HXs HX) ] ].
        apply (HVo g g1); [ | exact HVg ].
        apply (Mem.unchanged_on_implies _ _ _ _ Uw). intros b o (E & R) _. split; [ exact E | ]. unfold OW.O_CMD in R. lia.
    - exists k. split; [ exact Ev | split; [ | split; [ | exact (proj1 Hsp) ] ] ].
      + split; [ exact Hk | split; [ exact Nk | split ] ].
        * exists c, bsc. destruct Hsp as (L1 & L2 & _). exact (conj Kid (conj Hbsc (conj L1 L2))).
        * intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
          apply (in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
      + intros j (Hj & Njc & (c' & b' & Lc & Sc & L1 & L2) & Rj).
        destruct (Z.eq_dec j k) as [-> | Njk].
        * split; [ exact Hk | split; [ exact Nk | split ] ].
          -- exists c, bsc. destruct Hsp as (K1 & K2 & _). exact (conj Kid (conj Hbsc (conj K1 K2))).
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             apply (in_upd_new rs1 _ _ k Len). apply in_or_app. right. left. reflexivity.
        * split; [ exact Hj | split; [ exact Njc | split ] ].
          -- exists c', b'. split; [ exact Lc | split; [ exact Sc | split ] ];
               (apply LS; [ exact Hj | exact Njk | .. | first [ exact L1 | exact L2 ] ]); unfold OW.O_CMD, OW.O_SIDX; cbn [size_chunk]; lia.
          -- intros la' rs' Sl R. rewrite Hl in Sl. injection Sl as <-. rewrite R1 in R. injection R as <-.
             pose proof (Rj la rs Hl Rm) as I.
             apply in_upd; [ | intros I'; apply in_or_app; left; exact I' ].
             destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & E12 & -> & _))]; [ exact I | ].
             apply in_upd; [ exact I | ]. intros I'. rewrite E12 in I'. destruct I' as [E | I']; [ exfalso; exact (Njk (eq_sym E)) | exact I' ].
  Qed.
  Theorem spawn_step_f : forall m kp mdl c bsc t m' vr, noev m -> JS m -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> kidc c = true ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    JS m' /\ exists k, vr = OW.slot_v pool k /\ CH k m' /\ forall j, CH j m -> CH j m'.
  Proof.
    clear N12. intros m kp mdl c bsc t m' vr Hne HJ Hkp Hbsc Kid. destruct (kidc_kidf c Kid) as (Kf & Nf).
    intros Hev. destruct (spawn_step_g m kp mdl c bsc t m' vr Hne HJ Hkp Hbsc Kf (fun E => False_ind _ (Nf E)) Hev) as (J' & kn & E & C & M & _).
    exact (conj J' (ex_intro _ kn (conj E (conj C M)))).
  Qed.
  Theorem spawn_step : forall m kp mdl c bsc t m' vr, JS m -> 0 <= kp < OW.NSLOT ->
    Genv.find_symbol G c = Some bsc -> kidc c = true ->
    eval_funcall function_entry2 G m (Internal OH.f_spawn_object)
      [Vptr pool (Ptrofs.repr (kp * OW.OSZ)); Vint mdl; Vptr bsc Ptrofs.zero] t m' vr ->
    JS m' /\ exists k, vr = OW.slot_v pool k /\ CH k m' /\ forall j, CH j m -> CH j m'.
  Proof. intros m kp mdl c bsc t m' vr. exact (spawn_step_f m kp mdl c bsc t m' vr (or_introl N12)). Qed.
End STEP.
