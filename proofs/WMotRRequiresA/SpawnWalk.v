(* ======================================================================= *)
(* SpawnWalk.v -- LinkWalk's walk for bodies that SPAWN, keeping more:       *)
(*   Q     a set of tracked slots, each on a list other than 12: no spawn    *)
(*         hands one out (free slot, or list 12's head when the pool is      *)
(*         full), no store reaches one                                       *)
(*   W     ranges of the RUNNING slot's cells that must stay; [] asks        *)
(*         nothing.  Then a "fresh" pointer is never the running slot        *)
(*         A red coin of ring 6 is one (j_c)                                 *)
(*   R9, R4  the lists of the surface objects and of the buddies: no walked  *)
(*         body spawns into them (j_9; 4, 5 and 10 are LinkWalk's)           *)
(*   WInv, WRel   LinkWalk.LInv / LRel with those, and ListRel.LSR (which   *)
(*                script a ring holds)                                       *)
(*   spawn_w      spawn_object_at_origin keeps both                          *)
(*   w_fun_ok     so does every body the check w_fun accepts                 *)
(*   c_fun_ok     and one with a clear of raw word 22 (or a store of prevObj) *)
(*                through his parentObj or gMarioObject (OPT: both slots);   *)
(*                Q's slots keep all but those two cells (Dq)                *)
(* The walk is LinkWalk's, line by line; its checks are LinkWalk's with a    *)
(* conjunct.  To be merged into it when the natives' work there rests.       *)
(*   blk's third form: cur_obj_nearest_object_with_behavior (NearAny.near6), *)
(*                then tl_chk through the slot or NULL it returned           *)
(*   SKeep   (off by default) SlotGfx.SG's first three clauses, every slot *)
(*   np    "u = nearest(script); if (u) o->parentObj = u; else ..": LRel0    *)
(*                leaves the running slot's parentObj out, OPT says what it  *)
(*                holds; a first-layer body keeps it (SpawnHold.lof_par)     *)
(* ======================================================================= *)
From Coq Require Import ZArith List Lia Bool Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Events Memory
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep Linking.
From SM64.Generated Require behavior_actions object_helpers object_list_processor area math_util behavior_data behavior_script surface_load mario level_update memory buffers.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve FpuFloor.
From SM64.Proofs Require MtxfBody ObjHelpersBodies PrintBodies MathGeomGated CensusV2 SpawnBodies.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjAlloc ObjCreate ObjMake ObjOrigin ObjRing FullPool UnloadObj UnloadOw SpawnOw
  FfWorld AudioInv LsContract BhvVM SpawnNv TailFoot.
From SM64.Proofs.WMotRRequiresA Require Import TabDef LinkWalk.
From SM64.Proofs.WMotRRequiresA Require RenderAnim WpKit SpawnShc.
From SM64.Proofs.WMotRRequiresA Require ListRel LidReal BuddyCalls BuddyNear NearAny.
Import ListNotations.
Local Open Scope Z_scope.
Module OW := ObjWorld.
Module BO := behavior_actions.
Module OLP := object_list_processor.

(* ---- 1. the check ---- *)
(* what the nearest-object search is asked for: scripts of list 6, whose first word is a cell of WInv (NWP) *)
Definition NEAR : ident := object_helpers._cur_obj_nearest_object_with_behavior.
(* RCS runs on no slot of WMotR, so no clause of obj_w reads it: PIN says its first word *)
Definition RCS : ident := behavior_data._bhvBowserCourseRedCoinStar.
Definition nset : list ident := [RCS; behavior_data._bhvHidden1UpInPole; behavior_data._bhvHiddenRedCoinStar; behavior_data._bhvRedCoin].
Lemma nset_ok : forallb (fun s => (Pos.eqb s RCS || existsb (Pos.eqb s) (map BhvVM.v_s BhvVM.vm_tab)) && negb (mem_i s skipl) && nxi s
  && match BhvVM.words s with Init_int32 w :: _ => Int.eq w (Int.repr 393216) | _ => false end) nset = true.
Proof. vm_compute. reflexivity. Qed.
(* byte 108 (prevObj) of a tracked slot: true, kept, and no body of the second layer may store one; false, as the flame's native needs *)
Definition PKeep : Type := bool.
Existing Class PKeep.
Global Instance pk_on : PKeep | 100 := true.
(* Some L: every slot's children stay NULL and its sharedChild NULL or a gLoadedGraphNodes entry of an id of L (SGL, SKP), list 12 and the free
   slots too.  A model argument is then of kind KMat: a constant of L, or the caller's own KMat parameter (w_fun checks the body once per id) *)
Definition SKeep : Type := option (list Z).
Existing Class SKeep.
Global Instance sk_off : SKeep | 100 := None.
Definition XS {SK : SKeep} : list (Z * Z) := match SK with None => [] | Some _ => [(20, 24)] end.
Definition sk_on {SK : SKeep} : bool := match SK with None => false | Some _ => true end.
Definition mdk {SK : SKeep} : ak := match SK with None => any | Some _ => AK KMat end.
Fixpoint exps_l (L : list Z) (ks : list ak) : list (list ak) :=
  match ks with
  | [] => [[]]
  | AK KMat :: r => flat_map (fun z => map (cons (AI (Int.repr z))) (exps_l L r)) L
  | k :: r => map (cons k) (exps_l L r)
  end.
Definition exps {SK : SKeep} (ks : list ak) : list (list ak) := match SK with None => [ks] | Some L => exps_l L ks end.
Definition wx (W : list (Z * Z)) : bool := match W with [] => false | _ => true end.
Section CHK.
  Context {SK : SKeep}.
  Variable W : list (Z * Z).
  Variable bs : list ident.
  Variable ce : composite_env.
  Variable tab : atab.
  Variable rft : list ident.
  Variables (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident).
  Definition fsh (a : expr) : bool := negb (wx W) || selfv (fst sf) a.
  (* a matrix argument with W: in a fresh slot *)
  Definition am_ok (a : expr) : bool :=
    match pad ce (fst sf) a with Some d => (0 <=? d) && (d + 64 <=? OSZ) && negb (hits XL d 64) | None => false end.
  Definition ams (ts : list ident) (a : expr) : bool := match pad ce ts a with Some d => negb (hits XS d 64) | None => true end.
  Definition mdl_ok (ty : type) (a : expr) : bool :=
    match SK, cint a with
    | Some L, Some k => match typeof a with Tint _ _ _ => true | _ => false end && int_to ty k && existsb (fun z => (0 <=? z) && (z <? 256) && Int.eq k (Int.repr z)) L
    | _, _ => false
    end.
  Definition w_ak (k : ak) (ty : type) (a : expr) : bool :=
    match k with
    | AK KMat => mdl_ok ty a
    | _ => ak_ok bs ce ss sn sf sb lv k ty a && match k with AK KFresh => fsh a | AM => (negb (wx W) || am_ok a) && ams (ss ++ fst sf) a && ams (fst sf) a | _ => true end
    end.
  Fixpoint w_args (ks : list ak) (tys : list type) (al : list expr) : bool :=
    match ks, tys, al with
    | [], [], [] => true
    | k :: ks', ty :: tys', a :: al' => w_ak k ty a && w_args ks' tys' al'
    | _, _, _ => false
    end.
  Definition w_set (id : ident) (a : expr) : bool := l_set ss sn sf sb kc lv id a && (negb (mem_i id (fst sf)) || fsh (sub kc a)).
  Definition w_store (l r : expr) : bool :=
    l_store ce ss sn sf kc lv l r && own_ok W ce ss (sub kc l) && (negb (wx W) || negb (cel_store (snd sf) (sub kc l)))
    && (own_ok XS ce ss (sub kc l) && own_ok XS ce (fst sf) (sub kc l) && (negb sk_on || negb (cel_store (snd sf) (sub kc l)))).
  Definition w_call (optid : option ident) (a : expr) (al : list expr) : bool :=
    match a with
    | Evar f (Tfunction tys _ _) =>
        negb (mem_i f lv) &&
        match a_find f tab with Some ks => w_args ks tys (map (sub kc) al) | None => false end
        && match optid with Some t => (negb (mem_i t (fst sf)) || mem_i f rft) && negb (mem_i t (snd sf)) | None => true end
    | _ => false
    end
    && match optid with Some t => l_free sb kc t && negb (mem_i t ss) && negb (mem_i t sn) | None => true end.
  Definition w_ret (rf : bool) (a : expr) : bool := l_ret ss sf kc rf a && (negb rf || fsh (sub kc a)).
  Definition w_chk (rf : bool) (s : statement) : bool := SpawnBodies.sw_chk w_set w_store w_call (w_ret rf) s.
End CHK.
Definition w_fun0 {SK : SKeep} (W : list (Z * Z)) (bs : list ident) (ce : composite_env) (tab : atab) (rft : list ident) (rf : bool) (ks : list ak) (f : Clight.function) : bool :=
  let sk := map proj ks in
  let ps := map fst (fn_params f) in
  let '(ss, sn) := sets_of XA4 sk f in
  let sf := (fresh_of rft (if wx W then [] else ss) sk f, kind_params KCel ps sk) in
  let sb := map fst (sel is_ab ps ks) in
  let kc := sel is_ai ps ks in
  w_chk W bs ce tab rft ss sn sf sb kc (map fst (fn_vars f)) rf (fn_body f)
  && params_ok ss sn sf ps sk && l_params sb kc ps ks
  && forallb (fun t => l_free sb kc (fst t)) (fn_temps f).
Definition w_fun {SK : SKeep} (W : list (Z * Z)) (bs : list ident) (ce : composite_env) (tab : atab) (rft : list ident) (rf : bool) (ks : list ak) (f : Clight.function) : bool :=
  forallb (fun k => w_fun0 W bs ce tab rft rf k f) (exps ks).
(* a clear of the particle flags: a temp loaded from gMarioObject, or from the running slot's parentObj, then
   sets, then one store to raw word 22 (224..228), raw word 27 (244..248) or prevObj (108..112) of the slot it names *)
Section CCHK.
  Context {PK : PKeep} {SK : SKeep}.
  Variable bs : list ident.
  Variable ce : composite_env.
  Variable tab : atab.
  Variable rft : list ident.
  Variables (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident).
  Notation wc := (w_chk [] bs ce tab rft ss sn sf sb kc lv false).
  Definition m32 (ty : type) : bool := match access_mode ty with By_value Mint32 => true | _ => false end.
  Fixpoint tl_chk (a : ident) (s : statement) : bool :=
    match s with
    | Ssequence (Sset x r as s1) s2 => negb (Pos.eqb x a) && wc s1 && tl_chk a s2
    | Sassign l _ => m32 (typeof l) && match lad ce [a] l with Some d => (negb PK && (d =? 108)) || (d =? 224) || (d =? 244) | None => false end
    | _ => false
    end.
  (* gMarioState->numLives := ..., a loaded from gMarioState *)
  Fixpoint tm_chk (a : ident) (s : statement) : bool :=
    match s with
    | Ssequence (Sset x r as s1) s2 => negb (Pos.eqb x a) && wc s1 && tm_chk a s2
    | Sassign (Efield (Ederef (Etempvar b (Tpointer (Tstruct S1 (mk_attr false None)) (mk_attr false None))) (Tstruct S2 (mk_attr false None))) f ty) _ =>
        Pos.eqb b a && Pos.eqb S1 S2 && match access_mode ty with By_value Mint8signed => true | _ => false end && RenderAnim.fo_ok ce S2 f 173
    | _ => false
    end.
  Definition blk (s : statement) : bool :=
    match s with
    | Ssequence (Sset a (Evar g ty) as s1) s2 => m32 ty && negb (mem_i g lv) && wc s1 &&
        ((Pos.eqb g OLP._gMarioObject && tl_chk a s2) || (Pos.eqb g mario._gMarioState && tm_chk a s2)
         || (Pos.eqb g OLP._gCurrentObject && match s2 with
             | Ssequence (Sset b (Efield _ _ _ as l) as s3) s4 => m32 (typeof l) && wc s3 && match lad ce [a] l with Some d => d =? 104 | None => false end && tl_chk b s4
             | _ => false end))
    | _ => false
    end.
  (* t = nearest(script); h = t; if (h ...) { ... h->raw = ... }; rest *)
  Definition fr_t (t : ident) : bool := l_free sb kc t && negb (mem_i t ss) && negb (mem_i t sn) && negb (mem_i t (fst sf)) && negb (mem_i t (snd sf)).
  Definition nr (s : statement) : bool :=
    match s with
    | Ssequence (Ssequence (Scall (Some t) (Evar f (Tfunction tys _ _)) al) (Sset h (Etempvar t' _))) (Ssequence (Sifthenelse _ a Sskip) r) =>
        Pos.eqb f NEAR && negb (mem_i f lv) && existsb (fun g => w_args [] bs ce ss sn sf sb lv [AG g] tys (map (sub kc) al)) nset
        && Pos.eqb t t' && fr_t t && fr_t h && tl_chk h a && wc r
    | _ => false
    end.
  (* t = nearest(script); u = t; h = u; if (u) o->parentObj = h; else <the same for another script, or o->parentObj = NULL> *)
  Definition src (h : ident) (r : expr) : bool := match r with Etempvar h' _ => Pos.eqb h' h | Ecast (Econst_int _ _) _ => true | _ => false end.
  Definition pst (h : ident) (s : statement) : bool :=
    match s with
    | Ssequence (Sset x _ as s1) (Sassign l r) => negb (Pos.eqb x h) && wc s1 && m32 (typeof l) && match lad ce ss l with Some d => d =? 104 | None => false end && src h r
    | _ => false
    end.
  Definition nc (s : statement) (h : ident) : bool :=
    match s with
    | Ssequence (Ssequence (Scall (Some t) (Evar f (Tfunction tys _ _)) al) (Sset u (Ecast (Etempvar t' _) (Tpointer _ _)))) (Sset h' (Etempvar u' _)) =>
        Pos.eqb f NEAR && negb (mem_i f lv) && existsb (fun g => w_args [] bs ce ss sn sf sb lv [AG g] tys (map (sub kc) al)) nset
        && Pos.eqb t t' && Pos.eqb u u' && Pos.eqb h' h && fr_t t && fr_t u && fr_t h'
    | _ => false
    end.
  Definition nch (s : statement) : ident := match s with Ssequence _ (Sset h _) => h | _ => 1%positive end.
  Fixpoint np (s : statement) : bool :=
    match s with Ssequence c (Sifthenelse _ a b) => nc c (nch c) && pst (nch c) a && (pst (nch c) b || np b) | _ => false end.
  Fixpoint c_chk (s : statement) : bool :=
    wc s || (blk s || (nr s || np s)) || match s with Ssequence a b => c_chk a && c_chk b | Sifthenelse _ a b => c_chk a && c_chk b | _ => false end.
End CCHK.
Definition c_fun {PK : PKeep} {SK : SKeep} (bs : list ident) (ce : composite_env) (tab : atab) (rft : list ident) (ks : list ak) (f : Clight.function) : bool :=
  let sk := map proj ks in
  let ps := map fst (fn_params f) in
  let '(ss, sn) := sets_of XA4 sk f in
  let sf := (fresh_of rft ss sk f, kind_params KCel ps sk) in
  let sb := map fst (sel is_ab ps ks) in
  let kc := sel is_ai ps ks in
  c_chk bs ce tab rft ss sn sf sb kc (map fst (fn_vars f)) (fn_body f)
  && params_ok ss sn sf ps sk && l_params sb kc ps ks
  && forallb (fun t => l_free sb kc (fst t)) (fn_temps f).
Lemma bset9 : forallb (fun s => match BhvVM.words s with Init_int32 w :: _ => negb (ObjMake.bhv_list w =? 9) | _ => false end) bset = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- 2. soundness ---- *)
Section SOUND.
  Context {LM : RLim} {PK : PKeep} {SK : SKeep}.
  Variable lp : Clight.program.
  Hypothesis H12 : linked12 lp.
  Hypothesis Hsq : sqrtf_spec.
  Notation G := (lp_ge lp).
  Variables pool gB la fl bpg gol : block.
  Hypothesis Hp : Genv.find_symbol G OLP._gObjectPool = Some pool.
  Hypothesis HgB : Genv.find_symbol G OLP._gCurrentObject = Some gB.
  Hypothesis Hl : Genv.find_symbol G OLP._gObjectListArray = Some la.
  Hypothesis Hf : Genv.find_symbol G OLP._gFreeObjectList = Some fl.
  Hypothesis Hb : Genv.find_symbol G area._gObjParentGraphNode = Some bpg.
  Hypothesis Hgl : Genv.find_symbol G OLP._gObjectLists = Some gol.
  Variable k0 : Z.
  Hypothesis Hk0 : 0 <= k0 < OW.NSLOT.
  Notation oc := (Ptrofs.repr (k0 * OW.OSZ)).
  Variable nb0 : block.
  Hypothesis Hnb0 : Ple (Genv.genv_next G) nb0.
  Notation NB := nb0.
  Notation PB' := (PB XA4 G NB pool gB).
  Notation TI' := (TI XA4 G NB pool gB oc).
  Notation EI' := (EI XA4 G NB pool gB).
  Notation CVv' := (CVv XA4 XL G NB pool gB oc OSZ).
  Notation LInv0 := (LInv lp pool gB la fl gol k0 nb0).
  Notation LRelF := (LRel lp pool k0 nb0).
  (* LinkWalk.LRel but the cells LinkWalk.xcs *)
  (* and his parentObj: the red coin's init sets it *)
  Definition PAR (b : block) (z : Z) : Prop := b = pool /\ k0 * OW.OSZ + 104 <= z < k0 * OW.OSZ + 108.
  Definition LRel0 (m m' : mem) : Prop := Mem.unchanged_on (fun b z => (GK lp nb0 b z \/ RSC pool k0 b z) /\ ~ xcb G b z /\ ~ PAR b z) m m'.
  Lemma lx_of : forall m m', LRelF m m' -> LRel0 m m'.
  Proof. intros m m' R. exact (Mem.unchanged_on_implies _ _ _ _ R (fun b z Hz _ => proj1 Hz)). Qed.
  Lemma lx_refl : forall m, LRel0 m m. Proof. intros m. apply Mem.unchanged_on_refl. Qed.
  Lemma lx_trans : forall m1 m2 m3, LRel0 m1 m2 -> LRel0 m2 m3 -> LRel0 m1 m3.
  Proof. intros m1 m2 m3 A B. exact (Mem.unchanged_on_trans _ _ _ _ A B). Qed.
  Lemma x_ld : forall ch m m' g b z, Ple nb0 (Mem.nextblock m) -> LRel0 m m' -> Genv.find_symbol G g = Some b -> mem_i g skipl = false -> nxi g = true ->
    Mem.load ch m' b z = Mem.load ch m b z.
  Proof.
    intros ch m m' g b z N U S E1 E2. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid lp nb0 Hnb0 _ _ _ N S)).
    intros i Hi. split; [ left; exact (gk_glob lp nb0 Hnb0 g b i S E1) | split; [ exact (nx_ok G g b _ _ S (nxi_ok _ _ _ E2) i Hi) | ] ].
    intros (E & _). subst b. pose proof (Genv.genv_vars_inj G _ _ S Hp) as X. subst g. vm_compute in E1. discriminate E1.
  Qed.
  Lemma x_pool : forall z, ~ xcb G pool z.
  Proof. intros z. exact (nx_ok G POOL pool z (z + 1) Hp eq_refl z ltac:(lia)). Qed.
  Notation DFP0 := (DFP lp pool gB nb0).
  Notation BV' := (BV lp).
  Variable Q : Z -> Prop.
  Variable W : list (Z * Z).
  Variables R9 R4 : list Z.
  Hypothesis HQ : ~ Q k0.
  Hypothesis HW : forallb (fun r => ((16 <=? fst r) && (snd r <=? 96)) || ((104 <=? fst r) && (snd r <=? 608))) W = true.

  Definition Dt (d : Z) : Prop := 16 <= d < 96 \/ 104 <= d < 608.
  Definition SLW (o : ptrofs) : Prop := exists j, 0 <= j < OW.NSLOT /\ o = Ptrofs.repr (j * OW.OSZ) /\ ~ Q j /\ (wx W = true -> j <> k0).
  Definition slotw (v : val) : Prop := forall b o, v = Vptr b o -> b = pool /\ SLW o.
  (* the tracked cells *)
  (* of a tracked slot: prevObj only if PK (Mario's: the flame writes it), not raw words 22 and 27 (what a native writes in his parent or in Mario) *)
  Definition Dq (d : Z) : Prop := 16 <= d < 96 \/ 104 <= d < 108 \/ (PK = true /\ 108 <= d < 112) \/ 112 <= d < 224 \/ 228 <= d < 244 \/ 248 <= d < 608.
  Lemma dq_t : forall d, Dq d -> Dt d.
  Proof. unfold Dq, Dt. intros. lia. Qed.
  Definition QCt (z : Z) : Prop := exists j d, Q j /\ 0 <= j < OW.NSLOT /\ Dq d /\ z = j * OW.OSZ + d.
  Definition QCw (z : Z) : Prop := exists r, In r W /\ k0 * OW.OSZ + fst r <= z < k0 * OW.OSZ + snd r.
  Definition QC (b : block) (z : Z) : Prop := b = pool /\ (QCt z \/ QCw z).
  (* every slot's sharedChild, with SK *)
  Definition SC (b : block) (z : Z) : Prop := (exists L, SK = Some L) /\ b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * OW.OSZ + 20 <= z < j * OW.OSZ + 24.
  Definition DFX (b : block) (z : Z) : Prop := DFP0 b z \/ QC b z \/ SC b z.
  Notation DFW := (Mem.unchanged_on DFX).
  Notation LSR := (ListRel.LSR G k0).
  Definition WRel (m m' : mem) : Prop := LRel0 m m' /\ Mem.unchanged_on QC m m' /\ LSR m m'.
  Definition RQ (rs : list (list Z)) : Prop := nth 9 rs [] = R9 /\ nth 4 rs [] = R4 /\
    forall j, Q j -> 0 <= j < OW.NSLOT /\ exists i, (i < 12)%nat /\ In j (nth i rs []).
  (* his parentObj, when a pointer, and gMarioObject are slots: what a clear of the particle flags writes through *)
  (* and his `behavior' names a live script (BEGIN reads it; a coin sets it, SetBhv) *)
  Definition OPT (m : mem) : Prop :=
    (forall b o, Mem.load Mint32 m pool (k0 * OW.OSZ + 104) = Some (Vptr b o) -> exists j, 0 <= j < OW.NSLOT /\ Vptr b o = OW.slot_v pool j)
    /\ (forall g b o, Genv.find_symbol G OLP._gMarioObject = Some g -> Mem.load Mint32 m g 0 = Some (Vptr b o) -> exists j, 0 <= j < OW.NSLOT /\ Vptr b o = OW.slot_v pool j)
    /\ OW.bhv_at G pool m k0.
  (* the display-list pool's end points into the pool (BuddyEnv.be_gfx) *)
  Definition GFP (m : mem) : Prop := forall bpe bg, Genv.find_symbol G memory._gGfxPoolEnd = Some bpe -> Genv.find_symbol G buffers._gGfxPools = Some bg ->
    exists o, Mem.load Mint32 m bpe 0 = Some (Vptr bg o).
  (* gMarioState is &gMarioStates[0] (BuddyEnv.be_ptr) *)
  Definition PIN (m : mem) : Prop := (forall bp bs, Genv.find_symbol G mario._gMarioState = Some bp -> Genv.find_symbol G level_update._gMarioStates = Some bs ->
    Mem.load Mint32 m bp 0 = Some (Vptr bs Ptrofs.zero))
    (* and the Bowser course coin star's script starts with BEGIN(OBJ_LIST_LEVEL) (BuddyEnv.be_rcs) *)
    /\ (forall b, Genv.find_symbol G RCS = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)))
    /\ GFP m.
  (* the first words of the scripts searched for *)
  Definition NWP (m : mem) : Prop := forall s b, In s nset -> Genv.find_symbol G s = Some b -> Mem.load Mint32 m b 0 = Some (Vint (Int.repr 393216)).
  Definition SGL (L : list Z) (m : mem) : Prop :=
    (exists ln tb, Genv.find_symbol G area._gLoadedGraphNodes = Some ln /\ Genv.find_symbol G area._D_8033A160 = Some tb /\ Mem.load Mint32 m ln 0 = Some (Vptr tb Ptrofs.zero))
    /\ (forall k, 0 <= k < OW.NSLOT -> Mem.load Mint32 m pool (k * OW.OSZ + 16) = Some (Vint Int.zero))
    /\ (forall k, 0 <= k < OW.NSLOT -> exists v, Mem.load Mint32 m pool (k * OW.OSZ + 20) = Some v /\
         (v = Vint Int.zero \/ exists tb z, Genv.find_symbol G area._D_8033A160 = Some tb /\ In z L /\ Mem.load Mint32 m tb (4 * z) = Some v)).
  Definition SKP (m : mem) : Prop := forall L, SK = Some L -> SGL L m.
  Record WInv (m : mem) : Prop := {
    j_l : LInv0 m;
    j_r : forall rs, OW.rings m pool la = Some rs -> RQ rs;
    j_9 : forall s b w, In s bset -> Genv.find_symbol G s = Some b -> Mem.load Mint32 m b 0 = Some (Vint w) -> ObjMake.bhv_list w <> 9;
    j_o : OPT m;
    j_m : PIN m;
    j_n : NWP m;
    j_c : ListRel.R6 G (ListRel.oth k0) Q m;
    j_s : SKP m }.
  Lemma w_nb : forall m, WInv m -> Ple NB (Mem.nextblock m).
  Proof. intros m H. exact (i_nb _ _ _ _ _ _ _ _ _ (j_l m H)). Qed.
  Lemma wrel_refl : forall m, WRel m m.
  Proof. intros m. split; [ apply lx_refl | split; [ apply Mem.unchanged_on_refl | apply ListRel.lsr_refl ] ]. Qed.
  Lemma wrel_trans : forall m1 m2 m3, WRel m1 m2 -> WRel m2 m3 -> WRel m1 m3.
  Proof. intros m1 m2 m3 (A & B & X) (C & D & Y). split; [ exact (lx_trans _ _ _ A C) | split; [ exact (Mem.unchanged_on_trans _ _ _ _ B D) | exact (ListRel.lsr_trans _ _ _ _ _ X Y) ] ]. Qed.
  Lemma qcw_d : forall z, QCw z -> exists d, Dt d /\ z = k0 * OW.OSZ + d.
  Proof.
    intros z (r & Ir & Hz). pose proof (proj1 (forallb_forall _ _) HW r Ir) as E. cbv beta in E. exists (z - k0 * OW.OSZ). split; [ | lia ].
    unfold Dt. apply orb_true_iff in E as [E | E]; apply andb_prop in E as [E1 E2]; apply Z.leb_le in E1, E2; lia.
  Qed.
  Lemma bset_nxi : forallb nxi (OLP._gMarioObject :: bset) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma j9_keep : forall m m', WInv m -> LRel0 m m' ->
    forall s b w, In s bset -> Genv.find_symbol G s = Some b -> Mem.load Mint32 m' b 0 = Some (Vint w) -> ObjMake.bhv_list w <> 9.
  Proof.
    intros m m' H R s b w Is Sb L. apply (j_9 m H s b w Is Sb). rewrite <- L. symmetry.
    refine (x_ld Mint32 m m' s b 0 (w_nb m H) R Sb _ (fb_in _ _ s bset_nxi (or_intror Is))). apply negb_true_iff. exact (fb_in _ _ s bset_skip Is).
  Qed.
  Lemma skip_ls : forallb (fun g => negb (mem_i g skipl)) (OLP._gMarioObject :: bset) = true.
  Proof. vm_compute. reflexivity. Qed.
  Lemma ls_glob : forall m m', WInv m -> LRel0 m m' -> forall g b v, g = OLP._gMarioObject \/ In g bset -> Genv.find_symbol G g = Some b ->
    Mem.load Mint32 m b 0 = Some v -> Mem.load Mint32 m' b 0 = Some v.
  Proof.
    intros m m' H R g b v I Sg L. rewrite <- L. refine (x_ld Mint32 m m' g b 0 (w_nb m H) R Sg _ (fb_in _ _ g bset_nxi _)); [ | destruct I as [-> | I]; [ left; reflexivity | right; exact I ] ].
    apply negb_true_iff. refine (fb_in _ _ g skip_ls _). destruct I as [-> | I]; [ left; reflexivity | right; exact I ].
  Qed.
  Definition PSL (m : mem) : Prop := forall b o, Mem.load Mint32 m pool (k0 * OW.OSZ + 104) = Some (Vptr b o) -> exists j, 0 <= j < OW.NSLOT /\ Vptr b o = OW.slot_v pool j.
  Lemma psl_l : forall m m', WInv m -> LRelF m m' -> PSL m'.
  Proof.
    intros m m' H R b o L. apply (proj1 (j_o m H)). rewrite <- L. symmetry. refine (r_ld_s lp pool Hp k0 nb0 Hnb0 Mint32 m m' 104 (w_nb m H) R _). cbn [size_chunk]. unfold RSL. cbn [In]. tauto.
  Qed.
  Lemma opt_keep : forall m m', WInv m -> LRel0 m m' -> PSL m' -> OW.bhv_at G pool m' k0 -> OPT m'.
  Proof.
    intros m m' H R KP KB. destruct (j_o m H) as (A & B & _). split; [ | split; [ | exact KB ] ].
    - exact KP.
    - intros g b o Sg L. apply (B g b o Sg). rewrite <- L. symmetry. refine (x_ld Mint32 m m' _ g 0 (w_nb m H) R Sg _ _); vm_compute; reflexivity.
  Qed.
  Lemma gfp_l : forall m m', WInv m -> LRelF m m' -> GFP m'.
  Proof.
    intros m m' H R bpe bg S1 S2. destruct (proj2 (proj2 (j_m m H)) bpe bg S1 S2) as (o & L). exists o. rewrite <- L.
    refine (r_ld lp pool k0 nb0 Hnb0 Mint32 m m' _ bpe 0 (w_nb m H) R S1 _). vm_compute. reflexivity.
  Qed.
  Lemma pin_keep : forall m m', WInv m -> LRel0 m m' -> GFP m' -> PIN m'.
  Proof.
    intros m m' H R KG. split; [ | split; [ | exact KG ] ].
    - intros bp bs Sb Ss. rewrite <- (proj1 (j_m m H) bp bs Sb Ss). refine (x_ld Mint32 m m' _ bp 0 (w_nb m H) R Sb _ _); vm_compute; reflexivity.
    - intros b Sb. rewrite <- (proj1 (proj2 (j_m m H)) b Sb). refine (x_ld Mint32 m m' _ b 0 (w_nb m H) R Sb _ _); vm_compute; reflexivity.
  Qed.
  Lemma nw_keep : forall m m', WInv m -> LRel0 m m' -> NWP m'.
  Proof.
    intros m m' H R s b Is Sb. rewrite <- (j_n m H s b Is Sb). pose proof (proj1 (forallb_forall _ _) nset_ok s Is) as Y. cbv beta in Y.
    apply andb_prop in Y as (Y & _). apply andb_prop in Y as (Y & Q3). apply andb_prop in Y as (_ & Q2). apply negb_true_iff in Q2.
    exact (x_ld Mint32 m m' s b 0 (w_nb m H) R Sb Q2 Q3).
  Qed.
  Lemma tab_keep : forall m m' g b z, g = area._gLoadedGraphNodes \/ g = area._D_8033A160 -> Genv.find_symbol G g = Some b -> WInv m -> LRel0 m m' ->
    Mem.load Mint32 m' b z = Mem.load Mint32 m b z.
  Proof. intros m m' g b z E S H R. apply (x_ld Mint32 m m' g b z (w_nb m H) R S); destruct E as [-> | ->]; vm_compute; reflexivity. Qed.
  Lemma skp_keep : forall m m', WInv m -> LRel0 m m' ->
    (forall j d, (exists L, SK = Some L) -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)) -> SKP m'.
  Proof.
    intros m m' H R K L E. destruct (j_s m H L E) as ((ln & tb & Sn & St & T) & C & N). split; [ | split ].
    - exists ln, tb. split; [ exact Sn | split; [ exact St | rewrite (tab_keep m m' _ ln 0 (or_introl eq_refl) Sn H R); exact T ] ].
    - intros k Hk. rewrite (K k 16 (ex_intro _ L E) Hk (or_introl eq_refl)). exact (C k Hk).
    - intros k Hk. destruct (N k Hk) as (v & Lv & D). exists v. split; [ rewrite (K k 20 (ex_intro _ L E) Hk (or_intror eq_refl)); exact Lv | ].
      destruct D as [D | (tb0 & z & S0 & I & L0)]; [ left; exact D | right ]. exists tb0, z. split; [ exact S0 | split; [ exact I | ] ].
      rewrite (tab_keep m m' _ tb0 (4 * z) (or_intror eq_refl) S0 H R). exact L0.
  Qed.
  Lemma hits_xs : forall d n, 0 < n -> d + n <= 20 \/ 24 <= d -> hits XS d n = false.
  Proof. intros d n P D. unfold XS. destruct SK; [ | reflexivity ]. unfold hits. cbn [existsb fst snd]. rewrite orb_false_r. apply andb_false_iff. destruct D; [ right | left ]; apply Z.ltb_ge; lia. Qed.
  Lemma w_inv : forall m m', WInv m -> DFW m m' -> WInv m' /\ WRel m m'.
  Proof.
    intros m m' H U. assert (U0 : Mem.unchanged_on DFP0 m m') by exact (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => or_introl Hz)).
    destruct (d_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' (j_l m H) U0) as (I' & RF). pose proof (lx_of m m' RF) as R'.
    assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
    { intros rs L1. refine (ObjAlloc.rings_keep pool la DFP0 _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) U0 L1).
      - intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. right. split; [ reflexivity | ]. exists j, (96, 104).
        split; [ exact Hj | split; [ cbn; tauto | cbn [fst snd]; lia ] ].
      - intros i. left. exact (pb_glob lp pool gB Hp nb0 Hnb0 _ _ Hl eq_refl eq_refl). }
    assert (KB : OW.bhv_at G pool m' k0).
    { apply (OW.bhv_at_eq G pool m m' k0); [ | exact (proj2 (proj2 (j_o m H))) ]. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U0 (g_valid lp nb0 Hnb0 _ _ _ (w_nb m H) Hp)).
      intros z Hz. right. split; [ reflexivity | ]. exists k0, (524, 528). split; [ exact Hk0 | split; [ cbn; tauto | unfold OW.O_BHV in Hz; cbn [fst snd size_chunk] in *; lia ] ]. }
    assert (KL : LSR m m').
    { apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob m m' H R')).
      - intros k v Hk _ L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U0 _ L). intros z Hz. right. split; [ reflexivity | ]. exists k, (460, 500).
        split; [ exact Hk | split; [ cbn; tauto | unfold OW.O_CMD in Hz; cbn [fst snd size_chunk] in *; lia ] ].
      - intros k v Hk _ Co L. refine (Mem.load_unchanged_on _ _ _ _ _ _ _ U _ L). intros z Hz. right. left. split; [ reflexivity | left ]. exists k, (z - k * OW.OSZ).
        split; [ exact (Co Q (j_c m H)) | split; [ exact Hk | split; [ unfold Dq, OW.O_FLAGS in *; cbn [size_chunk] in Hz; lia | lia ] ] ]. }
    assert (KS : forall j d, (exists L, SK = Some L) -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
    { intros j d E Hj D. apply (Mem.load_unchanged_on_1 _ _ _ _ _ _ U (g_valid lp nb0 Hnb0 _ _ _ (w_nb m H) Hp)). intros z Hz. cbn [size_chunk] in Hz. destruct D as [-> | ->].
      - left. right. split; [ reflexivity | ]. exists j, (4, 20). split; [ exact Hj | split; [ cbn; tauto | cbn [fst snd]; lia ] ].
      - right. right. split; [ exact E | split; [ reflexivity | exists j; split; [ exact Hj | lia ] ] ]. }
    split; [ | split; [ exact R' | split; [ exact (Mem.unchanged_on_implies _ _ _ _ U (fun b z Hz _ => or_intror (or_introl Hz))) | exact KL ] ] ].
    constructor; [ exact I' | | exact (j9_keep m m' H R') | exact (opt_keep m m' H R' (psl_l m m' H RF) KB) | exact (pin_keep m m' H R' (gfp_l m m' H RF)) | exact (nw_keep m m' H R') | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c m H)) | exact (skp_keep m m' H R' KS) ].
    destruct (i_ls _ _ _ _ _ _ _ _ _ (j_l m H)) as (rs & fs & L1 & _). intros rs' L1'.
    rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r m H rs L1).
  Qed.
  Lemma slw_off : forall o0 d, SLW o0 -> 0 <= d <= OW.OSZ -> exists j, 0 <= j < OW.NSLOT /\ ~ Q j /\ (wx W = true -> j <> k0) /\
    Ptrofs.unsigned (Ptrofs.add o0 (Ptrofs.repr d)) = j * OW.OSZ + d.
  Proof.
    intros o0 d (j & Hj & -> & N1 & N2) Hd. exists j. split; [ exact Hj | split; [ exact N1 | split; [ exact N2 | ] ] ].
    change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
    assert (E : Ptrofs.unsigned (Ptrofs.repr (j * 608)) = j * 608)
      by (apply Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia).
    rewrite Ptrofs.add_unsigned, E. rewrite (Ptrofs.unsigned_repr d) by (change Ptrofs.max_unsigned with 4294967295; lia).
    apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
  Qed.
  Lemma slot_inj : forall j j' d d', 0 <= d < 608 -> 0 <= d' < 608 -> j * 608 + d = j' * 608 + d' -> j = j' /\ d = d'.
  Proof. intros. lia. Qed.
  (* a store into a slot that is not tracked and, if W asks, not the running one *)
  Lemma qc_off : forall j d n z, ~ Q j -> (wx W = true -> j <> k0) -> 0 <= d -> d + n <= OW.OSZ -> j * OW.OSZ + d <= z < j * OW.OSZ + d + n -> ~ QC pool z.
  Proof.
    intros j d n z N1 N2 D0 D1 Hz (_ & [(j' & d' & Q1 & Hj' & D' & ->) | K]).
    - change OW.OSZ with 608 in *. assert (j' = j) by (unfold Dq in D'; lia). subst j'. exact (N1 Q1).
    - assert (X : wx W = true) by (destruct K as (r & Ir & _); destruct W; [ destruct Ir | reflexivity ]).
      destruct (qcw_d z K) as (d' & D' & E). change OW.OSZ with 608 in *. unfold Dt in D'. apply (N2 X). lia.
  Qed.
  (* a store into the running slot off W *)
  Lemma qc_self : forall d n z, 0 <= d -> d + n <= OW.OSZ -> hits W d n = false -> k0 * OW.OSZ + d <= z < k0 * OW.OSZ + d + n -> ~ QC pool z.
  Proof.
    intros d n z D0 D1 H Hz (_ & [(j' & d' & Q1 & Hj' & D' & E) | (r & Ir & K)]).
    - change OW.OSZ with 608 in *. assert (j' = k0) by (unfold Dq in D'; lia). subst j'. exact (HQ Q1).
    - apply (hits_sound W d n r (z - k0 * OW.OSZ) H Ir); lia.
  Qed.
  Lemma dfx_off : forall j d n z, 0 <= j < OW.NSLOT -> 0 <= d -> d + n <= OW.OSZ -> hits XL d n = false -> hits XS d n = false -> j * OW.OSZ + d <= z < j * OW.OSZ + d + n ->
    ~ QC pool z -> ~ DFX pool z.
  Proof.
    intros j d n z Hj D0 D1 H HS Hz N [[(E & _) | (_ & K)] | [K | ((L & EL) & _ & j' & Hj' & K)]];
      [ exact (pool_PB lp pool gB Hp HgB nb0 E) | exact (lk_off j d n z Hj D0 D1 H Hz K) | exact (N K) | ].
    unfold XS in HS. rewrite EL in HS. unfold hits in HS. cbn [existsb fst snd] in HS. rewrite orb_false_r in HS. change OW.OSZ with 608 in *.
    apply andb_false_iff in HS as [HS | HS]; apply Z.ltb_ge in HS; lia.
  Qed.
  Lemma dfx_np : forall b z, b <> pool -> ~ PB' b -> ~ DFX b z.
  Proof. intros b z N1 N2 [[(E & _) | (E & _)] | [(E & _) | (_ & E & _)]]; auto. Qed.
  Lemma dfx_mo : forall b z, DFX b z -> ~ MO lp b z.
  Proof. intros b z [[(_ & N) | (-> & _)] | [(-> & _) | (_ & -> & _)]]; [ exact N | exact (mo_pool lp pool Hp z) .. ]. Qed.

  Definition akw (k : ak) (v : val) : Prop :=
    match k with
    | AK KSelf => SVv pool oc v | AK KNp => NPv XA4 G NB pool gB v | AK KAny => True | AK KFresh => slotw v
    | AK KCel => CVv' v | AK KMat => exists L z, SK = Some L /\ In z L /\ 0 <= z < 256 /\ v = Vint (Int.repr z)
    | AB => BV' v
    | AG g => exists b, Genv.find_symbol G g = Some b /\ v = Vptr b Ptrofs.zero
    | AI n => v = Vint n
    | AM => forall b o, v = Vptr b o -> b = pool /\ exists j d, 0 <= j < OW.NSLOT /\ 0 <= d /\ d + 64 <= OW.OSZ /\ hits XL d 64 = false
              /\ hits XS d 64 = false /\ ~ Q j /\ (wx W = true -> j <> k0) /\ Ptrofs.unsigned o = j * OW.OSZ + d
    end.
  Definition w_sem (fd : Clight.fundef) (ks : list ak) (rf : bool) : Prop :=
    forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> Forall2 akw ks vargs -> WInv m ->
      WInv m' /\ WRel m m' /\ (rf = true -> slotw vres).

  Lemma mdk_v : forall v L, akw mdk v -> SK = Some L -> exists z, In z L /\ 0 <= z < 256 /\ v = Vint (Int.repr z).
  Proof. intros v L H E. unfold mdk in H. rewrite E in H. destruct H as (L' & z & E' & I & R & ->). rewrite E in E'. injection E' as <-. exists z. auto. Qed.
  Lemma exps_ok : forall ks vargs, Forall2 akw ks vargs -> exists ks', In ks' (exps ks) /\ Forall2 akw ks' vargs.
  Proof.
    unfold exps. destruct SK as [L |] eqn:ES; [ | intros ks va H; exists ks; split; [ left; reflexivity | exact H ] ].
    induction 1 as [| k v ks va Hk _ (ks' & I & F)]; [ exists []; split; [ left; reflexivity | constructor ] | ].
    destruct k as [[] | | | | ]; try (match type of Hk with akw ?k0 _ => exists (k0 :: ks') end; split; [ exact (in_map _ _ _ I) | constructor; assumption ]).
    destruct Hk as (L' & z & E & Iz & _ & ->). rewrite ES in E. injection E as <-. exists (AI (Int.repr z) :: ks'). split; [ | constructor; [ reflexivity | exact F ] ].
    cbn [exps_l]. apply in_flat_map. exists z. split; [ exact Iz | exact (in_map _ _ _ I) ].
  Qed.

  (* ---- spawn_object_at_origin ---- *)
  Lemma ring_hd12 : forall (rs : list (list Z)) fs k l, NoDup (concat rs ++ fs) -> nth 12 rs [] = k :: l -> ~ In k l.
  Proof.
    intros rs fs k l N E I. assert (Lt : (12 < List.length rs)%nat) by (destruct (le_lt_dec (List.length rs) 12) as [Q0 | Q0]; [ rewrite nth_overflow in E by exact Q0; discriminate E | exact Q0 ]).
    destruct (nth_split rs [] Lt) as (l1 & l2 & Er & _). rewrite E in Er. rewrite Er, concat_app in N. cbn [concat] in N.
    apply NoDup_app_remove_r in N. apply NoDup_app_remove_l in N. cbn [app] in N. inversion N as [| ? ? N1 _]. subst. apply N1. apply in_or_app. left. exact I.
  Qed.
  Lemma took_n : forall m rs fs m1 rs1 k fs', NoDup (concat rs ++ fs) -> FullPool.took lp pool la fl bpg m rs fs m1 rs1 k fs' -> 
    forall i, i <> 12%nat -> ~ In k (nth i rs []) /\ nth i rs1 [] = nth i rs [].
  Proof.
    intros m rs fs m1 rs1 k fs' N T i Hi. destruct T as [(E & _ & ->) | (E & E' & (l & t1 & r & E12 & -> & _))].
    - subst fs. split; [ | reflexivity ]. intros I. exact (nodup_mid _ _ _ _ N (in_cat _ _ _ I) eq_refl).
    - split; [ | exact (ObjRing.upd_nth_ne rs 12 i l [] Hi) ]. subst fs. rewrite app_nil_r in N. intros I.
      apply (ObjRing.nodup_concat_disj rs i 12 k N Hi I). rewrite E12. left. reflexivity.
  Qed.
  Lemma spawn_wr : forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    forall m vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> Forall2 akw [any; any; mdk; AB] vargs -> WInv m -> ROOM pool fl m ->
      WInv m' /\ WRel m m' /\ (true = true -> slotw vres).
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva HX HR. pose proof (j_l m HX) as H.
    assert (Efd : fd = Internal object_helpers.f_spawn_object_at_origin)
      by (refine (is_fn lp H12 21 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    repeat match goal with Hx : Forall2 akw _ _ |- _ => inversion Hx; subst; clear Hx end.
    match goal with Hx : akw mdk _ |- _ => rename Hx into HM end.
    match goal with Hx : akw AB _ |- _ => pose proof Hx as HB; destruct Hx as (s & bs & Hin & Sbs & ->) end.
    match type of Hev with eval_funcall _ _ _ _ ?va _ _ _ => assert (HvL : Forall2 (akv lp pool gB k0 nb0) [any; any; any; AB] va)
      by (constructor; [ exact I | constructor; [ exact I | constructor; [ exact I | constructor; [ exact HB | constructor ] ] ] ]) end.
    destruct (spawn_room lp H12 pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 b _ Hs Hff m _ t m' vres Hev HvL H HR) as (I' & RF & _). pose proof (lx_of m m' RF) as Rl. clear HvL HB.
    destruct (i_ls _ _ _ _ _ _ _ _ _ H) as (rs & fs & L1 & L2 & L3 & i0 & Hi0 & K0). pose proof (w_nb m HX) as N.
    destruct (i_sc _ _ _ _ _ _ _ _ _ H s bs Hin Sbs) as (w & Lw & W13 & W4 & W5 & W10). pose proof (j_9 m HX s bs w Hin Sbs Lw) as W9.
    destruct (ObjOrigin.origin_real lp H12 pool la fl bpg gol Hp Hl Hf Hb Hgl m rs fs _ _ _ bs Ptrofs.zero w _ _ _
                L1 L2 L3 (i_gf _ _ _ _ _ _ _ _ _ H) (i_go _ _ _ _ _ _ _ _ _ H) Lw W13 W4 W5 W10
                (fun _ => conj (proj1 (AudioInv.aud_w_eq G m) (i_au _ _ _ _ _ _ _ _ _ H)) (Ple_trans _ _ _ Hnb0 N)) Hev)
      as (m1 & rs1 & k & fs' & Tk & Hk & Ev & R' & F' & Gx & U & Fc).
    pose proof (FullPool.took_unch lp pool la fl bpg _ _ _ _ _ _ _ Tk) as U1.
    pose proof (took_n _ _ _ _ _ _ _ L3 Tk) as TK.
    assert (Nk : k <> k0).
    { intros ->. destruct HR as [HR | HR]; [ rewrite HR in Hi0; exact (proj1 (TK i0 ltac:(clear - Hi0; lia)) K0) | ].
      destruct Tk as [(E1 & _) | (E1 & _)]; [ | exact (HR fs L2 E1) ]. subst fs. exact (nodup_mid _ _ _ _ L3 (in_cat _ _ _ K0) eq_refl). }
    destruct (j_r m HX rs L1) as (Q9 & Q4 & QQ).
    assert (Nq : ~ Q k) by (intros K; destruct (QQ k K) as (_ & i & Hi & I); exact (proj1 (TK i ltac:(lia)) I)).
    assert (Len : List.length rs1 = OW.NLIST).
    { pose proof (proj1 (proj1 (ObjRing.rings_iff pool m la rs (ne_g lp _ _ _ _ Hp Hl eq_refl)) L1)) as E.
      destruct Tk as [(_ & _ & ->) | (_ & _ & (l & t1 & r & _ & -> & _))]; [ exact E | rewrite ObjRing.upd_length; exact E ]. }
    assert (Wn : 0 <= ObjMake.bhv_list w) by exact (proj1 (Int.unsigned_range (ObjMake.idx_v w))).
    assert (Hi : (Z.to_nat (ObjMake.bhv_list w) < List.length rs1)%nat) by (rewrite Len; change OW.NLIST with 13%nat; lia).
    assert (QB : forall j d, j <> k -> 0 <= j < OW.NSLOT -> Dt d -> ObjAlloc.AKEEP pool la fl bpg pool (j * OW.OSZ + d) /\ ObjCreate.KP pool (k * OW.OSZ) pool (j * OW.OSZ + d)).
    { intros j d Njk Hj D. unfold Dt in D. change OW.OSZ with 608 in *. split.
        - split; [ intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (ne_g lp _ _ _ _ Hp Hb eq_refl K) ]
                 | intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (ne_g lp _ _ _ _ Hp Hl eq_refl K) | exact (ne_g lp _ _ _ _ Hp Hf eq_refl K) ] ];
            change OW.OSZ with 608 in K; unfold OW.G_PREV, OW.G_CHILD, OW.O_NEXT, OW.O_PREV in K; lia.
        - unfold ObjCreate.KP. change OW.OSZ with 608. right. lia. }
    assert (UP : forall P : block -> Z -> Prop, (forall b0 z, P b0 z -> b0 = pool /\ ObjAlloc.AKEEP pool la fl bpg b0 z /\ ObjCreate.KP pool (k * OW.OSZ) b0 z) -> Mem.unchanged_on P m m').
    { intros P QA. apply (Mem.unchanged_on_trans _ _ m1).
      + refine (Mem.unchanged_on_implies _ _ _ _ U1 (fun x z Hz _ => _)). destruct (QA x z Hz) as (E & A1 & A2). split; [ exact A1 | split; [ exact A2 | ] ].
        rewrite E. apply (UnloadObj.gblk_not G _ _ _ Hp). vm_compute. reflexivity.
      + exact (Mem.unchanged_on_implies _ _ _ _ U (fun x z Hz _ => proj2 (QA x z Hz))). }
    assert (KB : OW.bhv_at G pool m' k0).
    { apply (OW.bhv_at_eq G pool m m' k0); [ | exact (proj2 (proj2 (j_o m HX))) ].
      refine (Mem.load_unchanged_on_1 (fun b0 z => b0 = pool /\ k0 * OW.OSZ + 524 <= z < k0 * OW.OSZ + 528) _ _ _ _ _ (UP _ _) (g_valid lp nb0 Hnb0 _ _ _ N Hp) _).
      + intros b0 z (-> & Hz). split; [ reflexivity | ]. replace z with (k0 * OW.OSZ + (z - k0 * OW.OSZ)) by lia. apply (QB k0 _ (fun E => Nk (eq_sym E)) Hk0). unfold Dt. lia.
      + intros z Hz. unfold OW.O_BHV in Hz. cbn [size_chunk] in Hz. split; [ reflexivity | lia ]. }
    assert (KL : LSR m m').
    { assert (Inc : forall i j, In j (nth i rs1 []) -> In j (nth i rs []) /\ j <> k).
      { intros i j Ij. destruct (Nat.eq_dec i 12) as [-> | Ni].
        2:{ destruct (TK i Ni) as (N1 & N2). rewrite N2 in Ij. split; [ exact Ij | intros ->; exact (N1 Ij) ]. }
        destruct Tk as [(E1 & _ & ->) | (E1 & _ & (l & t1 & r & E12 & -> & _))].
        - split; [ exact Ij | intros ->; subst fs; exact (nodup_mid _ _ _ _ L3 (in_cat _ _ _ Ij) eq_refl) ].
        - pose proof (proj1 (proj1 (ObjRing.rings_iff pool m la rs (ne_g lp _ _ _ _ Hp Hl eq_refl)) L1)) as El.
          rewrite ObjRing.upd_nth_eq in Ij by (rewrite El; change OW.NLIST with 13%nat; lia). rewrite E12. split; [ right; exact Ij | intros ->; exact (ring_hd12 rs fs k l L3 E12 Ij) ]. }
      refine (ListRel.lsr_spawn G k0 pool la Hp Hl m m' rs rs1 k s bs w _ L1 Inc (proj2 (TK 0%nat ltac:(lia))) (fun i N => proj2 (TK i N)) Hin Sbs Lw (conj Wn W13) Nk Len R' Fc (ls_glob m m' HX Rl) _ _).
      { intros j v Hj Nj L. refine (Mem.load_unchanged_on (fun b0 z => b0 = pool /\ j * OW.OSZ + 460 <= z < j * OW.OSZ + 464) _ _ _ _ _ _ (UP _ _) _ L).
      + intros b0 z (-> & Hz). split; [ reflexivity | ]. replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia. apply (QB j _ Nj Hj). unfold Dt. lia.
      + intros z Hz. unfold OW.O_CMD in Hz. cbn [size_chunk] in Hz. split; [ reflexivity | lia ]. }
      intros j v Hj Nj _ _ L. refine (Mem.load_unchanged_on (fun b0 z => b0 = pool /\ j * OW.OSZ + 116 <= z < j * OW.OSZ + 118) _ _ _ _ _ _ (UP _ _) _ L).
      + intros b0 z (-> & Hz). split; [ reflexivity | ]. replace z with (j * OW.OSZ + (z - j * OW.OSZ)) by lia. apply (QB j _ Nj Hj). unfold Dt. lia.
      + intros z Hz. unfold OW.O_FLAGS in Hz. cbn [size_chunk] in Hz. split; [ reflexivity | lia ]. }
    assert (KS : SKP m').
    { intros L EL. destruct (mdk_v _ L HM EL) as (z & Iz & Rz & Ez). destruct (j_s m HX L EL) as ((ln & tb & Sn & St & T) & C & S0).
      assert (KC : forall j d, 0 <= j < OW.NSLOT -> d = 16 \/ (j <> k /\ d = 20) -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
      { intros j d Hj D. refine (Mem.load_unchanged_on_1 (fun b0 i => b0 = pool /\ j * OW.OSZ + d <= i < j * OW.OSZ + d + 4) _ _ _ _ _ (UP _ _) (g_valid lp nb0 Hnb0 _ _ _ N Hp) _).
        - intros b0 i (-> & Hi1). split; [ reflexivity | ]. destruct D as [-> | (Nj & ->)];
            [ | replace i with (j * OW.OSZ + (i - j * OW.OSZ)) by lia; apply (QB j _ Nj Hj); unfold Dt; lia ].
          destruct (Z.eq_dec j k) as [-> | Nj]; [ | replace i with (j * OW.OSZ + (i - j * OW.OSZ)) by lia; apply (QB j _ Nj Hj); unfold Dt; lia ].
          change OW.OSZ with 608 in *. split; [ split | unfold ObjCreate.KP; change OW.OSZ with 608; right; lia ].
          + intros [(_ & j' & Hj' & K) | (K & _)]; [ | exact (ne_g lp _ _ _ _ Hp Hb eq_refl K) ]. change OW.OSZ with 608 in K. unfold OW.G_PREV, OW.G_CHILD in K. lia.
          + intros [(_ & j' & Hj' & K) | [K | K]]; [ | exact (ne_g lp _ _ _ _ Hp Hl eq_refl K) | exact (ne_g lp _ _ _ _ Hp Hf eq_refl K) ]. change OW.OSZ with 608 in K. unfold OW.O_NEXT, OW.O_PREV in K. lia.
        - intros i Hi1. cbn [size_chunk] in Hi1. auto. }
      assert (T' : Mem.load Mint32 m' ln 0 = Some (Vptr tb Ptrofs.zero)) by (rewrite (tab_keep m m' _ ln 0 (or_introl eq_refl) Sn HX Rl); exact T).
      split; [ exists ln, tb; auto | split; [ intros j Hj; rewrite (KC j 16 Hj (or_introl eq_refl)); exact (C j Hj) | ] ].
      intros j Hj. destruct (Z.eq_dec j k) as [-> | Nj].
      - assert (Uz : Int.unsigned (Int.repr z) = z) by (apply Int.unsigned_repr; change Int.max_unsigned with 4294967295; lia).
        rewrite Ev, Ez in Hev.
        destruct (SpawnShc.origin_shc lp H12 pool ln tb k m _ _ (Int.repr z) _ t m' Hp Sn St (fun id b0 Sb => g_valid lp nb0 Hnb0 _ _ _ N Sb) Hk ltac:(rewrite Uz; exact Rz) Hev T') as (v & A & B).
        rewrite Uz in B. exists v. split; [ exact A | right ]. exists tb, z. auto.
      - destruct (S0 j Hj) as (v & Lv & D). exists v. split; [ rewrite (KC j 20 Hj (or_intror (conj Nj eq_refl))); exact Lv | ].
        destruct D as [D | (tb0 & zy & S1 & I1 & Ly)]; [ left; exact D | right ]. exists tb0, zy. split; [ exact S1 | split; [ exact I1 | ] ].
        rewrite (tab_keep m m' _ tb0 (4 * zy) (or_intror eq_refl) S1 HX Rl). exact Ly. }
    split; [ | split; [ split; [ exact Rl | split ] | ] ].
    - constructor; [ exact I' | | exact (j9_keep m m' HX Rl) | exact (opt_keep m m' HX Rl (psl_l m m' HX RF) KB) | exact (pin_keep m m' HX Rl (gfp_l m m' HX RF)) | exact (nw_keep m m' HX Rl) | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c m HX)) | exact KS ]. intros rs' E. rewrite R' in E. injection E as <-. split; [ | split ].
      + rewrite ObjRing.upd_nth_ne by lia. rewrite (proj2 (TK 9%nat ltac:(lia))). exact Q9.
      + rewrite ObjRing.upd_nth_ne by lia. rewrite (proj2 (TK 4%nat ltac:(lia))). exact Q4.
      + intros j Qj. destruct (QQ j Qj) as (Rj & i & Hi12 & I). split; [ exact Rj | exists i ]. split; [ exact Hi12 | ].
        rewrite <- (proj2 (TK i ltac:(lia))) in I. destruct (Nat.eq_dec i (Z.to_nat (ObjMake.bhv_list w))) as [E | Ne].
        * subst i. rewrite ObjRing.upd_nth_eq by exact Hi. apply in_or_app. left. exact I.
        * rewrite ObjRing.upd_nth_ne by exact Ne. exact I.
    - apply UP. intros b0 z (-> & Hz). split; [ reflexivity | ]. assert (Hz' : exists j d, j <> k /\ 0 <= j < OW.NSLOT /\ Dt d /\ z = j * OW.OSZ + d).
      { destruct Hz as [(j & d & Qj & Hj & D & E) | Hz]; [ exists j, d; split; [ intros ->; exact (Nq Qj) | pose proof (dq_t d D); auto ] | ].
        destruct (qcw_d z Hz) as (d & D & E). exists k0, d. split; [ intros E1; exact (Nk (eq_sym E1)) | auto ]. }
      destruct Hz' as (j & d & Njk & Hj & D & ->). exact (QB j d Njk Hj D).
    - exact KL.
    - intros _ b0 o0 E. rewrite Ev in E. injection E as <- <-. split; [ reflexivity | exists k; auto ].
  Qed.
  Lemma spawn_w : LM = 12%nat -> forall b fd, Genv.find_symbol G SPAWN = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem fd [any; any; mdk; AB] true.
  Proof. intros E b fd Hs Hff m vargs t m' vres Hev Hva H. exact (spawn_wr b fd Hs Hff m vargs t m' vres Hev Hva H (or_introl E)). Qed.
  Lemma sqrtf_w : forall b fd, Genv.find_symbol G math_util._sqrtf = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
    w_sem fd [any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev _ H. rewrite (MtxfBody.sqrtf_memid lp H12 Hsq b fd m vargs t m' vres Hs Hff Hev).
    split; [ exact H | split; [ apply wrel_refl | discriminate ] ].
  Qed.
  Lemma rot_w : forall b fd, Genv.find_symbol G math_util._mtxf_rotate_zxy_and_translate = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_sem fd [AM; any; any] false.
  Proof.
    intros b fd Hs Hff m vargs t m' vres Hev Hva HI.
    assert (Efd : fd = Internal math_util.f_mtxf_rotate_zxy_and_translate)
      by (refine (is_fn lp H12 13 _ _ _ _ _ Hs Hff); vm_compute; reflexivity).
    rewrite Efd in Hev. inversion Hva as [| ? vd ? l1 P1 F1]; subst. inversion F1 as [| ? va ? l2 _ F2]; subst.
    inversion F2 as [| ? vb ? l3 _ F3]; subst. inversion F3; subst. cbn [akw] in P1.
    pose proof (TailFoot.rot_spec lp H12 pool gB Hp HgB vd va vb m t m' vres Hev (fun b0 o E => proj1 (P1 b0 o E))) as U.
    assert (R : TailFoot.regok vd).
    { intros b0 o E. destruct (P1 b0 o E) as (_ & j & d & Hj & D1 & D2 & _ & _ & _ & _ & ->).
      change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *. change Ptrofs.max_unsigned with 4294967295. lia. }
    specialize (U R).
    destruct (w_inv m m' HI) as (I' & R').
    { refine (Mem.unchanged_on_implies _ _ _ _ U _). intros b0 z Hd _ (d0 & E & Hz).
      destruct (P1 b0 d0 E) as (-> & j & d & Hj & D1 & D2 & D3 & DS & N1 & N2 & Eo).
      refine (dfx_off j d 64 z Hj D1 D2 D3 DS _ (qc_off j d 64 z N1 N2 D1 D2 _) Hd); lia. }
    split; [ exact I' | split; [ exact R' | discriminate ] ].
  Qed.

  (* ---- the walk: LinkWalk, from its record Tm on ---- *)
  Record Tw (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (le : temp_env) : Prop := {
    t_ti : TI' ss sn le;
    t_fr : forall t v, le ! t = Some v -> mem_i t (fst sf) = true -> slotw v;
    t_ce : forall t v, le ! t = Some v -> mem_i t (snd sf) = true -> CVv' v;
    t_b : forall t v, le ! t = Some v -> mem_i t sb = true -> BV' v;
    t_k : KCT kc le }.
  Lemma sv_slot : wx W = false -> forall v, SVv pool oc v -> slotw v.
  Proof.
    intros X v H b o E. destruct (H b o E) as (-> & ->). split; [ reflexivity | exists k0 ].
    split; [ exact Hk0 | split; [ reflexivity | split; [ exact HQ | intros X1; congruence ] ] ].
  Qed.

  Section EX.
    Variable ce : composite_env.
    Hypothesis Hce : cext G ce.
    Variables (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident).
    Variables (e : env) (le : temp_env) (m : mem).
    Hypothesis T : Tw ss sn sf sb kc le.
    Hypothesis HE : EI' lv e.
    Let HT := t_ti _ _ _ _ _ _ T.

    Lemma slot_ex : forall a v, eval_expr G e le m a v -> selfv (fst sf) a || selfv ss a = true -> fsh W sf a = true -> slotw v.
    Proof.
      intros a v Hev Hs Hf1. unfold fsh in Hf1. destruct (wx W) eqn:X; cbn [negb orb] in Hf1; [ | clear Hf1 ].
      { exact (selfv_gen G (fun b o => b = pool /\ SLW o) e le m (fst sf) (fun t v0 Hg Hm => t_fr _ _ _ _ _ _ T t v0 Hg Hm) a v Hev Hf1). }
      apply orb_true_iff in Hs as [Hs | Hs].
      - exact (selfv_gen G (fun b o => b = pool /\ SLW o) e le m (fst sf) (fun t v0 Hg Hm => t_fr _ _ _ _ _ _ T t v0 Hg Hm) a v Hev Hs).
      - exact (sv_slot X v (selfv_sound XA4 G NB pool gB oc ss sn e le m HT a v Hev Hs)).
    Qed.
    Lemma pad_ex : forall (S : ptrofs -> Prop) ts, (forall t v, le ! t = Some v -> mem_i t ts = true -> forall b o, v = Vptr b o -> b = pool /\ S o) ->
      (forall a v, eval_expr G e le m a v -> forall d, pad ce ts a = Some d -> forall b o, v = Vptr b o ->
         b = pool /\ exists o0, S o0 /\ o = Ptrofs.add o0 (Ptrofs.repr d))
      /\ (forall a b o bf, eval_lvalue G e le m a b o bf -> forall d, lad ce ts a = Some d ->
         b = pool /\ (exists o0, S o0 /\ o = Ptrofs.add o0 (Ptrofs.repr d)) /\ bf = Full).
    Proof.
      intros S ts Ht. exact (pad_gen XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE ts S Ht).
    Qed.
    Lemma oc_off : forall d, 0 <= d <= OW.OSZ -> Ptrofs.unsigned (Ptrofs.add oc (Ptrofs.repr d)) = k0 * OW.OSZ + d.
    Proof.
      intros d Hd. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
      rewrite ptrofs_add_repr. apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 4294967295. lia.
    Qed.
    (* a store into the running slot *)
    Lemma d_self : forall l loc ofs bf v m',
      self_store ce ss OSZ l && own_ok XL ce ss l = true -> own_ok W ce ss l = true -> own_ok XS ce ss l = true -> eval_lvalue G e le m l loc ofs bf ->
      assign_loc G (typeof l) m loc ofs bf v m' -> DFW m m'.
    Proof.
      intros l loc ofs bf v m' H H3 H4 Hl1 Ha. apply andb_prop in H as [H1 H2]. unfold self_store in H1. unfold own_ok in H2, H3, H4.
      destruct (access_mode (typeof l)) eqn:Ea; try discriminate H1. destruct (lad ce ss l) as [d|] eqn:Ed; [ | discriminate H1 ].
      apply negb_true_iff in H2, H3, H4. apply andb_prop in H1 as [H0 Hsz]. apply Z.leb_le in H0, Hsz.
      destruct (proj2 (pad_ex (fun o => o = oc) ss (fun t v0 Hg Hm => proj1 (HT t v0 Hg) Hm)) _ _ _ _ Hl1 d Ed) as (-> & (o0 & -> & ->) & ->). pose proof (size_chunk_pos m0) as Hpos.
      change OSZ with OW.OSZ in Hsz. pose proof (oc_off d ltac:(lia)) as Eo.
      inv Ha; [ | congruence ].
      match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Ea in Hx; injection Hx as <- end.
      match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs end.
      eapply Mem.store_unchanged_on; [ eassumption | ]. intros i Hi.
      exact (dfx_off k0 d (size_chunk m0) i Hk0 H0 Hsz H2 H4 Hi (qc_self d (size_chunk m0) i H0 Hsz H3 Hi)).
    Qed.
    Lemma d_slot : forall ts l loc ofs bf v m', (forall t v, le ! t = Some v -> mem_i t ts = true -> slotw v) ->
      self_store ce ts OSZ l && own_ok XL ce ts l = true -> own_ok XS ce ts l = true -> eval_lvalue G e le m l loc ofs bf ->
      assign_loc G (typeof l) m loc ofs bf v m' -> DFW m m'.
    Proof.
      intros ts l loc ofs bf v m' Ht H H4 Hl1 Ha. apply andb_prop in H as [H1 H2]. unfold self_store in H1. unfold own_ok in H2, H4.
      destruct (access_mode (typeof l)) eqn:Ea; try discriminate H1. destruct (lad ce ts l) as [d|] eqn:Ed; [ | discriminate H1 ].
      apply negb_true_iff in H2, H4. apply andb_prop in H1 as [H0 Hsz]. apply Z.leb_le in H0, Hsz.
      destruct (proj2 (pad_ex SLW ts Ht) _ _ _ _ Hl1 d Ed) as (-> & (o0 & Ho0 & ->) & ->). pose proof (size_chunk_pos m0) as Hpos.
      change OSZ with OW.OSZ in Hsz.
      destruct (slw_off o0 d Ho0 ltac:(lia)) as (j & Hj & N1 & N2 & Eo).
      inv Ha; [ | congruence ].
      match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Ea in Hx; injection Hx as <- end.
      match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs end.
      eapply Mem.store_unchanged_on; [ eassumption | ]. intros i Hi.
      exact (dfx_off j d (size_chunk m0) i Hj H0 Hsz H2 H4 Hi (qc_off j d (size_chunk m0) i N1 N2 H0 Hsz Hi)).
    Qed.

    Lemma d_store : forall l r loc ofs bf v m', st_store XA4 XL ce lv ss sn sf OSZ l r = true ->
      own_ok W ce ss l = true -> negb (wx W) || negb (cel_store (snd sf) l) = true ->
      own_ok XS ce ss l && own_ok XS ce (fst sf) l && (negb sk_on || negb (cel_store (snd sf) l)) = true -> eval_lvalue G e le m l loc ofs bf ->
      assign_loc G (typeof l) m loc ofs bf v m' -> DFW m m'.
    Proof.
      intros l r loc ofs bf v m' H HW1 HW2 HS Hl1 Ha. apply andb_prop in HS as [HS HS3]. apply andb_prop in HS as [HS1 HS2]. unfold st_store in H. apply andb_prop in H as [_ H].
      apply orb_true_iff in H as [H | Hcel]; [ apply orb_true_iff in H as [H | Hfr]; [ apply orb_true_iff in H as [Hnp | Hself] | ] | ].
      - destruct (proj1 (proj2 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE) _ _ _ _ Hl1) Hnp) as (Hq1 & Hq2).
        apply (assign_loc_unch _ _ _ _ _ _ _ _ _ Ha). intros i. exact (dfx_np _ i Hq1 Hq2).
      - exact (d_self l loc ofs bf v m' Hself HW1 HS1 Hl1 Ha).
      - exact (d_slot (fst sf) l loc ofs bf v m' (t_fr _ _ _ _ _ _ T) Hfr HS2 Hl1 Ha).
      - assert (X : wx W = false) by (rewrite Hcel in HW2; destruct (wx W); [ discriminate HW2 | reflexivity ]).
        assert (XS0 : XS = []) by (rewrite Hcel in HS3; unfold XS, sk_on in *; destruct SK; [ discriminate HS3 | reflexivity ]).
        unfold cel_store in Hcel. destruct l as [| | | | | | lp0 ty0 | | | | | | |]; try discriminate Hcel.
        destruct lp0; try discriminate Hcel. apply andb_prop in Hcel as [Hm Hsz]. inv Hl1. cbn [typeof] in Ha.
        match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv He end;
          [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
        match goal with Hg : le ! _ = Some _ |- _ => pose proof (t_ce _ _ _ _ _ _ T _ _ Hg Hm _ _ eq_refl) as Hcv end.
        destruct Hcv as [(Hq1 & Hq2) | (-> & d & -> & D0 & D4 & Dh)].
        + apply (assign_loc_unch _ _ _ _ _ _ _ _ _ Ha). intros i0. exact (dfx_np _ i0 Hq1 Hq2).
        + destruct (access_mode ty0) eqn:Ea; try discriminate Hsz. apply Z.leb_le in Hsz.
          change OSZ with OW.OSZ in D4.
          pose proof (oc_off d ltac:(lia)) as Eo.
          inv Ha; [ | congruence ].
          match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Ea in Hx; injection Hx as <- end.
          match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs end.
          eapply Mem.store_unchanged_on; [ eassumption | ]. intros z0 Hz0.
          refine (dfx_off k0 d 4 z0 Hk0 D0 D4 Dh ltac:(rewrite XS0; reflexivity) _ (qc_off k0 d 4 z0 HQ _ D0 D4 _)); [ lia | intros X1; congruence | lia ].
    Qed.

    Lemma arr_glob : forall s t n a v, mem_i s lv = false -> eval_expr G e le m (Evar s (Tarray t n a)) v ->
      exists b, Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
    Proof.
      intros s t n a v Hlv Hev. inv Hev. match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end.
      { match goal with Hx : e ! s = Some _ |- _ => destruct (proj1 HE _ _ _ Hx) as (_ & _ & E); congruence end. }
      match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
        try (match goal with Hz : access_mode _ = _ |- _ => cbn in Hz; discriminate Hz end).
      eexists. split; [ eassumption | reflexivity ].
    Qed.
    Lemma adr_glob : forall s t ty v, mem_i s lv = false -> eval_expr G e le m (Eaddrof (Evar s t) ty) v ->
      exists b, Genv.find_symbol G s = Some b /\ v = Vptr b Ptrofs.zero.
    Proof.
      intros s t ty v Hlv Hev. inv Hev; [ | match goal with Hx : eval_lvalue _ _ _ _ (Eaddrof _ _) _ _ _ |- _ => inv Hx end ].
      match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hx end.
      { match goal with Hx : e ! s = Some _ |- _ => destruct (proj1 HE _ _ _ Hx) as (_ & _ & E); congruence end. }
      eexists. split; [ eassumption | reflexivity ].
    Qed.
    Lemma cast_pp : forall b o ty1 ty2 v, sem_cast (Vptr b o) ty1 ty2 m = Some v -> ptr_ty ty2 = true -> v = Vptr b o.
    Proof. intros b o ty1 ty2 v H H2. destruct ty2; try discriminate H2. exact (CensusV2.sem_cast_vptr_ptr _ _ _ _ _ _ _ H).
  Qed.

    Lemma ak_sound : forall k ty a v1 v2, w_ak W bset ce ss sn sf sb lv k ty (sub kc a) = true ->
      eval_expr G e le m a v1 -> sem_cast v1 (typeof a) ty m = Some v2 -> akw k v2.
    Proof.
      intros k ty a v1 v2 H Hev0 Hc.
      assert (DK : k = AK KMat \/ w_ak W bset ce ss sn sf sb lv k ty (sub kc a) = ak_ok bset ce ss sn sf sb lv k ty (sub kc a)
        && match k with AK KFresh => fsh W sf (sub kc a) | AM => (negb (wx W) || am_ok ce sf (sub kc a)) && ams ce (ss ++ fst sf) (sub kc a) && ams ce (fst sf) (sub kc a) | _ => true end)
        by (destruct k as [[] | | | | ]; auto).
      pose proof (proj1 (sub_ok lp kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev0) as Hev.
      rewrite <- (sub_ty kc a) in Hc. set (a' := sub kc a) in *. clearbody a'. clear Hev0 a.
      pose proof (proj1 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE)) as SE.
      destruct DK as [-> | DK].
      { cbn [w_ak] in H. unfold mdl_ok in H. destruct SK as [L |] eqn:ES; [ | discriminate H ]. destruct (cint a') as [k |] eqn:Ec; [ | discriminate H ].
        apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply existsb_exists in H3 as (z & Iz & H3). apply andb_prop in H3 as [H3 E3]. apply andb_prop in H3 as [Z0 Z1].
        apply Z.leb_le in Z0. apply Z.ltb_lt in Z1. apply Int.same_if_eq in E3.
        rewrite (proj2 (proj2 (SE _ _ Hev)) k Ec) in Hc.
        destruct (typeof a') as [|s0 s ? | | | | | | |]; try discriminate H1.
        destruct ty as [|sz sg ? | | | | | | |]; try discriminate H2. cbn [int_to] in H2. apply andb_prop in H2 as [H2 H4].
        apply Int.same_if_eq in H2. assert (E : sem_cast (Vint k) (Tint s0 s a) (Tint sz sg a0) m = Some (Vint (cast_int_int sz sg k)))
          by (destruct sz; try discriminate H4; reflexivity).
        rewrite E, H2 in Hc. injection Hc as <-. exists L, z. split; [ exact ES | split; [ exact Iz | split; [ lia | rewrite <- E3; reflexivity ] ] ]. }
      rewrite DK in H. clear DK. apply andb_prop in H as [H HX]. destruct k as [k | | g | n | ]; cbn [akw]; unfold ak_ok in H.
      - destruct k; cbn [karg_ok] in H; try discriminate H; try exact I; intros b o E; subst v2;
          rewrite (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) in Hev.
        + exact (selfv_sound XA4 G NB pool gB oc ss sn e le m HT _ _ Hev H b o eq_refl).
        + exact (proj1 (SE _ _ Hev) H b o eq_refl).
        + exact (slot_ex _ _ Hev H HX b o eq_refl).
        + destruct (SE _ _ Hev) as (Hn & Hpd & _). apply orb_true_iff in H as [H | H]; [ left; exact (Hn H b o eq_refl) | ].
          unfold cel_arg in H. destruct (pad ce ss a') as [d |].
          * apply andb_prop in H as [H K3]. apply andb_prop in H as [K1 K2]. apply Z.leb_le in K1, K2. apply negb_true_iff in K3.
            destruct (Hpd d eq_refl b o eq_refl) as (-> & ->).
            right. split; [ reflexivity | exists d; exact (conj eq_refl (conj K1 (conj K2 K3))) ].
          * destruct a'; try discriminate H.
            inv Hev; [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
            match goal with Hg : le ! _ = Some _ |- _ => exact (t_ce _ _ _ _ _ _ T _ _ Hg H b o eq_refl) end.
      - apply andb_prop in H as [Hty H]. destruct a'; try discriminate H.
        + destruct t; try discriminate H. apply andb_prop in H as [H1 H2]. apply negb_true_iff in H2.
          destruct (arr_glob _ _ _ _ _ H2 Hev) as (b & Sb & ->).
          exists i, b. split; [ exact (mem_i_true _ _ H1) | split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ] ].
        + destruct t; try discriminate H.
          inv Hev; [ | match goal with Hl' : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl' end ].
          match goal with Hg : le ! _ = Some _ |- _ => destruct (t_b _ _ _ _ _ _ T _ _ Hg H) as (s & b & Hin & Sb & ->) end.
          exists s, b. split; [ exact Hin | split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ] ].
      - apply andb_prop in H as [Hty H]. destruct a'; try discriminate H; [ destruct t; try discriminate H | destruct a'; try discriminate H ];
          apply andb_prop in H as [H1 H2]; apply negb_true_iff in H2; apply Pos.eqb_eq in H1; subst i;
          [ destruct (arr_glob _ _ _ _ _ H2 Hev) as (b & Sb & ->) | destruct (adr_glob _ _ _ _ H2 Hev) as (b & Sb & ->) ];
          (exists b; split; [ exact Sb | exact (cast_pp _ _ _ _ _ Hc Hty) ]).
      - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
        destruct (cint a') as [k|] eqn:Ec; [ | discriminate H3 ]. apply Int.same_if_eq in H3. subst k.
        rewrite (proj2 (proj2 (SE _ _ Hev)) n Ec) in Hc.
        destruct (typeof a') as [|[] ? ? | | | | | | |]; try discriminate H1.
        destruct ty as [|sz sg ? | | | | | | |]; try discriminate H2. cbn [int_to] in H2. apply andb_prop in H2 as [H2 H4].
        apply Int.same_if_eq in H2. assert (E : sem_cast (Vint n) (Tint I32 s a) (Tint sz sg a0) m = Some (Vint (cast_int_int sz sg n)))
          by (destruct sz; try discriminate H4; reflexivity).
        rewrite E, H2 in Hc. injection Hc as <-. reflexivity.
      - intros b o E. subst v2. rewrite (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) in Hev.
        assert (Go : forall ts d, (forall t v, le ! t = Some v -> mem_i t ts = true -> slotw v) -> pad ce ts a' = Some d ->
          (0 <=? d) && (d + 64 <=? OSZ) && negb (hits XL d 64) = true -> ams ce ts a' = true ->
          b = pool /\ exists j d, 0 <= j < OW.NSLOT /\ 0 <= d /\ d + 64 <= OW.OSZ /\ hits XL d 64 = false /\ hits XS d 64 = false /\ ~ Q j /\ (wx W = true -> j <> k0) /\ Ptrofs.unsigned o = j * OW.OSZ + d).
        { clear H HX. intros ts d Ht Ed H HA. unfold ams in HA. rewrite Ed in HA. apply negb_true_iff in HA.
          apply andb_prop in H as [H K3]. apply andb_prop in H as [K1 K2]. apply Z.leb_le in K1, K2. apply negb_true_iff in K3.
          destruct (proj1 (pad_ex SLW _ Ht) _ _ Hev d Ed b o eq_refl) as (-> & o0 & Ho0 & ->).
          change OSZ with OW.OSZ in K2. destruct (slw_off o0 d Ho0 ltac:(lia)) as (j & Hj & N1 & N2 & Eo).
          split; [ reflexivity | exists j, d; auto 12 ]. }
        apply andb_prop in HX as [HX HA2]. apply andb_prop in HX as [HX HA1].
        apply orb_prop in HX as [HX | HX].
        + apply negb_true_iff in HX. destruct (pad ce (ss ++ fst sf) a') as [d|] eqn:Ed; [ | discriminate H ]. apply (Go _ d) with (2 := Ed); [ | exact H | exact HA1 ].
          intros t v Hg Hm. rewrite mem_i_app in Hm. apply orb_true_iff in Hm as [Hm | Hm];
            [ exact (sv_slot HX v (proj1 (HT t v Hg) Hm)) | exact (t_fr _ _ _ _ _ _ T t v Hg Hm) ].
        + unfold am_ok in HX. destruct (pad ce (fst sf) a') as [d|] eqn:Ed; [ | discriminate HX ]. apply (Go _ d) with (2 := Ed); [ | exact HX | exact HA2 ].
          intros t v Hg Hm. exact (t_fr _ _ _ _ _ _ T t v Hg Hm).
    Qed.
    Lemma largs_sound : forall al tys vargs ks, eval_exprlist G e le m al tys vargs ->
      w_args W bset ce ss sn sf sb lv ks tys (map (sub kc) al) = true -> Forall2 akw ks vargs.
    Proof.
      intros al tys vargs ks H. revert ks. induction H as [| a bl ty tyl v1 v2 vl Hev Hc Hl' IH]; intros ks Hok;
        destruct ks as [| k ks]; cbn [map w_args] in Hok; try discriminate Hok; [ constructor | ].
      apply andb_prop in Hok as [Hk Hr]. constructor; [ exact (ak_sound k ty a v1 v2 Hk Hev Hc) | exact (IH ks Hr) ].
    Qed.
    Lemma tm_set : forall id v, l_free sb kc id = true ->
      (mem_i id ss = true -> SVv pool oc v) -> (mem_i id sn = true -> NPv XA4 G NB pool gB v) ->
      (mem_i id (fst sf) = true -> slotw v) -> (mem_i id (snd sf) = true -> CVv' v) -> Tw ss sn sf sb kc (PTree.set id v le).
    Proof.
      intros id v Hfr H1 H2 H3 H4. unfold l_free in Hfr. apply andb_prop in Hfr as [F1 F2]. apply negb_true_iff in F1.
      constructor.
      - intros t v' Hg. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; split; assumption | ].
        rewrite PTree.gso in Hg by exact Ne. exact (HT t v' Hg).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; exact (H3 Hm) | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_fr _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite PTree.gss in Hg; injection Hg as <-; exact (H4 Hm) | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_ce _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' Hg Hm. destruct (peq t id) as [-> | Ne]; [ congruence | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_b _ _ _ _ _ _ T t v' Hg Hm).
      - intros t v' n Hg Hm. destruct (peq t id) as [-> | Ne]; [ rewrite Hm in F2; discriminate F2 | ].
        rewrite PTree.gso in Hg by exact Ne. exact (t_k _ _ _ _ _ _ T t v' n Hg Hm).
    Qed.
    Lemma set_sound : forall id a v, WInv m -> w_set W ss sn sf sb kc lv id a = true -> eval_expr G e le m a v ->
      Tw ss sn sf sb kc (PTree.set id v le).
    Proof.
      intros id a v HI H Hev0. unfold w_set in H. apply andb_prop in H as [H HX]. unfold l_set in H. apply andb_prop in H as [Hfr H].
      pose proof (proj1 (sub_ok lp kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev0) as Hev. set (a' := sub kc a) in *. clearbody a'. clear Hev0 a.
      unfold st_set in H. apply andb_prop in H as [H Hcl]. apply negb_true_iff in Hcl.
      apply andb_prop in H as [H Hfs]. apply andb_prop in H as [Hs Hn].
      apply tm_set; [ exact Hfr | | | | congruence ]; intros Hm.
      - rewrite Hm in Hs. cbn in Hs.
        destruct a'; cbn [selfdef] in Hs; try (eapply (selfv_sound XA4 G NB pool gB oc ss sn e le m HT); [ exact Hev | exact Hs ]).
        apply andb_prop in Hs as [Hs Hty]. apply andb_prop in Hs as [Hx Hlv]. apply Pos.eqb_eq in Hx. subst i. apply negb_true_iff in Hlv.
        assert (Ev : v = Vptr pool oc) by (eapply (gco_load XA4 G NB pool gB oc HgB); [ exact HE | exact Hlv | exact Hty | exact (i_co _ _ _ _ _ _ _ _ _ (j_l m HI)) | exact Hev ]).
        rewrite Ev. intros b o E. injection E as <- <-. auto.
      - rewrite Hm in Hn. cbn in Hn. exact (proj1 (proj1 (s_eval XA4 G NB pool gB oc Hp HgB ce Hce ss sn e le m HT lv HE) _ _ Hev) Hn).
      - rewrite Hm in Hfs, HX. cbn [negb orb] in Hfs, HX. exact (slot_ex _ _ Hev Hfs HX).
    Qed.
  End EX.

  (* ---- the walk ---- *)
  Variable tab : atab.
  Variable rft : list ident.
  Definition w_good (fd : Clight.fundef) (ks : list ak) (rf : bool) : Prop :=
    (exists f ce, fd = Internal f /\ cext G ce /\ w_fun W bset ce tab rft rf ks f = true) \/ w_sem fd ks rf.
  Hypothesis HTab : forall f ks, a_find f tab = Some ks -> forall b fd, Genv.find_symbol G f = Some b ->
    Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd -> w_good fd ks (mem_i f rft).

  Definition wP (e : env) (le : temp_env) (m : mem) (s : statement) (t : trace) (le' : temp_env) (m' : mem) (out : outcome) : Prop :=
    exec_stmt function_entry2 G e le m s t le' m' out /\
    forall ce ss sn sf sb kc lv rf, cext G ce -> w_chk W bset ce tab rft ss sn sf sb kc lv rf s = true ->
      Tw ss sn sf sb kc le -> EI' lv e -> WInv m ->
      WInv m' /\ WRel m m' /\ Tw ss sn sf sb kc le' /\ (forall v ty, out = Out_return (Some (v, ty)) -> rf = true -> slotw v).
  Definition wF (m : mem) (fd : Clight.fundef) (vargs : list val) (t : trace) (m' : mem) (vres : val) : Prop :=
    eval_funcall function_entry2 G m fd vargs t m' vres /\
    forall ks rf, w_good fd ks rf -> Forall2 akw ks vargs -> WInv m -> WInv m' /\ WRel m m' /\ (rf = true -> slotw vres).

  Lemma undef_in : forall tms t v, (create_undef_temps tms) ! t = Some v -> In t (map fst tms).
  Proof.
    induction tms as [| [x ty] tms IH]; intros t v H; cbn [create_undef_temps map fst In] in *; [ rewrite PTree.gempty in H; discriminate H | ].
    destruct (peq t x) as [-> | Ne]; [ left; reflexivity | right ]. rewrite PTree.gso in H by exact Ne. exact (IH t v H).
  Qed.
  Lemma w_entry : forall ss sn sf sb kc ps ks tms vargs le, params_ok ss sn sf (map fst ps) (map proj ks) = true ->
    l_params sb kc (map fst ps) ks = true -> forallb (fun t => l_free sb kc (fst t)) tms = true ->
    Forall2 akw ks vargs -> bind_parameter_temps ps vargs (create_undef_temps tms) = Some le -> Tw ss sn sf sb kc le.
  Proof.
    intros ss sn sf sb kc ps ks tms vargs le Hpar Hlp Hfr Hva Hbp.
    assert (Hpt : forall t0 v, le ! t0 = Some v ->
              (mem_i t0 ss = true -> SVv pool oc v) /\ (mem_i t0 sn = true -> NPv XA4 G NB pool gB v)
              /\ (mem_i t0 (fst sf) = true -> slotw v) /\ (mem_i t0 (snd sf) = true -> CVv' v)
              /\ (mem_i t0 sb = true -> BV' v) /\ (forall n, kc_find t0 kc = Some n -> v = Vint n)).
    { intros t0 v Hgt. destruct (ObjHelpersBodies.bind_get _ _ _ _ _ _ Hbp Hgt) as [Hu | (i & Hi & Hvi)].
      - pose proof (undef_in _ _ _ Hu) as Hin. apply in_map_iff in Hin as (p & <- & Hin).
        pose proof (proj1 (forallb_forall _ _) Hfr p Hin) as Fr. cbv beta in Fr. unfold l_free in Fr.
        apply andb_prop in Fr as [F1 F2]. apply negb_true_iff in F1.
        apply MtxfBody.create_undef_temps_get in Hu. subst v.
        split; [ | split; [ | split; [ | split; [ | split ] ] ] ]; try (intros _ b o E; discriminate E); [ congruence | ].
        intros n E. rewrite E in F2. discriminate F2.
      - destruct (PrintBodies.forall2_nth_l _ _ _ _ _ Hva Hvi) as (kk & Hkk).
        pose proof (PrintBodies.forall2_nth _ _ _ _ _ _ Hva Hkk Hvi) as Hkv.
        clear -Hpar Hlp Hi Hkk Hkv. revert i ks Hpar Hlp Hi Hkk.
        induction (map fst ps) as [| p qs IH]; intros i ks Hpar Hlp Hi Hkk; [ destruct i; discriminate Hi | ].
        destruct ks as [| k1 ks]; cbn [map params_ok l_params] in Hpar, Hlp; [ discriminate Hpar | ].
        apply andb_prop in Hpar as [Hpk Hr]. apply andb_prop in Hpk as [Hpk Hp4].
        apply andb_prop in Hpk as [Hpk Hp3]. apply andb_prop in Hpk as [Hp1 Hp2].
        apply andb_prop in Hlp as [Hlp Hlr]. apply andb_prop in Hlp as [Hp5 Hp6].
        destruct i as [| i]; cbn [nth_error] in Hi, Hkk; [ | exact (IH i ks Hr Hlr Hi Hkk) ].
        injection Hi as <-. injection Hkk as <-.
        split; [ | split; [ | split; [ | split; [ | split ] ] ] ].
        * intros Hm. rewrite Hm in Hp1. destruct k1 as [[]| | | |]; try discriminate Hp1. exact Hkv.
        * intros Hm. rewrite Hm in Hp2. destruct k1 as [[]| | | |]; try discriminate Hp2. exact Hkv.
        * intros Hm. rewrite Hm in Hp3. destruct k1 as [[]| | | |]; try discriminate Hp3. exact Hkv.
        * intros Hm. rewrite Hm in Hp4. destruct k1 as [[]| | | |]; try discriminate Hp4. exact Hkv.
        * intros Hm. rewrite Hm in Hp5. destruct k1 as [[]| | | |]; try discriminate Hp5. exact Hkv.
        * intros n Hm. rewrite Hm in Hp6. destruct k1 as [[]| | | |]; try discriminate Hp6.
          apply Int.same_if_eq in Hp6. subst n0. exact Hkv. }
    constructor.
    - intros t v Hg. destruct (Hpt t v Hg) as (Q1 & Q2 & _). split; assumption.
    - intros t v Hg. exact (proj1 (proj2 (proj2 (Hpt t v Hg)))).
    - intros t v Hg. exact (proj1 (proj2 (proj2 (proj2 (Hpt t v Hg))))).
    - intros t v Hg. exact (proj1 (proj2 (proj2 (proj2 (proj2 (Hpt t v Hg)))))).
    - intros t v n Hg. exact (proj2 (proj2 (proj2 (proj2 (proj2 (Hpt t v Hg))))) n).
  Qed.

  Ltac chk H := unfold w_chk in H; cbn [SpawnBodies.sw_chk] in H.
  Ltac noret := let E := fresh in intros ? ? E; discriminate E.

  Lemma w_mutual :
    (forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out -> wP e le m s t le' m' out) /\
    (forall m fd vargs t m' vres, eval_funcall function_entry2 G m fd vargs t m' vres -> wF m fd vargs t m' vres).
  Proof.
    apply (exec_stmt_funcall_ind function_entry2 G wP wF); unfold wP, wF.
    - (* Sskip *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (wrel_refl m) (conj T _))). noret.
    - (* Sassign *) intros e le m a1 a2 loc ofs bf v2 v m' Hl1 Hr Hc Ha. split; [ eapply exec_Sassign; eassumption | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. unfold w_store in Hchk.
      apply andb_prop in Hchk as [Hchk X3]. apply andb_prop in Hchk as [Hchk X2]. apply andb_prop in Hchk as [Hchk X1]. unfold l_store in Hchk.
      rewrite <- (sub_ty kc a1) in Ha.
      pose proof (proj2 (sub_ok lp kc e le m (t_k _ _ _ _ _ _ T)) _ _ _ _ Hl1) as Hl2.
      assert (D : DFW m m').
      { apply orb_true_iff in Hchk as [Hchk | Hm]; [ exact (d_store ce Hce ss sn sf sb kc lv e le m T HE _ _ _ _ _ _ _ Hchk X1 X2 X3 Hl2 Ha) | ].
        exact (Mem.unchanged_on_implies _ _ _ _ (mst_store lp pool gB Hp nb0 ce Hce lv e le m HE _ _ _ _ _ _ Hm Hl2 Ha) (fun b z N _ => dfx_mo b z N)). }
      destruct (w_inv m m' HI D) as (I' & R'). refine (conj I' (conj R' (conj T _))). noret.
    - (* Sset *) intros e le m id a v Hev. split; [ exact (exec_Sset _ _ _ _ _ _ _ _ Hev) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk.
      refine (conj HI (conj (wrel_refl m) (conj (set_sound ce Hce ss sn sf sb kc lv e le m T HE id a v HI Hchk Hev) _))). noret.
    - (* Scall *) intros e le m optid a al targs tres cc vf vargs fd t m' vres Hcf Hev Hel Hff Hty _ IHf.
      split; [ exact (exec_Scall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcf Hev Hel Hff Hty (proj1 IHf)) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. unfold w_call in Hchk. apply andb_prop in Hchk as [Hc Ho].
      destruct a; try discriminate Hc. destruct t0; try discriminate Hc.
      apply andb_prop in Hc as [Hc Hof]. apply andb_prop in Hc as [Hlv Hk]. apply negb_true_iff in Hlv.
      cbn [typeof classify_fun] in Hcf. injection Hcf as <- <- <-.
      destruct (a_find i tab) as [ks|] eqn:Ef; [ | discriminate Hk ].
      assert (Hn : e ! i = None).
      { destruct (e ! i) as [[b0 tq]|] eqn:E; [ | reflexivity ]. destruct (proj1 HE _ _ _ E) as (_ & _ & H). congruence. }
      destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Hev Hn) as (b & Hs & ->).
      pose proof (HTab i ks Ef b fd Hs Hff) as Hg.
      pose proof (largs_sound ce Hce ss sn sf sb kc lv e le m T HE al _ vargs ks Hel Hk) as Hva.
      destruct (proj2 IHf ks (mem_i i rft) Hg Hva HI) as (I' & R' & Hres).
      refine (conj I' (conj R' (conj _ _))); [ | noret ].
      destruct optid as [tid|]; cbn [set_opttemp]; [ | exact T ].
      apply andb_prop in Ho as [Ho H2]. apply andb_prop in Ho as [H0 H1]. apply negb_true_iff in H1, H2.
      apply andb_prop in Hof as [Hof Hcl]. apply negb_true_iff in Hcl.
      apply (tm_set ss sn sf sb kc le T tid vres H0); intros Hm; try congruence.
      rewrite Hm in Hof. cbn in Hof. exact (Hres Hof).
    - (* Sbuiltin *) intros e le m optid ef al targs vargs t m' vres Hel Hext.
      split; [ exact (exec_Sbuiltin _ _ _ _ _ _ _ _ _ _ _ _ _ Hel Hext) | ].
      intros ce ss sn sf sb kc lv rf _ Hchk. chk Hchk. discriminate Hchk.
    - (* Sseq_1 *) intros e le m s1 s2 t1 le1 m1 t2 le2 m2 out D1 (_ & IH1) D2 (_ & IH2).
      split; [ exact (exec_Sseq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ D1 D2) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & Q2).
      exact (conj I2 (conj (wrel_trans _ _ _ R1 R2) (conj T2 Q2))).
    - (* Sseq_2 *) intros e le m s1 s2 t1 le1 m1 out D1 (_ & IH1) Hne. split; [ exact (exec_Sseq_2 _ _ _ _ _ _ _ _ _ _ _ D1 Hne) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 _].
      exact (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI).
    - (* Sifthenelse *) intros e le m a s1 s2 v1 b t le' m' out Hev Hbv D (_ & IH).
      split; [ exact (exec_Sifthenelse _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hev Hbv D) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      apply (IH ce ss sn sf sb kc lv rf Hce); [ destruct b; assumption | exact T | exact HE | exact HI ].
    - (* Sreturn None *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (wrel_refl m) (conj T _))). noret.
    - (* Sreturn Some *) intros e le m a v Hev. split; [ exact (exec_Sreturn_some _ _ _ _ _ _ _ Hev) | ].
      intros ce ss sn sf sb kc lv rf _ Hchk T _ HI. chk Hchk.
      refine (conj HI (conj (wrel_refl m) (conj T _))). intros v0 ty E Hrf. injection E as <- _.
      unfold w_ret, l_ret in Hchk. rewrite Hrf in Hchk. cbn [negb orb] in Hchk. apply andb_prop in Hchk as [Hchk X1].
      exact (slot_ex ss sn sf sb kc e le m T _ _ (proj1 (sub_ok lp kc e le m (t_k _ _ _ _ _ _ T)) _ _ Hev) Hchk X1).
    - (* Sbreak *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (wrel_refl m) (conj T _))). noret.
    - (* Scontinue *) intros e le m. split; [ constructor | ]. intros ce ss sn sf sb kc lv rf _ _ T _ HI.
      refine (conj HI (conj (wrel_refl m) (conj T _))). noret.
    - (* Sloop_stop1 *) intros e le m s1 s2 t le' m' out' out D (_ & IH) Hbr.
      split; [ exact (exec_Sloop_stop1 _ _ _ _ _ _ _ _ _ _ _ _ D Hbr) | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 _].
      destruct (IH ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & Q1).
      refine (conj I1 (conj R1 (conj T1 _))). intros v ty E. subst out. inv Hbr. exact (Q1 v ty eq_refl).
    - (* Sloop_stop2 *) intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 out2 out D1 (_ & IH1) Hnc D2 (_ & IH2) Hbr.
      split; [ eapply exec_Sloop_stop2; [ exact D1 | exact Hnc | exact D2 | exact Hbr ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & Q2).
      refine (conj I2 (conj (wrel_trans _ _ _ R1 R2) (conj T2 _))). intros v ty E. subst out. inv Hbr. exact (Q2 v ty eq_refl).
    - (* Sloop_loop *) intros e le m s1 s2 t1 le1 m1 out1 t2 le2 m2 t3 le3 m3 out D1 (_ & IH1) Hnc D2 (_ & IH2) D3 (_ & IH3).
      split; [ eapply exec_Sloop_loop; [ exact D1 | exact Hnc | exact D2 | exact D3 ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. pose proof Hchk as Hchk'. chk Hchk. apply andb_prop in Hchk as [H1 H2].
      destruct (IH1 ce ss sn sf sb kc lv rf Hce H1 T HE HI) as (I1 & R1 & T1 & _).
      destruct (IH2 ce ss sn sf sb kc lv rf Hce H2 T1 HE I1) as (I2 & R2 & T2 & _).
      destruct (IH3 ce ss sn sf sb kc lv rf Hce Hchk' T2 HE I2) as (I3 & R3 & T3 & Q3).
      exact (conj I3 (conj (wrel_trans _ _ _ (wrel_trans _ _ _ R1 R2) R3) (conj T3 Q3))).
    - (* Sswitch *) intros e le m a t v n sl0 le1 m1 out Hev Hsw D (_ & IH).
      split; [ eapply exec_Sswitch; [ exact Hev | exact Hsw | exact D ] | ].
      intros ce ss sn sf sb kc lv rf Hce Hchk T HE HI. chk Hchk.
      destruct (IH ce ss sn sf sb kc lv rf Hce (SpawnBodies.sw_chk_select _ _ _ _ _ _ Hchk) T HE HI) as (I1 & R1 & T1 & Q1).
      refine (conj I1 (conj R1 (conj T1 _))). intros v0 ty E. destruct out; cbn in E; try discriminate E. exact (Q1 v0 ty E).
    - (* internal *) intros m f vargs t e le1 le2 m1 m2 out vres m3 Hentry _ IHb Hor Hfree.
      assert (D : eval_funcall function_entry2 G m (Internal f) vargs t m3 vres)
        by (eapply eval_funcall_internal; [ exact Hentry | exact (proj1 IHb) | exact Hor | exact Hfree ]).
      split; [ exact D | ]. intros ks rf Hg Hva HI.
      destruct Hg as [(f' & ce & Ef & Hce & Hchk) | Hlf]; [ | exact (Hlf _ _ _ _ _ D Hva HI) ].
      injection Ef as <-. unfold w_fun in Hchk. destruct (exps_ok ks vargs Hva) as (ks1 & Ik & Hva1). apply (proj1 (forallb_forall _ _) Hchk) in Ik as Hchk1.
      clear Hchk Hva Ik. rename Hchk1 into Hchk. rename Hva1 into Hva. clear ks. rename ks1 into ks. unfold w_fun0 in Hchk. destruct (sets_of XA4 (map proj ks) f) as [ss sn].
      set (sf := (fresh_of rft (if wx W then [] else ss) (map proj ks) f, kind_params KCel (map fst (fn_params f)) (map proj ks))) in Hchk.
      set (sb := map fst (sel is_ab (map fst (fn_params f)) ks)) in Hchk. set (kc := sel is_ai (map fst (fn_params f)) ks) in Hchk.
      clearbody sf sb kc.
      apply andb_prop in Hchk as [Hchk Hq3]. apply andb_prop in Hchk as [Hchk Hq2]. apply andb_prop in Hchk as [Hbd Hq1].
      inv Hentry.
      match goal with H : alloc_variables _ _ _ _ _ _ |- _ => rename H into Hav end.
      match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => rename H into Hbp end.
      destruct (w_inv m m1 HI (av_unch _ _ _ _ _ _ _ Hav)) as (I1 & R1).
      assert (HE : EI' (map fst (fn_vars f)) e).
      { split; [ | intros x Hx; exact (alloc_vars_has _ _ _ _ _ _ Hav x (mem_i_true _ _ Hx)) ].
        intros x b ty Hx. destruct (alloc_vars_fresh _ _ _ _ _ _ Hav x b ty Hx) as [Hq0 | (Hpl & Hin)];
          [ rewrite PTree.gempty in Hq0; discriminate Hq0 | ].
        assert (Hn : Ple NB b) by exact (Ple_trans _ _ _ (w_nb m HI) Hpl).
        split; [ intros E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ Hp) Hn)) | ].
        split; [ | exact (mem_i_in _ _ Hin) ].
        intros [E | (_ & Q0 & _)]; [ | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q0 Hn)) ].
        subst b. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ HgB) Hn)). }
      pose proof (w_entry ss sn sf sb kc _ ks _ vargs le1 Hq1 Hq2 Hq3 Hva Hbp) as T.
      destruct (proj2 IHb ce ss sn sf sb kc (map fst (fn_vars f)) rf Hce Hbd T HE I1) as (I2 & R2 & _ & Q2).
      assert (D3 : DFW m2 m3).
      { apply (fl_unch _ _ _ _ Hfree). intros b lo hi Hin i _. destruct (boe_in _ _ _ _ _ Hin) as (x & ty & Hx).
        destruct (proj1 HE _ _ _ Hx) as (Hq & Hq' & _). exact (dfx_np b i Hq Hq'). }
      destruct (w_inv m2 m3 I2 D3) as (I3 & R3).
      refine (conj I3 (conj (wrel_trans _ _ _ (wrel_trans _ _ _ R1 R2) R3) _)).
      intros Hrf b o E. subst vres.
      destruct out as [ | | | [[v' t']|] ]; cbn in Hor; try (destruct (fn_return f); try contradiction; discriminate Hor).
      destruct Hor as (_ & Hc). pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Hc) as ->.
      exact (Q2 _ _ eq_refl Hrf b o eq_refl).
    - (* external *) intros m ef targs tres cc vargs t vres m' Hext.
      assert (D : eval_funcall function_entry2 G m (External ef targs tres cc) vargs t m' vres) by (eapply eval_funcall_external; exact Hext).
      split; [ exact D | ]. intros ks rf Hg Hva HI. destruct Hg as [(f' & ce & Ef & _) | Hlf]; [ discriminate Ef | ].
      exact (Hlf _ _ _ _ _ D Hva HI).
  Qed.

  Theorem w_fun_ok : forall fd ks rf, w_good fd ks rf -> w_sem fd ks rf.
  Proof. intros fd ks rf Hg m vargs t m' vres Hev Hva HI. exact (proj2 (proj2 w_mutual _ _ _ _ _ _ Hev) ks rf Hg Hva HI). Qed.
  Theorem w_stmt_ok : forall e le m s t le' m' out, exec_stmt function_entry2 G e le m s t le' m' out ->
    forall ce ss sn sf sb kc lv rf, cext G ce -> w_chk W bset ce tab rft ss sn sf sb kc lv rf s = true ->
      Tw ss sn sf sb kc le -> EI' lv e -> WInv m -> WInv m' /\ WRel m m' /\ Tw ss sn sf sb kc le'.
  Proof.
    intros e le m s t le' m' out Hx ce ss sn sf sb kc lv rf Hce Hc T HE HI.
    destruct (proj2 (proj1 w_mutual _ _ _ _ _ _ _ _ Hx) ce ss sn sf sb kc lv rf Hce Hc T HE HI) as (A & B & C & _). auto.
  Qed.
  (* ---- a body with a clear of the particle flags ---- *)
  Hypothesis W0 : W = [].
  Lemma xc_store : forall m m' bs v, WInv m -> Genv.find_symbol G level_update._gMarioStates = Some bs -> Mem.store Mint8signed m bs 173 v = Some m' -> WInv m' /\ WRel m m'.
  Proof.
    intros m m' bs v H Sb St.
    assert (Np : bs <> pool) by exact (ne_g lp _ _ _ _ Sb Hp eq_refl).
    assert (U : forall P : block -> Z -> Prop, (forall z, 173 <= z < 174 -> ~ P bs z) -> Mem.unchanged_on P m m')
      by (intros P NP; apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St); cbn [size_chunk]; intros i Hi; apply NP; lia).
    assert (I' : LInv0 m').
    { apply (dvm_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' (j_l m H)). apply U. intros z Hz (_ & V). apply V. left.
      exists level_update._gMarioStates. split; [ vm_compute; reflexivity | exact Sb ]. }
    assert (KP : PSL m').
    { intros b o L. apply (proj1 (j_o m H)). rewrite <- L. symmetry. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence. }
    assert (KG : GFP m').
    { intros bpe bg S1 S2. destruct (proj2 (proj2 (j_m m H)) bpe bg S1 S2) as (o & L). exists o. rewrite <- L. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (ne_g lp _ _ _ _ S1 Sb eq_refl). }
    assert (R' : LRel0 m m') by (apply U; intros z Hz (_ & X & _); apply X; left; exists level_update._gMarioStates, 173, 174; split; [ left; reflexivity | auto ]).
    assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
    { intros rs L1. refine (ObjAlloc.rings_keep pool la (fun b _ => b <> bs) _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) (U (fun b _ => b <> bs) (fun z _ X => X eq_refl)) L1).
      - intros j i _ _. congruence.
      - intros i. exact (ne_g lp _ _ _ _ Hl Sb eq_refl). }
    assert (KB : OW.bhv_at G pool m' k0).
    { apply (OW.bhv_at_eq G pool m m' k0); [ | exact (proj2 (proj2 (j_o m H))) ]. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence. }
    assert (KL : LSR m m').
    { apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob m m' H R'));
        [ intros k w _ _ L | intros k w _ _ _ L ]; (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | left; congruence ]). }
    assert (KS : forall j d, (exists L, SK = Some L) -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
    { intros j d _ _ D. apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence. }
    split; [ constructor; [ exact I' | | exact (j9_keep m m' H R') | exact (opt_keep m m' H R' KP KB) | exact (pin_keep m m' H R' KG) | exact (nw_keep m m' H R') | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c m H)) | exact (skp_keep m m' H R' KS) ] | split; [ exact R' | split ] ].
    - destruct (i_ls _ _ _ _ _ _ _ _ _ (j_l m H)) as (rs & fs & L1 & _). intros rs' L1'. rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r m H rs L1).
    - apply U. intros z _ (E & _). exact (Np E).
    - exact KL.
  Qed.
  Section CLR.
    Variables (ce : composite_env) (ss sn : list ident) (sf : list ident * list ident) (sb : list ident) (kc : list (ident * int)) (lv : list ident) (e : env).
    Hypothesis Hce : cext G ce.
    Hypothesis ei_e : EI' lv e.
    Notation wc := (w_chk [] bset ce tab rft ss sn sf sb kc lv false).
    Notation TT := (Tw ss sn sf sb kc).
    Notation ex := (exec_stmt function_entry2 G e).
    Definition slv (v : val) : Prop := forall b o, v = Vptr b o -> exists j, 0 <= j < OW.NSLOT /\ Vptr b o = OW.slot_v pool j.
    Definition SA (o : ptrofs) : Prop := exists j, 0 <= j < OW.NSLOT /\ o = Ptrofs.repr (j * OW.OSZ).
    Lemma wc_ok : forall s le m t le' m' out, wc s = true -> ex le m s t le' m' out -> WInv m -> TT le -> WInv m' /\ WRel m m' /\ TT le'.
    Proof. intros s le m t le' m' out C X I T. rewrite <- W0 in C. exact (w_stmt_ok _ _ _ _ _ _ _ _ X ce ss sn sf sb kc lv false Hce C T ei_e I). Qed.
    Lemma m32_e : forall ty, m32 ty = true -> access_mode ty = By_value Mint32.
    Proof. intros ty H. unfold m32 in H. destruct (access_mode ty) as [[]| | |]; try discriminate H. reflexivity. Qed.
    Lemma lad_at : forall le m a l loc ofs bf d, TT le -> (forall v, le ! a = Some v -> slv v) -> eval_lvalue G e le m l loc ofs bf -> lad ce [a] l = Some d -> 0 <= d <= 608 ->
      loc = pool /\ bf = Full /\ exists j, 0 <= j < OW.NSLOT /\ Ptrofs.unsigned ofs = j * OW.OSZ + d /\ exists o0, SA o0 /\ o0 = Ptrofs.repr (j * OW.OSZ).
    Proof.
      intros le m a l loc ofs bf d T Ha Hl1 Ed Hd.
      assert (Ht : forall t v, le ! t = Some v -> mem_i t [a] = true -> forall b o, v = Vptr b o -> b = pool /\ SA o).
      { intros t v L M b o E. apply mem_i_true in M. destruct M as [<- | []]. destruct (Ha v L b o E) as (j & Hj & Qe). unfold OW.slot_v in Qe. injection Qe as -> ->. split; [ reflexivity | exists j; auto ]. }
      destruct (proj2 (pad_ex ce Hce ss sn sf sb kc lv e le m T ei_e SA [a] Ht) _ _ _ _ Hl1 d Ed) as (-> & (o0 & (j & Hj & Eo) & ->) & ->).
      split; [ reflexivity | split; [ reflexivity | exists j ] ]. split; [ exact Hj | split; [ | exists o0; split; [ exists j; auto | exact Eo ] ] ].
      subst o0. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *. rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; try lia.
      rewrite !Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia.
    Qed.
    Lemma tl_ok : forall s a, tl_chk bset ce tab rft ss sn sf sb kc lv a s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      (forall v, le ! a = Some v -> slv v) -> WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      induction s; intros a C le m t le' m' out X I T Ha; try discriminate C.
      - cbn [tl_chk] in C. apply andb_prop in C as (C1 & C2). apply m32_e in C1. destruct (lad ce [a] e0) as [d |] eqn:Ed; [ | discriminate C2 ].
        assert (Hd : (PK = false /\ d = 108) \/ d = 224 \/ d = 244) by (apply orb_true_iff in C2 as [Q0 | Q0]; [ apply orb_true_iff in Q0 as [Q0 | Q0]; [ apply andb_prop in Q0 as (K0 & Q0); apply negb_true_iff in K0 | ] | ]; apply Z.eqb_eq in Q0; auto).
        apply RenderAnim.assign_inv in X as (b' & o' & bf & v2 & v & Hlv & _ & _ & Has & -> & _).
        destruct (lad_at le m a e0 b' o' bf d T Ha Hlv Ed ltac:(lia)) as (-> & -> & j & Hj & Eo & _).
        inv Has; [ | congruence ]. match goal with Hx : access_mode _ = By_value _ |- _ => rewrite C1 in Hx; injection Hx as <- end.
        match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite Eo in Hs; rename Hs into St end.
        destruct (w_inv m m' I) as (I' & R'); [ | exact (conj I' (conj R' T)) ].
        eapply Mem.store_unchanged_on; [ exact St | ]. cbn [size_chunk]. intros i Hi.
        refine (dfx_off j d 4 i Hj ltac:(lia) ltac:(change OW.OSZ with 608; lia) _ _ Hi _); [ destruct Hd as [(_ & ->) | [-> | ->]]; vm_compute; reflexivity | | ].
        { apply hits_xs; lia. }
        intros (_ & [(j' & d' & _ & Hj' & D' & E) | (r & Ir & _)]); [ | rewrite W0 in Ir; destruct Ir ].
        unfold Dq in D'. change OW.OSZ with 608 in *. destruct Hd as [(K0 & ->) | Hd]; [ rewrite K0 in D' | ]; lia.
      - destruct s1; try discriminate C. cbn [tl_chk] in C. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
        apply negb_true_iff, Pos.eqb_neq in C1.
        apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)];
          [ | exact (wc_ok _ _ _ _ _ _ _ C2 X1 I T) ].
        destruct (wc_ok _ _ _ _ _ _ _ C2 X1 I T) as (I1 & R1 & T1). apply RenderAnim.set_inv in X1 as (v & _ & -> & -> & _).
        exact (IHs2 a C3 _ _ _ _ _ _ X2 I1 T1 ltac:(intros v0 L; rewrite PTree.gso in L by congruence; exact (Ha v0 L))).
    Qed.
    Lemma tm_ok : forall s a bs, tm_chk bset ce tab rft ss sn sf sb kc lv a s = true -> Genv.find_symbol G level_update._gMarioStates = Some bs ->
      forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le -> le ! a = Some (Vptr bs Ptrofs.zero) -> WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      induction s; intros a bs C Sb le m t le' m' out X I T Ha; try discriminate C.
      - cbn [tm_chk] in C. destruct e0 as [ | | | | | | | | | | | l0 f ty | | ]; try discriminate C. destruct l0 as [ | | | | | | l1 ty1 | | | | | | | ]; try discriminate C.
        destruct l1 as [ | | | | | b tb | | | | | | | | ]; try discriminate C.
        destruct tb as [ | | | | [ | | | | | | | S1 [[] [] ] | ] [[] [] ] | | | | ]; try discriminate C. destruct ty1 as [ | | | | | | | S2 [[] [] ] | ]; try discriminate C.
        apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C1, C2. subst b S1.
        assert (Am : access_mode ty = By_value Mint8signed) by (destruct (access_mode ty) as [[] | | | ]; try discriminate C3; reflexivity).
        apply RenderAnim.assign_inv in X as (b' & o' & bf & v2 & v & Hlv & _ & _ & Has & -> & _).
        apply (RenderAnim.lv_fld G e m le a S2 f ty b' o' bf 173 (RenderAnim.fo_ok_lift ce _ S2 f 173 C4 Hce)) in Hlv as (o & L & -> & ->).
        rewrite Ha in L. injection L as <- <-. cbn [typeof] in Has.
        inv Has; [ | congruence ]. match goal with Hx : access_mode _ = By_value _ |- _ => rewrite Am in Hx; injection Hx as <- end.
        match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; change (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 173))) with 173 in Hs;
          destruct (xc_store m m' bs _ I Sb Hs) as (I' & R') end.
        exact (conj I' (conj R' T)).
      - destruct s1; try discriminate C. cbn [tm_chk] in C. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
        apply negb_true_iff, Pos.eqb_neq in C1.
        apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)];
          [ | exact (wc_ok _ _ _ _ _ _ _ C2 X1 I T) ].
        destruct (wc_ok _ _ _ _ _ _ _ C2 X1 I T) as (I1 & R1 & T1). apply RenderAnim.set_inv in X1 as (v & _ & -> & -> & _).
        exact (IHs2 a bs C3 Sb _ _ _ _ _ _ X2 I1 T1 ltac:(rewrite PTree.gso by congruence; exact Ha)).
    Qed.
    Lemma ms_sym : forall m bp v, WInv m -> Genv.find_symbol G mario._gMarioState = Some bp -> Mem.load Mint32 m bp 0 = Some v ->
      exists bs, Genv.find_symbol G level_update._gMarioStates = Some bs /\ v = Vptr bs Ptrofs.zero.
    Proof.
      intros m bp v I Sb L.
      destruct (SymbolicLinking.linkorder_resolves_symbol lp level_update.prog level_update._gMarioStates _ (linked12_LO_lvl lp H12) ltac:(vm_compute; reflexivity)) as (bs & Ss).
      exists bs. split; [ exact Ss | ]. rewrite (proj1 (j_m m I) bp bs Sb Ss) in L. injection L as <-. reflexivity.
    Qed.
    Lemma blk_ok : forall s, blk bset ce tab rft ss sn sf sb kc lv s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      intros s C le m t le' m' out X I T. destruct s; try discriminate C. destruct s1 as [ | | a r | | | | | | | | | | | ]; try discriminate C. destruct r as [ | | | | g ty | | | | | | | | | ]; try discriminate C.
      cbn [blk] in C. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply andb_prop in C1 as (C1 & Cv). apply m32_e in C1. apply negb_true_iff in Cv.
      assert (Eg0 : e ! g = None).
      { destruct (e ! g) as [(bx, tx) |] eqn:Q0; [ | reflexivity ]. destruct (proj1 ei_e _ _ _ Q0) as (_ & _ & Iv). congruence. }
      apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | exact (wc_ok _ _ _ _ _ _ _ C2 X1 I T) ].
      destruct (wc_ok _ _ _ _ _ _ _ C2 X1 I T) as (I1 & R1 & T1). apply RenderAnim.set_inv in X1 as (v & Ev & -> & -> & _).
      destruct (RenderAnim.ev_gvar G e m le g ty v Mint32 Eg0 C1 Ev) as (bg & Sg & Lg). cbn [Mem.loadv] in Lg. rewrite Ptrofs.unsigned_zero in Lg.
      apply orb_true_iff in C3 as [C3 | C3]; [ apply orb_true_iff in C3 as [C3 | C3] | ]; apply andb_prop in C3 as (Eg & C3); apply Pos.eqb_eq in Eg; subst g.
      - refine (tl_ok s2 a C3 _ _ _ _ _ _ X2 I1 T1 _). intros v0 L. rewrite PTree.gss in L. injection L as <-. intros b o ->. exact (proj1 (proj2 (j_o m I)) bg b o Sg Lg).
      - destruct (ms_sym m bg v I Sg Lg) as (bs & Ss & ->). exact (tm_ok s2 a bs C3 Ss _ _ _ _ _ _ X2 I1 T1 (PTree.gss _ _ _)).
      - destruct s2; try discriminate C3. destruct s2_1 as [ | | b l | | | | | | | | | | | ]; try discriminate C3. destruct l as [ | | | | | | | | | | | l0 fi tf | | ]; try discriminate C3.
        apply andb_prop in C3 as (C3 & C7). apply andb_prop in C3 as (C3 & C6). apply andb_prop in C3 as (C4 & C5). apply m32_e in C4.
        destruct (lad ce [a] (Efield l0 fi tf)) as [d |] eqn:Ed; [ | discriminate C6 ]. apply Z.eqb_eq in C6. subst d.
        apply RenderAnim.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)]; [ | exact (wc_ok _ _ _ _ _ _ _ C5 X3 I1 T1) ].
        destruct (wc_ok _ _ _ _ _ _ _ C5 X3 I1 T1) as (I3 & R3 & T3). apply RenderAnim.set_inv in X3 as (w & Ew & -> & -> & _).
        refine (tl_ok s2_2 b C7 _ _ _ _ _ _ X4 I3 T3 _). intros v0 L. rewrite PTree.gss in L. injection L as <-. intros b1 o1 ->.
        rewrite HgB in Sg. injection Sg as <-. pose proof (i_co _ _ _ _ _ _ _ _ _ (j_l m I)) as Lc. rewrite Lg in Lc. injection Lc as ->.
        inv Ew. match goal with Hx : eval_lvalue _ _ _ _ _ _ _ _ |- _ => rename Hx into Hlv end.
        assert (Ha : forall v0, (PTree.set a (Vptr pool oc) le) ! a = Some v0 -> v0 = Vptr pool oc) by (intros v0 L; rewrite PTree.gss in L; congruence).
        destruct (proj2 (pad_ex ce Hce ss sn sf sb kc lv e _ m T1 ei_e (fun o => o = oc) [a]
          ltac:(intros t0 v0 L M b0 o0 E; apply mem_i_true in M; destruct M as [<- | []]; rewrite (Ha v0 L) in E; injection E as <- <-; auto)) _ _ _ _ Hlv 104 Ed) as (-> & (o0 & -> & ->) & ->).
        match goal with Hx : deref_loc _ _ _ _ _ _ |- _ => inv Hx end; try congruence.
        match goal with Hx : access_mode _ = By_value _ |- _ => rewrite C4 in Hx; injection Hx as <- end.
        match goal with Hx : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in Hx; rename Hx into Lp end.
        apply (proj1 (j_o m I)). rewrite <- Lp. f_equal. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
        rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; try lia. rewrite !Ptrofs.unsigned_repr; change Ptrofs.max_unsigned with 4294967295; lia.
    Qed.
    Lemma sq_same : forall va m v m', WpKit.calls G object_helpers._sqrtf va m v m' -> m' = m.
    Proof.
      intros va m v m' (b & fd & t & S & F & H). rewrite (BuddyCalls.sqrtf_res lp b fd H12 S F) in H. inv H.
      match goal with K : external_call _ _ _ _ _ _ _ |- _ => exact (Hsq _ _ _ _ _ _ _ K) end.
    Qed.
    Lemma near_w : forall m b fd g bg t m' v, WInv m -> Genv.find_symbol G NEAR = Some b -> Genv.find_funct G (Vptr b Ptrofs.zero) = Some fd ->
      In g nset -> Genv.find_symbol G g = Some bg -> eval_funcall function_entry2 G m fd [Vptr bg Ptrofs.zero] t m' v -> WInv m' /\ WRel m m' /\ slv v.
    Proof.
      intros m b fd g bg t m' v I S F Ig Sg H. rewrite (LidReal.is_fn_of lp _ _ _ (linked12_LO_object_helpers lp H12) BuddyNear.dm_nst _ _ S F) in H.
      destruct (i_ls _ _ _ _ _ _ _ _ _ (j_l m I)) as (rs & fs & L1 & _).
      assert (V : forall x bx, Genv.find_symbol G x = Some bx -> Mem.valid_block m bx) by (intros x bx Sx; exact (g_valid lp nb0 Hnb0 _ _ _ (w_nb m I) Sx)).
      destruct (NearAny.near6 lp H12 sq_same pool la bg m (nth 6 rs []) t m' v (ne_g lp _ _ _ _ Hp Hl eq_refl) (V _ _ Hl) (V _ _ Hp)) as (U & R); try assumption.
      - intros bx Sx. assert (bx = gol) as -> by (pose proof Hgl as Y; unfold OLP._gObjectLists in Y; unfold object_helpers._gObjectLists in Sx; congruence). split; [ exact (V _ _ Hgl) | exact (i_go _ _ _ _ _ _ _ _ _ (j_l m I)) ].
      - exact (V _ _ Sg).
      - exact (j_n m I g bg Ig Sg).
      - exact (ObjLoop.rings_nth _ _ _ _ L1 6%nat ltac:(unfold OW.NLIST; lia)).
      - destruct (w_inv m m' I) as (I' & R').
        { destruct U as [U1 U2 U3]. constructor; [ exact U1 | intros b0 z k p _ Vb; exact (U2 b0 z k p Vb Vb) | intros b0 z _ Pm; exact (U3 b0 z (Mem.perm_valid_block _ _ _ _ _ Pm) Pm) ]. }
        split; [ exact I' | split; [ exact R' | ] ]. intros b0 o E. destruct R as [-> | (k & Hk & ->)]; [ discriminate E | exists k; split; [ exact Hk | symmetry; exact E ] ].
    Qed.
    Lemma fr_set : forall x v le, fr_t ss sn sf sb kc x = true -> TT le -> TT (PTree.set x v le).
    Proof.
      intros x v le F T. unfold fr_t in F. apply andb_prop in F as (F & F5). apply andb_prop in F as (F & F4). apply andb_prop in F as (F & F3). apply andb_prop in F as (F1 & F2).
      apply negb_true_iff in F2, F3, F4, F5. apply (tm_set ss sn sf sb kc le T x v F1); intros Hm; congruence.
    Qed.
    Lemma nr_ok : forall s, nr bset ce tab rft ss sn sf sb kc lv s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      intros s C le m t le' m' out X I T. unfold nr in C.
      destruct s as [ | | | | | s1 s2 | | | | | | | | ]; try discriminate C. destruct s1 as [ | | | | | s11 s12 | | | | | | | | ]; try discriminate C.
      destruct s11 as [ | | | o f al | | | | | | | | | | ]; try discriminate C. destruct o as [x | ]; [ | discriminate C ]. destruct f as [ | | | | f tf | | | | | | | | | ]; try discriminate C.
      destruct tf as [ | | | | | | tys tr cc | | ]; try discriminate C. destruct s12 as [ | | h rh | | | | | | | | | | | ]; try discriminate C. destruct rh as [ | | | | | x' tx | | | | | | | | ]; try discriminate C.
      destruct s2 as [ | | | | | s21 r | | | | | | | | ]; try discriminate C. destruct s21 as [ | | | | | | c a b | | | | | | | ]; try discriminate C. destruct b; try discriminate C.
      apply andb_prop in C as (C & C8). apply andb_prop in C as (C & C7). apply andb_prop in C as (C & C6). apply andb_prop in C as (C & C5). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3).
      apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C1, C4. subst f x'. apply negb_true_iff in C2.
      apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
      2:{ exfalso. apply Hne. inv X1; match goal with K : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv K end; [ | congruence ].
          match goal with K : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv K end. reflexivity. }
      apply RenderAnim.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (_ & Hne)]; [ | congruence ].
      apply RenderAnim.call_inv in X3 as (ta & tr' & cc' & vf & vargs & fd & vres & Cf & Ef & El & Ff & _ & Ev & -> & _). cbn [typeof classify_fun] in Cf. injection Cf as <- <- <-.
      assert (Hn : e ! NEAR = None).
      { destruct (e ! NEAR) as [[b0 tq]|] eqn:E; [ | reflexivity ]. destruct (proj1 ei_e _ _ _ E) as (_ & _ & H). congruence. }
      destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ef Hn) as (bf & Sf & ->).
      apply existsb_exists in C3 as (g & Ig & C3). rewrite <- W0 in C3.
      pose proof (largs_sound ce Hce ss sn sf sb kc lv e le m T ei_e al _ vargs [AG g] El C3) as Va.
      inversion Va as [ | k v0 ks vs Hv Hvs ]; subst. inversion Hvs; subst. destruct Hv as (bg & Sg & ->).
      destruct (near_w m bf fd g bg t3 m3 vres I Sf Ff Ig Sg Ev) as (I3 & R3 & Sl).
      apply RenderAnim.set_inv in X4 as (w & Ew & -> & -> & _). cbn [set_opttemp] in *.
      assert (w = vres) as -> by (inv Ew; [ match goal with K : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in K; congruence end | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]).
      pose proof (fr_set h vres _ C6 (fr_set x vres le C5 T)) as T3.
      assert (Hh : forall v0, (PTree.set h vres (PTree.set x vres le)) ! h = Some v0 -> slv v0) by (intros v0 L; rewrite PTree.gss in L; injection L as <-; exact Sl).
      assert (Y : forall t0 le0 m0 o0, ex (PTree.set h vres (PTree.set x vres le)) m3 (Sifthenelse c a Sskip) t0 le0 m0 o0 -> WInv m0 /\ WRel m3 m0 /\ TT le0).
      { intros t0 le0 m0 o0 X0. apply RenderAnim.if_inv in X0 as (v1 & [] & _ & _ & X0); [ exact (tl_ok a h C7 _ _ _ _ _ _ X0 I3 T3 Hh) | ].
        inv X0. exact (conj I3 (conj (wrel_refl _) T3)). }
      apply RenderAnim.seq_inv in X2 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & _)].
      - destruct (Y _ _ _ _ X5) as (I5 & R5 & T5). destruct (wc_ok _ _ _ _ _ _ _ C8 X6 I5 T5) as (I6 & R6 & T6).
        exact (conj I6 (conj (wrel_trans _ _ _ R3 (wrel_trans _ _ _ R5 R6)) T6)).
      - destruct (Y _ _ _ _ X5) as (I5 & R5 & T5). exact (conj I5 (conj (wrel_trans _ _ _ R3 R5) T5)).
    Qed.
    (* ---- the red coin's parentObj ---- *)
    Lemma par_store : forall m m' v, WInv m -> slv v -> Mem.store Mint32 m pool (k0 * OW.OSZ + 104) v = Some m' -> WInv m' /\ WRel m m'.
    Proof.
      intros m m' v H Sv St.
      assert (U : forall P : block -> Z -> Prop, (forall z, k0 * OW.OSZ + 104 <= z < k0 * OW.OSZ + 108 -> ~ P pool z) -> Mem.unchanged_on P m m')
        by (intros P NP; apply (Mem.store_unchanged_on _ _ _ _ _ _ _ St); cbn [size_chunk]; intros i Hi; apply NP; lia).
      assert (I' : LInv0 m').
      { apply (dvm_inv lp pool gB la fl bpg gol Hp HgB Hl Hf Hb Hgl k0 Hk0 nb0 Hnb0 m m' (j_l m H)). apply U. intros z Hz (_ & V). apply V. right. right. split; [ reflexivity | right; right; right; exact Hz ]. }
      assert (KP : PSL m').
      { intros b o L. rewrite (Mem.load_store_same _ _ _ _ _ _ St) in L. apply (Sv b o). injection L as L. destruct v; try discriminate L; exact L. }
      assert (KG : GFP m').
      { intros bpe bg S1 S2. destruct (proj2 (proj2 (j_m m H)) bpe bg S1 S2) as (o & L). exists o. rewrite <- L. apply (Mem.load_store_other _ _ _ _ _ _ St). left. exact (ne_g lp _ _ _ _ S1 Hp eq_refl). }
      assert (R' : LRel0 m m') by (apply U; intros z Hz (_ & _ & X); apply X; split; [ reflexivity | exact Hz ]).
      set (RC := fun b z => b = la \/ b = pool /\ exists j, 0 <= j < OW.NSLOT /\ j * OW.OSZ + 96 <= z < j * OW.OSZ + 104).
      assert (URC : Mem.unchanged_on RC m m').
      { apply U. intros z Hz [E | (_ & j & Hj & Hr)]; [ exact (ne_g lp _ _ _ _ Hp Hl eq_refl E) | change OW.OSZ with 608 in *; lia ]. }
      assert (KR : forall rs, OW.rings m pool la = Some rs -> OW.rings m' pool la = Some rs).
      { intros rs L1. refine (ObjAlloc.rings_keep pool la RC _ _ _ m' _ (ne_g lp _ _ _ _ Hp Hl eq_refl) URC L1).
        - intros j i Hj Hi. unfold OW.O_NEXT, OW.O_PREV in Hi. right. split; [ reflexivity | exists j; split; [ exact Hj | lia ] ].
        - intros i. left. reflexivity. }
      assert (KB : OW.bhv_at G pool m' k0).
      { apply (OW.bhv_at_eq G pool m m' k0); [ | exact (proj2 (proj2 (j_o m H))) ]. apply (Mem.load_store_other _ _ _ _ _ _ St). right. unfold OW.O_BHV. cbn [size_chunk]. lia. }
      assert (KL : LSR m m').
      { apply (ListRel.lsr_keep G k0 pool la Hp Hl m m' KR (ls_glob m m' H R')); [ intros k w Hk _ L | intros k w Hk _ _ L ];
          (rewrite (Mem.load_store_other _ _ _ _ _ _ St); [ exact L | right ]); unfold OW.O_CMD, OW.O_FLAGS; change OW.OSZ with 608 in *; cbn [size_chunk]; lia. }
      assert (KS : forall j d, (exists L, SK = Some L) -> 0 <= j < OW.NSLOT -> d = 16 \/ d = 20 -> Mem.load Mint32 m' pool (j * OW.OSZ + d) = Mem.load Mint32 m pool (j * OW.OSZ + d)).
    { intros j d _ _ D. apply (Mem.load_store_other _ _ _ _ _ _ St). right. change OW.OSZ with 608. cbn [size_chunk]. lia. }
    split; [ constructor; [ exact I' | | exact (j9_keep m m' H R') | exact (opt_keep m m' H R' KP KB) | exact (pin_keep m m' H R' KG) | exact (nw_keep m m' H R') | exact (ListRel.lsr_r6 _ _ _ _ _ KL (j_c m H)) | exact (skp_keep m m' H R' KS) ] | split; [ exact R' | split ] ].
      - destruct (i_ls _ _ _ _ _ _ _ _ _ (j_l m H)) as (rs & fs & L1 & _). intros rs' L1'. rewrite (KR rs L1) in L1'. injection L1' as <-. exact (j_r m H rs L1).
      - apply U. intros z Hz (_ & [(j & d & Qj & Hj & D & E) | (r & Ir & _)]); [ | rewrite W0 in Ir; destruct Ir ]. unfold Dq in D. change OW.OSZ with 608 in *. change OW.NSLOT with 240 in *.
        assert (j = k0) by lia. subst j. exact (HQ Qj).
      - exact KL.
    Qed.
    Lemma pst_ok : forall h s, pst bset ce tab rft ss sn sf sb kc lv h s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      (forall v, le ! h = Some v -> slv v) -> WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      intros h s C le m t le' m' out X I T Ha. unfold pst in C. destruct s as [ | | | | | s1 s2 | | | | | | | | ]; try discriminate C. destruct s1 as [ | | x rx | | | | | | | | | | | ]; try discriminate C.
      destruct s2 as [ | l r | | | | | | | | | | | | ]; try discriminate C.
      apply andb_prop in C as (C & C5). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2). apply negb_true_iff, Pos.eqb_neq in C1. apply m32_e in C3.
      destruct (lad ce ss l) as [d |] eqn:Ed; [ | discriminate C4 ]. apply Z.eqb_eq in C4. subst d.
      apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | exact (wc_ok _ _ _ _ _ _ _ C2 X1 I T) ].
      destruct (wc_ok _ _ _ _ _ _ _ C2 X1 I T) as (I1 & R1 & T1). apply RenderAnim.set_inv in X1 as (v0 & _ & -> & -> & _).
      apply RenderAnim.assign_inv in X2 as (b' & o' & bf & v2 & v & Hlv & Er & Cs & Has & -> & _).
      destruct (proj2 (pad_ex ce Hce ss sn sf sb kc lv e _ m T1 ei_e (fun o => o = oc) ss (fun t v1 Hg Hm => proj1 (t_ti _ _ _ _ _ _ T1 t v1 Hg) Hm)) _ _ _ _ Hlv 104 Ed) as (-> & (o0 & -> & ->) & ->).
      inv Has; [ | congruence ]. match goal with Hx : access_mode _ = By_value _ |- _ => rewrite C3 in Hx; injection Hx as <- end.
      match goal with Hs : Mem.storev _ _ _ _ = Some _ |- _ => unfold Mem.storev in Hs; rewrite (oc_off 104 ltac:(change OW.OSZ with 608; lia)) in Hs; rename Hs into St end.
      assert (Sv : slv v).
      { intros b o ->. pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ Cs) as ->. unfold src in C5. destruct r as [ | | | | | h' th | | | | | rc tc | | | ]; try discriminate C5.
        - apply Pos.eqb_eq in C5. subst h'. inv Er; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
          match goal with K : _ ! h = Some _ |- _ => rewrite PTree.gso in K by congruence; exact (Ha _ K _ _ eq_refl) end.
        - destruct rc; try discriminate C5. exfalso. inv Er; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
          match goal with K : sem_cast _ _ _ _ = Some (Vptr _ _) |- _ => pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ K) as -> end.
          match goal with K : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv K end. match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end. }
      destruct (par_store m m' v I Sv St) as (I2 & R2). exact (conj I2 (conj R2 T1)).
    Qed.
    Lemma nc_ok : forall s h, nc bset ce ss sn sf sb kc lv s h = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      out = Out_normal /\ WInv m' /\ WRel m m' /\ TT le' /\ (forall v, le' ! h = Some v -> slv v).
    Proof.
      intros s h C le m t le' m' out X I T. unfold nc in C.
      destruct s as [ | | | | | s1 s2 | | | | | | | | ]; try discriminate C. destruct s1 as [ | | | | | s11 s12 | | | | | | | | ]; try discriminate C.
      destruct s11 as [ | | | o f al | | | | | | | | | | ]; try discriminate C. destruct o as [x | ]; [ | discriminate C ]. destruct f as [ | | | | f tf | | | | | | | | | ]; try discriminate C.
      destruct tf as [ | | | | | | tys tr cc | | ]; try discriminate C. destruct s12 as [ | | u ru | | | | | | | | | | | ]; try discriminate C. destruct ru as [ | | | | | | | | | | ru cu | | | ]; try discriminate C.
      destruct ru as [ | | | | | x' tx | | | | | | | | ]; try discriminate C. destruct cu as [ | | | | tcu acu | | | | ]; try discriminate C.
      destruct s2 as [ | | h1 rh | | | | | | | | | | | ]; try discriminate C. destruct rh as [ | | | | | u' tu | | | | | | | | ]; try discriminate C.
      apply andb_prop in C as (C & C9). apply andb_prop in C as (C & C8). apply andb_prop in C as (C & C7). apply andb_prop in C as (C & C6). apply andb_prop in C as (C & C5). apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3).
      apply andb_prop in C as (C1 & C2). apply Pos.eqb_eq in C1, C4, C5, C6. subst f x' u' h1. apply negb_true_iff in C2.
      apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
      2:{ exfalso. apply Hne. inv X1; match goal with K : exec_stmt _ _ _ _ _ (Scall _ _ _) _ _ _ _ |- _ => inv K end; [ | congruence ].
          match goal with K : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv K end. reflexivity. }
      apply RenderAnim.seq_inv in X1 as [(t3 & le3 & m3 & t4 & X3 & X4) | (_ & Hne)]; [ | congruence ].
      apply RenderAnim.call_inv in X3 as (ta & tr' & cc' & vf & vargs & fd & vres & Cf & Ef & El & Ff & _ & Ev & -> & _). cbn [typeof classify_fun] in Cf. injection Cf as <- <- <-.
      assert (Hn : e ! NEAR = None).
      { destruct (e ! NEAR) as [[b0 tq]|] eqn:E; [ | reflexivity ]. destruct (proj1 ei_e _ _ _ E) as (_ & _ & H). congruence. }
      destruct (MathGeomGated.evar_fun_val _ _ _ _ _ _ _ _ _ Ef Hn) as (bf & Sf & ->).
      apply existsb_exists in C3 as (g & Ig & C3). rewrite <- W0 in C3.
      pose proof (largs_sound ce Hce ss sn sf sb kc lv e le m T ei_e al _ vargs [AG g] El C3) as Va.
      inversion Va as [ | k v0 ks vs Hv Hvs ]; subst. inversion Hvs; subst. destruct Hv as (bg & Sg & ->).
      destruct (near_w m bf fd g bg t3 m3 vres I Sf Ff Ig Sg Ev) as (I3 & R3 & Sl).
      apply RenderAnim.set_inv in X4 as (w & Ew & -> & -> & _). cbn [set_opttemp] in *.
      assert (Sw : slv w).
      { intros b o ->. inv Ew; [ | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ].
        match goal with K : sem_cast _ _ _ _ = Some (Vptr _ _) |- _ => pose proof (CensusV2.sem_cast_vptr_inv _ _ _ _ _ _ K) as -> end.
        match goal with K : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv K; [ | match goal with K1 : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K1 end ] end.
        match goal with K : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in K; injection K as -> end. exact (Sl _ _ eq_refl). }
      apply RenderAnim.set_inv in X2 as (w2 & Ew2 & -> & -> & ->).
      assert (w2 = w) as -> by (inv Ew2; [ match goal with K : (PTree.set _ _ _) ! _ = Some _ |- _ => rewrite PTree.gss in K; congruence end | match goal with K : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv K end ]).
      split; [ reflexivity | split; [ exact I3 | split; [ exact R3 | split; [ exact (fr_set h w _ C9 (fr_set u w _ C8 (fr_set x vres le C7 T))) | ] ] ] ].
      intros v0 L. rewrite PTree.gss in L. injection L as <-. exact Sw.
    Qed.
    Lemma np_ok : forall s, np bset ce tab rft ss sn sf sb kc lv s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      fix IH 1. intros s C le m t le' m' out X I T. destruct s as [ | | | | | s1 s2 | | | | | | | | ]; try discriminate C. destruct s2 as [ | | | | | | c a b | | | | | | | ]; try discriminate C.
      cbn [np] in C. apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
      apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
      2:{ exfalso. exact (Hne (proj1 (nc_ok _ _ C1 _ _ _ _ _ _ X1 I T))). }
      destruct (nc_ok _ _ C1 _ _ _ _ _ _ X1 I T) as (_ & I1 & R1 & T1 & Hh).
      apply RenderAnim.if_inv in X2 as (v1 & q & _ & _ & X2).
      assert (Y : WInv m' /\ WRel m1 m' /\ TT le').
      { destruct q; [ exact (pst_ok _ _ C2 _ _ _ _ _ _ X2 I1 T1 Hh) | ]. apply orb_true_iff in C3 as [C3 | C3]; [ exact (pst_ok _ _ C3 _ _ _ _ _ _ X2 I1 T1 Hh) | exact (IH b C3 _ _ _ _ _ _ X2 I1 T1) ]. }
      destruct Y as (I2 & R2 & T2). exact (conj I2 (conj (wrel_trans _ _ _ R1 R2) T2)).
    Qed.
    Lemma c_ok : forall s, c_chk bset ce tab rft ss sn sf sb kc lv s = true -> forall le m t le' m' out, ex le m s t le' m' out -> WInv m -> TT le ->
      WInv m' /\ WRel m m' /\ TT le'.
    Proof.
      induction s; intros C le m t le' m' out X I T; cbn [c_chk] in C; apply orb_true_iff in C as [C | C];
        try (apply orb_true_iff in C as [C | C]; [ exact (wc_ok _ _ _ _ _ _ _ C X I T) | apply orb_true_iff in C as [C | C]; [ exact (blk_ok _ C _ _ _ _ _ _ X I T) | apply orb_true_iff in C as [C | C]; [ exact (nr_ok _ C _ _ _ _ _ _ X I T) | exact (np_ok _ C _ _ _ _ _ _ X I T) ] ] ]); try discriminate C; apply andb_prop in C as (C1 & C2).
      - apply RenderAnim.seq_inv in X as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)]; [ | exact (IHs1 C1 _ _ _ _ _ _ X1 I T) ].
        destruct (IHs1 C1 _ _ _ _ _ _ X1 I T) as (I1 & R1 & T1). destruct (IHs2 C2 _ _ _ _ _ _ X2 I1 T1) as (I2 & R2 & T2). exact (conj I2 (conj (wrel_trans _ _ _ R1 R2) T2)).
      - apply RenderAnim.if_inv in X as (v1 & b & _ & _ & X). destruct b; [ exact (IHs1 C1 _ _ _ _ _ _ X I T) | exact (IHs2 C2 _ _ _ _ _ _ X I T) ].
    Qed.
  End CLR.
  Theorem c_fun_ok : forall ce ks f, cext G ce -> c_fun bset ce tab rft ks f = true -> w_sem (Internal f) ks false.
  Proof.
    intros ce ks f Hce C m vargs t m' vres Hev Hva HI. unfold c_fun in C. destruct (sets_of XA4 (map proj ks) f) as (ss, sn).
    apply andb_prop in C as (C & C4). apply andb_prop in C as (C & C3). apply andb_prop in C as (C1 & C2).
    inv Hev. match goal with Hx : function_entry2 _ _ _ _ _ _ _ |- _ => inversion Hx as [_ _ _ Hav Hbp]; subst; clear Hx end.
    match type of Hav with alloc_variables _ _ _ _ ?e0 ?m1 => rename e0 into e; rename m1 into ma end.
    assert (D1 : DFW m ma) by exact (av_unch _ _ _ _ _ _ _ Hav).
    destruct (w_inv m ma HI D1) as (I1 & R1).
    assert (HE : EI' (map fst (fn_vars f)) e).
    { split; [ | intros x Hx; exact (alloc_vars_has _ _ _ _ _ _ Hav x (mem_i_true _ _ Hx)) ].
        intros x b ty Hx. destruct (alloc_vars_fresh _ _ _ _ _ _ Hav x b ty Hx) as [Hq0 | (Hpl & Hin)];
          [ rewrite PTree.gempty in Hq0; discriminate Hq0 | ].
        assert (Hn : Ple NB b) by exact (Ple_trans _ _ _ (w_nb m HI) Hpl).
        split; [ intros E; subst b; exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ Hp) Hn)) | ].
        split; [ | exact (mem_i_in _ _ Hin) ].
        intros [E | (_ & Q0 & _)]; [ | exact (Plt_strict _ (Plt_Ple_trans _ _ _ Q0 Hn)) ].
        subst b. exact (Plt_strict _ (Plt_Ple_trans _ _ _ (g_lt lp nb0 Hnb0 _ _ HgB) Hn)). }
    pose proof (w_entry _ _ _ _ _ _ ks _ vargs _ C2 C3 C4 Hva Hbp) as T.
    match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => destruct (c_ok ce _ _ _ _ _ _ e Hce HE _ C1 _ _ _ _ _ _ Hx I1 T) as (I2 & R2 & _) end.
    match goal with Hx : Mem.free_list ?m2 _ = Some _ |- _ => assert (D3 : DFW m2 m');
      [ apply (fl_unch _ _ _ _ Hx); intros b lo hi Hin i _; destruct (boe_in _ _ _ _ _ Hin) as (x & ty & Hx1); destruct (proj1 HE _ _ _ Hx1) as (Hq & Hq' & _); exact (dfx_np b i Hq Hq')
      | destruct (w_inv m2 m' I2 D3) as (I3 & R3) ] end.
    split; [ exact I3 | split; [ exact (wrel_trans _ _ _ (wrel_trans _ _ _ R1 R2) R3) | discriminate ] ].
  Qed.
End SOUND.
Lemma winv_lm : forall {a b : RLim} {lp pool gB la fl gol k0 nb0 Q R9 R4 m}, a = b ->
  WInv (LM := a) lp pool gB la fl gol k0 nb0 Q R9 R4 m -> WInv (LM := b) lp pool gB la fl gol k0 nb0 Q R9 R4 m.
Proof. intros a b lp pool gB la fl gol k0 nb0 Q R9 R4 m -> H. exact H. Qed.
