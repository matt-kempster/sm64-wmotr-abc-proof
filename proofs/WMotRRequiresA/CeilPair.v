(* ======================================================================= *)
(* CeilPair (GOAL 2, 2026-12-06; spine via SquishData -> UmiSplit): the    *)
(* CEILING half of the squish pairing, proved from the generated Clight    *)
(* bodies of find_ceil_from_list and find_ceil (surface_collision.c).       *)
(*                                                                          *)
(*   - fclx_value: find_ceil_from_list returns NULL with memory unchanged,  *)
(*     or a surface s of the list with one float h stored through pheight, *)
(*     and s is a HIT at its (x, z) arguments (fcl_hit: the three edge     *)
(*     tests `edge > 0 -> continue` failed, ny <> 0, h is the plane        *)
(*     height);                                                              *)
(*   - fc_pair: the ceiling find_ceil stores into *pceil is NULL -- and    *)
(*     then the returned height is 20000 -- or a surface on a CEILING list *)
(*     (slot 1 of a partition cell) of the entry memory whose hit at the   *)
(*     s16 casts of posX / posZ is exactly the returned height.           *)
(* With FloorHeight.ff_pair this is the pairing SquishData.sq_guard_false  *)
(* needs (a floor hit and a ceiling hit, or NULL / 20000, at one s16 x/z). *)
(* The definitions ceil_head / cedge_ok / fcl_hit(16) live here (moved     *)
(* from SquishData, which imports this file).                              *)
(* ======================================================================= *)

From Coq Require Import ZArith List Lia.
From compcert Require Import Coqlib Errors Maps AST Integers Floats Values Memory Events
  Globalenvs Ctypes Cop Clightdefs Clight ClightBigstep.
From SM64.Generated Require surface_collision.
From SM64.Proofs.WMotRRequiresA Require Import FloorList FloorHeight CeilList.
From SM64.Proofs.WMotRRequiresA Require CeilHeight.
Import ListNotations.

(* ---------------------------------------------------------------------- *)
(* 1. Ceiling heads and ceiling hits.                                      *)
(* ---------------------------------------------------------------------- *)

(* a ceiling list head: slot 1 (SPATIAL_PARTITION_CEILS) of a partition
   cell -- generated find_ceil indexes [cellZ][cellX][1] (offset 8 of the
   24-byte cell, SurfaceNode = 8 bytes, .next at 0) *)
Definition ceil_head (ge : genv) (m : mem) (hd : val) : Prop :=
  exists id bp z x, In id part_ids /\ Genv.find_symbol ge id = Some bp
    /\ (0 <= z < 16)%Z /\ (0 <= x < 16)%Z
    /\ Mem.loadv Mint32 m (Vptr bp (Ptrofs.repr (384 * z + 24 * x + 8))) = Some hd.

Lemma ceil_head_part : forall ge m hd, ceil_head ge m hd -> part_head ge m hd.
Proof.
  intros ge m hd (id & bp & z & x & Hin & Hs & _ & _ & Hl).
  exists id, bp, (Ptrofs.repr (384 * z + 24 * x + 8)). auto.
Qed.

(* find_ceil_from_list's edge tests: `edge > 0` continues, so a hit has
   every edge value <= 0 (the floor's are >= 0: FloorList.edge_ok) *)
Definition cedge_ok (x z xi zi xj zj : int) : bool :=
  negb (Int.lt Int.zero (Int.sub (Int.mul (Int.sub zi z) (Int.sub xj xi))
                                 (Int.mul (Int.sub xi x) (Int.sub zj zi)))).

(* a ceiling hit: FloorList.ffl_hit with the ceiling's edge tests (same
   vertex and normal offsets, same plane height, ny <> 0) *)
Definition fcl_hit (m : mem) (s xv zv : val) (h : float32) : Prop :=
  exists bs os X Z x1 z1 x2 z2 x3 z3 nx ny nz oo,
    s = Vptr bs os /\ xv = Vint X /\ zv = Vint Z
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 10))) = Some (Vint x1)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 14))) = Some (Vint z1)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 16))) = Some (Vint x2)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 20))) = Some (Vint z2)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 22))) = Some (Vint x3)
    /\ Mem.loadv Mint16signed m (Vptr bs (Ptrofs.add os (Ptrofs.repr 26))) = Some (Vint z3)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 28))) = Some (Vsingle nx)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 32))) = Some (Vsingle ny)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 36))) = Some (Vsingle nz)
    /\ Mem.loadv Mfloat32 m (Vptr bs (Ptrofs.add os (Ptrofs.repr 40))) = Some (Vsingle oo)
    /\ cedge_ok X Z x1 z1 x2 z2 = true /\ cedge_ok X Z x2 z2 x3 z3 = true
    /\ cedge_ok X Z x3 z3 x1 z1 = true
    /\ Float32.cmp Ceq ny (Float32.of_bits (Int.repr 0)) = false
    /\ h = plane_h X Z nx ny nz oo.

Definition fcl_hit16 (m : mem) (s xv zv : val) (h : float32) : Prop :=
  fcl_hit m s xv zv h /\ s16v xv /\ s16v zv.

Lemma fcl_hit_transfer : forall M mb b o xv zv h,
    (forall ch z, Mem.load ch M b z = Mem.load ch mb b z) ->
    fcl_hit16 M (Vptr b o) xv zv h -> fcl_hit16 mb (Vptr b o) xv zv h.
Proof.
  intros M mb b o xv zv h F ((bs & os & X & Z & x1 & z1 & x2 & z2 & x3 & z3 & nx & ny & nz & oo & Es & R) & S).
  injection Es as <- <-. cbn [Mem.loadv] in R. rewrite !F in R. split; [| exact S].
  exists b, o, X, Z, x1, z1, x2, z2, x3, z3, nx, ny, nz, oo. split; [reflexivity |]. exact R.
Qed.

(* ---------------------------------------------------------------------- *)
(* 2. find_ceil_from_list: the surface it returns is a hit at (x, z).      *)
(* ---------------------------------------------------------------------- *)

Lemma gt_ii : forall (ge : genv) a b w m,
    sem_binary_operation ge Ogt a tint b tint m = Some w ->
    exists i j, a = Vint i /\ b = Vint j /\ w = Val.of_bool (Int.lt j i).
Proof.
  intros ge a b w m H.
  destruct a as [| i | | | |]; destruct b as [| j | | | |];
    try (cbn in H; first [discriminate H | destruct Archi.ptr64; discriminate H]).
  exists i, j. split; [reflexivity | split; [reflexivity |]].
  assert (E : sem_binary_operation ge Ogt (Vint i) tint (Vint j) tint m
              = Some (Val.of_bool (Int.lt j i))) by reflexivity.
  rewrite E in H. injection H as H. symmetry. exact H.
Qed.

Definition cedge_e (x z xi zi xj zj : ident) : expr :=
  Ebinop Ogt
    (Ebinop Osub
       (Ebinop Omul (Ebinop Osub (tv zi) (tv z) tint) (Ebinop Osub (tv xj) (tv xi) tint) tint)
       (Ebinop Omul (Ebinop Osub (tv xi) (tv x) tint) (Ebinop Osub (tv zj) (tv zi) tint) tint)
       tint)
    (Econst_int (Int.repr 0) tint) tint.

Lemma ev_cedge : forall (ge : genv) e le m x z xi zi xj zj vx vz vxi vzi vxj vzj v,
    le ! x = Some vx -> le ! z = Some vz -> le ! xi = Some vxi -> le ! zi = Some vzi ->
    le ! xj = Some vxj -> le ! zj = Some vzj ->
    eval_expr ge e le m (cedge_e x z xi zi xj zj) v ->
    bool_val v tint m = Some false ->
    exists X Z XI ZI XJ ZJ, vx = Vint X /\ vz = Vint Z /\ vxi = Vint XI /\ vzi = Vint ZI
      /\ vxj = Vint XJ /\ vzj = Vint ZJ /\ cedge_ok X Z XI ZI XJ ZJ = true.
Proof.
  intros ge e le m x z xi zi xj zj vx vz vxi vzi vxj vzj v Hx Hz Hxi Hzi Hxj Hzj H Hb.
  unfold cedge_e, tv in H. ev_inv.
  cbn [typeof] in *.
  repeat match goal with
         | Hs : sem_binary_operation _ Osub _ tint _ tint _ = Some _ |- _ =>
             let E1 := fresh in let E2 := fresh in let E3 := fresh in
             destruct (sub_ii _ _ _ _ _ Hs) as (? & ? & E1 & E2 & E3); clear Hs; subst
         | Hs : sem_binary_operation _ Omul _ tint _ tint _ = Some _ |- _ =>
             let E1 := fresh in let E2 := fresh in let E3 := fresh in
             destruct (mul_ii _ _ _ _ _ Hs) as (? & ? & E1 & E2 & E3); clear Hs; subst
         | Hs : sem_binary_operation _ Ogt _ tint _ tint _ = Some _ |- _ =>
             let E1 := fresh in let E2 := fresh in let E3 := fresh in
             destruct (gt_ii _ _ _ _ _ Hs) as (? & ? & E1 & E2 & E3); clear Hs; subst
         | Hm : Vint _ = Vint _ |- _ => injection Hm as Hm; subst
         end.
  repeat match goal with Hl : le ! ?i = Some ?a, Hl' : le ! ?i = Some ?b |- _ =>
           rewrite Hl in Hl'; injection Hl' as Hl'; subst; clear Hl' end.
  do 6 eexists. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  unfold cedge_ok.
  match goal with Hb : bool_val (Val.of_bool ?c) _ _ = Some false |- _ =>
    destruct c eqn:L; [vm_compute in Hb; discriminate Hb |] end.
  change Int.zero with (Int.repr 0). rewrite L. reflexivity.
Qed.

Ltac hit_ce :=
  repeat match goal with
  | Hv : eval_expr _ _ ?L _ (Ebinop Ogt (Ebinop Osub
            (Ebinop Omul (Ebinop Osub (Etempvar ?zi _) (Etempvar ?z _) _)
                         (Ebinop Osub (Etempvar ?xj _) (Etempvar ?xi _) _) _)
            (Ebinop Omul (Ebinop Osub (Etempvar _ _) (Etempvar ?x _) _)
                         (Ebinop Osub (Etempvar ?zj _) (Etempvar _ _) _) _) _) _ _) ?v,
    Hb : bool_val ?v _ _ = Some false |- _ =>
      eapply (ev_cedge _ _ L _ x z xi zi xj zj) in Hv;
      [| lkup | lkup | lkup | lkup | lkup | lkup | exact Hb];
      clear Hb;
      let E1 := fresh in let E2 := fresh in let E3 := fresh in let E4 := fresh in
      let E5 := fresh in let E6 := fresh "Edge" in
      destruct Hv as (? & ? & ? & ? & ? & ? & E1 & E2 & E3 & E4 & E5 & E6 & ?);
      subst
  | Hi : Vint _ = Vint _ |- _ => injection Hi as Hi; subst
  end.
Ltac hit_cfin :=
  repeat match goal with
  | Hi : Vint _ = Vint _ |- _ => injection Hi as Hi; subst
  | Hi : Vsingle _ = Vsingle _ |- _ => injection Hi as Hi; subst
  end;
  unfold fcl_hit; do 14 eexists;
  repeat (split; [first [reflexivity | eassumption] |]); first [reflexivity | eassumption].

(* the loop invariant: memory untouched, ceil still NULL, the cursor is
   reachable from the head, pheight / x / y / z unchanged *)
Definition InvX (m : mem) (node0 ph xv yv zv : val) (le : temp_env) : Prop :=
  exists nd, le ! surface_collision._surfaceNode = Some nd
    /\ (forall s, on_list m nd s -> on_list m node0 s)
    /\ le ! surface_collision._ceil = Some (Vint Int.zero)
    /\ le ! surface_collision._pheight = Some ph
    /\ le ! surface_collision._y = Some yv
    /\ le ! surface_collision._x = Some xv
    /\ le ! surface_collision._z = Some zv.

Lemma fclx_iter : forall ge e m le t le1 m1 out1 node0 ph xv yv zv,
    cenv_has ge ->
    exec_stmt function_entry2 ge e le m fcl_s1 t le1 m1 out1 ->
    InvX m node0 ph xv yv zv le ->
    (out1 = Out_break /\ m1 = m /\ le1 = le)
    \/ (out1 = Out_continue /\ m1 = m /\ InvX m node0 ph xv yv zv le1)
    \/ (out1 = Out_break /\ exists s h, on_list m node0 s
          /\ le1 ! surface_collision._ceil = Some s
          /\ Mem.storev Mfloat32 m ph (Vsingle h) = Some m1
          /\ fcl_hit m s xv zv h).
Proof.
  intros ge e m le t le1 m1 out1 node0 ph xv yv zv HC H (nd & Hnd & Hreach & Hfl & Hph & Hy & Hxx & Hzz).
  cbv [fcl_s1 fcl_loop surface_collision.f_find_ceil_from_list fn_body Swhile] in H.
  xinv.
  (* the guard said stop: nothing changed *)
  all: try (left; split; [reflexivity | split; reflexivity]).
  (* the two node loads *)
  all: match goal with
       Hs : eval_expr _ _ ?L _ (Efield (Ederef (Etempvar surface_collision._surfaceNode _) _)
                                 surface_collision._surface _) _ |- _ =>
         assert (Hle1 : L ! surface_collision._surfaceNode = Some nd) by (ptg; exact Hnd);
         destruct (sn_surf _ _ _ _ _ _ HC Hle1 Hs)
           as (bn & on & -> & Ls)
       end.
  all: match goal with
       Hn : eval_expr _ _ ?L _ (Efield (Ederef (Etempvar surface_collision._surfaceNode _) _)
                                 surface_collision._next _) _ |- _ =>
         assert (Hle2 : L ! surface_collision._surfaceNode = Some (Vptr bn on)) by (ptg; exact Hnd);
         destruct (sn_next _ _ _ _ _ _ HC Hle2 Hn)
           as (bn' & on' & Eb & Ln); injection Eb as <- <-
       end.
  (* a continue: the cursor moved to next, still reachable *)
  all: try (right; left; split; [reflexivity | split; [reflexivity |]];
            eexists; split; [ptg; reflexivity |];
            split; [intros s0 Hs0; apply Hreach; eapply ol_next; [exact Ln | exact Hs0] |];
            repeat (split; [ptg; assumption |]); ptg; assumption).
  (* the ceiling: pheight written, ceil := surf *)
  all: right; right; split; [reflexivity |].
  all: match goal with
       | Hc : eval_expr _ _ ?L _ (Ebinop Ogt (Ebinop Osub (Etempvar surface_collision._y tint) _ tfloat) _ tint) ?v,
         Hb : bool_val ?v _ _ = Some false |- _ =>
           lazymatch L with context [PTree.set surface_collision._height ?hv _] =>
             let Hhh := fresh "Hhh" in let Hyy := fresh "Hyy" in
             assert (Hhh : L ! surface_collision._height = Some hv) by (ptg; reflexivity);
             assert (Hyy : L ! surface_collision._y = Some yv) by (ptg; exact Hy);
             destruct (CeilHeight.cchk_eval _ _ _ _ _ _ _ Hhh Hyy Hc Hb) as (h0 & -> & Hk)
           end
       end.
  all: repeat match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv Hl end.
  all: repeat match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
         inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end]
       end.
  all: repeat match goal with Hx : (PTree.set _ _ _) ! _ = Some _ |- _ =>
         progress (repeat first [ rewrite PTree.gss in Hx
                                | rewrite PTree.gso in Hx by (let HH := fresh in intro HH; cbv in HH; discriminate HH) ])
       end.
  all: repeat match goal with Hx : Some _ = Some _ |- _ => inv Hx end.
  all: match goal with Hc : sem_cast (Vsingle _) _ _ _ = Some _ |- _ => cbn in Hc; inv Hc end.
  all: match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => inv Ha end;
       try (cbn in *; discriminate).
  all: eexists; eexists; split; [apply Hreach; apply ol_here; exact Ls |].
  all: split; [ptg; reflexivity |].
  all: match goal with Hp : _ ! surface_collision._pheight = Some (Vptr _ _) |- _ =>
         rewrite Hph in Hp; inv Hp end.
  all: match goal with Hm : access_mode _ = By_value _ |- _ => cbn in Hm; inv Hm end.
  all: split; [eassumption |].
  all: hit_v HC.
  all: ofs_fix.
  all: hit_ce.
  all: hit_n.
  all: hit_h.
  all: hit_cfin.
Qed.

Lemma fclx_loop_spec : forall ge e m le t le' m' out node0 ph xv yv zv,
    cenv_has ge ->
    exec_stmt function_entry2 ge e le m fcl_loop t le' m' out ->
    InvX m node0 ph xv yv zv le ->
    out = Out_normal
    /\ ((m' = m /\ le' ! surface_collision._ceil = Some (Vint Int.zero))
        \/ (exists s h, on_list m node0 s
              /\ le' ! surface_collision._ceil = Some s
              /\ Mem.storev Mfloat32 m ph (Vsingle h) = Some m'
              /\ fcl_hit m s xv zv h)).
Proof.
  intros ge e m le t le' m' out node0 ph xv yv zv HC H.
  rewrite fcl_loop_shape in H.
  remember (Sloop fcl_s1 Sskip) as S eqn:ES. revert ES.
  induction H; intros ES HI; try discriminate ES.
  - injection ES as -> ->.
    match goal with Hx : exec_stmt _ _ _ _ _ fcl_s1 _ _ _ _,
                    Hb : out_break_or_return _ _ |- _ =>
      destruct (fclx_iter _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hx HI)
        as [(-> & -> & ->) | [(-> & _ & _) | (-> & s & h & Hs & Hf & Hst & Hh)]];
      inv Hb
    end.
    + destruct HI as (nd & _ & _ & Hfl & _). split; [reflexivity | left; split; auto].
    + split; [reflexivity | right; exists s, h; auto].
  - injection ES as -> ->.
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _,
                    Hb : out_break_or_return _ _ |- _ => inv Hs; inv Hb end.
  - injection ES as -> ->.
    match goal with Hx : exec_stmt _ _ _ _ _ fcl_s1 _ _ _ _,
                    Hn : out_normal_or_continue _ |- _ =>
      destruct (fclx_iter _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hx HI)
        as [(-> & _ & _) | [(-> & -> & HI') | (-> & _)]];
      [inv Hn | | inv Hn]
    end.
    match goal with Hs : exec_stmt _ _ _ _ _ Sskip _ _ _ _ |- _ => inv Hs end.
    eauto.
Qed.

(* THE CONTRACT, with the hit *)
Theorem fclx_value : forall (ge : genv),
    cenv_has ge ->
    forall m node x y z ph t m' vres,
      eval_funcall function_entry2 ge m
        (Internal surface_collision.f_find_ceil_from_list) [node; x; y; z; ph] t m' vres ->
      (m' = m /\ vres = Vint Int.zero)
      \/ (on_list m node vres /\ exists h, Mem.storev Mfloat32 m ph (Vsingle h) = Some m'
            /\ fcl_hit m vres x z h).
Proof.
  intros ge HC m node x y z ph t m' vres H.
  inv H.
  match goal with He : function_entry2 _ _ _ _ _ _ _ |- _ => inv He end.
  match goal with Ha : alloc_variables _ _ _ _ _ _ |- _ => inv Ha end.
  match goal with Hb : bind_parameter_temps _ _ _ = Some _ |- _ =>
    cbn [bind_parameter_temps surface_collision.f_find_ceil_from_list fn_params] in Hb;
    injection Hb as <- end.
  match goal with Hx : exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => rewrite fcl_body_shape in Hx; inv Hx end;
    [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
       congruence].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence (Sset _ _) _) _ _ _ _ |- _ => inv Hx end;
    [| match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end;
       congruence].
  match goal with Hs : exec_stmt _ _ _ _ _ (Sset _ _) _ _ _ _ |- _ => inv Hs end.
  repeat match goal with Hc : eval_expr _ _ _ _ (Ecast _ _) _ |- _ =>
    inv Hc; [| match goal with Hl : eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inv Hl end] end.
  repeat match goal with Hk : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ =>
    inv Hk; [| match goal with Hl : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inv Hl end] end.
  repeat match goal with Hc : sem_cast (Vint _) _ _ ?mm = Some _ |- _ =>
    change (sem_cast (Vint (Int.repr 0)) (typeof (Econst_int (Int.repr 0) tint)) (tptr tvoid) mm)
      with (Some (Vint (Int.repr 0))) in Hc; injection Hc as <- end.
  match goal with Hx : exec_stmt _ _ _ ?L ?mm (Ssequence fcl_loop _) _ _ _ _ |- _ =>
    assert (HI : InvX mm node ph x y z L)
      by (exists node; split; [ptg; reflexivity |]; split; [auto |];
          repeat (split; [ptg; reflexivity |]); ptg; reflexivity)
  end.
  match goal with Hx : exec_stmt _ _ _ _ _ (Ssequence _ _) _ _ _ _ |- _ => inv Hx end.
  - match goal with Hl : exec_stmt _ _ _ _ _ fcl_loop _ _ _ _ |- _ =>
      destruct (fclx_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hl HI) as (_ & Hr) end.
    match goal with Hs : exec_stmt _ _ _ _ _ (Sreturn _) _ _ _ _ |- _ => inv Hs end.
    match goal with Ht : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
      inv Ht; [| match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv Hl end] end.
    match goal with Ho : outcome_result_value _ _ _ _ |- _ => destruct Ho as (_ & Hc) end.
    apply cast_surf_ptr in Hc. subst vres.
    match goal with Hf : Mem.free_list _ _ = Some _ |- _ =>
      cbn [blocks_of_env PTree.elements Mem.free_list] in Hf; injection Hf as <- end.
    destruct Hr as [(-> & Hf) | (s & h & Hs & Hf & Hst & Hh)];
      match goal with Hg : _ ! surface_collision._ceil = Some _ |- _ => rewrite Hf in Hg; inv Hg end.
    + left; auto.
    + right; eauto.
  - match goal with Hl : exec_stmt _ _ _ _ _ fcl_loop _ _ _ _ |- _ =>
      destruct (fclx_loop_spec _ _ _ _ _ _ _ _ _ _ _ _ _ HC Hl HI) as (-> & _) end.
    congruence.
Qed.

Lemma fclx_call : forall (ge : genv) e le m tid args targs tres cc t le' m' out,
    cenv_has ge -> fcl_pinned ge -> e ! surface_collision._find_ceil_from_list = None ->
    exec_stmt function_entry2 ge e le m
      (Scall (Some tid) (Evar surface_collision._find_ceil_from_list (Tfunction targs tres cc)) args)
      t le' m' out ->
    exists node x y z ph fl,
      eval_exprlist ge e le m args targs [node; x; y; z; ph]
      /\ out = Out_normal /\ le' = PTree.set tid fl le
      /\ ((m' = m /\ fl = Vint Int.zero)
          \/ (on_list m node fl /\ exists h, Mem.storev Mfloat32 m ph (Vsingle h) = Some m'
                /\ fcl_hit m fl x z h)).
Proof.
  intros ge e le m tid args targs tres cc t le' m' out HC Hpin He H.
  inv H.
  cbn [typeof classify_fun] in *.
  match goal with Hc : fun_case_f _ _ _ = fun_case_f _ _ _ |- _ => inv Hc end.
  match goal with Hv : eval_expr _ _ _ _ (Evar _ _) _ |- _ => inv Hv end.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inv Hl end; [congruence |].
  match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inv Hd end;
    cbn [access_mode] in *; try discriminate.
  match goal with Hf : Genv.find_funct _ (Vptr _ _) = Some _ |- _ =>
    cbn [Genv.find_funct] in Hf; rewrite pred_dec_true in Hf by reflexivity;
    rewrite (Hpin _ _ ltac:(eassumption) Hf) in * end.
  match goal with Hev : eval_funcall _ _ _ _ _ _ _ _ |- _ =>
    destruct (fcl_args5 _ _ _ _ _ _ Hev) as (node & x & y & z & ph & ->);
    destruct (fclx_value _ HC _ _ _ _ _ _ _ _ _ Hev) as [(-> & ->) | (Ho & h & Hst & Hh)] end.
  - do 6 eexists. split; [eassumption |]. split; [reflexivity |]. split; [reflexivity |]. left; auto.
  - do 6 eexists. split; [eassumption |]. split; [reflexivity |]. split; [reflexivity |]. right; eauto.
Qed.
