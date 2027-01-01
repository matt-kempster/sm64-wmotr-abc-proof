(* GeoShc.v (unwired: SlotGfx.SG through a spawn) -- geo_obj_init leaves its second argument in the slot's sharedChild (byte 20), and *)
(* spawn_object_at_origin hands it gLoadedGraphNodes[model] (org_arg).                                                                 *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Values AST Ctypes Cop Clight ClightBigstep Clightdefs Memory Maps Globalenvs.
From SM64.Proofs Require Import SymbolicLinking.
From SM64.Proofs.WMotRRequiresA Require Import BodyFrame ObjWorld ObjAlloc ObjCreate ObjGeo.
From SM64.Proofs.WMotRRequiresA Require ObjSelf RenderAnim.
From SM64.Generated Require graph_node math_util.
Module RA := RenderAnim.
Module MU := math_util.
Module GN := graph_node.
Import ListNotations.
Local Open Scope Z_scope.
Local Transparent Archi.ptr64.
Definition ASG : statement := match GTAIL with Ssequence a _ => a | _ => Sskip end.
Definition REST : statement := match GTAIL with Ssequence _ b => b | _ => Sskip end.
Lemma tail_eq : GTAIL = Ssequence ASG REST. Proof. reflexivity. Qed.
Definition A_SH : expr := Efield (Ederef GP GNO) GN._sharedChild (tptr (Tstruct GN._GraphNode noattr)).
Lemma asg_eq : ASG = Sassign A_SH (Etempvar GN._sharedChild (tptr tvoid)). Proof. reflexivity. Qed.
Lemma lad_SH : ObjSelf.lad CEG [GN._graphNode] A_SH = Some 20. Proof. vm_compute. reflexivity. Qed.
Lemma rest_fx : forall v, exists F', fx CEG GN._graphNode REST [(Mint32, 20, SC v)] = Some F' /\ In (Mint32, 20, SC v) F'.
Proof. intros v. eexists. split; [ vm_compute; reflexivity | cbn [In]; tauto ]. Qed.

Section G.
  Variable ge : genv.
  Variables pool gB : block.
  Hypothesis Hpool : Genv.find_symbol ge ObjSelf.POOL = Some pool.
  Hypothesis HgB : Genv.find_symbol ge ObjSelf.GCO = Some gB.
  Hypothesis Hce : ObjSelf.cext ge CEG.
  Hypothesis Hset : forall b fd, Genv.find_symbol ge GN._vec3f_set = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal MU.f_vec3f_set.
  Hypothesis Hfc : forall b fd, Genv.find_symbol ge GN._vec3f_copy = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal MU.f_vec3f_copy.
  Hypothesis Hsc : forall b fd, Genv.find_symbol ge GN._vec3s_copy = Some b ->
    Genv.find_funct ge (Vptr b Ptrofs.zero) = Some fd -> fd = Internal MU.f_vec3s_copy.
  Variable k : Z.
  Hypothesis Hk : 0 <= k < NSLOT.
  Notation b0 := (k * OSZ).
  Notation ov := (slot_v pool k).
  Notation xs := (exec_stmt function_entry2 ge empty_env).


  Theorem geo_shc : forall m sc pv av t m' vr, eval_funcall function_entry2 ge m (Internal GN.f_geo_obj_init) [ov; sc; pv; av] t m' vr ->
    Mem.valid_block m pool -> (exists i, sc = Vint i) \/ (exists b o, sc = Vptr b o) ->
    Mem.load Mint32 m' pool (b0 + 20) = Some sc /\ Mem.unchanged_on (KP pool b0) m m'.
  Proof.
    intros m sc pv av t m' vr H Hv Nsc. set (F := @nil fact). assert (HF : facts m pool b0 ov F) by apply facts_nil.
    destruct (fcall_inv0 ge GN.f_geo_obj_init m _ t m' vr eq_refl H) as (le & le' & out & Hbd & Hx & _).
    cbn [fn_params GN.f_geo_obj_init bind_parameter_temps] in Hbd. injection Hbd as Hle.
    assert (Hg : le ! GN._graphNode = Some ov).
    { rewrite <- Hle. rewrite !PTree.gso by RA.neq. apply PTree.gss. }
    assert (Hsc' : le ! GN._sharedChild = Some sc) by (rewrite <- Hle; rewrite !PTree.gso by RA.neq; apply PTree.gss).
    destruct d_ok as ((S1 & S2) & (P1 & P2) & (A1 & A2)).
    rewrite GB_eq in Hx.
    apply RA.seq_inv in Hx as [(t1 & le1 & m1 & t2 & X1 & X2) | (X1 & Hne)].
    2:{ apply RA.call_inv in X1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). contradiction. }
    destruct (vcall ge pool gB Hpool HgB Hce k Hk GN._vec3f_set tfloat [tfloat; tfloat; tfloat] (tptr tvoid) GN._scale [ONE; ONE; ONE] D_SC
                MU.f_vec3f_set le m t1 le1 m1 Out_normal F lad_SC S1 S2 Hset
                (fun m0 l ofs vs t0 m1 vr H Vl Hlo => v3set_frame ge m0 l ofs vs t0 m1 vr H Vl Hlo)
                Hg Hv HF X1) as (-> & _ & U1 & HF1).
    pose proof (Mem.valid_block_unchanged_on _ _ _ _ U1 Hv) as Hv1.
    apply RA.seq_inv in X2 as [(t3 & le3 & m3 & t4 & X3 & X4) | (X3 & Hne)].
    2:{ apply RA.call_inv in X3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). contradiction. }
    destruct (vcall ge pool gB Hpool HgB Hce k Hk GN._vec3f_copy tfloat [tptr tfloat] (tptr tvoid) GN._pos [Etempvar GN._pos (tptr tfloat)] D_PS
                MU.f_vec3f_copy le m1 t3 le3 m3 Out_normal _ lad_PS P1 P2 Hfc
                (fun m0 l ofs vs t0 m1 vr H Vl Hlo => v3c_frame ge MU.f_vec3f_copy m0 l ofs vs t0 m1 vr (or_intror eq_refl) H Vl Hlo)
                Hg Hv1 HF1 X3) as (-> & _ & U3 & HF3).
    pose proof (Mem.valid_block_unchanged_on _ _ _ _ U3 Hv1) as Hv3.
    apply RA.seq_inv in X4 as [(t5 & le5 & m5 & t6 & X5 & X6) | (X5 & Hne)].
    2:{ apply RA.call_inv in X5 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E). contradiction. }
    destruct (vcall ge pool gB Hpool HgB Hce k Hk GN._vec3s_copy tshort [tptr tshort] (tptr tvoid) GN._angle [Etempvar GN._angle (tptr tshort)] D_AN
                MU.f_vec3s_copy le m3 t5 le5 m5 Out_normal _ lad_AN A1 A2 Hsc
                (fun m0 l ofs vs t0 m1 vr H Vl Hlo => v3c_frame ge MU.f_vec3s_copy m0 l ofs vs t0 m1 vr (or_introl eq_refl) H Vl Hlo)
                Hg Hv3 HF3 X5) as (-> & _ & U5 & HF5).
    rewrite tail_eq in X6. rewrite asg_eq in X6.
    apply RA.seq_inv in X6 as [(t7 & le7 & m7 & t8 & X7 & X8) | (X7 & Hne)].
    2:{ apply RA.assign_inv in X7 as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & E). contradiction. }
    apply RA.assign_inv in X7 as (b & o & bf & v2 & v & Hl & He & Hc & Has & -> & _).
    destruct (lad_at ge pool gB Hpool HgB CEG Hce GN._graphNode k le m5 _ b o bf 20 Hg Hl lad_SH) as (-> & -> & ->).
    apply RA.ev_temp in He. rewrite Hsc' in He. injection He as <-.
    assert (Ev : v = sc) by (destruct Nsc as [(i & ->) | (x & y & ->)]; cbn in Hc; injection Hc as <-; reflexivity). subst v.
    pose proof (RA.store_by_value ge (typeof A_SH) m5 pool _ Full sc m7 Mint32 eq_refl eq_refl Has) as Hs.
    rewrite (slot_fld k 20 Hk) in Hs by (unfold OSZ; lia).
    destruct (rest_fx sc) as (F' & EF & IF).
    destruct (fx_sound ge pool gB Hpool HgB CEG Hce GN._graphNode k Hk REST _ _ EF _ _ _ _ _ _ X8 Hg) as (_ & _ & HF6 & U6).
    { intros ch d s [E | []]. injection E as <- <- <-. rewrite (Mem.load_store_same _ _ _ _ _ _ Hs).
      destruct Nsc as [(i & ->) | (x & y & ->)]; reflexivity. }
    split; [ exact (HF6 _ _ _ IF) | ].
    assert (U7 : Mem.unchanged_on (KP pool b0) m5 m7).
    { eapply Mem.store_unchanged_on; [ exact Hs | ]. intros i Hi. cbn [size_chunk] in Hi. unfold KP, OSZ in *. intros [Q | Q]; [ exact (Q eq_refl) | lia ]. }
    exact (Mem.unchanged_on_trans _ _ _ _ U1 (Mem.unchanged_on_trans _ _ _ _ U3 (Mem.unchanged_on_trans _ _ _ _ U5 (Mem.unchanged_on_trans _ _ _ _ U7 U6)))).
  Qed.
End G.
