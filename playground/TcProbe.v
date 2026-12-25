(* probe: which terrain natives walk under "gSurfacesAllocated untouched"
   (ObjSelf.s_fun3, XA = allow-list, no protected own cells) *)
From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST Ctypesdefs Clight.
From SM64.Generated Require object_helpers.
From SM64.Proofs.WMotRRequiresA Require Import ObjTable ObjKit ObjWalk ObjSelf ObjFrame ObjSpawn.
From SM64.Proofs.WMotRRequiresA Require CollisionCensus.
Import ListNotations.
Local Open Scope string_scope.
Definition XA : option (list ident) := Some allow_n.
Definition rnd (st : list s_cand) : list s_cand :=
  let tab := p_tab_of st in
  flat_map (fun c => let '(fid, i, _) := c in
    match s_body fid i with
    | Some (ce, f) =>
        let ok := fun ks => s_fun3 XA [] ce OSZ tab spawn_rft (mem_i fid spawn_rft) ks f in
        let k1 := to_fresh (smart_kinds object_helpers._Object tab f) in
        let k2 := smart_kinds object_helpers._Object tab f in
        let k3 := to_fresh (typed_kinds object_helpers._Object f) in
        let k4 := typed_kinds object_helpers._Object f in
        if ok k1 then [(fid, i, k1)] else if ok k2 then [(fid, i, k2)]
        else if ok k3 then [(fid, i, k3)] else if ok k4 then [(fid, i, k4)] else []
    | None => []
    end) st.
Fixpoint rnds (n : nat) st := match n with O => st | S n' => rnds n' (rnd st) end.
Definition tb : list ident := map (fun c => let '(f, _, _) := c in f) (rnds 40 p_start).
Definition ter_fns : list ident := nodup Pos.eq_dec (flat_map CollisionCensus.code_of CollisionCensus.terrain_bhvs).
Eval vm_compute in (List.length tb, List.length ter_fns).
Eval vm_compute in map string_of_ident (filter (fun f => negb (mem_i f tb)
   && match CollisionCensus.body_of f with nil => false | _ => true end) ter_fns).
