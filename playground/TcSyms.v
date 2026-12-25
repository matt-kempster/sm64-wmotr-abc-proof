(* is gSurfacesAllocated outside SafeB (non_safeb_syms) / known to MWF? *)
From Coq Require Import List Bool.
From SM64.Generated Require surface_load.
From SM64.Proofs Require Import CensusV2 SpawnInit MWFReal.
From SM64.Proofs.WMotRRequiresA Require Import ObjFrame.
Eval vm_compute in map (fun x => (mem_id x non_safeb_syms, mem_id x stored_globals, mem_id x safe_ptr_syms))
  (surface_load._gSurfacesAllocated :: surface_load._gSurfaceNodesAllocated
   :: surface_load._sSurfacePool :: surface_load._sSurfaceNodePool
   :: surface_load._gDynamicSurfacePartition :: surface_load._gStaticSurfacePartition :: nil).
