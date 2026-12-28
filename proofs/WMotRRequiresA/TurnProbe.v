From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjCensus ObjFamily NativeSweep TurnTab.
Import ListNotations.
Module OW := ObjWorld.
Definition c (s:ident) := ObjFamily.clsw OW.sp_scripts ObjCensus.live12 OW.live_bhvs OW.pbc_ids s.
Definition nm := Ctypesdefs.string_of_ident.
Compute (map NativeSweep.sname TurnTab.row_sites).
Compute (map NativeSweep.sname (filter (fun x => TurnTab.tn (fst (fst x))) NativeSweep.open_sites)).
Compute (let lv := OW.live_bhvs in map (fun x => (nm x, ObjFamily.memi x lv, let cx := c x in map nm (filter (fun s => ObjFamily.bl_eqb (c s) cx && negb (TurnTab.tn s)) lv))) TurnTab.tn_list).
