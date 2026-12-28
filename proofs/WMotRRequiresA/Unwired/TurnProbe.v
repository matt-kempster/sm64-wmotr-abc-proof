From Coq Require Import ZArith List Bool String.
From compcert Require Import Coqlib AST.
From SM64.Proofs.WMotRRequiresA Require Import BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjFamily ObjLists NativeSweep.
Import ListNotations.
Definition fams (l : list ident) (s : ident) : list ident :=
  filter (fun x => if ObjFamily.cls_dec (ObjFamily.CL x) (ObjFamily.CL s) then true else false) l.
