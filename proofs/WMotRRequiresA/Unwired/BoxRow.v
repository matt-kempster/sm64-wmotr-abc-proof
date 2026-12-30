(* BoxRow.v -- TurnRow.turn_ter at bhvExclamationBox from what its loop native does (nat_row).                                    *)
From Coq Require Import ZArith Lia List Bool.
From compcert Require Import Coqlib Integers Floats Values AST Ctypes Clight ClightBigstep Memory Maps Globalenvs.
From SM64.Generated Require object_list_processor behavior_data behavior_script behavior_actions object_helpers level_update mario surface_load area.
From SM64.Proofs Require Import SymbolicLinking RealFrameLinked LinkedTwelve CensusV2 MWFReal.
From SM64.Proofs Require Import HeightInvariant WMotRWorld FrameSplit FrameCalls NoAImpliesNoFlyLinked AGates SpawnInit.
From SM64.Proofs.WMotRRequiresA Require Import FfWorld BhvVM.
From SM64.Proofs.WMotRRequiresA Require ObjWorld ObjInv ObjRing ObjStep ObjLoop ObjPhase ClearKeep BhvStep SlotUpd FpuFloor FpuValue SurfXf SurfObj BoxLoad BoxHold BoxNat BoxEntry SpawnHold CollWalk.
From SM64.Proofs.WMotRRequiresA Require LidHold LidView LidUpd LidPlace TabDef TabsSine HoldTer HoldRow HoldWalk NonTerWalk TurnRow.
From SM64.Proofs.WMotRRequiresA.Unwired Require TurnWalk BoxTurn LidRow.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 120.
#[local] Existing Instance ClearKeep.pf_on.
Module OW := ObjWorld.
