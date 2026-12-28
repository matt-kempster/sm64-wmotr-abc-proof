(* JRBTitleDemo.v -- Verified properties of the SM64 JRB title-screen demo tape (jrb.bin) *)
From Coq Require Import List ZArith Arith Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Record DemoEntry : Type := mkDemoEntry {
  de_timer : nat;
  de_stick_x : Z;
  de_stick_y : Z;
  de_btn : Z
}.

(** Header entry (index 0 in jrb.bin): 12-frame idle header *)
Definition jrb_demo_header : DemoEntry := mkDemoEntry 12%nat (0) (0) 0.

(** The 153 active DemoInput entries of jrb.bin (indices 1..153; index 154 is the 0-timer terminator). *)
Definition jrb_demo_entries : list DemoEntry := [
  mkDemoEntry 60%nat (0) (0) 0;
  mkDemoEntry 1%nat (0) (24) 0;
  mkDemoEntry 1%nat (0) (77) 0;
  mkDemoEntry 34%nat (0) (81) 0;
  mkDemoEntry 6%nat (0) (81) 128;
  mkDemoEntry 3%nat (0) (81) 192;
  mkDemoEntry 7%nat (0) (81) 64;
  mkDemoEntry 8%nat (0) (81) 0;
  mkDemoEntry 107%nat (0) (81) 128;
  mkDemoEntry 4%nat (0) (81) 0;
  mkDemoEntry 1%nat (9) (80) 0;
  mkDemoEntry 1%nat (27) (77) 0;
  mkDemoEntry 1%nat (37) (76) 0;
  mkDemoEntry 1%nat (49) (72) 0;
  mkDemoEntry 3%nat (52) (71) 0;
  mkDemoEntry 2%nat (57) (70) 0;
  mkDemoEntry 1%nat (58) (70) 0;
  mkDemoEntry 3%nat (60) (70) 0;
  mkDemoEntry 2%nat (60) (70) 128;
  mkDemoEntry 7%nat (61) (69) 128;
  mkDemoEntry 8%nat (63) (69) 128;
  mkDemoEntry 1%nat (59) (64) 128;
  mkDemoEntry 1%nat (56) (60) 0;
  mkDemoEntry 1%nat (49) (52) 0;
  mkDemoEntry 3%nat (43) (45) 0;
  mkDemoEntry 3%nat (42) (45) 0;
  mkDemoEntry 1%nat (41) (45) 0;
  mkDemoEntry 1%nat (36) (40) 0;
  mkDemoEntry 1%nat (34) (38) 0;
  mkDemoEntry 1%nat (32) (36) 0;
  mkDemoEntry 2%nat (29) (34) 128;
  mkDemoEntry 1%nat (27) (32) 128;
  mkDemoEntry 1%nat (26) (32) 128;
  mkDemoEntry 1%nat (26) (31) 128;
  mkDemoEntry 2%nat (25) (31) 128;
  mkDemoEntry 1%nat (24) (38) 128;
  mkDemoEntry 1%nat (24) (41) 128;
  mkDemoEntry 1%nat (24) (44) 128;
  mkDemoEntry 1%nat (24) (46) 128;
  mkDemoEntry 1%nat (23) (49) 0;
  mkDemoEntry 1%nat (21) (51) 0;
  mkDemoEntry 1%nat (16) (52) 0;
  mkDemoEntry 7%nat (0) (54) 0;
  mkDemoEntry 1%nat (0) (55) 0;
  mkDemoEntry 1%nat (-16) (58) 0;
  mkDemoEntry 1%nat (-27) (61) 0;
  mkDemoEntry 1%nat (-36) (64) 0;
  mkDemoEntry 1%nat (-54) (69) 128;
  mkDemoEntry 3%nat (-54) (70) 128;
  mkDemoEntry 1%nat (-56) (69) 128;
  mkDemoEntry 2%nat (-57) (69) 128;
  mkDemoEntry 1%nat (-58) (69) 128;
  mkDemoEntry 7%nat (-59) (69) 128;
  mkDemoEntry 2%nat (-59) (69) 0;
  mkDemoEntry 1%nat (-53) (68) 0;
  mkDemoEntry 1%nat (-31) (62) 0;
  mkDemoEntry 1%nat (0) (48) 0;
  mkDemoEntry 1%nat (0) (30) 0;
  mkDemoEntry 1%nat (0) (26) 0;
  mkDemoEntry 1%nat (0) (20) 0;
  mkDemoEntry 1%nat (0) (18) 0;
  mkDemoEntry 1%nat (0) (15) 0;
  mkDemoEntry 1%nat (0) (12) 0;
  mkDemoEntry 1%nat (0) (11) 0;
  mkDemoEntry 1%nat (0) (11) 128;
  mkDemoEntry 12%nat (0) (9) 128;
  mkDemoEntry 4%nat (0) (8) 128;
  mkDemoEntry 17%nat (0) (8) 0;
  mkDemoEntry 8%nat (0) (8) 128;
  mkDemoEntry 1%nat (0) (9) 128;
  mkDemoEntry 5%nat (0) (10) 128;
  mkDemoEntry 2%nat (0) (11) 128;
  mkDemoEntry 1%nat (0) (11) 0;
  mkDemoEntry 1%nat (0) (15) 0;
  mkDemoEntry 1%nat (-8) (18) 0;
  mkDemoEntry 1%nat (-10) (19) 0;
  mkDemoEntry 1%nat (-13) (22) 0;
  mkDemoEntry 10%nat (-15) (23) 0;
  mkDemoEntry 3%nat (-15) (23) 128;
  mkDemoEntry 1%nat (-15) (21) 128;
  mkDemoEntry 1%nat (0) (14) 128;
  mkDemoEntry 16%nat (0) (0) 128;
  mkDemoEntry 12%nat (0) (0) 0;
  mkDemoEntry 17%nat (0) (0) 128;
  mkDemoEntry 15%nat (0) (0) 0;
  mkDemoEntry 13%nat (0) (0) 128;
  mkDemoEntry 1%nat (0) (0) 0;
  mkDemoEntry 1%nat (-12) (0) 0;
  mkDemoEntry 1%nat (-19) (0) 0;
  mkDemoEntry 1%nat (-28) (0) 0;
  mkDemoEntry 1%nat (-33) (0) 0;
  mkDemoEntry 3%nat (-37) (0) 0;
  mkDemoEntry 1%nat (-45) (0) 0;
  mkDemoEntry 1%nat (-52) (0) 0;
  mkDemoEntry 1%nat (-54) (0) 0;
  mkDemoEntry 2%nat (-59) (0) 0;
  mkDemoEntry 5%nat (-61) (0) 0;
  mkDemoEntry 15%nat (-61) (0) 128;
  mkDemoEntry 9%nat (-61) (0) 0;
  mkDemoEntry 2%nat (-61) (0) 128;
  mkDemoEntry 1%nat (-51) (0) 128;
  mkDemoEntry 1%nat (-23) (0) 128;
  mkDemoEntry 5%nat (0) (0) 128;
  mkDemoEntry 1%nat (18) (0) 0;
  mkDemoEntry 1%nat (27) (0) 0;
  mkDemoEntry 1%nat (28) (0) 0;
  mkDemoEntry 1%nat (32) (0) 0;
  mkDemoEntry 1%nat (48) (8) 0;
  mkDemoEntry 1%nat (61) (8) 0;
  mkDemoEntry 4%nat (64) (8) 0;
  mkDemoEntry 1%nat (69) (8) 0;
  mkDemoEntry 1%nat (76) (8) 128;
  mkDemoEntry 2%nat (77) (8) 128;
  mkDemoEntry 6%nat (78) (8) 128;
  mkDemoEntry 5%nat (78) (8) 0;
  mkDemoEntry 6%nat (78) (0) 0;
  mkDemoEntry 11%nat (78) (0) 128;
  mkDemoEntry 1%nat (78) (0) 0;
  mkDemoEntry 6%nat (79) (0) 0;
  mkDemoEntry 1%nat (77) (0) 0;
  mkDemoEntry 3%nat (76) (0) 0;
  mkDemoEntry 3%nat (76) (0) 128;
  mkDemoEntry 2%nat (78) (0) 128;
  mkDemoEntry 8%nat (79) (0) 128;
  mkDemoEntry 13%nat (79) (0) 0;
  mkDemoEntry 12%nat (79) (0) 128;
  mkDemoEntry 4%nat (79) (0) 0;
  mkDemoEntry 1%nat (76) (0) 0;
  mkDemoEntry 1%nat (36) (0) 0;
  mkDemoEntry 9%nat (0) (0) 0;
  mkDemoEntry 10%nat (0) (0) 128;
  mkDemoEntry 1%nat (0) (8) 0;
  mkDemoEntry 1%nat (0) (17) 0;
  mkDemoEntry 1%nat (-11) (27) 0;
  mkDemoEntry 1%nat (-37) (46) 0;
  mkDemoEntry 2%nat (-38) (48) 0;
  mkDemoEntry 3%nat (-39) (49) 0;
  mkDemoEntry 1%nat (-42) (50) 0;
  mkDemoEntry 1%nat (-51) (54) 0;
  mkDemoEntry 1%nat (-56) (57) 0;
  mkDemoEntry 3%nat (-60) (59) 0;
  mkDemoEntry 1%nat (-63) (60) 128;
  mkDemoEntry 13%nat (-64) (60) 128;
  mkDemoEntry 6%nat (-64) (59) 0;
  mkDemoEntry 1%nat (-63) (59) 0;
  mkDemoEntry 1%nat (-56) (56) 0;
  mkDemoEntry 1%nat (-55) (55) 0;
  mkDemoEntry 1%nat (-54) (54) 0;
  mkDemoEntry 1%nat (-47) (49) 0;
  mkDemoEntry 1%nat (-42) (44) 0;
  mkDemoEntry 1%nat (-36) (39) 0;
  mkDemoEntry 1%nat (-21) (26) 0;
  mkDemoEntry 60%nat (-21) (26) 0
].

Definition total_frames (l : list DemoEntry) : nat :=
  fold_left (fun acc e => (acc + de_timer e)%nat) l 0%nat.

Definition count_mask_frames (mask : Z) (l : list DemoEntry) : nat :=
  fold_left (fun acc e => if Z.eqb (Z.land (de_btn e) mask) 0 then acc else (acc + de_timer e)%nat) l 0%nat.

Definition count_neg_stick_y_frames (l : list DemoEntry) : nat :=
  fold_left (fun acc e => if Z.ltb (de_stick_y e) 0 then (acc + de_timer e)%nat else acc) l 0%nat.

Fixpoint last_mask_frame_aux (mask : Z) (cur : nat) (last : nat) (l : list DemoEntry) : nat :=
  match l with
  | [] => last
  | e :: rest =>
      let next_cur := (cur + de_timer e)%nat in
      let next_last := if Z.eqb (Z.land (de_btn e) mask) 0 then last else (next_cur - 1)%nat in
      last_mask_frame_aux mask next_cur next_last rest
  end.

Definition last_mask_frame (mask : Z) (l : list DemoEntry) : nat :=
  last_mask_frame_aux mask 0%nat 0%nat l.

Fixpoint idle_prefix_frames (l : list DemoEntry) : nat :=
  match l with
  | [] => 0%nat
  | e :: rest =>
      if (Z.eqb (de_stick_x e) 0 && Z.eqb (de_stick_y e) 0 && Z.eqb (de_btn e) 0)%bool
      then (de_timer e + idle_prefix_frames rest)%nat
      else 0%nat
  end.

(** Exact tape length and entry count *)
Theorem jrb_demo_entry_count : length jrb_demo_entries = 153%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_demo_total_frames : total_frames jrb_demo_entries = 739%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_demo_idle_prefix : idle_prefix_frames jrb_demo_entries = 60%nat.
Proof. vm_compute. reflexivity. Qed.

(** No Z presses (mask 0x20), no C-button presses (mask 0x0F), no negative stickY *)
Theorem jrb_demo_zero_Z_frames : count_mask_frames 32 jrb_demo_entries = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_demo_zero_C_frames : count_mask_frames 15 jrb_demo_entries = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_demo_zero_neg_stickY_frames : count_neg_stick_y_frames jrb_demo_entries = 0%nat.
Proof. vm_compute. reflexivity. Qed.

(** Exact A-button count and last A frame (0-indexed: f = 664) *)
Theorem jrb_demo_A_frames : count_mask_frames 128 jrb_demo_entries = 337%nat.
Proof. vm_compute. reflexivity. Qed.

Theorem jrb_demo_last_A_frame : last_mask_frame 128 jrb_demo_entries = 664%nat.
Proof. vm_compute. reflexivity. Qed.

(** Post-Chest-4 cutscene delay constants from treasure_chest.inc.c and star spawn *)
Definition chest_spawn_delay_frames : nat := 60%nat.
Definition star_timestop_frames : nat := 112%nat.
Definition post_chest4_delay_frames : nat := (chest_spawn_delay_frames + star_timestop_frames)%nat.

Theorem post_chest4_delay_eq : post_chest4_delay_frames = 172%nat.
Proof. reflexivity. Qed.

(** Exact Chest-4 deadlines *)
Theorem jrb_demo_unfreeze_deadline : forall f_c4 : nat,
  (f_c4 + post_chest4_delay_frames <= total_frames jrb_demo_entries)%nat ->
  (f_c4 <= 567)%nat.
Proof.
  intros f_c4 H. rewrite post_chest4_delay_eq, jrb_demo_total_frames in H. lia.
Qed.

Theorem jrb_demo_post_cutscene_A_deadline : forall f_c4 : nat,
  (f_c4 + post_chest4_delay_frames <= last_mask_frame 128 jrb_demo_entries)%nat ->
  (f_c4 <= 492)%nat.
Proof.
  intros f_c4 H. rewrite post_chest4_delay_eq, jrb_demo_last_A_frame in H. lia.
Qed.

Theorem jrb_demo_strict_A_deadline : forall f_c4 : nat,
  (f_c4 <= 479)%nat ->
  (f_c4 + post_chest4_delay_frames <= last_mask_frame 128 jrb_demo_entries)%nat.
Proof.
  intros f_c4 H. rewrite post_chest4_delay_eq, jrb_demo_last_A_frame. lia.
Qed.
