# C-up braking on Princess’s Secret Slide

A controller-only run reaches **+131.335876** in the upper tunnel. A separate, deliberately placed state on collision triangle 868 reaches **+333.387573 after 61 updates** from +35. Reaching that triangle in the braking action from a normal entrance and carrying its speed to the lower rail remain open.

**[Access, higher charges and returns to the road](access-and-transfer.md)** — The [JP controller climbs](access-and-transfer.md#climbing-beneath-868) gain 151.792 units uphill and 9.676 in a separate run under 868. The road under 868 spans at most 13.69 units in the exact geometry. The [earlier launches](access-and-transfer.md#earlier-airborne-approaches) land on 853 before the first bend. The best rollout clearance is 231.639. Prepared tests raise the freefall departure to +617.100464. A different test lands on 1510 at +107.998787. The report gives the conditional Rocq bounds and reproduction commands. The original stock ROM comparisons and limited searches follow.

## Reproduce on the stock JP ROM

From Ubuntu-24.04 with the repository’s Mupen64Plus development headers, Rice video, HLE RSP, GCC and Xvfb installed, supply a JP ROM and a new output directory.

```sh
bash replay-braking.sh /path/to/baserom.jp.z64 /path/to/new-output-directory
```

The script checks the ROM digest, uses level select to enter PSS at its normal spawn, and verifies the resulting samples. Tick 0 is the first observed in-stage Mario update. [braking-inputs.csv](braking-inputs.csv) contains independently generated inputs starting at that tick. Each row counts consecutive frames with the same buttons and signed raw stick coordinates. In the normal run the only in-stage button is C-up (8), pressed once with neutral stick. All following inputs are neutral.

Mario crosses the first slope while in `ACT_BRAKING` with C-up active. On normal PSS terrain `apply_slope_decel` subtracts 0.4 from positive speed, then `apply_slope_accel` adds 5.3 times the horizontal component of the floor normal while facing downhill. This test only checks which half of the circle Mario faces. The acceleration has the same magnitude nearly across the slope as it does straight down. The ordinary run reaches (−6570.400, 4146.026, −3933.640) at tick 272 with +131.335876. At 273 he hits the wall and reflects to −131.736053, then knockback reduces his speed to −32.805939 at 274. Source functions are `act_braking`, `apply_slope_decel` and `apply_slope_accel` in `src/game/mario_actions_moving.c`, plus `perform_ground_step` in `src/game/mario_step.c`.

## Controlled comparison on face 868

In the comparison runs the same controller prefix establishes C-up and braking normally. At tick 160 [braking.c](braking.c) changes Mario’s position, cached floor pointer and height, facing yaw, and forward speed. It finds the floor by all nine vertex coordinates. The game updates velocity components and movement on the next tick. The three cases use the following starting fields.

| Case | X, Y, Z | Facing yaw | Forward speed |
| --- | --- | ---: | ---: |
| Toward negative Z | −4048.533333, 4107.389160, 3182.3 | 32176 | 35 |
| Toward positive Z | −3934.233333, 4113.002441, 1154.6 | −576 | 35 |
| B at departure | −3961.182471, 3913.360148, 1836.186032 | −552 | 35 |

Face 868 has floor normal Y = 0.05628225. Speed increases by about 4.8916 per update. The horizontal displacement per quarter is scaled by this small normal Y. This lets Mario build speed almost along a contour of the steep surface.

| Case | First update above 333 | Last supported update and speed | Departure update and speed |
| --- | --- | --- | --- |
| Toward negative Z | 61 at +333.387573 | 115 at +597.534058 | 116 into freefall at +602.425659 |
| Toward positive Z | 61 at +333.387573 | 112 at +582.859253 | 113 into freefall at +587.750854 |
| B at departure | 61 at +333.387573 | 66 at +357.845581 | 67 into airborne butt slide at +355.647095 |

Both neutral departures had the death plane as the next floor and went out of bounds before landing on another floor. The third comparison presses B with neutral stick on update 67. Its airborne butt slide permits steering. A subsequent Wafel search tried 8,500 controller branches across 391 saved high-speed points derived from the conditional face starts. It produced 2,019 airborne butt-slide branches from B without observing a landing on another ordinary floor before speed fell below 100, Mario dropped below Y = −5000, or the 140-update horizon ended.

A second Wafel search focused on steering after the B departure. It ran 37,500 variants from 335 conditional airborne states starting at speeds of at least 200. Mario held a strong turn, then kept, reversed or released it. None reached a new ordinary floor before speed fell below 110, Mario dropped below Y = −4800, or the 115-update horizon ended. Together the two searches leave an open transfer problem between this upper face and the lower rail.
