# Can the arch route land far enough downhill?

**In the calculator, yes.** Change three sticks on the [known JP approach](../../docs/pin-late.md) and center the stick at the landing. Mario’s first ground quarter catches 894 and 1050 together at +57.394 incoming speed. He then stays on the road. The paired contact happens at the smaller wall radius, unlike the one that starts the box-star flight.

This is a [static calculation](pin_shift_air.cpp). The measured starting point is sample 532 in [pin_arch_jp.py](pin_arch_jp.py). The new inputs have yet to be checked in a JP replay. The calculation keeps the previous camera yaw of +4051 through 537 and holds Mario’s facing at −28708 throughout freefall. It assumes ordinary dry freefall, inherited A, no extra buttons and the same automatic slide transition on landing.

## Three changed sticks

| Sample | Earlier controller line | New candidate |
|---:|---:|---:|
| 533 | (32, 28) | (47, 110) |
| 534 | (52, 20) | (56, 110) |
| 535 | (32, 26) | (75, 110) |
| 536 | (44, 14) | (44, 14) |
| 537 | (−16, 65) | (−16, 65) |
| 538 | Launch poll | (0, 0) |

For the first quarter of 537, Mario reaches Y −1931 above the road at −1942.306. On the second he reaches Y −1948 and snaps to floor 1220. The new landing is **X 1461.556030, Y −1943.703003, Z −2797.003906**, about 12.065 units farther downhill than the prior exact match. X stays above 1456 and Z stays above −2810. That keeps him clear of 894 and 1050 until the first ground movement. The calculator also checks the other static triangles, including the lower face 1051.

| Quarter on 538 | Proposed X, Z | Result |
|---:|---|---|
| 1 | 1455.93274, −2810.06323 | Radius 24 catches 894 then 1050. Mario ends at 1479.99927, −2786.13818 on 1541. |
| 2 | 1474.37598, −2799.19751 | Still on 1541. The first push put him too far east to cross the edge. |
| 3 | 1468.75269, −2812.25684 | Both queries contact 1050. Mario moves onto 1584. |
| 4 | 1500.37927, −2825.49268 | The larger query contacts 1050 again. |

Changing only 533 to (48, 110) moves the first proposal to X 1456.00684. The centered launch misses 894 by less than 0.007 units. Full stick on 538 can recover that contact in the model. With (47, 110), all 754 direction bins between −2864 and +9199 relative to stored slide yaw give the radius-24 pair and stay grounded. With (48, 110), the range is −1696 through +9423, or 695 bins. These are relative directions in the game’s lookup table. The centered example needs no assumption about stored slide yaw.

A second, less delicate schedule uses (34, 86), (84, 102), (−35, 109), (56, 112), (93, 92) on 533–537. It lands at X 1459.373169, Z −2797.914063 with +58.424751. Centering on 538 proposes X 1455.59094 and Z −2811.99756 on the first quarter. Here 2,884 of the 4,096 full stick directions also give the smaller pair. Again every sampled pair stays grounded.

## Why change at least three polls?

Take the original five sticks above and let any two of them vary. The calculator puts the 65,536 raw pairs for each poll into 1,360 boxes enclosing the possible forward and sideways changes. Each box retains the extremes of both components and allows them independently. For all ten choices of polls it checks every pair of boxes. This covers 42,949,672,960 raw assignments including repeats.

The interval screen allows all magnitudes and directions of the slide stick separately from the air inputs. It bounds loss between 0.95 and 1 and splits the sideways sine into 32 ranges when needed. At each step the endpoints enclose the same binary32 additions, products, divisions and square roots in the slide formulas. None of the boxes can produce both X ≤ 1456.01 and Z ≤ −2809.99 at the first proposal. Those inequalities relax the projected edges of 894 and 1050.

So three is the minimum number of changed air polls **for this particular five-poll comparison**. This assumes landing on the second quarter of 537 on 1220 or 1541, no intervening position correction, and a paired collision directly from the first proposed position. It does not cover earlier changes, a different camera, a prior wall push, a changed landing phase or a different movement action. This is a calculator result, separate from the Rocq checks.

## Why another wall contact matters

I gave the last air input more sideways speed. In the `alt` search, 701,255 landings passed the initial position filter. Over all the slide directions tried there were 11,528,403 first-quarter lower pairs and no immediate airborne launches. That is a count of combinations, including repeated states. In the `tune` search, I weighted the first four forward accelerations by the remaining travel time and varied the fifth direction separately. Another 42,478 trial landings passed the filter. They gave 2,275,152 pairs and no launch.

The largest westward component found in the first search was 32.373875. The five inputs were (72, 120), (72, 120), (115, 120), (115, 120), (−120, 40), followed by a full slide input at +11776 relative to stored slide yaw. The landing on 1541 was X 1464.007446, Z −2797.989746 at +57.185658.

| Quarter | Proposed X, Z | Result |
|---:|---|---|
| 1 | 1455.95398, −2810.00049 | The smaller pair pushes Mario to X 1479.99963. |
| 2 | 1471.94617, −2798.14893 | Clear. |
| 3 | 1463.89270, −2810.15967 | Both wall checks catch 1050 and move him to X 1505.99841. |
| 4 | 1497.94495, −2822.41235 | Another 1050 contact. He stays on 1584. |

### What the interval check contributes

Run `bounds` for the checks used alongside [PinShift](../../proofs/PinShift.v). Over all raw pads at camera +4051, the effective forward and sideways inputs, obtained by dividing the two computed contributions by 1.5 and 10, have squared length below 1.0001. The forward speed stays within 44…60 from the supplied sample 532. The calculator budgets rounding per input for three speed operations and for the two Z products, one sum and up to four position additions. It also includes the errors in replacing the two coefficients with −0.92563 and +0.37843. The resulting allowances are under 0.000023 speed and 0.001071 position. Rocq allows 0.001 and 0.004 respectively.

The interval calculation splits forward speed and sideways velocity into quarter-unit intervals and slide steering into 32 intervals, with arbitrary magnitude. It gets westward speed below 35.676 and downhill speed below 61.977. In the two-wall model, after the lower pair, crossing X 1456 requires at least three more quarters. For a clean approach the fourth proposed X is at least 1450, and Z at least −2837. This follows from a starting X of at least 1479.856 and Z at least −2786.28, with even 38 westward and 66 downhill allowed for three quarters. The Z estimate here assumes no intervening displacement. The [main report](../../docs/pin-shift.md) explains the complementary upper bound on Z.

On the rectangle X 1450…1456, Z −2837…−2810, with the lower wall query at Y −1936…−1900, the calculator checks all three projected edges of 1050 by intervals, checks its presence in each relevant cell and bounds signed plane distance between −6.000 and +0.156. Its radius-24 push alone returns X to at least 1473.844. Both walls in the same lower query use the original point for testing. The correction by 894 has no X component. This covers the specified approach to the edge. A different floor, height, earlier collision, later landing phase or extra movement could change the conclusion.

## Collision checks and reproduction

The candidate check follows `update_mario_geometry_inputs` (offset 60, radius 50, then offset 30, radius 24), `perform_air_quarter_step` (offsets 150 and 30, both radius 50), and `perform_ground_quarter_step` (offset 30, radius 24, then offset 60, radius 50). It rejects an earlier wall contact or missing floor, checks the Y comparison at each air quarter and checks that the mesh has no ceiling above the tested rectangle. It uses the existing local surface file and the shared [motion calculator](../late-1042/search/motion.h).

In the PSS proof directory under Ubuntu-24.04, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_shift_air.cpp -o build/pin_shift_air
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_shift_air")
```
