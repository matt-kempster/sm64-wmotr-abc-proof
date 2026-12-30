# How large a correction would the timer-31 freefall need?

**At least 593.156 units east and at least 811.312 units of net horizontal correction** across the [987 candidate landing times](late1541.md) in this movement model. The easiest case for both lower bounds is row 41, first contact on quarter 4 and the later landing on update 39, quarter 3. The [JP pickup example](spent1541_jp.md) on row 19 needs 933.622 east and a net correction of at least 1,172.812. These lower bounds can come from different inequalities. They cannot be added together.

Imagine summing only Mario’s movement velocities from the first rebound to the 1541 landing. The remaining X/Z displacement has to come from somewhere else, such as the **net** effect of wall pushes. A push in the opposite direction cancels part of an earlier one. The [wall calculation](latepush.md) bounds that help at 224.869 east. Its exclusion already follows from the weaker 452.653 requirement. A contact changing Mario’s action, facing or velocity would require a different calculation.

## Checks on the movement order

In `src/game/mario_actions_airborne.c`, `act_butt_slide_air` increments the timer and tests the height gap before turning. If the timer forces freefall on update 31, the ordinary freefall routine supplies the movement on 31 itself. In `src/game/mario.c`, `set_mario_action_airborne` has no special velocity initialization for freefall. The switch starts a new in-game timer. All update numbers here count from the original flight for bookkeeping.

After a rebound on update 2 or 3 there are therefore 28 or 27 turns left. The ordinary freefall updates have fixed facing but can add sideways movement. The calculation takes [the vertical windows and timer exclusion](late1541.csv) as inputs. It does not independently re-establish which earlier polls can trigger the switch.

## Independent horizontal calculation

[The calculator](lateproj.cpp) loads the rebound centers and the candidate windows. It does not call the earlier horizontal solver. It recomputes the minimum eastward deficit for each of the 86 schedules and compares those minima with [the earlier results](late1541free.csv). All agree within 0.002. The minimum across the 987 possible final quarters is 452.6535339.

A simple improvement comes from measuring progress along **X + kZ**. For a facing bin `a`, let `P = sin(a) + k cos(a)` and `Q = sin(a + 16384) + k cos(a + 16384)`, using the game’s trig table. One movement contributes forward speed times P, plus any sideways speed times Q. Dividing the projected deficit by `sqrt(1 + k²)` gives a lower bound on the length of the net X/Z correction. With k = 5/8 this gives 547.015, still granting independent changes of speed and yaw.

## Keeping the stick costs together

In the ordinary airborne slide and freefall routines, the two effects use the same analog magnitude and relative angle. Let C and S denote the stick’s cosine and sine components scaled by intended magnitude divided by 32. The maximum norm of the game’s 4,096 trig pairs is 1.0000000367621. We allow 1.000001, with C at most 1.

* At these speeds, an update adds at most −1.349 + 1.5 C to forward speed. The game subtracts 0.35, applies the stick and then subtracts one. The 0.001 allowance covers single-precision rounding. Even a 2.86 loss each movement stays well above 32.
* A slide update turns by 512 S with at most 1.01 units of rounding and integer conversion. A freefall update instead adds 10 S sideways. Each accepted quarter allows 0.002 position error per coordinate for arithmetic rounding, including the velocity products.
* For r slide updates turning through at least D, the absolute sum of S is at least `b = max(0,D−1.01r)/512`. The sum of the stick vectors has norm at most `1.000001r`, so their C components sum to at most `sqrt((1.000001r)²−b²)`. This bounds future speed gains and therefore the minimum current speed compatible with the arrival. The same argument starting at the rebound bounds the maximum current speed.

The calculator tries all 27 final yaw bins separately. Within each it bounds the projected contribution of every slide movement over all feasible heading bins, each with its own speed bounds. It gives freefall speed gain at most 0.151 per update for this step. If every feasible P is negative on a particular slide update, using less than full forward input later reduces the attainable projection further. We can then reserve a penalty of `1.5 min(−P) × sum(1−C)` over later freefall moves, using the speed lower bound from the final speed alone. The 0.01 switch in the code chooses between two valid upper estimates. Neither estimate is required to be tight.

For the fixed freefall heading, write each speed as final speed minus all later speed changes. In the sum over freefall, increment j then has coefficient `D = −(j−1)P`, which is nonnegative. Use final speed 288.390625 for the upper estimate because P is negative. If the reserved weights during slide total W and the executed fraction of this freefall movement is f, the combined stick-dependent term is at most

```
−1.349 D − 1.5 W + 1.000001 × sqrt((1.5(D+W))² + (10 f Q)²).
```

This keeps a sideways correction from also receiving the full forward speed gain. The [results](lateproj.csv) include X alone and projections along (4,3) and (32,25). Each column is minimized independently over the indicated window. The calculation uses double precision for these estimates with conservative motion tolerances. It is separate from the Rocq results and does not replay controller inputs.

## Reproduction

Use the [same two-group contact log](spent1541.md#reproduce) and the two late-landing CSVs. From the PSS proof directory in Ubuntu-24.04 run

```sh
g++ -std=c++17 -O3 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/lateproj.cpp -o build/lateproj
build/lateproj instrumentation/fast-reset build/spent1541check.log > build/lateproj.csv
cmp build/lateproj.csv instrumentation/fast-reset/lateproj.csv
```
