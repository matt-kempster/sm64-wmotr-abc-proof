# Other ways to land on nim’s T11 rail

**Freefall can feed the second reset.** The useful distinction is between the movement Mario uses to touch 1033 and the one he executes immediately afterward. The source allows several actions to put him into butt slide on the next update. Across the archived approaches, all six families below still come up short on speed, direction or height, even when the calculator grants the action change.

This is a [calculator check](../instrumentation/fast-reset/rail1033_actions.cpp) against the [archived returns](join1033.md). We used the 402,571 records as inputs, continued deceleration as in the [rail search](rail-window.md), and examined 27,125,855 projected endpoints. The projections and the bounds below are conditional. No new starting states were supplied. No emulator was used.

## What has to match

The target is the [second reset](rail-window.md) at **+302 or faster**, facing **−13810** after one ground update. The recorded exit uses +302.046539. The second test permits any exit yaw within 1,536 units (8.4375°). Neither test claims +302 is necessary for all pickups.

The terminal cuboid covers all 18,606 integer columns of 1033. The truncated coordinates are X 656 to 993 and Z −5798 to −5544, with Y −2358 to −2266. We even ignore X and Z when comparing launches. One ground slide can change facing by at most 512. The central landing yaws are therefore −14322 to −13298, or −15858 to −11762 in the wider test. Every one of those 4,097 yaws faces downhill on 1033, which has floor angle −24864 and normal Y 0.970958948. The test requires the slide to still use this slope when Mario acts.

| Air action before touching 1033 | Lowest eligible start Y | Exit ceiling at −13810 | Exit ceiling with ±1536 |
|---|---:|---:|---:|
| Freefall from an edge | −2696 | +298.845 | +300.234 |
| Jump kick | −2756 | +299.805 | +301.194 |
| Forward or backward rollout | −2824 | +300.285 | +301.674 |
| Slide kick → freefall | −2016 | +275.186 | +286.622 |
| Slide kick → bounce → freefall | −2062 | +283.806 | +295.622 |
| Airborne butt slide → freefall without a bounce | −1169 | +261.639 | +267.837 |

The least restrictive ceiling is **+301.674**, still 0.326 short. That row comes from sample 3695 in `walk1205/neighborhood`, row 661. Mario has +293.884 speed and yaw −12594 there. The estimate lets him keep his speed, launch into a rollout, spend 25 air movements accelerating and gain the entire slope allowance. Whether he can actually do any of that is irrelevant to this exclusion.

## What the game does

* **Freefall and jump kick.** On a clean landing, both can select `ACT_FREEFALL_LAND`. In `mario_actions_moving.c`, `common_landing_cancels` checks for a slide before first-person input and the landing timer. On PSS, the normal of 1033 makes it slippery. In `mario.c`, `ACT_BEGIN_SLIDING` selects butt slide for the entire landing yaw range. A stomach slide leaving an edge into freefall is included in the zero vertical speed case.
* **Forward and backward rollout.** They start with vertical velocity +30 and land in `ACT_FREEFALL_LAND_STOP`. With neutral stick and the slide flag, `check_common_landing_cancels` in `mario_actions_stationary.c` can reach `ACT_BEGIN_SLIDING` through `check_common_action_exits`.
* **Slide kick.** A normal second touchdown selects `ACT_SLIDE_KICK_SLIDE`. Without fresh A its edge departure goes to freefall, so this misses the immediate airborne butt slide. There is another path. `act_slide_kick` in `mario_actions_airborne.c` can switch to freefall when the incremented timer exceeds 30 and support is more than 500 below. The first descending bounce resets that timer to zero. Allow the switch on any movement from 31 onward, even if the support gap would prevent it. After a bounce, count from that bounce.
* **Airborne butt slide to freefall.** The same timeout condition can change Mario’s action before landing. In the no-bounce test we allow all but the last movement to steer. The last movement uses freefall. Earlier changes are covered by giving the extra steering budget away. The [one-bounce test](rail-wide.md) also allows this transition.
* **Dive.** The game clips positive forward speed to +48 on entry, even when entered with B from freefall. It ordinarily lands in dive slide. Even granting 128 air updates at +0.16 per update would only get a positive dive to +68.48 before landing. A backward dive stays subject to the sign restriction below.

## Backward bounds

For each action and flight length, work back from the bottom of the rail. Keep the Y range, possible yaw and maximum signed speed together. The [output](../instrumentation/fast-reset/rail1033_actions.txt) gives the lowest integer Y still worth considering for each family. At each archived Y we use the longest permissible duration, which gives the most speed and turn. A high enough Y alone says nothing about the ability to launch or reach the correct X and Z.

Start with vertical speed 0 for freefall from an edge or airborne butt slide, +20 for jump kick, +30 for rollout and +12 for slide kick. Apply gravity of 4 down to −75, or 2 for slide kick. Keeping gravity at 2 even after switching from slide kick to freefall favours greater height. For the final movement of each leg use the better of one or four quarters. Add 100 units per landing for the floor snap, a previous-floor quarter and rounding. On a slide-kick bounce, take half the absolute downward speed **after** gravity, as in `perform_air_step`.

At most two legs are needed for these tests. Even with +37.5 at each start and gravity 2, the excess above a steady −75 sums to at most 3,220.5 per leg. A shortened last movement adds at most 56.25 more, on top of the 100 landing allowance. From at most −325 a flight of 128 movements would therefore end below −2358. This justifies stopping the enumeration.

Grant every launch 512 yaw units and the full local slope gain plus 0.250 for lateral velocity and rounding, using the [same first slide calculation](rail-window.md#numerical-margins-and-scope). Grant a rise of 238 before takeoff, except for slide kick. There we allow 80 extra units even though an immediate `act_crouch_slide` → `ACT_SLIDE_KICK` transition checks B **before** performing ground movement. We do not cover an earlier independent climb to another launch state.

`update_air_without_turn` permits sideways movement but preserves facing. Grant +0.16 per movement, with a separate bound for speeds crossing up through +36. For timer freefall after a turning flight use the [joint speed and steering cost](rail-window.md) for the preceding movements. The calculator checks that the turn and speed bound never decreases with duration. Any no-turn step is covered by spending zero turn budget, since the forward input is still at most one. A backward start cannot become a fast forward slide under these assumptions. The existing sign test retains 10,957 yaw units of margin in the backward half at high speed. If speed passes through zero, or a slide kick sets it to +32, even +40 followed by 128 more gains of +0.16 cannot recover the speed.

## Lateral speed

This detail matters when a timer change puts Mario in freefall. `update_air_without_turn` adds up to 10 units perpendicular to the facing vector **including in stored slide velocity**. At signed speed at least +290 this adds less than 0.175 to its norm, allowing for the trig table and rounding. The ratio 10/290 is below 0.035. Across the central landing range the lowest tabulated cosine is 0.195090324. After allowing for the perpendicular component, sequential stick rotation and normalization, the unit Z component exceeds (0.19 − 0.035 − 0.051)/1.01, hence exceeds 0.100.

For 1033 the slope contribution has components (−1.644377112, −1.737787962). Its projection is at most 1.645 − 1.737 × 0.100. The gain perpendicular to travel adds at most 2.4²/(2 × 290) < 0.010. Add 0.030 for numerical margins, as in the [rail calculation](rail-window.md#numerical-margins-and-scope). Together with 0.175 the sum is less than **1.8**. The central exit therefore needs at least +300.2 entering the slide. For the wider range use the entire grade and numerical allowance of 2.65. For the slower branches, repeat the calculation down to +230 with 0.220 norm allowance, 0.044 lateral fraction, Z above 0.090 and 0.013 for the perpendicular gain. The sum is still below 1.8. Below +230 even adding 10 sideways and 2.4 grade falls below every reported ceiling.

These are calculator and game-source bounds. They leave open different controller approaches, turns before the assumed transition, additional landings and launches, interruptions that change action or facing, cancelled air quarters, and other successful exits. Credit goes to nim for T11, Kieran for the recordings and opening inputs, and BBMaths for the cuboid approach.

## Reproduction

Use the [same static tables and local archive inputs](rail-window.md#reproducing-the-checks) in Ubuntu-24.04 from the PSS project directory.

```bash
f=instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
  "$f/rail1033_actions.cpp" -o build/t11-static/rail1033_actions
(cd build/t11-static && OMP_NUM_THREADS=1 ./rail1033_actions \
  ../../../../../build/pss-tyler/corner-study) >build/rail1033_actions.out
diff --strip-trailing-cr "$f/rail1033_actions.txt" build/rail1033_actions.out
```
