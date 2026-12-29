# Can Mario turn after leaving the road?

**If we wait for these fast drops, the steering opportunity is gone.** The [calculator](pin_after_drop.cpp) found 72,499 modeled drops with speed magnitude at least 290 and enough height to test. In each case Mario moves uphill and outward until he falls too low to land near [Approach B](../../docs/pin-landing.md). Even a glancing wall push would be interesting here. The movement boxes never touch a wall.

This is a finite calculator check of continuations from the [controller archive](return_bank.h). The ground part assumes first-person deceleration. The test does not replay each row in JP, and it does not cover movement changes before leaving the ground.

## Where the turn would have to happen

From 402,571 archived starts, the ground calculator takes each row up to its first drop, stopping at sample 3795 or when the preceding speed magnitude falls below 240. This reproduces the [earlier counts](pin_touchdown.md) of 217,819 first drops, 213,343 of them at Y ≥ −2024. That cutoff allows for the floor query reaching up to 78 units above Mario’s truncated Y. Once below −2024 and still falling, he cannot directly land on the tested patch around Y −1942.4. Counts include repeated histories.

West is decreasing X and downhill is decreasing Z. None of the 213,343 first drops went both ways at once. Here are the fast rows. The last two columns are conservative lower bounds on velocity components over the rest of each ordinary fall, rounded down to whole units.

| Initial travel and sign | Rows | Facing yaw | Highest Y | Uphill | Away from road |
|---|---:|---|---:|---:|---:|
| East, positive | 22,595 | +4320…+7978 | −1938.315 | +196 | +99 |
| West, positive | 32,186 | −4196 | −1938.016 | +241 | +95 |
| West, negative | 17,718 | +24790…+29856 | −1871.965 | +178 | +61 |

The positive rows are already lower than either the −1863 or the −1875.605 supplied start. On the [1188 route](pin_before_inputs.md#closest-approach-via-1188), Mario leaves 1541 at sample 3683 with yaw −4196. Clearing the camera flags at 3684 gives the stick a say in velocity, but no longer gives him room for the needed turn.

## What controls were allowed?

Each fast row begins with zero vertical speed. The screen assumes dry, ordinary freefall without wind, a wing cap, object interference or a fresh A press. At every update it allows all accelerations from −1.5 through +1.5 and sideways speed from −10 through +10, independently, including all intermediate magnitudes. The camera and stick cannot supply every combination. Allowing extra ones makes a miss stronger.

* In `mario_actions_airborne.c`, `act_freefall` calls `common_air_action_step` and `update_air_without_turn`. The latter updates velocity while leaving facing alone. Contact is necessary for a wall or ledge turn. The 24, 50 and 150 values in the tests refer to distinct radii and vertical offsets.
* B in freefall selects a dive. Its initialization in `mario.c` adds 15 and caps forward speed at +48. This ruins a positive high-speed approach. A negative start can keep considerable magnitude. For that reason the calculator repeats the negative rows with a dive allowed at any one update or never. Even this wider set still has at least +167 uphill speed and +57 outward speed. None can turn via contact in time.
* Z selects ground pound, which sets forward speed to zero. The extra height can matter on other routes. It does not preserve the incoming speed here.
* The other 140,844 drops at eligible heights start below 290 in magnitude. The script gives each positive line maximum forward acceleration on every update until the first crossing below −2024, including that last update. It grants at least +48 initially for this estimate. The largest resulting speed is **+291.049194**, short of +301.628540. The longest fall takes 30 updates. Even granting a dive, a negative start at −239 or lower remains negative through that many ordinary updates. The slower calculation covers uninterrupted falls only. An intervening landing or other change needs its own check.

## How the movement boxes work

The script uses single-precision endpoints and the game’s sine and cosine tables, with floating-point contraction disabled. At each step it propagates the speed range, then bounds X and Z velocity and every quarter-step position. The vertical update is independent of the stick here. No fast trajectory needs more than 37 quarter-steps.

On each box it checks the upper and lower wall queries both before movement and during the air steps. It tests the wall plane and projected edge conditions without assuming any particular wall order. For floors and ceilings it uses truncated X and Z, integer edge tests and plane-height ranges. The death plane itself is far below the tested heights. Any possible wall, landing, blocking ceiling or map boundary ends the check as unresolved. This avoids relying on what happens after a bonk or a ledge grab. It also avoids mistaking a change in position from a wall push for new facing.

All fast boxes cleared those tests. This rules out waiting for steering in those modeled falls to connect directly to the working landing. A different last ground movement, an earlier takeoff, a new recharge or a different finish remains open.

## Reproduction

From the PSS proof directory under Ubuntu-24.04, with the project’s existing surface file and archived controller rows in the workspace, run the following.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_after_drop.cpp -o build/pin_after_drop
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_after_drop")
```

Groups 0, 1 and 101 are the three rows of the table. Adding 1000 restricts each row to initial Y ≥ −1943. Group 2101 repeats the negative set with the optional dive. A status of 0 counts boxes that reach below −2024 without a possible contact. This is a static calculation, separate from the Rocq checks and the JP pickup replays.
