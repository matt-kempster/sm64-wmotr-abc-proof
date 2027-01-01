# Can the first bounce lead to a different spot on 1033?

**No archived approach survives even if we let Mario land anywhere on 1033.** In this test the next ground slide must still launch from the slope of 1033 with at least +302 speed and facing −13810. The [earlier test](rail-window.md#can-a-first-bounce-buy-the-missing-steering-time) had fixed the landing near X 691 on nim’s T11. Here we grant all 18,606 truncated X/Z columns on the triangle, every ordinary stick and a full 512 yaw units during that last slide. No particular takeoff X, Z or stored slide yaw is required.

nim identified T11 and Kieran developed the original movie and savestate. The [calculator](../instrumentation/fast-reset/rail1033_wide.cpp) starts with the same 402,571 archived return records and 27,125,855 projected ground endpoints as [the earlier sweep](rail-window.md). These are potential ways to arrive, including generous movement permissions. Their inclusion does not certify controller reachability. This test used the projections only. It ran no emulator and supplied no new starting state.

## Working backwards

Keep three integers together. Count `f` air movements through the first bounce on any quarter, then `n` more through contact with 1033 on quarter `q`. In a single airborne butt slide, gravity applies before the bounce halves and reverses the vertical velocity. Use the [same drop equations](rail-window.md#can-a-first-bounce-buy-the-missing-steering-time) from zero initial vertical speed. Grant both contacts a snap of up to 81 units upwards and one downwards, including rounding. This relaxes a local limit from the older landing.

For signed second-leg drop D, the bounce Y must lie between −2358 + D − 81 and −2266 + D + 1. Add the first-leg drop, with the same snap allowance, to get the launch Y. Even with this leeway, the departure remains below −325 and the bounce below −240. A bounce below −2700 cannot rise to the target. The first leg is already too long at 60 movements and the second at 70. Longer falls only increase those discrepancies. The surviving durations span at most 62 air movements.

Allow the [turn and forward acceleration budget](rail-window.md#why-speed-and-steering-cannot-be-spent-twice) on every air update. For each intermediate facing bin, charge for the minimum turn to the bin and separately for the minimum turn from that bin to the rail. Starting from the launch speed ceiling, sum the two upward-rounded speed allowances. The slope and rounding on the exit add at most 1.414. For flights past 30 updates we also allow the [timer freefall](rail-actions.md#lateral-speed), granting 1.800 on exit and an extra 2.51 units of lateral movement per quarter from air movement 31. At fixed facing we can allow the same forward input and set the turn input to zero. Even allowing +0.16 gain on each of 62 updates, the +302 exit requires at least 302 − 1.800 − 62 × 0.16 = +290.28 throughout. We round this down to +290 for movement bounds. The calculation still requires ordinary gravity and an immediate exit using 1033. In particular it grants a slide on arrival even if the actual action would prevent one.

## Where the two approaches fail

The [results](../instrumentation/fast-reset/rail1033_wide.txt) start with 5,926 timing triples. Of these, 834 survive the combination of launch height, possible flat support somewhere at the right height, turn and speed. They involve 86 initial facings and 3,102 distinct combinations of initial facing and timing. The two groups fail for different reasons.

* **Facing −4196.** All 834 timings can start this way on paper, including 262 that last at least 31 updates. Move the lowest possible Z forward from takeoff and the highest possible Z backwards from the full rail. Grant all helpful wall pushes independently of X. For each query, sum up to twice its radius times the magnitude of each negative Z normal, allowing 0.00005 per normal and 0.1 per query for rounding. Maximize that sum across all X at each Z grid cell. In reverse, a cell can contribute at most the lesser of its upper edge and the destination Z plus the allowed push. All first-leg and second-leg queries fit the tested Y range −2800 to −1300. Even then, the two Z intervals miss by **at least 920.03 units** at the bounce.
* **Facings −9716 to −9581.** The 85 remaining facings support 1,509 timing and facing pairs lasting 27 air movements and 759 lasting 28. Their departure cuboids together fit X 1330 to 1623, Y −2239 to −2221 and Z −5034 to −4886, with speed at most +297.616. The first bounce would have to occur on air movement 11 through 16. For these shorter flights the timer cannot intervene.

For the second group, follow the first leg forward with every horizontal movement allowed by the split steering budget. At each wall query, retain separate 32-unit X strips and divide each strip into boxes at most 32 units wide in Z. Use the same [wall collision code](../instrumentation/fast-reset/rail1033_edge.cpp) as the earlier ground search. Keep the hull within each X strip after every query. Allow 0.01 horizontal and 0.002 vertical slack per movement quarter. Grant all four potential bounce quarters and ignore every obstruction from an earlier floor. Intersect with each 32-unit support tile whose normal Y is at least 0.9848077 and whose height fits both legs.

**No strip intersects a possible first bounce.** The closest case explains why it helps to keep X and Z together. On movement 11 of a 27-movement flight, the overall Z range reaches −6030.46. A tile of floor 1502 at an eligible height extends to −6019. Those intervals overlap. But the part of the flight at the right X misses the tile in Z by **at least 208.47 units**. This is the smallest separation in any comparison with a compatible X and Y. The other bounce opportunities either miss by more or lack any floor at the required height.

## Scope and reproduction

This is a finite calculator check using the existing [Rocq steering bound](../proofs/RailTurn.v). The archive, interval implementation and collision queries are outside that theorem. It assumes the same single ground-slide departure, uninterrupted completed quarters up to each contact, ordinary in-bounds coordinates and no new vertical lift, wall-induced action changes or changes to the exit slope. Different launch histories, further grounded resets, a different exit or other actions can change the question.

Run from the PSS proof project with the existing local static geometry, trig table and archived return inputs. The output path below is under the ignored build directory.

```bash
g++ -O3 -std=c++17 -ffp-contract=off -Ibuild/t11-static -Iinstrumentation/fast-reset \
    instrumentation/fast-reset/rail1033_wide.cpp -o build/t11-static/rail1033_wide
cd build/t11-static
./rail1033_wide ../../../../../build/pss-tyler/corner-study >rail1033_wide.out
```
