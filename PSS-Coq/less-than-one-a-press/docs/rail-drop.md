# Why a second takeoff from 1509’s return still misses 1033

**Neither of the last two starting groups can deliver the required rebound in the ordinary two-flight calculation.** That closes the [105 groups](rail-all.md) drawn from the archived return projections for this particular way of joining nim’s second reset. The overall 0.5×A question remains open.

The useful distinction is between *getting airborne again* and *using the new bounce*. Mario can lose the route at the latter step. A fresh airborne butt slide needs a sufficiently flat floor on the way down. If he lands on a steep one he goes back into grounded slide. He cannot save that contact for later in the flight.

Credit to nim for T11, Kieran for the reference recordings and BBMaths for suggesting cuboids. This study uses the existing calculator data and Rocq. It includes no new emulator tests, supplied starts or controller runs.

## Where does the first flight start?

Start on **1509**. Turn into a grounded butt slide if possible. Depart above the very low floor 1653, bounce once, land and slide off the road again immediately. After that reset Mario must use the renewed bounce **before** landing on 1033. The goal is a spent bounce, at least +300.500 speed and yaw −14322 to −13298 anywhere on 1033 in Y −2358 to −2266. This includes the smaller recorded landing target.

| First slide | Group 33 | Group 35 |
|---|---:|---:|
| Starting yaw | −10415 to −10269 | −10201 to −10108 |
| Original projections | 529 | 2,464 |
| Distinct endpoints | 487 | 2,276 |
| Projections in boxes that could drop | 504 | 2,464 |
| Possible departure quarter | 4 | 4 |
| Best speed ceiling before filtering drops | +292.538 | +291.603 |

We reconsidered all 529 projections for group 33. The [previous check](rail-remote.md) kept four-unit position bins. This time we also start each distinct endpoint separately and subdivide possible velocity components down to 0.125. Use the same velocity box on each of the four quarters. Update the normal under Mario, apply both wall queries and test the selected floor in each integer column. Carry forward only positions **more than 100 units above** the floor. Keep Mario’s height at the instant of the drop.

For group 33 the fourth-quarter positions still allowed by this calculation fit inside this cuboid, rounded outwards.

| Coordinate | From | To |
|---|---:|---:|
| X | 1251.50 | 1254.18 |
| Y | −2286.57 | −2285.20 |
| Z | −5272.43 | −5271.57 |

These endpoints come from projecting deceleration. The test grants an immediate transition into sliding there. Neither that transition nor every point in this cuboid has a controller history.

## How long would Mario need?

[Rocq](../proofs/RailAll.v) now gives these **necessary** minimum numbers of airborne updates for group 33. Add both flight lengths. Leave out the ground movements. Each row assumes the indicated upper bound on how much speed the intermediate slide adds.

| Intermediate gain at most | Wide target on 1033 | Recorded region |
|---|---:|---:|
| +3.322, the best nearby allowance | 33 | 37 |
| +3.063, the best remote allowance | 34 | 39 |
| +0.250, the flat-floor allowance | 52 | 57 |

The old example with 13 air updates, then 8 to a rebound and 10 more to 1033, totals 31. Its upper speed bound is **+300.294**, short by 0.206 even using +3.322. The smaller target example with 16, 8 and 13 totals 37. That one survives the nearby timing check but cannot use a remote slope.

The theorem `RailAll.timings33` uses two ordinary airborne legs from the JP or US movement tables, the original yaw interval, the +292.538 launch ceiling and up to 512 units of turn on each ground movement. Even giving Mario both turns, the two flights need at least 1,859 units of steering for the wide target or 2,418 for the smaller one. The smaller target needs +301.079 at yaw −13872 to −13857. The proof uses the [air steering inequality](rail-all-proof.md) to reject every duration below each entry. The speed ceilings, actual support and geometric intersections remain calculator inputs.

## What happens when the two flights stay together?

Each row fixes the update of the first rebound. The entries give the updates on which the **first flight ends**, counting from its start. The following ground slide must take off immediately. Each timing gets its own set of possible positions. We keep the two support classes separate after the body pushes.

| Group | Rebound on | Landing with nearby support | Landing with remote support |
|---|---:|---|---|
| 33 | 1 | 9–14 | None |
| 33 | 2 | 10–16 | 14 |
| 33 | 3 | 12–18 | 14–16 |
| 35 | 3 | 15–16 | None |

These are 20 nearby and four remote timing combinations for group 33, plus two nearby for group 35. They allow a second takeoff after the height, speed and steering tests. They are neither successful inputs nor counts of distinct routes. Update 1 is included generously even if vertical speed at the landing test would not be negative. Later first rebounds were also checked. None passed all the requirements for the second departure.

In group 33, just four of the 24 combinations have any possible second-flight contact in the retained height and steering window. They all start with a first rebound on update 3 and a **nearby** intermediate slide. The other 20, including every remote combination, have no such contact. Both group 35 combinations also miss.

| First landing update in group 33 | Second-flight floor | Normal Y | Slope |
|---:|---:|---:|---:|
| 12 or 13 | 1020 | 0.963182 | 15.60° |
| 12 or 13 | 1021 | 0.968288 | 14.47° |
| 14 | 1032 | 0.965840 | 15.02° |
| 15 | 1028 | 0.951672 | 17.89° |

The fresh-bounce test requires normal Y at least **0.9848077297**, roughly 10° or flatter. All four fail. [RailFirst](rail-first-proof.md) checks the generated landing decision for a supplied normal. The [static calculator](../instrumentation/fast-reset/t11_static.js) checks these specific normals using matching JP and US collision data. The map of possible contacts comes from the calculator. A second bounce outside this timing, height and heading window would not answer the question.

## Why the remote option matters

Keep the landing floor and tile through the two body pushes. The floor selected *after* the pushes supplies the slope. The calculation keeps both cases whenever the gap straddles 100. That includes [remote sliding](remote-slide.md) over a much lower slope. On each ground quarter, the test looks for another drop using the current support normal and the corrected position.

We repeated the calculation with the original four-unit starting bins, the original yaw ranges and each group’s best launch ceiling. Group 33 gives the same 24 combinations. Group 35 allows six nearby combinations in the coarser test. Both groups still fail. As a stress test, granting **+10.500** during the early steering calculation instead of the largest available **+3.322** gives group 33 nine extra timing combinations through the second rebound screen. They require a first rebound on update 6 or 7 in that loose calculation. With the slope limit in force, neither first rebound is available. Those nine are a warning about pooling incompatible steering and speed allowances. They do not establish any landing on 1033.

## Could Mario use the intermediate takeoff as the final exit instead?

The known [exit from 1033](join1033.md) has yaw −13810 and speed +302.046539. Even ignoring position and giving Mario 30 air updates before the intermediate slide, the best bounds at that yaw are **+299.925 for group 33** and **+298.889 for group 35**. For group 33, give both 512-unit ground turns and charge the remaining 2,371 yaw units against acceleration. The calculation is 292.538 + 4.065 + 3.322 = 299.925. The same two-leg inequality applies with zero updates in the second leg.

This rules out copying the recorded exit directly. A useful next test is to work backward from the pickup to determine whether any **different** final flight can start at or below those speeds. Its starting position, heading, action, bounce state and speed would all have to intersect a departure from an archived approach. The second-flight boxes in this report were filtered for returning to 1033. Recompute them for a different destination before drawing conclusions.

## Scope and reproduction

This is a conditional exclusion for the [archived positive-speed projections](rail-all.md#how-the-calculator-bounds-the-movement) through sample 3795. It assumes ordinary airborne butt slide, up to 30 air updates per flight, one qualifying rebound per flight, two ground turns of at most 512, at most 10 perpendicular speed on entry, zero initial vertical velocity, ordinary gravity, completed in-bounds quarters, static selected floors, immediate relaunch and no external lift. Other input histories, interrupted movement, an additional action, a different timer history and cheaper endings are open.

The [calculator](../instrumentation/fast-reset/rail_drop.cpp) keeps the first rebound update, landing update and gap class separate through the second bounce search. It can still pool positions within 16-unit tiles, contact quarters, headings and speed ceilings. This broadens the possibilities. Recheck the largest gain over 86 nearby and 43 remote potential supports before the individual tests. Even 60 straight updates add at most 9.181, so the first takeoff must have at least 287.997 speed. The fine scan keeps boxes down to 287.980. It discards no qualifying flight on this comparison. The code uses a generous height cutoff of −2636 for a second bounce. Even 276.25 units of subsequent rise, including a final floor correction, cannot get Mario from below that cutoff to −2358.

[Group 33 output](../instrumentation/fast-reset/rail_drop33.txt) · [Group 35 output](../instrumentation/fast-reset/rail_drop35.txt) · [Arithmetic and accounting check](../instrumentation/fast-reset/rail_drop.py)

In the output, `join`, `check` and `flight` share the first rebound update, first landing update and gap class (0 nearby, 1 remote). `join` counts landing tiles, support boxes, boxes with a viable slide plan, the highest potential departure, a speed bound in thousandths, possible drop emissions and retained tiles. `check` gives the facing interval, speed ceiling, remaining turn, maximum and required durations, qualifying contact count and timing bounds. `flight` lists the second launch envelope and any rejected steep contacts. Zero times and height −8192 mark missing candidates.

With the [existing projection archive](rail-all.md#reproduce-the-result), run from the PSS proof directory. The Python checker also works from the saved output without the archive.

```bash
f=instrumentation/fast-reset
node "$f/t11_static.js" --check
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
    "$f/rail_drop.cpp" -o build/t11-static/rail_drop
(
    cd build/t11-static
    for group in 33 35
    do
        ./rail_drop ../all-departures.csv ../../../../../build/pss-tyler/corner-study "$group" fine > "../flight$group.txt"
    done
)
python3 -B "$f/rail_drop.py" build/flight33.txt build/flight35.txt
python3 -B "$f/rail_drop.py"
```

Replace `fine` with `coarse` to repeat with the older bins or `loose` to grant +10.500 during the early comparison. Only the fine pass is checked against the saved timing counts. No mode runs an emulator.

## Proof check

The group 33 timing theorem is included in `rail_all_checked` and in the PSS main theorem. The new boundary built with Coq 8.16.1 and CompCert 3.15 on the `sm64-item-proof` switch. The `rail_all_checked` assumption check lists four permitted foundations in `build/audit/20270101-064713-jmp0iq_s/assumptions-1.log`. The calculator supplies the collision and slope checks. Run the selected audit in Ubuntu from this directory.

```bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailAll rail_all_checked PSS.Proofs.RailEdge rail_edge_checked \
  PSS.Proofs.RemoteSlide remote_slide_checked PSS.Proofs.RemotePush remote_push_checked \
  PSS.Proofs.Rail1516 rail1516_checked
```
