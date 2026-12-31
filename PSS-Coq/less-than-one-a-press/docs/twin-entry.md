# How can Mario enter the T11 boxes?

**[The other entry point is 1033](join1033.md).** The upper bypass gets Mario onto this rail already sliding, about 201 speed short at the closest grounded sample. Working backward from the second landing excludes a clean uninterrupted air slide and two isolated late wall queries under the stated conditions. More involved collisions remain open.

**The pillar gives us one of the positions. It cannot give us the required movement in one more ordinary slide.** A separate backward calculation rules out the tested ordinary descent ending in freefall at the first landing. Those results leave open a different action, a different approach to the second landing, or a different ending. We still lack a controller-only box-star pickup.

[Offline comparison](t11-cuboids.html#pillar) · [All seven position and movement boxes](twin-cuboids.md) · [Uninterrupted air slide](twin1510.md) · [Controller replays and supplied finishes](twin-replay.md)

## Why changing the stick at 2175 falls short

The controller archive places Mario on the corner of 1510 with the correct stored yaw. [TwinPillar.v](../proofs/TwinPillar.v) checks that position against the quarter-eight cuboid and its exact landing height. It also checks the JP and US slide expressions used in the existing proofs. The following result assumes a ground slide actually executes, with no intervention between the slide calculation and the first quarter.

* Start with a stored horizontal slide vector of rounded length from 20 to 101. The next ordinary slide on the 1510 grade has speed less than its previous stored length plus **4**. This uses the rounded arithmetic, including the sequential rotation of X and Z and normalization of the rotated vector. The main estimate allows each rotated component to move by 6. Even the shortest admitted vector is long enough after rotation for the normalization bound.
* The proof gives the stick considerable freedom. Normalized strength takes any value from 0 to 1, the lateral sine can range independently from −1 to 1, and the forward term after negative-speed adjustment can range from −3 to 1. Each of the two slope direction components can be anywhere from −1 to 1. The slope comes from the 1510 triangle. These hypotheses cover the usual normalized controls at the observed speed and require no particular camera yaw.
* For a starting point with X ≥ 993 and Z ≤ −5614 in the proof's coordinate bounds, the new X velocity is at least −105. The [direct gate on 903](../proofs/T11Ground.v) requires X velocity below −300.95. An intervening wall push, a change of action or a later quarter needs its own check.
* Substituting the two **stored** components −64.53907012939453 and +13.547867774963379 gives the speed bound **below 70**. The separate [fixed-camera calculation](twin-cuboids.md#has-a-controller-route-entered-one-of-these-cuboids) gives the tighter +66.912056 maximum over raw stick pairs, and checks all four ground quarters. Those observations are input to the proof. The theorem does not prove their provenance from normal entry.

## Can freefall bring Mario to the first landing?

We grant a landing anywhere in the **entire** 1510 position box, including the positions outside the 97 exact matches. It may use a positive speed between +307.64044189453125 and +307.640472412109375 and any facing from −14224 through −14209. We drop the requirements on the camera, stored yaw, ground action and vertical speed after contact. In particular, we do not require the freefall landing animation to give immediate access to sliding.

Our earlier [wider calculation](twin1510.md) covered an uninterrupted airborne butt slide. The [new calculator](../instrumentation/fast-reset/t11_freefall.cpp) allows freefall on the last **one or more** movements. It grants an arbitrary switch time, including switches that the action timer might forbid. An earlier airborne slide may turn by up to 513 yaw units per movement. In freefall the facing stays fixed, but the full lateral allowance of 10 is included. The two axes get independent allowances, giving Mario more freedom than a single stick could provide. At a lower-wall-only contact we allow the ledge check to fail and Mario to continue.

| Distance back to the launch or latest rebound | Coverage | Result |
| --- | --- | --- |
| 1 to 9 air movements | All 45 combinations of total length and final freefall length. Four possible landing quarters, five depth intervals and eleven launch or rebound cases make 9,900 checks. | No qualifying start. |
| 10 or more | Inspect nine movements in reverse. Separate final freefall lengths 1 through 8 and 9 or more. Each uses 700 quarter, depth and descent intervals. | 6,158 of 6,300 checks end outside the support bound or have no surviving states. |
| The other 142 intervals | 46 end in seven freefall movements, 48 in eight, and 48 in nine or more. Split the last class by its legal lengths. | All **519** extensions fail to intersect a qualifying support. |

**How can a nine-movement search say anything about a longer flight?** Use the combined coordinate P = 2X − Z again. Across both static meshes, live supports in the height range from −6000 to +3200 have integer query P at most 9984. The interval check for the last nonempty wall query returned upper bounds 10549.568 at radius 50 and 10535.976 at radius 24. Even allowing one last ground quarter of 130 on each axis only gets us to 10940 from a wall. The calculation cuts at **10950**.

[TwinDrift.v](../proofs/TwinDrift.v) proves that the earlier regular movements cannot get back to the road once we are beyond that cut. Each earlier fixed-facing freefall quarter increases P by at least 140 in reverse, including lateral movement and rounding. One hundred such quarters would run out of in-bounds coordinates. This leaves at most 33 freefall movements, counting the last nine. Before freefall, Mario could steer. The proof checks the JP and US direction tables and a cumulative lower bound for the next 120 reversed airborne slide quarters. Their combined contribution stays nonnegative for every prefix, even if individual quarters could start to help. A longer uninterrupted slide needs a nearby floor on a movement with timer above 30, since going more than 500 above support would switch it into freefall. The same bound rules out that poll there.

For the 142 intervals left by the cut, there is a second limit. Their uncapped downward distance per quarter on the landing movement is at most 12. With initial upward velocity at most 37.5 and gravity subtracting 4 per movement, that allows at most 22 movements including the landing. We traced them back to each possible start. To avoid losing any launch, we allow a height snap from as much as 79.02 below the landing and allow support before body pushes, including cases where the next ground movement uses a different floor.

## Scope and reproduction

This is a combined result. Rocq proves the local binary32 bounds, mesh inequalities and conditional reverse displacement. The static calculator supplies the interval intersections, order of wall probes, first nine movements and 519 extensions. We assume in-bounds completed quarters, ordinary gravity capped at −75, a launch at zero vertical speed or one ordinary rebound from an eligible surface, no wind or external action change, static geometry and a timer without wraparound. We use the speed and orientation hypotheses of the regular air updates and do not allow a later bonk to change action. A canceled quarter, new lift, a different velocity or an alternative landing needs a separate test. Coordinates and motion alone do not prove camera access or the remainder of the pickup.

Run from the PSS project. The [input generator](../instrumentation/fast-reset/t11_static.js) checks both versions and reconstructs the static calculator data from the proof inputs.

~~~bash
node instrumentation/fast-reset/t11_static.js
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static \
  -Iinstrumentation/fast-reset instrumentation/fast-reset/t11_freefall.cpp -o build/t11-static/t11_freefall
(cd build/t11-static && ./t11_freefall)
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.TwinLanding twin_landing_checked PSS.Proofs.TwinApproach twin_approach_checked PSS.Proofs.TwinCuboids twin_cuboids_checked PSS.Proofs.TwinDrift twin_drift_checked PSS.Proofs.TwinPillar twin_pillar_checked
~~~
