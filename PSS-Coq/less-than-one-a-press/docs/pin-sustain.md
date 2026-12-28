# Staying in Rory’s guardrail pin

Rory Coughlan’s corner has a **local minimum of +281.6334228515625 on first contact** for a continuous, forward, fixed-heading brake. The interval calculator allows missed contacts and any starting position within the local bounds. It excludes every slower entry in that model. The unrestricted minimum in the game is open.

The [JP control](pin-entry.md) starts with braking, position, facing and speed supplied. It begins the first braking update at +281.507232666015625. The two speed operations happen before movement. The first paired push therefore happens at +281.6334228515625, on quarter four, and the brake reaches +315.200012 on update 267. That control has no known controller prefix or successful pickup. The separate prepared +288 approach collected the star.

[Interval calculation and assumptions](../instrumentation/fast-reset/pin_survival.md) · [Rocq proof](../proofs/PinSustain.v) · [Controller replay](../instrumentation/fast-reset/pin_backward_inputs.md) · [Route list](t11-routes.md)

## Where did the lower starts go?

A wall pair here means that the same collision query gets pushed by 894 and then 1050. The lower test has radius 24 and the upper test has radius 50. The larger push sends Mario farther out. A slower arrival can miss the rail on a later quarter and still find it again. That is how a start as slow as +46.9 gets past +282.5 before falling out.

The new [interval search](../instrumentation/fast-reset/pin_survival.cpp) allows any corrected position in X [1456, 1506.1], Z (−2811, −2759.9], Y [−1945, −1939] on 1220/1541. Proposed positions before the corrections can be outside. The test includes the narrow part below Z −2810 that can still select the road due to integer truncation. It uses all 4,096 pairs of direction coefficients, allowing all sixteen low-bit choices per pair for the glancing test. It checks the start of movement and the ends of quarters 1 through 4. These are deliberately more possibilities than a player can choose.

* **Starting below +280.** Rocq proves that an uninterrupted positive brake using the two rounded operations for this grade must visit [+280, +280.12615966796875] before reaching +315.1. This covers any length of approach. Every one of the 4,135 possible speed values at that crossing is among the calculator’s exclusions.
* **Starting at +280 or higher.** For all 53,524 Float32 values from +280 through +281.633392333984375, no interval survives even to +283.1. A second run allows straight braking to continue through steep upper hits. It gives the same exclusion.
* **At the next value.** The normal calculation leaves quarter 3 and quarter 4 in the heading bin −24544 through −24529. The relaxed calculation also leaves quarter 2. An interval left over can contain impossible states. Quarter 4 has the concrete JP control.

The interval calculations are executable checks. Rocq proves the speed crossing and the separate geometry below. The interval implementation itself has not been verified in Rocq. The result leaves room for leaving and returning, new actions, changes in heading, other floor grades, unusual heights or other collisions.

## Exact minimum for a stretch of consecutive pairs

The new Rocq proof leaves the first horizontal query free within the corner. It assumes one nonnegative speed and one direction from the JP or US game tables, the common road grade, and no extra correction between contacts. It checks the horizontal projection edges and wall offsets. For the final two quarters the first query's horizontal bounds are relaxed as in [PinEntry](pin-entry.md). The [independent calculator](../instrumentation/fast-reset/pin_gap.cpp) also checks the heights, wall calls and selected floors at the witnesses.

| Consecutive pairs | Smallest speed for the horizontal tests | Starting query X, Z at yaw −24544 |
|---|---:|---|
| Lower → upper → lower | +282.6387939453125 | 1431.869995, −2833.899902 |
| Upper → lower → upper → lower | +282.6429443359375 | 1406.132935, −2859.542969 |

The first lower push alone can start deeper in the rail. An upper push immediately before it removes that freedom. This explains why the four-pair result is slightly higher. At each threshold the final proposed Z is exactly −2810 and the calculator selects 1541. With one less Float32 step, the last Z is −2809.999755859375, the pair is missed and the calculator selects 1653. The four-pair bound used to depend on one particular mid-update position. It now covers every starting point satisfying these four horizontal tests.

## Why timing matters

The speed recurrence also forces any positive brake starting below +281.759613037109375 and reaching +315.1 into at least one of the following two speed intervals. In the proof the upper endpoints are excluded. The position ranges are **additional conditions** on the proposed upper query. The speed recurrence alone does not put Mario there.

| Interval | Upper query X | Upper query Z |
|---|---|---|
| +281.759613037109375 to +281.84002685546875 | 1405 to 1406.5 | −2861 to −2859.365 |
| +282.59 to +282.6429443359375 | 1430.115 to 1431 | −2836.5 to −2835.35 |

If the corresponding position range holds and the upper push is paired, Rocq proves that for **every westward and downhill direction** the very next proposed point is on opposite sides of the two projection edges. Either X is below 1456 and Z above −2810, or X is above 1456 and Z below −2810. It cannot immediately catch both. This is a useful way to eliminate a proposed pair sequence even if the exact angle is unknown. Single-wall pushes and later recovery still require the separate interval check.

## What happened to the controller approach?

The [JP replay from floor 982](../instrumentation/fast-reset/pin_backward_inputs.md) reproduces the backward arrival on 1541 at sample 3704 under both A histories. The proposed change from yaw −27107 to −24640 also flips the sign of the speed. After looking up the velocities it is a 166.38° change in travel. The first-person request clears one update after the drop. An earlier B transition at 1212 did reverse sign, but the actual velocity had already dropped to 90.

For this approach the useful target is a **positive westward and downhill velocity before 1050** or a different preceding reflection. Simply getting to the right spot with enough speed magnitude leaves a turn that the tested inputs cannot supply.

## Reproduce

The selected audit passed. All 137 modules are connected to the main PSS result. The main theorem uses six allowed foundations and the new proof uses four. From the PSS project directory in Ubuntu, run the selected audit.

~~~sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinSustain pin_sustain_checked
~~~

From the same directory in Ubuntu-24.04, run the [interval calculation](../instrumentation/fast-reset/pin_survival.md#reproduce) and [contact checks](pin-return-tests.md#reproduce-the-calculations). The [JP replay](../instrumentation/fast-reset/pin_backward_inputs.md#reproduce) uses the existing local controller movie.
