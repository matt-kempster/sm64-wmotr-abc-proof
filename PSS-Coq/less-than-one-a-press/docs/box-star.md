# Where should Mario start the ground pound?

**[Alternative timing and action checks](pickup-windows.md)** The 60-unit threshold below applies to the intact box. A second visit with a waiting star can use a 49-unit start or direct airborne overlap. A later check alone does not save a low fourth-rise hit.

**[JP example from a supplied rebound on 1601](spent1541.md)** At the last update before Z, Mario is inside BBMaths’s cuboid with 6.435546875 units of height to spare. The replay collects the box star. Reaching the earlier rebound is open.

**BBMaths suggested working backward from a volume near the box.** That gives us a way to compare every approach, including [Rory’s corner](pin-feed.md) and [nim’s T11](t11-routes.md), without demanding that they finish at the same point. Use Mario’s feet on the update **just before pressing Z**. The following target is for an airborne Mario approaching from below with the box still intact.

| Coordinate | Low, stationary ground-pound target | Convenient integer range |
|---|---:|---:|
| X | −6467.7314453125 to −6302.2685546875 | −6467 to −6303 |
| Y | −4424 inclusive to −4370 exclusive | −4424 to −4371 |
| Z | 5687.2685546875 to 5852.7314453125 | 5688 to 5852 |

This is an **inner cuboid**. In this model every point in it passes both the attack and the immediate pickup geometry under the timing below. A point outside it can also work. For example, a flight ending with X offset −113 and Z offset −23 still has less than 117 horizontal distance. Use the full rounded distance test before discarding such a flight.

[BoxStar.v](../proofs/BoxStar.v) proves the timing comparison, the largest centered square on the local grid, the outer bounds and the missed fourth rise. [The calculator](../instrumentation/fast-reset/box_star.cpp) uses the static floor and ceiling tables and tests three supplied flights. No new emulator run was used here. **Getting into this region from normal entry with the right action remains open.**

## Why the third rise matters

The [height and action study](near-finish.md) tests this target against the 8.097-unit controller pass. All 3,037,375 static floor queries over a box enclosing the low target selected the platform. The [JP and US deck proof](deck-pound.md) extends the gap check to every point passing the pickup test under the stated floor-selection assumptions. Reaching freefall through the slide timer would have to happen earlier.

The box is centered at X −6385, Z 5770. Its bottom interaction plane is at Y −4210. Mario’s normal hitbox reaches 160 above his feet. To break the box, his feet must reach at least −4370. The first three ground-pound rises give him 20, then 18, then 16, for 54 total. Although he moves up, his stored vertical velocity is already −50, which lets the game classify the contact as an attack.

The star waits until after its appearance cutscene before it can be grabbed. Mario needs to remain high enough for it. Count only updates where Mario runs, starting at 1 on the first Z input. Let *k* be the first rise after which the hitboxes overlap.

| Player update | Assumed ordering on this line |
|---|---|
| k + 1 | Collision detection sees the overlap and Mario attacks. |
| k + 2 | The box processes the attack. This is the last update with its ordinary ceiling. |
| k + 3 through k + 10 | The box takes eight movement updates. |
| k + 11 | It spawns the star. Mario updates before the star starts time stop. |
| k + 12 | The first resumed player update runs before the star enables its hitbox. |
| Next collision check | The star sees Mario’s position after k + 12 player updates. |

The usual animation ends startup after 11 + 4 = 15 updates. Mario has risen 110 by update 10 and holds that height through update 15. Rise three puts the star’s first check at that height. With a first hit on rise four, Mario has already started falling and lost at least 50 before the check.

| Feet Y before pressing Z | First box overlap | Immediate pickup under this clock |
|---|---|---|
| [−4390, −4370) | Rise 1 | In range |
| [−4408, −4390) | Rise 2 | In range |
| [−4424, −4408) | Rise 3 | In range |
| [−4480, −4424) | Rises 4–10 | Box in range, star too high at the check |
| Below −4480 | None during an ordinary startup | Too low even for the box |

At **−4424** the third rise puts Mario’s head exactly at the bottom of the box. Vertical contact counts. At **−4425** he needs the fourth rise. The distinction costs far more than one unit of height at the pickup check. On the [near pass on floor 1805](../instrumentation/fast-reset/near-pound.md), Y −4484 would still put his head four units short after all ten rises, even granting a ground pound there. For the early hit he would need to be **60 units higher**, and airborne.

The upper limit −4370 separates starts that are already vertically overlapping before Z. Those starts, ground pounding onto the box from above, and later collections after moving away and returning are separate problems. The late exclusion assumes no intervening landing, correction or new source of height that would lift Mario above the stated falling envelope.

## What the hitboxes actually test

The PSS macro object in `levels/pss/areas/1/macro.inc.c` is the first box star at (−6385, −4200, 5770). `include/macro_presets.inc.c` selects the box content. The JP and US Clight checks in the proof cover the hitbox constants, the box scale call, Mario’s packed radius and height, the choice of spawned star, the startup offset expression and several comparisons in object collision. The macro placement and the following scheduling facts come from reading the game code and remain explicit inputs to the model.

* The box uses radius 40, height 30 and down offset 5 at scale two. With Mario’s radius 37 and height 160, his feet must be in **[−4370, −4150]** at the attack check.
* The moving box rises by 22, 14, 6 and −2, then holds. The star starts at Y −4160 with no horizontal travel on the box branch. The proof evaluates the two vertical arcs. After 25 movements the star is at −4210, then after 51 more it reaches −4165. Its enabled hitbox has radius 80, height 50 and no down offset. Mario’s feet must be in **[−4325, −4115]** at pickup.
* Both horizontal checks require `sqrtf(dx*dx + dz*dz) < 117`. The proof uses round-to-nearest binary32 at each operation including a correctly rounded square root. In this coordinate range one position step is 1/2048. The largest centered axis-aligned square has half-width **169434/2048**. Adding one tick makes the diagonal corner fail. This maximality concerns equal half-widths. The larger enclosing rectangle X (−6502, −6268), Z (5653, 5887) includes false positives near its corners.
* The box collision mesh in `actors/exclamation_box_outline/collision.inc.c` has its underside at Y −4140 when doubled. In the low window the head stays below this while the box loads its mesh. The proof assumes an unobstructed rise with exact vertical integer increments, as on the local binary32 grid.

The clock follows `src/game/object_list_processor.c`, `data/behavior_data.c`, the box and sparkle-star behaviors, `src/game/object_helpers.c`, and the startup animation in `assets/anims/anim_3C_3D.inc.c`. The attack and pickup branches are in `src/game/interaction.c`. The model presumes an eligible ground pound, full height, no horizontal displacement, health at least 0x100, free collision slots, an active tangible child at the check, no competing interaction and normal cutscene and time-stop order. Rocq checks the local model and selected generated expressions. It does not execute the whole scheduler or show that any controller history establishes these premises.

## Checks against the route data

The integer square contains 27,225 horizontal pairs. All 54 integer heights give **1,470,150** positions. The rounded disk contains 42,969 pairs, with 12 more exactly on the rejected boundary. The calculator checked all **2,320,326** integer positions in the disk and height band against the static floor and ceiling and the low-start test. This count measures geometry, not different ways to get there.

| Approach | Final X | Feet Y | Final Z | First rise reaching the box |
|---|---:|---:|---:|---:|
| [Earlier JP pickup from supplied freefall](pin-landing.md) | −6385.662 | −4414.541 | 5769.243 | 3 |
| [Shifted freefall +291.015625](pin-shift.md) | −6404.906 | −4417.375 | 5766.819 | 3 |
| [Aligned +291.265625](../instrumentation/fast-reset/pin_feed_actions.md) | −6400.982 | −4417.564 | 5770.749 | 3 |
| Slower supplied +288.390625 | −6497.891 | −4415.580 | 5746.540 | 3 |

The last three examples use landing X 1494 and Z −2786. Each produced 576 geometric hits out of 1,500 landing points with its own fixed inputs. All 576 in each set also passed the early pickup check. The slow example misses the inner square and passes the circular check. Only the first row has a prior observed star grab here, starting from a supplied state. At +66 the earlier JP run pressed Z, at +70 the box reacted, at +79 the child appeared and at +182 Mario was in the star-grab action. The last recorded Y is after collection.

## Reproduce

Run the [selected proof audit](pin-feed.md#reproduce) in Ubuntu. In Ubuntu-24.04 from the PSS proof directory, with the existing local surface data, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/box_star.cpp -o build/box_star
(cd ../../../build/pss-tyler/corner-study && "$p/build/box_star")
```
