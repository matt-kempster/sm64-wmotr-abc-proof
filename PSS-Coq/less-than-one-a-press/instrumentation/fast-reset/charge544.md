# Can an upper-road charge feed the 544 bypass?

**The last arch is the only promising brake hold in the upper-road section checked here.** The difficulty is where it puts Mario. Keeping the braking direction used by the [controller bypass](pinBypass.md) would require leaving the arch at least 39 units farther east than an ordinary push from its left post can put him. The right post lines up with a different heading, but access to that combination is open.

## What the controller actually needs at the edge

The [JP replay](charge544.py) uses Kieran’s opening and inherited A, with the controller route through the normal PSS warp. On sample 543 Mario is braking at X 1459.837524, Z −2435.492676, speed +69.969116, yaw −31412. B with a centered stick produces airborne butt slide at X 1455.445923, Z −2469.870605, speed +69.658409, yaw −31441. Sample 543 is the target for reproducing the approach before B. Other positions can also work.

Keep the 543 heading during unpushed downhill braking. The JP sine and cosine give an X/Z displacement ratio of 0.12957229145. Speed and grade scale both coordinates together. Working backward gives these positions.

| Z at the arch | Ideal X for the straight approach |
| ---: | ---: |
| −1618 | 1565.762 |
| −1644 | 1562.393 |
| −1668 | 1559.283 |
| −1719 | 1552.675 |
| −1769 | 1546.197 |

Even with one unit of accumulated error per axis, X must lie between 1545 and 1567 anywhere in that Z range. A single radius-50 correction from the X 1456 face of the left post reaches X 1506. Extra pushes, a different heading or a changed release point require separate tests.

What if we relax the heading? With the same error allowance, a straight line from the [observed hold](rory-arch.md) at X 1480, Z −1644 toward the 543 position requires yaw in **−32512 through −32481**. Mario actually holds −24568. The corresponding calculation from X 2251, Z −1644 at the right post admits only **−24576 through −24561**, precisely the left hold’s direction bin. This is an interesting geometric match. Mario would have to move west, away from the right post, so simply mirroring the left approach would give the wrong sign. Neither calculation supplies a reachable turn or a controller charge on the right.

## How much can the final descent add?

The static wall survey selects triangles with absolute normal Y at most 0.01, positive normal Z and bounding boxes overlapping X 1200–2550, Y −2010 to −1050, Z −2699 to 2450. A positive Z push can oppose downhill movement. All 24 candidates sit on three planes.

* The earlier beams at Z 1715 and 83 sit on floors 1246/1247 and 1230/1231. Even granting the full very slippery slope term gives less than 0.028 against 0.4 braking drag. Holding there loses speed.
* Z −1668 is the [demonstrated arch](rory-arch.md). Past this arch the surveyed stretch has no other positive-Z wall plane. The rail entrance at Z −2810 is already beyond the 544 release.

On 1220 and 1541 the [braking update](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c) gains about 0.1262 per update. Assume positive uninterrupted braking with gain at most 0.127, yaw −31412, no pushes or extra movement, and a total Z error at most one unit on each tested suffix. Downhill travel is at least 0.986 times the new speed before that allowance. If Mario finishes at speed V, his last n updates therefore need at least 0.986 × (nV − 0.127 n(n−1)/2) downhill units before the error allowance. Starting at or past Z −1618 leaves only 817.493 to the 543 position.

| Desired speed before B | At most this many full updates | Necessary speed at the start of this stretch |
| ---: | ---: | ---: |
| +69.969116 | 11 | +68.572116 |
| +100 | 8 | +98.984 |
| +200 | 4 | +199.492 |
| +272.8 | 3 | +272.419 |
| +295.8 | 2 | +295.546 |

These are comparison speeds. The +295.8 figure comes from Rory Coughlan’s separate pin example. There is no established minimum for completing the box-star route from the 544 launch.

## What the fast arch releases actually do

We repeated the [three B-only sweeps](rory_arch_sticks.py) with inherited A and recorded the launch X/Z ranges. Each uses every raw stick pair at its own checkpoint. The game state comes entirely from the controller history. Ranges below round outward to three decimal places.

| Release | Airborne out of 65,536 | X range | Z range |
| --- | ---: | --- | --- |
| 2090 | 33,970 | 1410.647–1432.000 | −1792.369 to −1618 |
| 2100 | 37,922 | 1410.006–1432.000 | −1793.055 to −1618 |
| 2103 | 38,759 | 1410.012–1432.000 | −1793.261 to −1618 |

All 110,651 airborne results have zero vertical velocity, yaw between −25080 and −24069, speed above 260 and below 274. They start west of the bypass and are still traveling west. These are bounds on the release itself. The later flight needs a separate steering argument.

## Repeat the checks

From the workspace with the [guide variables](../../docs/guide.md) and [JP surface table](../late-1042/search/README.md), run the following. Omit the last option to skip the full stick sweeps.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/charge544.py" build/pss-tyler/into1044/fast44.m64 --launches
~~~

These finite calculations and replays are outside Rocq. The geometry filter leaves other actions, airborne charges, revised approach points and other parts of PSS open.
