# The rail grab fails for different reasons on the two climbs

The west climb misses the wall when a grab would have to happen. The east
retreat can line up beautifully with rail 982, but Mario is still sliding
along the road. The two obstacles are different even though the result is
the same. Neither replay reaches the rail.

**Follow-up.** [The 46 east windows on butt slide can all be reached in stomach slide](belly-rail.md) with one stick correction to the other climb. The historical split below describes the earlier runs.

## What actually runs

The JP controller calculator starts at the PSS window warp with A held,
checks the box break at sample 4245 and tracks the still-uncollected child
star from 4254. It takes the two east climbs and west climbs 183 and 204
through their archived inputs. Nineteen other input sequences branch off
the east climbs, including all eight archived approaches to 779. Each
branch restores only a checkpoint calculated from those same inputs.
No Mario fields or world objects are changed.

The export contains 12,257 post-spawn samples, counting each alternative
suffix from its first changed poll. The near-rail screen takes every
sample at Z ≤ −1600, including the seam before the rails begin at
Z −1778. This gives 2,812 samples with four logged ground quarters apiece,
11,248 quarters altogether. Every one has Mario on the floor at zero
vertical speed, in butt slide or stomach slide. The screen deliberately
includes repeated positions shared between branches.

The second calculation asks what the *geometry* of each position would
allow **if** the next update used the ledge-enabled freefall equations.
That premise is never applied to the controller calculator. The two
calculations have separate outputs.

| Recorded path | Samples in screen | Any stick fits the freefall geometry | Every stick fits |
|---|---:|---:|---:|
| East butt slide | 413 | 253 | 0 |
| East stomach slide | 384 | 252 | 0 |
| West 183 | 422 | 0 | 0 |
| West 204 | 421 | 0 | 0 |
| East alternative suffixes | 1,172 | 411 | 67 |
| **Total** | **2,812** | **916** | **67** |

Counting distinct exported position, speed, heading, vertical speed,
camera, floor and action tuples gives 2,358 starts, 828 with some
geometric overlap and 64 with full overlap. This still does not count
all reachable controller histories.

## The 779 retreat offers the most room on the right

On 50 of the 67 full-overlap samples the first quarter points to 982
for all 65,536 raw stick pairs. Thirteen more point to 981 and four split
between 981 and 982. All give floor 982 at the projected 14-unit end
of the climb. That last test checks only the support under the endpoint.

Two different controller histories almost coincide at Y −4027.854004.
Both have a full-overlap sample on floor 1389. The following bounds are
rounded outward.

| Field | `cross779_early`, after 6719 | `cross779_belly`, after 6684 |
|---|---:|---:|
| Measured action | Butt slide | Stomach slide |
| Measured X, Z | −5893.679688, −1826.438110 | −5893.681641, −1826.380737 |
| Signed speed | −32.430244 | −31.444408 |
| Facing / camera yaw | −27421 / −22048 | −27933 / −20864 |
| Conditional velocity X | 5.999 to 23.494 | 4.030 to 21.973 |
| Conditional velocity Z | 21.144 to 31.292 | 21.362 to 30.694 |
| Conditional grip X | −5833.919 to −5833.844 | −5833.917 to −5833.848 |
| Conditional grip Z | −1819.657 to −1817.007 | −1819.535 to −1817.086 |
| Minimum road clearance | 0.6401367 | 0.6401367 |
| Minimum excess over a 100-unit ledge | 1.2685546 | 1.2685546 |

These are enclosing intervals of the discrete outputs. They do not
license mixing arbitrary coordinates, velocities and headings. The
minimum road clearance is less than one unit. A fall of just one unit
in quarter one would already invalidate some of those floor tests
if the same floor remained selected.

The original input into the first start is stick (−119, 37) at 6719,
after taking `cross779_early.csv` from 6671. For the other, use
`cross779_belly.csv` from 6637 through stick (−124, 71) at 6684.
A stays held. Replaying **every** signed-byte stick pair with A alone
on the next poll gives 65,536 butt slides on 1389 in the first case
and 65,536 stomach slides on 1389 in the second. No stick changes the
action there.

All 67 full-overlap samples were also checked on the JP calculator with
13 stick probes and all eight combinations of B, Z and C-up alongside
inherited A. All 6,968 trials retained the original slide and
`INPUT_ABOVE_SLIDE`. The 4,784 butt-slide outcomes ended on 1389, 1404
or 1410. The 2,184 stomach-slide outcomes ended on 1389 or 1404.
These button trials sample stick choices. Only the A-alone sweeps at
the specified individual starts cover the full stick rectangle.

The game code explains why changing the stick on the last update
does so little. In `mario_actions_moving.c`, the normal jump path in
`common_slide_action_with_jump` needs a fresh A press. A stomach slide
can roll out with B only when `INPUT_ABOVE_SLIDE` is clear. Leaving
the ground in `common_slide_action` selects airborne butt slide from
butt slide, but ordinary freefall from stomach slide. In the latter
case the freefall movement is on a later update. A new B or Z press
during `act_freefall` in `mario_actions_airborne.c` would switch to a
dive or ground pound before the grab test. The useful missing movement
is an earlier loss of support with a ledge-enabled action by the time
Mario returns to 784.

## Earlier and higher opportunities on the right

Direct geometry to 982 first appears after sample **6381** on the
butt-slide climb and **6386** on the stomach-slide climb. The first
counts are 25,375 and 25,369 stick pairs respectively. The east crests
at 6704 and 6709 admit 15,946 pairs each via 1067 to rail 981, with
11,778 first fitting on quarter three and 4,168 on quarter four.
A first-quarter-only test would miss both crest opportunities.

The older **6569** result needs a qualification. The true controller
history reproduces the archived stomach slide on floor 1409,
X −5882.458496, Y −3984.289063, Z −2232.359619, facing +16099, speed
+2.814839. Stick (67, 31) at 6570 still leaves Mario on 1409. Every
one of the 65,536 inherited-A-only sticks does the same. The earlier
`t11_rail.py` comparison explicitly changed the action for its
successful branch. The independent geometry calculation reproduces
its 27,087 candidate pairs and the (67, 31) grab coordinates
(−5822.545410, −3881.033203, −2228.388428) without modifying the
replay. That number describes an action requirement, not controller
access to the charging rail.

## Why the west screen is empty

After the seam at Z −1778, 352 starts on 183 and 351 on 204 have
**no lower-wall contact** over the 46,071,808 start and stick pairs
in the one-update calculation. On quarters still above the road,
within Z −2797 to −1778, the closest approach to either infinite wall
plane of 785 and 1130 remains outside the 50-unit contact radius.

| West path | Closest start sample | Margin beyond radius 50 |
|---|---:|---:|
| 183 | 7078 | 0.17138671875 |
| 204 | 7060 | 0.1787109375 |

One update before the seam, at 6759 and 6748 respectively, Mario can
move toward the wall. But none of the west candidates from any screened
sample has a lower wall, no upper wall and clearance above the road on
the same quarter. Changing the incoming movement before that seam is
a distinct question from choosing the stick at those recorded starts.

## How to reproduce

Run the Python commands from the PSS project root with the local JP
calculator Python environment. Use the same local input exports as
`climb_continuous.py` and `brush_alt784.history`, namely
`build/climb-continuous.csv`, `build/west-verified/west-183.csv` and
`build/west-verified/west-204.csv`. The static calculator uses the
project's `build/t11-static/surfaces` and JP trig tables.

```sh
python -B instrumentation/fast-reset/ledge_histories.py
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static \
  instrumentation/fast-reset/ledge_histories.cpp -o build/t11-static/ledge_histories
(cd build/t11-static && OMP_NUM_THREADS=3 ./ledge_histories > ledge-histories.csv)
python -B instrumentation/fast-reset/ledge_histories.py --check east --deep
python -B instrumentation/fast-reset/ledge_histories.py --check belly --deep
```

The static pass uses the game's signed stick dead zone, magnitude cap,
squared intended magnitude, camera yaw, air drag, lateral velocity,
initial geometry correction and up to four air quarters. It groups
identical intended angle and magnitude pairs with multiplicity. The
65,536 inputs give 20,129 such groups. It tests 184,287,232 weighted
pairs and finds 27,458,938 geometric matches. Each counted pair stops
at the first successful quarter or landing. A match needs a lower wall
without an upper wall, nonpositive velocity along the wall displacement,
nonpositive vertical velocity, feet strictly above the road and a floor
60 units behind the correction more than 100 above Mario. The calculator
checks the local rectangle for ceiling clearance. All vertical speeds
used are the observed zero.

`build/t11-static/ledge-histories.csv` lists first-hit groups by route,
sample, quarter, wall, rail and projected endpoint. Sum `pairs` within
a sample to detect full coverage. The output stick maximizes the
group's road clearance. West plane diagnostics use only the overlapping
Z span, and a magnitude of 1e9 marks an unused extremum.

This is a finite controller check and a conditional geometry calculation.
It gives no universal upper bound on later climbs, no new ascent record
and no proof excluding earlier departures or other actions.
