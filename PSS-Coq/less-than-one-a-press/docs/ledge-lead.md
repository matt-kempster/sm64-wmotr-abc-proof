# What if Mario fell one or two updates earlier?

The two tempting starts beside 784 fail when we try to get there in
ordinary freefall from farther uphill. **Three other timing and position
combinations survive** out of the [67 full-stick windows](ledge-histories.md).
The distinction matters. Mario reaches all three earlier positions in a
butt slide. He would need to be falling there already.

**Follow-up.** [All three now have matching stomach-slide arrivals](belly-rail.md) five samples later. They still lack the fall. The original timings below use the butt-slide histories.

## What happens on the recorded controller paths

I replayed each prefix from the JP PSS window with A held and no fresh A
press. I used the first stick from each geometric continuation on the
next poll, without changing the action. All three runs kept the exposed
star alive. All three ended that poll in butt slide on floor 1404 with
`INPUT_ABOVE_SLIDE` set.

| Controller suffix | Last recorded sample | Next raw stick | Actual Y after that stick | Actual signed speed |
|---|---:|---:|---:|---:|
| `steer784_streak` | 6738 | (32, −68) | −4016.939941 | −23.850252 |
| `turn784_charged_gain` | 6683 | (−7, −79) | −4020.723877 | −30.421846 |
| `turn784_charged_gain` | 6684 | (16, −72) | −4023.447021 | −31.484827 |

Those are single controller checks, not exhaustive searches for a
different action. Reproduce each by using `climb_continuous.py`'s verified
east stream through 6692 for `steer784_streak.csv` or 6640 for
`turn784_charged_gain.csv`, then that suffix through the sample listed.
Use the table's stick on the next poll, with only inherited A held.

## Working backward through the grip boxes

For each window after sample N the target is the horizontal box enclosing
**all** quarter-one ledge positions on that route and sample, including both
sides of the 981/982 seam. For a lead of n completed airborne updates I ask
whether the first grab can fall inside that same box on quarter 4n + 1,
starting from the measured fields at N − n. The goal is the grip, so the
incoming motion need not duplicate the old ground slide at N. The
calculation allows any height that fits the floor and ledge tests.

| Lead | Hits the road or falls below the contact | Too high for the lip | Moves too far downhill | Would grab sooner | Still fits |
|---|---:|---:|---:|---:|---:|
| One update | 0 | 12 | 48 | 6 | 1 |
| Two updates | 54 | 0 | 8 | 3 | 2 |
| Each longer lead | 67 | 0 | 0 | 0 | 0 |

The columns count the first failed condition. They do not add up all
possible reasons for failure. A premature catch is a timing mismatch
here and might itself be useful elsewhere.

The `cross779_early` target at **6719** and the `cross779_belly` target
at **6684** both require contact feet strictly between −4028.878174 and
−4026.359619 in the enclosing calculation. One poll earlier the measured
Y in both histories is −4025.933105. That makes contact Y −4026.933105,
inside the vertical window. But even the most favorable projected
movement is too long.

| Target | Maximum distance along the wall to the box | Lower bound on travel | Excess |
|---|---:|---:|---:|
| Early 6719 | 22.873 | 26.224 | 3.351 |
| Belly 6684 | 22.567 | 26.311 | 3.744 |

Two polls earlier the calculated contact height is −4030.083496, over
1.20 below even the lowest road cell in the box. Neither case benefits
from simply moving the start of the same fall earlier.

## The three conditional intersections

Here the first stick is the same one shown above. Later aims are full
magnitude in yaw units **relative to Mario's facing**, where 0 means
straight ahead. Each motion uses the earlier measured speed, facing,
position, camera yaw and zero vertical velocity. The only action premise
is ledge-enabled ordinary freefall from that point. No freefall action
was inserted into a replay.

| Target after sample | Earlier sample | Later aims | Contact | Feet Y | Road clearance | Lip above feet |
|---|---:|---|---|---:|---:|---:|
| Streak 6739 | 6738 | 0 | Quarter 5 on 981 | −4015.606201 | 1.829102 | 100.285889 |
| Charged 6685 | 6683 | +5632, 0 | Quarter 9 on 982 | −4024.177734 | 0.117920 | 101.543457 |
| Charged 6686 | 6684 | 0, +1536 | Quarter 9 on 982 | −4026.829834 | 0.639893 | 101.373047 |

**6685 is the simplest collision sequence.** It passes eight quarters
without touching a wall. On quarter nine the road clearance is less than
an eighth of a unit. By contrast the 6686 path needs the earlier contacts
with 784 to fail the ledge test. A small positive correction dot product
prevents the first grab, and on quarter eight the lip is only 99.937256
above the feet. One quarter later it clears 100. The streak path also
depends on a small positive dot product at the first contact. These are
binary32 calculations with little room for error.

The calculator checks every later yaw bin within ±144 of each listed
aim, including all combinations of the two later aims. There are 3,040
distinct full-magnitude angles among integer stick pairs of raw radius at
most 80. Their largest circular gap is 285 yaw units, so any camera yaw
can supply an aim within that tolerance under the ordinary input rules.
All these checks also require floor 982 under the projected 14-unit climb
endpoint. They do not simulate the climb animation.

## Scope and calculation

The vertical test uses `perform_air_step` and `apply_gravity` in
`mario_step.c`. Starting at zero vertical velocity, the game applies −4
after each whole airborne update. The first n updates lose 2n(n−1)
height. The next quarter loses another n. For n from 1 through 9 the
loss is therefore n(2n−1). From 10 onwards it is at least 190 even
with terminal velocity. Every measured post-spawn Y is below −3900,
so these later arrivals cannot touch the bottom of wall 784 at the
required 30-unit offset.

The calculator pads each horizontal grip bound by 0.001 and reverses
the 60-unit normal offset with another 0.001 allowance. Across the
entire height slab of wall 784 it checks every integer cell in both
boxes using the project's static floor queries. Even changing the
height within that slab always selects road floors 1389, 1404 or 1410
in the feet box and only 981 or 982 in the grip box. The test keeps
the most favorable road minimum and lip maximum independently, even
when they come from different cells.

For the horizontal test, project onto the downhill tangent
`(normal.z, −normal.x)` of 784. For update j starting at zero, let d
be 1 for a full update or ¼ for the final quarter. Let p and r be the
projections of the facing axis and its rightward perpendicular. At
relative yaw θ the full-stick contribution to total travel is

```text
1.5 × (n + ¼ − j) × p × cos θ + 10 × d × r × sin θ
```

The forward term carries into the remaining updates. The sideways
term lasts only for the current one. Taking the extrema over all
4,096 game trig bins and zero also covers every smaller magnitude.
The signed speeds remain negative, with p negative. The minimum
displacement calculation lets Mario reduce backward speed by the
extra 2 units every update. The maximum counts that adjustment only
when even the most favorable acceleration still triggers it.

This projection assumes uninterrupted ordinary freefall, unchanged
facing and corrections normal to 783/784. The calculator includes a
0.06-unit numerical allowance on each side. For the leads that survive
height there are at most nine quarters and three initial geometry
updates. Even two triangle corrections per wall call give at most 48
corrections. At these coordinates a single binary32 position rounding
costs at most 0.000245 per axis, and the tangent's absolute coefficients
sum to less than 1.03. The allowance also covers the movement additions,
the 60-unit translation, speed arithmetic and the small difference
between the two wall normals. This is a calculator bound, with no
claim of a Rocq certificate for the floating-point implementation.

Earlier grabs are checked against the complete one-poll stick results.
The last three intersections are then checked quarter by quarter with
the static geometry and the controller angle ranges above. A different
initial lift, unrelated wall push, interrupted step, different facing
or different launch position is outside this exclusion. It supplies
no universal uphill ceiling.

## Reproduction

Generate the two local tables in [the history check](ledge-histories.md)
first. From the PSS project root run

```sh
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static \
  instrumentation/fast-reset/ledge_lead.cpp -o build/t11-static/ledge_lead
(cd build/t11-static && ./ledge_lead > ledge-lead.csv)
```

The CSV records every target and each lead from 1 to 9. Rows rejected
on height skip the horizontal test. The three `open` rows also print
the quarter traces to standard error.
