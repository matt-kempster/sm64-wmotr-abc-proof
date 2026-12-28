# Can the upper posts hold Mario past +273 another way?

**The larger wall check can keep Mario pinned for three quarter-steps. The fourth ends braking.** That distinction matters when trying to get a +303 launch. At the ordinary gain of about +0.12619 per update, Mario would have to complete at least seven updates in the +273 to +274 band alone. The local calculator finds room for at most **five quarter-steps** in that band at either post, even allowing mixed contacts.

This is a calculator result with explicit restrictions. The separate [Rocq maximum of +272.877533](../../docs/charge-maxima.md) concerns the usual two-wall lower reset. No new maximum for arbitrary controller histories follows here.

## What went wrong with the side of the post?

The normal charge aims at the corner so both lower walls push Mario back by the same amount. Instead, aim almost directly across the road, at the narrow space between the ranges of the front and back lower checks. The same side wall can then act twice. The first push leaves him 24 units from the side. The upper push leaves him 50 units away, buying another 26 units before his next movement.

[The calculator](mixed.py) reproduces these two supplied examples on the real mesh with initial speed +273.2. Both use Z −1693.25.

| Post | Initial X | Yaw | Repeated wall | Speed during movement |
| --- | ---: | ---: | ---: | ---: |
| Left | 1506 | −16385 | 1689 | +273.326202 |
| Right | 2225 | +16385 | 1662 | +273.326202 |

The first three quarter-steps return X to its starting value. On the last quarter, the upper hit is too head-on to count as glancing. The ground movement reports a wall, and braking would switch to knockback. These are supplied calculator starts. No controller entry to either was assumed.

## How wide was the screen?

The interval check starts at any X from one unit outside the road edge to 128 units inward, and Z within 128 of −1668. It requires staying in that window after every quarter and after the geometry checks before movement. It uses the common 1220/1541 grade and the eight vertical triangles of that post. It allows all 2,049 direction bins touching the downhill half, including both sideways limits. Each run covers one fixed heading with speed free to vary inside the specified band.

It splits proposed positions at the two radii and at the edges of each face. Opposing walls use the same proposed position when computing their pushes. The checks occur in order 24 then 50 during movement, and 50 then 24 before subsequent updates. At the fourth quarter, any glancing upper contact suffices to keep the candidate, even when wall ordering would select a different one. The screen allows missed or doubled contacts at the shared edges found by the single-precision determinant check for the ordinary projected floor heights. It pads movement by 0.002 units per axis and each contact calculation by 0.004. Merging boxes or heading ranges can leave spurious candidates. Groups surviving 24 quarters are checked again bin by bin.

| Speed band | Fourth-quarter glancing requirement | Left bins remaining after 24 quarters | Right bins remaining after 24 quarters |
| --- | --- | --- | --- |
| +272 to +273, control | Yes | 2558–2562 | 1534–1538 |
| +273 to +274 | Ignored | 3071–3072 | 1024–1025 |
| +273 to +274 | Yes | None by quarter six | None by quarter six |
| +298 to +303 | Ignored | None by quarter six | None by quarter five |

Allowing the non-glancing collisions is a diagnostic. The two remaining bins on either side point almost horizontally, matching the side-only example. The control interval keeps the known diagonal directions. Even ignoring glancing would leave a second obstruction at the higher speed band.

The calculation assumes ordinary floor seating throughout, the listed post faces with their usual availability, and no other corrections. It does not implement a full level update, other floors, an intervening landing or action change. In particular, arriving with the needed speed from elsewhere and leaving immediately remains a separate question.

## Changing actions from the actual charge

[The JP replay](branches.py) uses Kieran’s opening and the established [left](../fast-reset/rory-arch.md) and [fast right](../fast-reset/right-inside.md) controller approaches from the ordinary PSS window warp after castle setup. It never supplies an in-course pose. Inherited A and A up throughout gave the same counts below. Each row is for **one** A history.

| JP observation | Left | Right |
| --- | ---: | ---: |
| Schedules | 17,120 | 17,120 |
| Still local and braking throughout four polls | 6,444 | 6,444 |
| Still local after changing action | 6,048 | 6,072 |
| Of those, back in braking by poll four | 0 | 0 |
| Fastest fourth poll after changing action and staying local | +100.718361 | +100.717987 |
| Fastest immediate airborne butt slide in this menu | +273.629425 | +273.701141 |

Every action change that remained local for four polls ended in grounded butt slide. The fastest such examples started by pressing B at poll 850 with stick (0, 120), keeping that stick for three more polls. An early release can build a little speed while still under the slide cap. It failed to sustain the faster charge.

Each post has 16 branch points including the transition between two and four paired pushes per update, and the final five possible releases. Each point tries 65 sticks with all eight B, Z and C-up combinations, both with and without C-up on the three follow-up polls, plus 30 standard movement schedules. A test ends early on leaving the local grounded window. Schedules may share inputs before that happens. This does not cover all possible sequences.

## Reproduce

From the workspace root in PowerShell, use the project’s Wafel JP Python for the controller comparisons. The calculator runs separately using the local generated data.

~~~powershell
$p = "reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/pillar-alternatives"
$python = "reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$movie = "build/pss-tyler/into1044/fast44.m64"
python -B "$p/mixed.py"
& $python -B "$p/branches.py" $movie
& $python -B "$p/branches.py" $movie --released
~~~
