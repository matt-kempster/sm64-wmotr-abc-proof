# Why the upper arch misses the road-side bypass

**The upper arch supplies the speed, but the release points west.** An ordinary airborne butt slide cannot steer back to the old launch area within 14 updates at speed 90 or more without a large extra displacement. The [faster controller route](carry544.md) instead keeps the speed from the rollout and goes past the post without stopping to charge.

## Which releases we checked in JP

Start from the [1220 arch hold](rory-arch.md) after Kieran’s normal PSS opening. For each poll from 535 through 2103 inclusive, branch from the actual braking history and try B with each of 65 sticks. Advance the original history to the next checkpoint. Run again with A up throughout. [The scan](arch544.py) checks the A history and compares every airborne start across the two runs.

| B release window | Airborne results per A history | Speed at launch |
| --- | ---: | ---: |
| 987–1099 | 1,074 | +130.717865 to +143.086243 |
| 2027–2103 | 1,117 | +260.012634 to +273.629425 |

Of 101,985 trials per history, 99,794 entered grounded butt slide. Every airborne result had X ≤ 1480, Z ≥ −1880, facing −25080 through −24069 and zero vertical speed. The [separate exhaustive stick check](charge544.md) at 2090, 2100 and 2103 also puts all 110,651 inherited-A airborne outcomes in that starting region. Those three polls overlap with the first scan. The counts should not be added.

## What Rocq establishes

[Arch544.arch544_checked](../../proofs/Arch544.v) uses the JP and US direction tables and the ordinary airborne butt-slide rule from [RorySteering](../../proofs/RorySteering.v). A new stick is allowed each update. Begin after launch at the facing above. Count up to 14 updates, including a possible fraction of the final one. If the final speed is at least 90, then 500 or more units of downhill travel projected from those velocities require **at least 210 units west**. During the first six updates, at least 42% of the forward speed goes west. The next eight still cannot point east.

Take the X and Z limits from the replays. Allow up to 20 additional units downhill, including rounding and pushes. Mario starts at most at X 1480, so once he gets as far as Z −2400 the projection puts him at most at X 1270. The difference to each target is a lower bound on the net extra eastward displacement required, also including rounding and pushes.

| Target by update 14 | Extra east required |
| --- | ---: |
| Road-side area X ≥ 1405, Z ≤ −2400, covering both observed B launches | 135 |
| As far east as a point of face 894 at Z −2810 | 84 |

The second line compares against the mesh face, without assuming a collision test at zero radius. Neither target is necessary for every possible bypass. The theorem is about projected motion given the stated conditions. The release data come from JP controller trials. The theorem does not bound the pushes that the level can actually supply, cover a flight after a new action or bounce, or rule out going west around the rail and finding a different landing.

## Reproduce

Use the [workspace variables](../../docs/guide.md) and the local movie. For the three full stick sweeps see [the separate instructions](charge544.md).

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/arch544.py" build/pss-tyler/into1044/fast44.m64
~~~

The module is part of the main PSS boundary. The pipeline audit checked all 88 imports and the assumptions of both `pss_speed_boundary` and `arch544_checked`. This is a local exclusion under explicit assumptions. The complete route remains open.
