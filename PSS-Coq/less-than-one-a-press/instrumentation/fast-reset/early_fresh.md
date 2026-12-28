# A fresh landing on 1510 at +120.585

**The faster approach still spends its first grounded movement too far east of nim’s T11.** Starting at the [sample 524 rail crossing](carry544.md), Mario can use one rebound on 1584, fly over 1040 and touch 1510 on 549. That lets him carry +120.584633 into his first grounded slide update, up from [the previous +117.401711](ground1510.md). No new A press is needed. The demonstrated double relaunch through T11 began that update at +307.640472, a comparison point with no claim of global minimality.

## What the controller did

[The replay](early_fresh.py) starts at the usual PSS window warp after castle setup, with Kieran’s opening, inherited A and only controller inputs in PSS. Use `REFINED` on 525–549. The numbers are relative steering angles converted to raw sticks using current facing and camera yaw. The small corrections against 1050 and 1048 leave the airborne action intact. The first bounce on 530 reverses vertical speed to +18 and consumes the rebound, with the airborne timer still running at 9. On 549 the game switches to grounded butt slide and clears its timer. That alone does not give Mario another airborne steering window. He still needs to leave the ground on 550.

| Steering from 525 | X | Y | Z | Speed on 549 | Facing | Floor after 550 | Fastest speed after 550 |
|---|---:|---:|---:|---:|---:|---:|---:|
| CLOSE | 1136.432 | −2353.467 | −5633.664 | +111.810249 | −28048 | 1511 | +113.536285 |
| WIN | 1178.917 | −2355.237 | −5686.230 | +119.805702 | −29970 | 1503 | +121.403709 |
| REFINED | 1171.589 | −2357.858 | −5699.988 | +120.584633 | −30093 | 1503 | +122.173538 |

For each of the three arrivals all 65,536 raw sticks on 550 with A held and no other buttons gave grounded butt slide on the listed floor. None produced the 903 → 1034 or 903 → 1038 wall pair in a single check. The fastest 550 stick on REFINED was (24,94). The stored slide yaw was −32391 throughout the incoming flight on each of these three lines. The demonstrated landing’s yaw of −14216 differs even at the level of sine-table bins.

## How much more speed could better steering buy?

The [air speed calculation](../../proofs/AirMaximum.v) optimizes speed independently of geometry. From +118.4783935546875 at 524 the 25-update full-forward arithmetic gives +122.22843170166016. That is only **1.643799** above REFINED. This comparison assumes ordinary positive airborne slide speed updates. It does not imply Mario can land on 1510 with the full-forward choice. The replay compares every update of each of the three flights against the binary32 calculation and yaw tolerance of [RorySteering.tick](../../proofs/RorySteering.v). Checking those observations is separate from proving that all possible game histories obey those hypotheses.

The first search tried 5,194 distinct requested steering schedules. 2,580 landed directly on 1510. Four next-stick choices on each gave 10,320 grounded continuations. Refining WIN with 3,916 distinct schedules gave 821 landings on 1510. A [separate launch search](early_fresh_launch.py) varied the dive, B release and first three airborne inputs. 2,595 of its 7,311 schedules landed on 1510. Distinct schedules can give identical raw inputs or differ after landing.

The closest fresh landing of the launch search was **133.671 horizontal units** from the reference. Use the `NEAREST` plan with B (13,127) on 521. It reaches (1118.388, −2359.347, −5660.325) at +108.122520 on 549, facing −27823 with stored yaw −32208. Neutral, forward and both quarter turns on 550 all remained grounded on 1511. This variant uses a different 524 crossing. The speed calculation for the three fixed-crossing flights does not apply to it.

## Replay from the workspace

The first two commands after the path settings replay the selected lines. The sweep checks the three fixed-crossing lines. The last three commands repeat the searches.

~~~powershell
$f = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$f/early_fresh.py" $m
& $jp -B "$f/early_fresh_launch.py" $m
& $jp -B "$f/early_fresh.py" $m --sweep
& $jp -B "$f/early_fresh.py" $m 5200
& $jp -B "$f/early_fresh.py" $m --refine 4000
& $jp -B "$f/early_fresh_launch.py" $m 7400
~~~
