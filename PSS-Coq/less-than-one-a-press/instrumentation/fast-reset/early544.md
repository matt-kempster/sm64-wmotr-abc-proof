# Save the rollout speed with a one-poll turn

**Mario can pass Rory’s rail in airborne butt slide at +118.470 on the road side or +116.473 outside.** The [JP replays](early544.py) use Kieran’s opening after a normal PSS window warp. The castle setup can be prepared. The inputs from the warp onward work with A inherited and with A up throughout, with no new A press. These are approaches past the corner. Neither demonstrates Rory Coughlan’s sustained pin or a pickup.

## Why the turn helps

On the road line below, Mario lands the rollout at +104.523788 on poll 501. I tried two sticks from that same landing. The [earlier walking input](rory-downhill.md) (−110, 127) gives +48 and yaw −30150. Pulling straight back (0, −120) gives **turning around** at +104.123787 and yaw −32198. C-up on the next poll interrupts the turn, giving **braking** at +103.723785 with the same yaw. The slope then builds speed. Since Mario keeps the old facing, set up the heading during the dive slide before the rollout.

## Inputs

Keep A held or up throughout. The table lists extra buttons. Both routes use Kieran’s fast44 through poll 461.

| Poll | Road side | Outside |
| --- | --- | --- |
| 462–470 | (−24, 127) | (16, 127) |
| 471–479 | (−10, 127) | (−46, 127) |
| 480–501 | (0, 127), B on 480 only | Same |
| 502 | (0, −120) | Same |
| 503 | C-up, centered | Same |
| 504–518 | Center | Center |
| 519 | Center | B (−120, 127) |
| 520–521 | Center | (−89, 86), (−90, 84) |
| 522 | B (84, 127) | (−91, 83) |
| 523 | (80, 94) | (−92, 82) |
| 524 | (−7, 121) | (−93, 81) |

**Road side.** B starts airborne butt slide at +118.661888 on 522. On 523 the stick turns Mario from yaw −32493 to +32718 across the wrap. A push from 1050 puts him over 1584 at (1505.887, −1932.129, −2829.725) with +118.469948. Use (0, 121) on 525–544. On 531 vertical velocity changes from −32 to +18 as Mario bounces on 1584. By 544 he’s over 1512 at (1520.998, −2137.593, −5292.359), still in airborne butt slide at **+121.619865**, yaw +32707. The [earlier route](pinBypass.md) was only just leaving the road at +69.658409 on 544.

**Outside.** B starts airborne butt slide at +117.916382 on 519. The five subsequent sticks aim an eighth turn from facing. On 524 a push from 891 helps Mario reach (1295.522, −1930.623, −2864.492) at +116.472939, yaw −29739. He passes west of the rail without a push from 894. Aiming along facing from here sends Mario into backward air knockback on 1365 on 543. He still needs a useful landing or turn.

## Other checks

* A single dive stick (−17, 127) through 462–479 works too. Use the shared rollout, turn and C-up, center through 520, then B (0, 127) on 521 and (121, 0), (121, −9) on 522–523. Mario crosses at +116.205849 over 1584.
* The second road variant changes only the 471–479 stick to (−9, 127), the B stick to (12, 127), then uses (119, 28) on 523. It launches at +119.039963 but spends more speed steering and crosses at +117.975830.
* Even with the [old rollout](pinBypass.md) of (−120, 44) on 480–501 after Kieran’s opening through 479, Z (−32, 127) on 502 starts crouch slide at +82.565895. Keep that stick without Z through 526. Above the slide Mario changes to butt slide on 511 and becomes airborne on 526 at +100.924156. Aim a quarter turn from facing on 527–532. He passes outside at +92.824158 without any wall push since 462.

## Scope and reproduction

For each A history, the first grid tried 275 dive and rollout pairs. Of those, 259 landed at speed at least 94 on 501 and 69 passed the freefall edge filter. Trying B in place of freefall produced 449 airborne launches without a push from 894. Of 4,041 constant relative steering tests, 830 crossed Z below −2810 over 1584 and 263 crossed with X below 1405 while still in airborne butt slide and without an 894 push since launch. Those are search criteria, not necessary conditions for a finish.

A second grid split the dive at 471. Of 2,024 pairs, 690 passed the yaw filter and 123 passed the speed and edge filters. Four selected approaches got a finer B and steering test. The best reported speeds are observations in these grids. No global maximum follows.

Run `early544.py build/pss-tyler/into1044/fast44.m64` from the workspace root using the JP Wafel Python environment. It checks the five lines and writes raw pads and per-poll results to `build/pss-tyler/early544/replay-{held,up}.json`. Add `--search` to repeat the grids.
