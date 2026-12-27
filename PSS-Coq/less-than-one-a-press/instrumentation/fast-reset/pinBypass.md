# Going around Rory’s guardrail

**An earlier B release lets Mario pass the end of the rail while steering in an airborne butt slide.** He gets back onto the road, and his speed at that point is only +49.390. The much faster floor 982 returns offered another way to get the slide action, but that happened at the far side of the tunnel after losing over 1,900 units of height.

These tests start with the normal PSS warp and Kieran’s opening. Rory Coughlan supplied the separate pin example. The [JP script](pinBypass.py) uses controller inputs only in PSS. Every comparison was run both with inherited A and with A up throughout. Figures are per A history unless stated otherwise.

## Why an earlier B works

On the [earlier braking line](rory-downhill.md), a B release on 546 can put Mario in the air but he runs into the end of the rail. This time change the rollout and leave the road on 544. That gives Mario room to turn from westward to eastward motion while still moving downhill.

| Polls | Extra button | Raw stick |
| --- | --- | --- |
| Through 479 | As recorded | Kieran’s fast44 opening |
| 480–501 | B on 480 only | (−120, 44) |
| 502 | None | (−110, 127) |
| 503 | C-up | Center |
| 504–543 | None | Center |
| 544 | B | Center |
| 545–549 | None | (121, 0), (121, −10), (121, −13), (121, −16), (120, −19) |
| 550–554 | None | (120, −22), (120, −19), (120, −22), (120, −24), (119, −27) |
| 555–559 | None | (119, −29), (118, −31), (118, −33), (117, −35), (117, −37) |

The last 15 inputs aim a quarter turn left of the current facing each poll, compensating for camera motion. On 544 Mario is in airborne butt slide at X 1455.446, Y −1909.281, Z −2469.871 and +69.658409 speed. His X reaches 1448.156 on 546 and starts increasing on 547. On 550 he passes the end of the guardrail, with a single push from 1050, at X 1508.552 and Z −2826.688. He is over 1584 at +61.537708. No 894 push occurs from launch through the return to grounded butt slide on 559 at +49.390022. He has stayed on the road side of the rail.

We varied 175 rollout sticks and four choices at 502. Of 700 trials, 468 distinct combinations of braking X, Z and heading survived the filter on 503. At 80 prospective edge contacts, we tested 17 B sticks just before a drop or 894 contact. Of 1,360 releases, 1,222 gave airborne butt slide. For those releases we aimed along Mario’s facing or a quarter turn to either side for up to 17 more updates. None of those follow-ups reached X below 1405 and Z below −2810 while still in airborne butt slide. This tests one way around the outside, with no claim that the rectangle is necessary.

## What the fast returns do after falling

The [890 lines](rory890.md), [1541 approaches](rory-access.md), [first drops](rory_approach.md) and [894 and 1690 detours](third-turn.md) established the contacts. Here we continued 38 distinct controller histories beyond the drop. Each got 63 continuations including neutral, 30 movement sequences, 16 directions recalculated against facing and camera, and delayed B or Z. We watched up to 65 updates for a non-airborne action, stopping on leaving the course or falling below Y −4670.

Only 67 of 2,394 trials reached a non-airborne action in range, including ledge grabs and knockbacks. All came from three starts with nearly westward motion, the shallow 890 line, the positive template dropping on 3749 and 894 case 1783. None of the eight detours through 1690 reached such a contact. The highest of the 67 was already at Y −3859.008. We tried five follow-ups on each of the 63 contacts above speed magnitude 100, giving 25 airborne slide starts within three polls.

We then tried 160 movement sequences and sticks on the fastest observed contact for each of ten floors. On 981, 1133 and 1131 all 160 initiated airborne butt slide immediately at each contact. The highest launch speeds in those samples were +170.050, +228.305 and +229.610 respectively. In contrast, a +209.456 landing on 1417 and +166.572 landing on 1410 led to grounded butt slide on every tested branch through five updates. The 1417 landing was ordinary freefall, so it does not provide the [airborne slide rebound](rory-arch.md).

To replay the fastest launch, use the positive template from [the original drop list](rory_approach.py) with (6, −109) on 3603 and C-up (−50, −124) on 3626, then (0, −120) and center. Freefall starts on 3749. Aim −8192 relative to facing for 36 polls, landing on 1131 at +229.172. B with (−85, 85) on 3786 gives +229.609772 at X −7000.156, Y −3867.860, Z −2238.501 and yaw −15703. With (−121, 7) then (−121, −8), yaw reaches −14679 two polls later. Unfortunately Mario is already at X −7450.834. For each of the three fastest launches we tried straight ahead and both quarter-turn steering directions. All nine entered backward air knockback six polls after launch. On 981 wall 1130 intervened. The other two sent him beyond X −8100.

## What changed before 1193 and 1188

The [earlier comparison](west1193_rory.md) mainly followed trajectories that stayed in deceleration. This replay continued each of the 30 movement alternatives and 65 stick choices on each of 3602–3611 through 3750 or four consecutive updates below speed magnitude 180. Inputs after the variation return to the original plan. On 3615 there were 54 jump kicks with inherited A. With A up, 45 trials were in moving punch. Among the 950 trials per history, 552 entered X 1100–2500, Z −3000 to −1300, Y at least −2024. None had negative Z velocity in that region. No airborne butt slide appeared at Y at least −2060 in these windows. The fastest arrival in the region reached +305.364 on 1584 at 3685, heading uphill. Earlier changes and other controller schedules remain open.

Run the project Wafel Python from the workspace root with the script path, `build/pss-tyler/into1044/fast44.m64` and each of `upper`, `early` and `falls`. The last mode performs the first-contact pass followed by the landing comparisons. Local data in `build/pss-tyler/pinBypass` include the winning raw stick sequences. These finite comparisons neither demonstrate a box-star pickup nor rule out all ways around the pin.
