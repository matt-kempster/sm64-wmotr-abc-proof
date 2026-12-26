# A controller approach to Rory Coughlan’s guardrail from above

**Mario can brake into the 894 → 1050 pair from standard PSS entry.** At sample 546 he reaches floor 1541 at +71.400070, facing −31412. On the next update he leaves the corner while still braking. This reaches the two walls once. It does not reproduce the sustained charge or establish access to a box-star finish.

## Exact JP inputs

Use Kieran’s [opening through sample 479](../east-charge/verify.py) after the normal castle window warp. The castle approach may be prepared. The [replay](rory_downhill.py) uses only controller inputs inside PSS. These rows work both with A already held across entry and with A up in PSS. No fresh A press is used.

| Sample | Additional buttons | Raw stick | Result |
| --- | --- | --- | --- |
| 480 | B | (−86, 60) | Forward rollout from the dive slide on 1246 at +100.709 |
| 481–501 | None | (−86, 60) | Freefall landing stop on 1231 at +90.020, facing +32076 |
| 502 | None | (−110, 127) | Walk at +48 and yaw −31412 |
| 503 | C-up | (0, 0) | Enter braking on 1231 at +47.600 |
| 504–545 | None | (0, 0) | Reach 1220 at +71.274 on 545 |
| 546 | None | (0, 0) | Braking on 1541 at +71.400, wall pushes 894 → 1050 |
| 547 | None | (0, 0) | Braking on 1584 at +71.526, four pushes on 1050 |

The turn at 502 changes facing by +2048. Walking also caps the positive speed at +48 before the braking update. This earlier rollout moves the transition onto a sufficiently flat part of the upper road. The [braking and slide checks](rory-brake.md) explain why the order matters.

The measured position on 546 is **(1479.966187, −1942.605347, −2786.144531)**, about 0.039 horizontal units from the rounded pin reference (1479.999, −2786.165). Velocity on 547 is (−9.191, −70.933) in XZ. The uncorrected quarter movement along X would be only about −2.29 after the ground normal factor. The projected face of 894 stops at X 1456, almost 24 units to the west. Mario misses it on that next update and moves down the road. This comparison concerns these inputs and this heading only.

The [strip calculator](rory_strip.cpp) holds the 546 position and speed fixed, then tries each of the 4,096 sine-table bins on the first quarter of 547. It applies braking and the downhill term, giving +71.52626, and tests both wall radii. Zero directions reproduce the pair on that quarter. The total proposed ground movement is about 17.79 units, less than the X gap alone. This is a local geometry check even granting arbitrary facing. It leaves earlier input changes and other contact patterns open.

## Releasing with B

At each sample from 543 through 548 the replay checks 30 [movement alternatives](controller_transitions.py) and 66 B inputs, each followed through twelve updates, with the stick centered after the chosen sequence. None of these 576 trials per A history recorded more than one consecutive 894 → 1050 pair over the window. The following outcomes agree for both A histories.

* On **546**, 12 of 66 B inputs immediately reach airborne butt slide. The fastest starts at +72.149216 with (−67, 100). It hits 894 twice, misses 1050 and becomes backward air knockback on 547 with a centered stick.
* On **547**, all 66 begin a grounded butt slide. Rory’s release stick (−117, −49) gives +70.624115 on 1584, with only 1050 pushes.

So the launch action can be reached from above, but the fast [flight and pickup](../../docs/rory-pin.md) require a different approach.

## Search coverage

For each A history, 189 alternatives omitting the B rollout from samples 494–502 reached floor 1541 in 81 trials. One simple route keeps the original inputs through 501 and uses (−24, 127) without B from 502. This gives a dive slide just 4.059 units from the pin at +100.952 on 526. It does not give braking.

The initial 573 trials per A history included these 189, earlier rollout timings, C-up and Z plus C-up after upper landings and direct C-up or Z plus C-up during a dive slide. Twelve reached 1541 in braking. A separate 55-stick test after a rollout at 480 with (−24, 127) reached 1541 in braking on all 55 choices. In the final 90 trials with a different air stick and a fixed walk, 33 reached 1541 in braking. One produced the two pushes together. Each branch runs until the first of sample 555, Z below −3270 or leaving the level.

Run `rory_downhill.py path/to/fast44.m64 --quick` with the JP Wafel Python runtime to verify just the approach in both A histories. Omit `--quick` to repeat the search. Trial counts include overlapping schedules and are not reachability bounds.
