# Can Mario brake at the two upper bends?

**He reaches both bends in a dive slide. He also reaches floors 855 and 851 in braking, but faces west when the proposed charge needs him going east.** The JP tests below start at the ordinary PSS window warp, with the castle setup outside the claim. Every count is per A history. Inherited A and A up throughout gave the same results. There was no new A press, supplied position, sustained charge or box-star pickup.

## Touching the four walls

Take Kieran’s fast44 opening. In two **separate** replays, replace 15 polls with raw stick (−67, −100), no buttons except the chosen A hold, then resume the original inputs.

| Replacement polls | Wall pushes, in order | Support and signed speed |
| --- | --- | --- |
| 176–190 | 840 three times on 200, then 852 on 201 | 855 at +96.405, 851 at +97.560 |
| 246–260 | 832 and 829 on 264, 829 on 265, 828 on 266 | 830 at +88.976, 826 at +90.630, 826 at +92.554 |

For each bend, 21 of 325 stick schedules reached both target walls. None hit both in the same update. For each example above we also tried 30 movement sequences at 11 starting polls (193–203 or 259–269), filling out each sequence to six polls with centered C-up. All 1,980 observations per bend remained in dive slide with the above-slide input bit set. The JP `act_dive_slide` checks this bit before allowing the B rollout.

## Entering in braking

From the warp walk with (0, 127) for 87 updates, then (−67, 127) for four. Center and hold C-up. Number the first walk as 34 for this independent comparison. Braking begins on 125. On 251 Mario is at (−5129.678, 4307.527, −4737.300) on 855 at **+123.074, yaw −11108**. The 840/852 vertex is only 61.670 units away horizontally. Its Y is 4301. Height is available here, but the [sample +360 hold](../../docs/brake-holds.md) uses yaw +7056, a turn of 18,164 units or 99.78°. The fixed brake continues past it and hits 804/803 on 265. Changing the four sticks to (−70, 127) ends the brake much earlier at 817 on 148.

The separate **+7152** heading for the modeled flight toward 868 differs from this approach by **18,260 yaw units (100.305°)**. The brake would need to reverse the sign of X travel. The [conditional model](arch-edge.md#what-if-the-faster-bends-work) starts its slide update at +380.005 and leaves the edge at +378.161. The speed required to enter the hold is a separate question.

Of 336 walking turns, 202 entered 855 in braking and 200 entered 851. These groups overlap. All ended in backward ground knockback. None touched a target wall while braking or reached 826/830 in that action. The closest braking observation to 828/829 was still 5,235.947 units away horizontally. The lower road at these X values is too low for an ordinary supported return under the [existing approach assumptions](../../docs/brake-holds.md#can-mario-bring-the-speed-in).

Press B instead on any one poll from 240 through 252 of the −67 walk, trying 65 sticks and keeping each stick for 13 polls. All 845 trials immediately changed to grounded butt slide. In that window 76 reached both 840 and 852, another 149 reached 840 alone, and none regained braking. For example B on 242 with (−85, 85) reaches 852 on 254 at +101.692. This makes a way to **start braking again** on the slope more interesting than a smaller position correction. The finite comparisons leave other action histories open.

Run the project’s JP Wafel Python from the workspace with `-B`, [upper_bends.py](upper_bends.py) and `build/pss-tyler/into1044/fast44.m64`. The script checks the A history on each update and branches only from checkpoints reached with those controls.
