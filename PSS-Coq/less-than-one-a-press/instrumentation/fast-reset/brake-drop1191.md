# A high-speed turn into air at the rear corner

There is a way to change yaw, enter freefall and still have over 300 speed on the following update. The catch is **which side of the rail Mario lands on first**. He can do it at the rear corner of floor 1787. The next flight goes off the outside of the chute.

## Replaying the turn

Use [row 1456](turn-drop1191.py) through sample 3627. This is the JP replay with Kieran’s opening, a prepared castle approach and only controller inputs from the normal PSS entry. Keep A held from before entry. All sample numbers refer to completed updates.

| Sample | Input | What happens |
| --- | --- | --- |
| 3628 | Z + C-up, (120, 0) | A crouch slide sets yaw −4353. |
| 3629 | (0, −120) | Mario brakes along wall 733. |
| 3630 | B, (−120, 0) | He starts a jump kick at −345.622. |
| 3631–3643 | Center | Walls 696 and 733 hold him in the corner. He lands on 1787 on 3640 at X −5178, Z 4168. Three neutral updates preserve −322.122 and yaw −4353. |
| 3644 | (120, 0) | Facing turns by +2048 to −2305. Mario leaves the floor at −321.022. |
| 3645 | Center | He is still airborne at −318.672. |

Skipping B gives a faster drop at −346.660 on 3631, with the original yaw. With A up throughout, B gives a moving punch instead of the kick. Mario is already falling at −305.260 on 3640.

We tried 64 evenly spaced directions at radius 120, rounding each coordinate, and center on 3644 after the inherited-A kick. Thirty-two directions started walking. Center stopped him. The other 32 entered freefall with yaw −3677, −2660 or −2305. All 32 retained speed magnitude over 300 on 3645. With the stick centered after release they all left the playable area before another landing. There is no demonstrated transfer to nim’s T11 from this turn.

## Can the other 32 sticks walk back into the chute?

On 3644 **all 32 walking results stayed at X −5178, Z 4168**. Thirty faced −6401 and one each faced −4818 and −5906. The walking action alone doesn't tell us whether Mario actually went anywhere.

For each of those 32 sticks, try adding C-up immediately. Separately, keep that first stick without buttons, then on 3645 try 16 directions or center. Cross them with five follow-ups. Press C-up on 3645, delay C-up to 3646 with the same stick, keep walking with that stick through 3647, or try B + C-up or Z + C-up on 3645. After each C-up use (0, −120) on the next poll. Center for the remaining polls.

The comparison stops at a speed magnitude of 300 or less, a fast chute floor, air other than the jump kick, or 20 updates. Across **2,752 trials**, none reached floors 776, 777, 778 or 782 above 300.

| First outcome | Trials |
| --- | ---: |
| Freefall east of the corner with positive X velocity | 1,223 |
| Speed magnitude fell to 300 or less | 1,315 |
| Still above 300 after 20 updates, pinned at the same X and Z every poll | 214 |

The fastest 1790 landing below gave even less time. On 3635 we tried the 64 directions and center with no buttons beyond inherited A, C-up, B, B + C-up, Z or Z + C-up. All 390 attempts went straight into freefall over floor 1653 at yaw +4060. Other approach histories remain open.

## Why this does not fix the later brake

On the [original brake timing](input1191.md), keep 1456 through 3633. On 3634 try Z + C-up with each of the 64 sticks or the original (8, −67), then (0, −120), then center. At every subsequent poll starting in braking above 300 magnitude, try B with 16 similarly spaced directions or center. Compare the next centered update too.

Both A histories independently gave 13,736 B trials. In 13,486 Mario turned at over 300 speed magnitude. **Zero** of those turns stayed above 300 a poll later. No B update became airborne above 300. Moving the brake earlier on this route made an important difference.

## Moving the brake around

We tried all seven [entry schedules](turn-drop1191.py). On each, replace the original C-up or any of the preceding six polls with Z + C-up and one of 32 directions at radius 120 or the original stick. Use (0, −120) next, then center. Count attempts even when two pads happen to agree. We tested B with eight directions and center at the last available high-speed braking poll before the first drop or speed loss.

Each A history produced 361 airborne departures above 300 among 1,617 starting schedules with no B. The fastest came from row 8963, Z + C-up at (−46, −111) on 3621. It left at −357.763 on 3624, facing +4060. For inherited A, 3,375 of the 4,527 B trials took off above 300, all landing above 300 within 50 updates. The fastest landing was on floor 1790 at −333.398 on 3634 after adding B with (0, 120) on 3624. A landing here can last only a moment. This test counts first contact.

With A up, 3,015 of the same 4,527 B tests were airborne above 300 on the B update. None landed within 50 updates or before leaving the area. On both A histories, every B update that was immediately airborne above 300 preserved its prior yaw. The turn on 3644 requires a separate walking input after landing.

## Reproduce

Use the same interpreter, movie and working directory as [the earlier checks](input1191.md#reproduce). The [script](brake-drop1191.py) uses the seven pad histories transcribed in the repository.

```powershell
$brake = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/brake-drop1191.py'
& $py -B $brake $movie --kick
& $py -B $brake $movie --walk
& $py -B $brake $movie --late
& $py -B $brake $movie
```
