# Ground pound from the 18.342-unit pass

**Pressing Z on 3715 does land Mario on rail 1033. He can then slide directly under the box.** The ground pound gives up all +272.949 forward speed and the final slide misses the bottom of the box by 114 vertical units. No box break or star pickup occurred.

This [JP replay](near_pound.py) uses the [near case](drop-cases.json) of the [drop survey](../../docs/drop-direction.md). nim identified T11 and Kieran developed the reference recordings. The castle setup precedes the normal window warp. From entry onward only controller inputs are used. Keeping A held across entry and keeping it released throughout PSS gave identical recorded measurements on samples 3704–4040. Neither history uses a new A press.

## Controller line

Samples denote completed updates. Use the floor 982 charge through 3584, then the [inner route](../air-1044/starts.py) from 3585. Replace the stick on 3603 with (13, −15), use C-up with (−35, −116) on 3626, then (0, −120) on 3627 without C-up. Center through 3714. The last speed reversals are on 1190, 1037 and 1190.

| Samples | Input beyond A history | Result |
| --- | --- | --- |
| 3714 | Center | Freefall at (933.444, −2368.881, −5588.695), facing −12126, 18.342 XZ from (919, −5600) |
| 3715 | Z and center | Ground pound starts, speed becomes zero, Y rises by 20 |
| 3716–3730 | Center | Floor 1033 appears on 3716. Peak Y is −2258.881. Mario lands at Y −2272.506 on 3730 without moving in XZ |
| 3731–3915 | (0, 127) | Butt slide starts at +2.386, goes airborne at +44.235 on 3752 and returns to the road on 3763 |
| 3916–3977 | (23, 127) | On 3977 Mario reaches (−6380.138, −4484, 5763.525) at +66.599, 8.097 XZ from box center |
| 3978–4040 | Center | Slides past the box and comes to rest in the finish room |

The drop is close to nim’s spot. The replay never recorded the consecutive 903 → 1034 or 903 → 1038 wall pushes used to detect the overlap. The ground pound lifts Mario 110 units during its startup. The rail at his XZ is 96.375 above the drop, leaving 13.625 to spare. This recovers the rail while losing the momentum that the high-speed finishes use.

The horizontal distances on 3976–3978 are 74.123, 8.097 and 56.563. All are within the combined hitbox radius of 117. The game also checks vertical overlap in `detect_object_hitbox_overlap` in `src/game/object_collision.c`. Mario's hitbox reaches −4484 + 160 = −4324. The box's bottom is −4200 − 10 = −4210. Closing the 114-unit gap would still require a suitable attacking action.

## Watching the two branches

The three local videos in `build/pss-tyler/near-film` show the inherited-A line. JP Mupen64Plus uses level select to enter PSS for recording. The [pad export and check](near_record.py) use the ordinary window warp in the simulation. From the first controlled sample on 34, action, signed speed, XYZ, floor height and facing agree on every captured update, 3,762 through 3795 on the original and 4,017 through 4050 with the Z tap. Each video uses the identical recorded opening from the 982 charge study. The inputs and positions agree through 3584 with that opening. The overlapping images at the joins agree exactly.

* `PSS-1190-1037-1190-original.mp4` follows the original centered inputs through the fall. After 3714 Mario gets a push from 903 on 3715 and moves out to 299.742 XZ units from the reference. He hits 1374 on 3738 and falls away.
* `PSS-1190-1037-1190-ground-pound.mp4` follows the same route through 3714, then the Z input and return above. The close pass occurs at 2:04.067 and the landing at 2:04.600. Sliding on 1033, Mario comes within **4.472 XZ units** of the reference on 3734 at only +8.987. The closest pass under the box is at 2:12.833. Both real-time videos retain game audio.
* `PSS-1190-T11-slow-comparison.mp4` starts just before release and slows down the final turns. The two endings appear side by side at 0:22, then the video follows the rail branch to the box. This comparison is silent.

To repeat the checks, run `near_record.py <fast44.m64> <capture directory> pass 3795` or `near_record.py <fast44.m64> <capture directory> pound 4050` with the workspace JP Python runtime. Add `--verify` with the corresponding original recorder log at `pass/states.csv` or `pound/states.csv`. The first pad after the entry sequence applies to sample 34. The last pad row holds A with a centered stick as padding after the capture.

## Checks and limits

* With the stick centered, a single Z tap on each sample 3709–3725 gave only one landing on 1033, from 3715. Earlier taps gave no ground pound. Taps on 3716–3720 stayed airborne through the 3770 cutoff. Taps on 3721–3725 landed on 1012, 1475, 1473, 1471 and 1471 respectively.
* Each A history got the [30 movement alternatives](controller_transitions.py) at 16 timings. Each local branch followed 28 updates including the substituted inputs. The nine starts near the box gave 270 trials per history. Of those, 264 passed inside its horizontal radius with Mario's radius included. The smallest vertical gap there was 114. No local trial triggered the wall pair, box break or pickup. Earlier windows end before the finish room.
* This leaves open earlier changes that bring Mario above the box, a different way to land without losing speed and other input sequences. It establishes no global speed minimum or impossibility result.

Run `near_pound.py path/to/fast44.m64 --out build/pss-tyler/near-pound` from the workspace with the JP Wafel Python runtime. The two CSVs include the controller suffix, action, position, speed, yaw, floor, velocity and object hitbox measurements. The button field omits the separately controlled A history.
