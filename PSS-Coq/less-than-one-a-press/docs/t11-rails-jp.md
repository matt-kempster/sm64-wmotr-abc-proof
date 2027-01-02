# What five controller replays show at rail 1033

**The player can reach rail 1033 in butt slide. The fastest grounded sample in these checks is +100.152588.** The high-speed route from 982 reaches +272.949371 nearby, in freefall below the rail. Z gets him onto it by giving up his horizontal speed. None of the five runs reaches the [tiny starting patch with its required motion](t11-clock-access.md), breaks the box or collects its star.

The comparisons start with inherited A and use no further A press. The new Mupen64Plus and Wafel JP runs each use the game's level menu to enter PSS and leave Mario's ordinary spawn untouched. They replay controller input from sample 34, following Kieran's opening. No Mario state is supplied, changed or restored. The older reference logs start from the normal PSS window warp after the project's castle launch setup. The agreement below checks the in-course movements. It does not establish a controller route through the castle to that window.

| Run | JP emulator updates compared with Wafel | Compared with older window-warp logs | What happens |
|---|---:|---|---|
| [close](../instrumentation/fast-reset/approach1494.md) | 591 | All 591 | 1033 at +92.819481 on 553 |
| launch | 591 | First 491 and 42 later observations | Closest grounded point in the [archived set](t11-clock-access.md) |
| fly | 591 | First 491 and 42 later observations | Fastest grounded point in that set |
| [pass](../instrumentation/fast-reset/near-pound.md) | 3,762 | All 3,762 | Hits the front of the striped pillar |
| pound | 4,017 | All 4,017 | Lands on the rail with zero speed, later passes underneath the box |

The **9,552** comparisons count repeated prefixes. Action, forward speed, XYZ, floor height and facing yaw agree on every controlled update. The floating fields match at binary32 precision. The [observer](../instrumentation/fast-reset/t11-rails-jp.py) also checks A, the input streams and the available window references. The [log](../instrumentation/fast-reset/t11-rails-jp.txt) records selected movements as action, floor, X, Y, Z, speed, facing, stored slide yaw, camera and ordered wall contacts. Floor IDs, pushes, stored yaw and camera are from Wafel. The emulator records facing and floor height but does not independently report those other fields.

## What the corrected calculator keeps

The [positive regression](../instrumentation/fast-reset/t11_pass.cpp) compares 24 consecutive movements in the existing controller-only `pass` recording. The [25 archived observations](../instrumentation/fast-reset/t11-pass.csv) are samples 3714 through 3738, inclusive, from `build/pss-tyler/near-film/pass.csv` in the workspace. Each contains the same held A input and centered stick. The calculator compares adjacent rows using the neutral freefall update, actual direction table and ordered wall probes. It runs against the recorded numbers without launching Wafel or an emulator.

The [comparison log](../instrumentation/fast-reset/t11-pass.txt) matches all 24 positions, speeds and XYZ velocities and all 13 airborne contacts in order. The revised inverse keeps each input point across 240 single probes, including the body probes, and all 96 paired air quarters. These are positive checks of the collision calculation. The 24 movements belong to the earlier 9,552 comparisons and add no new controller replay.

* On sample 3715 the calculator places the 903 contact on the first quarter, low probe only. The wall pushes along the current velocity. In that situation a ledge grab fails and freefall continues. The [proposed 975 contact](t11-join.md) is a different case, with the opposite sign.
* On sample 3717 the pre-input high body probe also touches 1356 at exactly 50 units. That adds zero displacement. The archive lists six air pushes on 1356 and has no extra entry for that body contact. The regression explicitly checks it separately and requires the position to stay unchanged.
* On sample 3738 the pillar contacts are 1374 → 1390 → 1374 → 1374. The first pair occurs on the second quarter at the upper probe. Both upper and lower touch on the fourth quarter. The archive ends this movement in the wall-hit action, so the inverse allows an interruption here.

The probe breakdown is calculated. The archived Wafel data supply the ordered wall IDs. The earlier Mupen comparison verifies the resulting actions and movement values listed above. **No row in this regression hits wall 975 or records a grab on 1177.** Run `bash pipeline/check-t11-freefall.sh` for the full regression, including the old and corrected freefall calculations.

## Where the routes differ

On sample 555, launch is at (716.917114, −2340.217285, −5761.950195) with +100.061127 speed. Facing and stored yaw both read −23383 and the camera reads +6783. Fly reaches +100.152588 with both yaws at −23433 and camera +6770. Both are airborne above 1511 one update later. The target uses facing −13863, stored yaw −14480 and positive Z velocity. The latest comparisons of the conditional finish use an archived camera of +992. Whether a camera history works has to be checked with the chosen inputs.

The two 982 lines agree up to sample 3714 at (933.443970, −2368.881104, −5588.695312), facing −12126 in freefall. The centered line hits 903 on 3715, then 1374, 1390, 1374 and 1374 on 3738. This wall contact really does interrupt the motion. Mario goes into backward knockback at −16 on 3739. The [calculated corner route](t11-source.md) instead contacts 1402 and 770 at compatible angles. Pressing Z on 3715 lands Mario on 1033 at zero speed on 3730. On 3977 his grounded slide is 8.097 units from the box center horizontally, but his feet are at −4484, 60 below the low ground-pound target.

## Reproduce with the existing local archives

From the PSS project run `& ../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe -B instrumentation/fast-reset/t11-rails-jp.py` in PowerShell. Add `--export` once in a fresh capture workspace to create the launch and fly stick streams from the recorded schedules. It refuses to overwrite them. The remaining three input streams already belong to the local recordings.

Run the existing movie helpers below from the workspace's `build/pss-tyler` directory in Ubuntu-24.04, then run the Python check without `--export`. Use new capture directories when repeating. The comparison reads the named sessions here. Keep game data and captures local.

```bash
bash direct1033-film/play.sh close check1033-close 1049 1049 320x240
bash direct1033-film/play.sh check1033-launch check1033-check1033-launch 1049 1049 320x240
bash direct1033-film/play.sh check1033-fly check1033-check1033-fly 1049 1049 320x240
bash near-film/play.sh pass check1033-pass 4220 4220 320x240
bash near-film/play.sh pound check1033-pound 4475 4475 320x240
```

Mupen returned status 1 at the test-shot shutdown. The direct helper handles that status internally and the near helper returns it. All five logs report the requested final frame, finished emulation and ROM closure. The checker requires those messages, the exact tick counts, the idle spawn at tick 41, and per-update agreement through the last requested movement.
