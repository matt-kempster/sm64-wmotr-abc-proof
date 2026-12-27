# Does changing the walk let Mario brake longer at the upper arch?

On this JP sample, turning Mario a little earlier can reproduce the best known launch on floor 1220. It did not give a faster one. This is the [upper arch](rory-arch.md), separate from Rory Coughlan’s corner farther down the road.

Start from Kieran’s opening and follow the existing [arch inputs](rory_arch.py) through poll 512. Here is a second way to get the launch with inherited A or with A up throughout.

| Poll | Non-A input | Result | Speed | Facing |
| --- | --- | --- | ---: | ---: |
| 513 | (−78, 100) | Walk | +37 | −26116 |
| 514 | (−121, 127) | Walk | +36 | −24567 |
| 515–2102 | C-up, centered | Last pinned update on 1220 | +272.800262 | −24567 |
| 2103 | B, (0, 120) | Airborne butt slide at Y −1828.662 | +273.629425 | −24602 |
| 2104 | (−121, 0) | Turn +512 | +272.281708 | −24090 |
| 2105 | (−121, −9) | Turn +512 | +270.931702 | −23578 |

At 514 the original yaw −24568 and the new −24567 use the same 16-unit sine-table bin. The path converges to X 1480, Z −1644 on 2102. Of 65 B releases tested there, 23 started an airborne butt slide. The fastest tested release remained 32.371 speed short of +306. The two full turns together cost 2.698 more speed.

## Scope of the controller checks

The [JP search](archLip.py) varied walking sticks at 513 and 514 with inherited A. It saw 670 distinct walking headings and replayed 280 representatives after grouping by X, Z, speed and sine-table bin. Eighteen survived in braking to at least 549, with a floor 1220 check starting at 543. The best two both reached +272.800262. The next strongest stopped at +136.121796. We tried 65 B releases on the top six with both A histories and continued the fastest airborne choices with two turns.

A separate search changed earlier sticks from 502 onward, aiming the last walking stick for the diagonal using the camera yaw. We shortened or lengthened the small forward-stick section by one update to move C-up earlier or later. The first menu perturbs a single poll. The second changes the X inputs on 502–504 and the last small forward poll together. The table counts trials including duplicates, then unique positions and speeds ending in a walking action in the diagonal bin. The last column counts those still braking at 549 with at least four wall pushes on 1220.

| Menu | C-up starts | Trials | Distinct diagonal starts | Contacts at 549 |
| --- | ---: | ---: | ---: | ---: |
| Single poll | 514 | 748 | 112 | 0 |
| Single poll | 515 | 816 | 107 | 68 |
| Single poll | 516 | 884 | 1 | 0 |
| Combined | 514 | 1,323 | 282 | 0 |
| Combined | 515 | 1,323 | 273 | 18 |
| Combined | 516 | 1,323 | 219 | 0 |

The single-poll contacts all had +76.811478 speed at 549. The combined menu also reached +74.505333, +76.306473 and +77.558243. We continued up to two representatives per speed in each menu, then tested B releases on up to five of those per menu with both A histories.

## Six polls sooner, or four later

Advancing the launch from 2103 to 2097 costs only 0.010376 speed. Keeping the brake until 2106 works too, but the extra time buys no extra speed. To reproduce either path use the original [arch sequence](rory-arch.md) with these replacements.

| Poll | Earlier launch | Longer brake |
| --- | --- | --- |
| 502 | (18, 119) | (10, 119) |
| 503 | (20, 98) | (12, 98) |
| 504 | (−12, 124) | (−12, 124) |
| 509 | (−11, 8) | (−11, 8) |
| 514 | (−107, 110) | (−116, 121) |
| C-up centered | 515–2096 | 515–2106 |
| B with (0, 120) | 2097 at +273.619049 | 2107 at +273.629211 |

Each release enters airborne butt slide at yaw −24602 and Y −1828.662. The same next two steering sticks in the first table give +512 yaw twice. This timing flexibility changes neither the height problem nor the need for a faster approach. It is a finite controller test. Other inputs, pins and finishes remain open.

Run `archLip.py build/pss-tyler/into1044/fast44.m64` from the workspace root with the project Wafel interpreter and the script’s full path. The comparisons use the standard window entry. No in-course action, position or facing is assigned.
