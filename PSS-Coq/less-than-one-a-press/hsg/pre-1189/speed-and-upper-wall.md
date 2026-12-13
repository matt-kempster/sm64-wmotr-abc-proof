# The speed match and the earlier upper-wall approach

## Two inputs generate Kieran’s exact signed speed

Replay Kieran’s `pss_hsg.m64` from its paired castle-warp state. Replace the two zero-based controller inputs below and use Kieran’s remaining controls. The movie enters PSS at the ordinary spawn and keeps A released.

| Input index | Buttons | Stick X | Stick Y |
| ---: | --- | ---: | ---: |
| 2004 | Released | −128 | −123 |
| 2005 | Released | +23 | −51 |

The stock US replay reached the finish-room back wall at −382.845001 on sample 2010. On sample 2055 it produced exactly the same signed float speed as reference sample 5, **−337.845001220703125** in JP. Mario was at (−1187.23022, −2994.83789, −3702.88306). His post-reflection horizontal velocity was (−49.05946, −334.26401). The reference vector is (+228.41454, −248.92979). From sample 2054 to 2055 Mario’s actual position changed by (+168.118, +18.080, −126.496) in X/Y/Z. The wall changed the velocity during the update. In both runs, the velocity observations refer to the end of the update.

While Mario stays in the decelerating action in first person, `update_decelerating_speed` moves the signed speed one unit toward zero each update. A slippery-wall reflection then flips its sign. Kieran’s original −384.082489 return therefore keeps the fractional part .082489 on this uninterrupted segment. The two new inputs change the flight speed before the turnaround and produce .845001 instead.

## A prepared incoming line through walls 1186, 1041 and 1189

In the JP physics test, start from the ordinary speed-buildup replay in the decelerating action, then supply a position on floor 1621, signed speed and facing. The starting position is (2050, −2173.18115, −4647.66949), speed −343.845001 and facing yaw −11826. The first ten controller updates are neutral. The eleventh uses stick (104, −56), with all buttons released. The stock US replay supplied those quantities at sample 2011 and reproduced the sequence below. Surface numbers refer to lines in the PSS collision source.

| Update | Result |
| ---: | --- |
| 1 | Wall 1186 turns Mario at (2201.80371, −2187.51758, −4786.43408) to +342.845001, moving toward −X and −Z. |
| 4 | Wall 1041 turns him to −339.845001, moving toward +X and −Z. |
| 6 | At (1804.98425, −2263.71533, −5673.71729), his velocity is (+228.41453552246094, 0, −248.92979431152344). It matches Kieran’s sample 5 component for component. The X positions differ by one float step, 0.0001221 units. |
| 7 | Wall 1189 turns him west at +336.845001. |
| 10 | The upper wall check contacts faces 903 and 1034 in sequence. Mario enters freefall at +333.845001. |
| 11 | Mario lands on the slide in the freefall-landing action. |

This gives a second approach to wall 1041. It starts on a different line from Kieran’s supplied sample 0 and merges at wall 1041. Reaching the prepared starting state from normal entry with this speed and orientation remains open. The two-input speed match is a separate controller-only run.

Run the [replay verifier](replay-speed-and-upper-wall.py) with the project’s Wafel JP Python and the path to Kieran’s original `pss_hsg.m64`. The [stock US observations](speed-upper-wall-us.csv) include samples before and after the speed match and all eleven updates from the prepared upper-rail approach. At stock US sample 2020→2021, the fourth upper wall check registered 903 followed by 1034. Sample 2022 is the landing.
