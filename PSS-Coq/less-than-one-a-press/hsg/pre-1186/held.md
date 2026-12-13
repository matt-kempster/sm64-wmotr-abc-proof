# Reaching wall 1186 with A already held

Starting from the normal PSS spawn, Mario reached **(2050.065674, −2173.181152, −4647.672363)** on raw sample 2114. This is 0.06574 units from the prepared starting point. Mario was decelerating backward at −260.024078, facing −21971 with velocity (+223.439, +132.994). He hit wall 1186 on the next movement update. The needed Z motion is negative. The actual reflection sent Mario toward +Z and into wall 1048.

The four JP replays use the same controller inputs. For the three diagnostics, only the specified Mario fields change once, immediately after sample 2114. The game computes new velocity components during the next movement update. A stays down throughout PSS with no fresh press.

| Values supplied at sample 2114 | Result |
| --- | --- |
| None | Wall 1186 on 2115 at +259.024, then wall 1048 on 2119. |
| Signed speed −343.845001 | Wall 1186 on 2115, then wall 1048 on 2118. |
| Facing yaw −11826 | Wall 1186 on 2115, wall 1041 on 2119 and both adjacent faces 1190 and 1189 on 2123. The outgoing speed at 1189 is +251.024 at yaw −13916. Mario misses the timed T11 pair. |
| Speed and yaw | Walls 1186, 1041 and 1189 on 2115, 2118 and 2121. On 2124 he hits the overlapping faces 903 and 1034 in succession and enters freefall at +333.845. Stick (104, −56) lands him on 2125. |

## Search scope

The controller search varied the rail exit, finish-room steering and timing of first-person deceleration after Kieran’s speed buildup. It tried 26,000 proposals and retained 13,893 distinct decelerating states of speed magnitude at least 260, deduplicated by position, speed and yaw. During up to 127 neutral-stick updates in the tracked part of the upper slide, 4,704 returns showed a sign-changing reflection on 1186, including 3,397 with negative incoming speed. No tracked sequence continued directly to a sign-changing reflection on 1041, and the search found no paired T11 push. A separate local refinement tried 9,000 proposals with 2,792 distinct decelerating starts. It screened reached positions for the conditional landing after supplying both fields. The retained case above passed that test. These search counts can overlap and do not give a speed bound for all possible returns.

At the retained position and its natural speed of −260.024078, a diagnostic sampled initial facing yaw from −32768 through 32752 in steps of 16. It required 1186 on the first movement update, then 1041 and 1189 on the next two updates with wall pushes. Under neutral stick with A held, 1,046 of 4,096 headings reached the first wall, 218 continued to the second and 158 continued to the third. None of those 158 produced the paired T11 push by update 19. The verifier’s `--angles` option repeats this sampled test.

## Reproduction

Use the [JP verifier](held-replay.py) with the workspace’s local held-adaptive.m64 variant of Kieran’s speed buildup. The verifier checks the first 1,988 controller records by hash. The JP harness starts at a prepared castle position outside the level and takes the ordinary warp with A already down. [Controller replacements](held-inputs.csv) use raw zero-based input indices, with A inherited in every row. The 43 steering inputs and 83 neutral-stick polls end at sample 2114. The replay then uses ten neutral-stick inputs and (104, −56) in each branch. [JP measurements](held-jp.csv) include the wall-push indices, with repeats for successive contacts within one update. Surface indices 503, 358, 506, 220 and 351 correspond to collision source lines 1186, 1041, 1189, 903 and 1034. nim identified the overlap and Kieran developed the buildup and T11 recordings.
