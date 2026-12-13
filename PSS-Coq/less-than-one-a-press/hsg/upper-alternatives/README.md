# Two more upper charging spots and a direct approach to 1044

**Both rail entrances near Z = −2760 are reachable from normal PSS entry. Both build to about 200 speed. The east route hits 1044 at exactly the working coordinates. The lower return can hit the same wall in first-person deceleration. Neither naturally makes the working departure.**

nim identified the T11 overlap. Kieran developed the reference finish and speed-buildup movies. These tests branch from those recordings and use the game’s regular slide spawn. No new A press occurs in PSS. The inherited-A tests begin with A down in the castle. The setup before that warp is outside the scope of the route.

## What controller input actually reaches

| Route | Result | Remaining obstacle |
| --- | --- | --- |
| [East rail entrance, 881](rail.md) | Charge to −200.853. Touch 1044 at exactly (1480.072998, −2142.602295, −4360.922852) after the side push. | Stomach slide at −83.586, yaw 8950. The known departure is −345.845 at yaw −11826 in first-person deceleration. |
| [West rail entrance, 894](#west-rail-entrance) | Charge to −200.340. Take a different exit that passes 1044 airborne at −193.527 and lands at −188.425. | The fast flight misses the required heading and wall bounce. |
| [Lower return, A released](west.md) | Reflect off 1044 at −251.925, then 1186 and 1041. | Next wall is 1188. Another return hits 1044 at +302.927 but heads toward +Z. |
| [Lower return, A inherited](west.md) | Reflect from 1044 in first-person deceleration, within 0.00294 units of the working point. | At −212.426 and yaw −17064, the Z velocity is +14.002. Mario needs to travel toward −Z. |

### Why another thousand cycles are unlikely to solve it

The [geometry screen](mesh.md) tested 359 exposed floor edges against 606 wall triangles. Four upper-road candidates survived the slope and alignment screen. They sit at the two ends of the crossbeam and the two rail entrances. The earlier crossbeams supply too little downhill acceleration to replace the air loss in a straight backward cycle. This screen does not cover every wall interaction.

On the east side Mario can transfer directly from the [previous crossbeam charge](../upper-charge/README.md) into a second charge. The perpendicular face starts roughly 50 units from the stop position. A quarter-step toward that face at 200 speed covers 50 units. At the eight-reflection start’s +360.845 magnitude, straight travel would cover about 90 units. In a separate prepared test on the east edge, all 65,536 next sticks from a straight −360.845 landing went into a stomach slide. The controller route also loses speed on the second sliding update after the side push. This limits the tested charging mechanism. It does not establish a universal speed cap.

## West rail entrance

Follow the released recording for 513 samples, stop on the crossbeam, walk toward the left end, then crouch-slide off its uphill edge facing back up the road. The [inputs](left-inputs.csv) start at sample 514. At 627 Mario lands near X = 1456.014, Z = −1651.224, speed −10.700. After the crossbeam post pushes him inward, steer back toward the left edge while sliding backward. Use (102, 123) on 666 and (117, 107) on 667. Wall 894 stops the fall and Mario lands at (1456, −1940.011230, −2760) at −45.990 on floor 1220.

The floor begins at X = 1456 while the front of the rail ends there. The controller search paired small outward ground movements with inward air movements using the camera yaw and the game’s quantized stick directions. It then checked the resulting movement in the game. Every one of **1,936 complete cycles** returns to X = 1456 exactly. At 4539 Mario has −199.354. Stick (14, −123) on 4540 puts him at X = 1455.996704 and −200.340 in freefall. All 65,536 unbuttoned next sticks from this particular state leave him in freefall for that update. Other departures made earlier in the cycle can return to the edge.

Stick (−12, −125) on 4541 brings Mario in through the side at 1050. He carries −193.527 through Z = −4332 on 4548, about 91 units above the target’s Y. He lands at (1501.704, −2274.249, −5381.431) on 4554. Two updates later the stomach slide has reduced his speed to −100.159. This is a useful way of retaining momentum in the air. It does not produce the first reflection of the prepared sequence.

A second JP test sampled 56 earlier and later departures, one per rounded speed from 145 through 200, with 16 steering choices each. Of 896 short trials, 401 touched 1044. On the first contact 243 were in a stomach slide, 155 in freefall and three in a ledge grab. The closest end-of-update position was 2.236 units from the target at −98.850. The scan stops at the first 1044 push, past Z = −4800 or after 16 updates. It counts contacts only.

Run [left-replay.py](left-replay.py) with the project’s Wafel JP Python and the workspace movie `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64`. Use `--scan` for the 896 releases and `--all-sticks` for the next-input sweep. [JP observations](left-jp.csv)

## What would finish from 1044?

In both held-A trials below, the supplied departure takes 3, 6 and 9 updates to hit 1186, 1041 and 1189. On update 12 the fourth upper wall query pushes Mario first with 903 and then with 1034 at T11. He lands on the next update. These are **conditional pickups**. The control for each trial uses the same movie and initial savestate and leaves the departure unchanged. Both controls leave the box intact.

| Held-A approach | One-time change at 1044 | T11 | Box break | Box child appears | Child collected |
| --- | --- | ---: | ---: | ---: | ---: |
| East rail, 4678 | Deceleration, first-person mode, −345.845001 and yaw −11826 | 4690 | 4747 | 4756 | 4862 |
| Lower return, 2156 | −345.845001 and yaw −11826 | 2168 | 2225 | 2234 | 2340 |

The game already has the matching position on the first approach and the matching action and camera mode on the second. These paths cannot be spliced just because they pass through the same place. The [east-rail comparison](rail.md) also reproduces the T11 landing with A released after supplying the departure, but the later rebound loses height. The [lower-return comparison](west.md) tests changing speed alone, yaw alone and both together.

**One update before 1044**, a different held-A approach gets within 17.061 units of the intended starting point at +311.413. Giving it yaw −19742 is enough to hit all four intended walls, then it hits 1037. Of all 65,536 supplied starting yaws, 913 matched the four scheduled reflections and zero hit both T11 faces on update 13. Giving that same approach +346.845 and yaw −19742 also gets the pair and landing. This timing test does not rule out a different speed, position or follow-up.

## Validation and files

The [stock comparison script](stock-check.py) checks 138 US and JP milestone pairs, the two wall sequences and the identity of the star in each pickup. Run it with the workspace Python interpreter. It needs only the included tables and the preceding eight-reflection reference table.

The [US trace excerpts](stock-us.csv) are indexed by completed inputs. Samples at which a diagnostic change occurs record the new fields. The unmodified value appears in the paired control. Coordinates, signed speed and other recorded movement fields were checked against the JP milestones. Float comparisons converted the US observer’s nine-digit decimals back to single precision. Wall numbers refer to lines in the PSS collision file matched by all nine vertex coordinates. The stored wall is recorded separately from the fourth upper query. A blank query field can also mean that the hook did not record that query. The sliding hit on 1044 was checked via the stored wall, the quarter-step position and the JP push record.

| US trace label | Local playback under `build/pss-tyler/next/` | What it checks |
| --- | --- | --- |
| left | `left.m64` and `left.st` | West charge and flight, A released |
| exact | `exact.m64` and `exact.st` | East charge and exact 1044 hit, A released |
| triple | `triple.m64` and `triple.st` | Lower return through 1044, 1186, 1041 and 1188, A released |
| equal / upper | Held control / supplied departure at 4678 | East approach and full comparison |
| carry / chosen | Held control / supplied departure at 2156 | Lower approach and full comparison |

For the held tests the local observer initializes the carried A bit in the castle. The two supplied runs also change the listed fields at the indicated sample. Playing only the controller files cannot supply those fields. Each US finish check verifies that a star appeared as the box’s child and Mario used that same object. The emulator wrappers timed out waiting for shutdown after writing the expected final samples. No ROM, savestate or movie is included in this report.

## Where to look next

The most promising target is an earlier turnaround from Kieran’s lower buildup, or a shortcut into the last part of the road that preserves first-person deceleration. For the direct pre-1044 approach, the [distance estimate](west.md#search-scope-and-the-distance-problem) requires at least 386.845 at the chute mouth under its stated assumptions. Kieran’s recording has 377.082. A test that skips one of those road sections or gains speed partway up would change that calculation. On the upper road, a technique that avoids the perpendicular wall and the second ordinary sliding update would also change the result.
