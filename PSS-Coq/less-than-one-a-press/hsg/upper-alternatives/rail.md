# Charging at wall 881 and joining at wall 1044

**Mario reaches a second charging spot from normal PSS entry. He can also hit wall 1044 and end that update at exactly the same three coordinates as the prepared eight-reflection line.** The second charge reached −200.853. After the 1044 bounce he has −83.586 speed in a stomach slide. The working line has −345.845 in first-person deceleration.

nim identified T11. Kieran made the two reference recordings. This test builds on the [earlier crossbeam approach](../upper-charge/README.md). It uses controller input from the normal PSS spawn to 1044, then compares unchanged controls with a single change to Mario’s departure from that wall.

## From the crossbeam to a second charge

The second spot is at the front of the long right railing, about 1,142 units downhill from the crossbeam. It uses the same floor 1541 and a different wall, [triangle 881](../../../../../reference-sm64-decomp/levels/pss/areas/1/collision.inc.c#L881). Its face is slightly slanted. Steering must compensate for the wall’s small push toward +X on each update.

Start with the previous approach through sample 3212, where the crossbeam’s side pushes Mario to X = 2225. The [new inputs](rail-inputs.csv) steer east while moving downhill, then reduce the sideways motion just before the railing. At 3222 Mario is at X = 2275.6714, Z = −2720.0918. He slides off at 3223 and comes back on 3224. The next 1,433 updates keep him against triangle 881. Every landing uses floor 1541 and every intervening freefall sees the death plane.

| Sample with A released | Sample with A inherited | Event | Signed speed |
| ---: | ---: | --- | ---: |
| 3223 | 3224 | First freefall by wall 881 | −100.111 |
| 3224 | 3225 | First landing on the edge | −99.254 |
| 3973 | 3974 | 375 returns and departures | −152.784 |
| 4657 | 4658 | 717 returns and departures | −200.853 |
| 4658 | 4659 | Stick (10, −108) contacts 881 and 890, landing at X = 2225.4854 | −200.002 |
| 4659 | 4660 | Stomach slide toward the left side | −196.703 |
| 4660 | 4661 | Second sliding update | −99.071 |
| 4677 | 4678 | First wall push since the side landing, on 1044 | −83.586 |

**What if Mario stays on the edge?** From released sample 4657, the JP sweep covered every unbuttoned stick pair. Of 65,536 inputs, 4,380 returned to the edge, 5,208 landed inside the road and 55,948 remained airborne. The fastest edge return was −199.987091 at (16, −73). The fastest inside landing was −200.003326 at (−7, −128). Only this one update was exhaustive. The measurement does not exclude returns on later updates or distinct charging techniques.

## Joining directly at 1044

The controller path leaves wall 881 via 890 and then travels straight to wall 1044 without another wall push. It skips the earlier scheduled reflections. A search over steering angles for 19 updates, followed by adjustments to individual sticks, gave an exact match to the [US reference](../pre-1186/geometry-us.csv) at update 15 when read as single-precision floats.

| Value after 1044 | Controller path | Working reference |
| --- | ---: | ---: |
| X | 1480.072998046875 | 1480.072998046875 |
| Y | −2142.602294921875 | −2142.602294921875 |
| Z | −4360.9228515625 | −4360.9228515625 |
| Signed speed | −83.585930 | −345.845001 |
| Facing yaw | 8950 | −11826 |
| Action | Stomach slide | Deceleration |
| First-person camera mode | Off | On |

The [JP replay](rail-replay.py) checks both A states. The unchanged path touches no wall over the next 12 neutral updates. At the reached position I tested all 16 subsets of the four differing values in the table. Only setting all four together once gave the three scheduled reflections on 1186, 1041 and 1189 at updates 3, 6 and 9, followed by consecutive pushes from 903 and 1034 in a single resolution on update 12. Stick (−97, 76) then lands Mario at +333.994934. These [JP milestones](rail-jp.csv) use that short landing test.

## Conditional box-star finish

The [long finish](rail-finish.csv) uses (2, 26) to land at +332.585297 on update 13. Those sticks were fitted to the earlier held-A finish. The [four JP comparisons](rail-finish-jp.csv) use the same controls apart from the inherited A bit. Both unmodified controls left the box intact. With all four departure values supplied, both runs reached T11 and landed. The later rebound had vertical speed +37.5 on update 49. On update 50 it retained +33.5 with A held and dropped to +9.375 with A released.

Only the run with A already held and the supplied departure collected the star. It broke the box on held sample 4747, spawned its child on 4756 and collected that same child on 4862. The [finish verifier](rail-finish.py) checks the child’s parent and Mario’s used object. It checks that no A press occurred in PSS. This finish depends on the changed departure state.

## Reproduction

Use the project’s Wafel JP Python with either verifier. Pass the two local files `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` and `build/pss-tyler/hsg/private-cases/held-adaptive.m64` in that order. The entry routine prepares the castle window before PSS and checks the movie prefixes. Use `--all-sticks` with `rail-replay.py` to repeat the full next-stick test.

For the controller sequence, take 513 records of the released prefix or 514 of the inherited prefix. Append [the first charge](../upper-charge/entry-inputs.csv), the first record of [its exit](../upper-charge/release-inputs.csv), then [the second charge through 1044](rail-inputs.csv). Sample labels in these input files are for A released. Add one for inherited A and keep that bit set throughout. The [full continuation](rail-finish.csv) starts on the update after 1044. The controller files alone reproduce the unchanged path.
