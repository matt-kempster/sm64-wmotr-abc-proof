# Charging on the right side of the upper arch

**Mario can hold the inner corner of the right post on floor 1541 and build +272.872070 in braking.** Both the inherited-A and A-up JP replays work from a normal PSS window warp after castle setup. [The script](right_inside.py) uses Kieran’s fast44 opening through 461. All movement in PSS comes from the controller. No new A press occurs.

The post puts Mario at **X 2251, Z −1644**, exactly the point from the [straight approach calculation](charge544.md). The catch is which way he faces. The right charge leaves him looking east and downhill at +24578. A straight run toward the older guardrail launch would require west and downhill at −24576 through −24561 under the assumptions of that calculation. The nearest end of that interval is 16,382 yaw units away, almost a quarter turn. The [left charge](rory-arch.md) provides the westward heading on the other side of the road.

## How to play both lines

The last walking update puts Mario on 1230, the gentle road before the steep section. The stick steers toward the right post while he can still walk. Press C-up to start braking before the slope would put him into a slide. He then travels east as far as he travels downhill. On 534 he reaches the post and two walls start pushing him back.

Choose one column and keep A either held or up throughout. Sticks are raw X and Y. Only the extra buttons shown are used.

| Poll | Longer hold | Faster hold | Extra button |
| --- | --- | --- | --- |
| 462–479 | (−20, 127) | (−23, 127) | None |
| 480–501 | (0, 127) | (0, 127) | B on 480 only |
| 502 | (−10, 121) | (16, 121) | None |
| 503 | (−8, 121) | (14, 121) | None |
| 504–508 | (−7, 121) for five polls | (12, 121), (10, 121), (8, 121), (0, 121), (0, 121) | None |
| 509–513 | (95, 79), (93, 81), (91, 84), (88, 87), (17, 18) | (88, 87), (86, 89), (83, 91), (80, 94), (48, 61) | None |
| 514 through last hold | Center through 2111 | Center through 2102 | Hold C-up |

| Checkpoint | Longer hold | Faster hold |
| --- | --- | --- |
| 513, walking at +37 | X 1559.890, Z −951.744, yaw +24579 | X 1553.010, Z −942.107, yaw +24578 |
| 534, first pair | +73.738670 | +74.990440 |
| Two pairs per update | 535–1030 | 535–1020 |
| Four pairs per update | 1031–2111 | 1021–2102 |
| Total paired updates | 1,578 | 1,569 |
| Last held speed | +272.756012 | +272.872070 |
| C-up one more time | Freefall on 2112 at +272.882202 | Freefall on 2103 at +272.998260 |

The side of the post (1661 or 1662) pushes Mario west. The front (1667) pushes him uphill. The replays check every pair in order, the rising speed, floor, facing and A history. On both freefall exits, 1662 and 1667 are followed by 1670 and 1676, and Mario goes east off the road. Those higher freefall speeds are separate from the final speeds on 1541.

## Releasing with B on the faster line

At 2103 we tried B with every raw stick pair from the faster hold, keeping A held. We also replayed each speed winner from the window with A up throughout. The two winners reproduced in both A histories.

| Action | Inputs | Forward speed | Facing | X |
| --- | ---: | --- | --- | --- |
| Grounded butt slide | 26,625 | +258.018219 to +272.731049 | +24158 to +25011 | 2251 |
| Airborne butt slide | 38,911 | +262.158905 to +273.701141 | +24069 to +25090 | 2299.001 to 2320.990 |

**B with (7, 127)** gives the fastest air release, +273.701141 at X 2302.975, Y −1828.662, Z −1694.735, facing +24602. All airborne results have positive X velocity of at least +177.469 and zero vertical speed. They start east of the road and are still moving away. B with (10, 64) gives the fastest grounded release. The paired pushes keep Mario at X 2251, Z −1644, even though the speed display still reads +272.731.

On 2104 we compared the first poll of 30 standard action sequences plus 65 sticks each with and without B. This menu can repeat the same first input. In all 160 trials per A history from the fastest grounded release, Mario was still on the post and the speed had fallen to +94.937 through +100.704. In all 160 from the fastest airborne release he stayed airborne with +270.851 through +273.851 but reached X 2481.467 or farther east.

## What was searched

The inherited-A search varied the early dive-slide stick, the walking direction, the final walking poll from 509 through 513 and the last aimed stick. It looked near X + Z = 607, the diagonal through the corner, and tried one attainable facing per direction-table bin among the five starting at +24544, +24560, +24576, +24592 and +24608. Of 5,351 walking prefixes within that grid, 561 distinct approach keys were tested after filtering. The search kept 172 with a paired contact and a braking approach that survived to the poll-559 screen. Grouping by speed, X, Z and facing bin at that point left ten representatives. The fastest hold came from that search. The longer hold above was found separately and matches the longest observed duration.

These counts describe a limited screen. The sweep over all raw B sticks applies only to the one faster checkpoint on 2103 with A held. Other release times, actions and later wall contacts could change the outcome. Neither charge demonstrates a route to the box star.

## Reproduction

From the workspace with the [guide variables](../../docs/guide.md), run the JP script without a mode to replay both controller histories. Use `search` for the nearby walks, `release` for the full B sweep or `follow` for the next-poll comparisons.

~~~powershell
& $python -B "$pss/instrumentation/fast-reset/right_inside.py" build/pss-tyler/into1044/fast44.m64
~~~
