# The first airborne input after the 1191 drop

**Mario can land on top of the rail by tapping Z immediately. That landing costs all his horizontal speed.** Every stick tested without another button kept the fastest replay heading east, away from nim’s T11. These JP checks start from Kieran’s opening, use the ordinary PSS window warp after the castle setup and change only controller inputs in PSS.

## One update to choose

Take [the +19536 approach to 1015](timing1015-search.md). The fastest example, row 103553, leaves the road beside 1191 on 3699 at X 1687.125, Y −2282.053, Z −6269.966. Mario faces +19402 and has +288.171 forward speed. His vertical velocity is zero. The floor lookup has fallen to the death plane on 1653 at Y −8191.

| Input on 3700, center afterward | What happens first | Where it ends |
| --- | --- | --- |
| Center | Pushes on 974 then 975, speed +286.821. X 2076.900, Z −6465.028. | No more wall pushes. Backward air knockback on 3723 near the map boundary, then −16 on 3724. No landing before the area closes. |
| B, or B and Z together | Dive with a push on 975, speed +46.650. | Falls away from the rail without landing. |
| Z | Ground pound. Horizontal speed becomes zero. | Lands on 1176 on 3715 at Y −2169.929. |
| Center, then Z on 3701 | Moves east past the rail before stopping. | No landing. |

The order of the button checks in [act_freefall](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L525-L548) explains why B wins over Z. In [the start of the ground pound](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L918-L951), Mario rises by 20, then 18 and so on down to 2 if he has headroom. Here he gains 110 units, while the rail is about 112.124 units above the start. Floor 1176 is already detected on 3702. The landing puts Mario slightly higher than the peak of the rise.

## How much control comes back?

The [JP check](after-drop1191.py) tried every signed byte pair for the stick on 3700 with no other button changes, once with inherited A held and separately with A up throughout. All 65,536 pairs per history left Mario in freefall facing +19402 with the same two pushes and floor 1653. The extrema below are independent.

| After 3700 | Minimum | Maximum |
| --- | ---: | ---: |
| X | 2072.535156 | 2081.264160 |
| Z | −6472.972656 | −6457.082520 |
| Forward speed | +285.321198 | +288.321198 |
| X velocity | +271.789490 | +278.163452 |
| Z velocity | −91.170631 | −71.977585 |

[Air control](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L216-L255) adds a small sideways component without rotating Mario’s facing. Stick (−8, 123) gives the maximum forward speed in this comparison. Stick (−124, −69) gives the smallest X velocity, which is still eastward.

## All seven drops

With both A histories, tapping Z on the first poll after the drop lands rows 103553 and 100462 on 1176. Rows 100025, 101775, 101973, 988 and 155 land on 1165. All seven lose their speed. The last row drops one update later, so it needs Z on 3701.

Try the [30 standard movement changes](controller_transitions.py) immediately after each drop and again after one centered poll. Center after each sequence and stop at the first landing or area exit. In each A history 63 of 210 immediate trials ground-pound onto the rails at zero speed. The other 147 and all 210 delayed trials leave the area without landing. No tested sequence triggers the T11 pair or the box.

After each immediate Z landing, try nine held sticks with axes drawn from −120, 0 and 120. On the first poll after landing add no buttons, C-up, Z, Z with C-up, B or B with C-up. For each A history the 378 trials all begin a butt slide. On leaving the [earlier study’s rail group](rail1176.md) of 1176, 1165, 1175 and 1177, the next floor reading is 1653 in 234 trials, 1501 in 126 and 1174 in 18. The peak speed magnitude through that update is 28.673323. A floor reading can be far below Mario in the air. These tests leave other landing recoveries open.

The seven arrivals establish controller access to this fall. They do not give a minimum for a successful T11 continuation or for other routes to the star.

## Reproduction

Use the [timing study’s local inputs and PowerShell variables](timing1015-search.md#reproduction) from the workspace root.

```powershell
& $py -B "$f/after-drop1191.py" $movie --banks --menu --sticks --rail
```

Omit `--banks` to use just the fastest example without the two local input tables. Omit `--sticks` to skip the 131,072 individual one-update replays. The menu and rail comparisons are optional.
