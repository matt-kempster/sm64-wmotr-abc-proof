# Can Mario charge on floor 1023?

**The four ground-pound recoveries lead to a short downhill slide.** None of the tested approaches builds sustained speed on 1023. The ordinary single-wall reset used on 982 also fails a geometry test here and on the next three rail floors. That leaves multiple-wall arrangements, other actions and routes reaching the rail differently open.

These are the [1192 controller routes](../bypass-1192/README.md) that fall east of nim’s T11 overlap. Kieran made the high-speed and T11 recordings. The four routes share the [982 charge](../east-charge/README.md) and use one Z tap immediately after freefall. The ground pound stops the motion before Mario lands.

## Steering from the four landings

[Ground-pound landing](../../../../../reference-sm64-decomp/src/game/mario_actions_stationary.c) selects a butt slide above the slippery slope. The [butt slide](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c) steers the existing slide components and adds downhill acceleration. At rest both components are zero. The slope sends Mario toward negative X and negative Z.

| Route | Landing on 1023 | First update ending on 1033 | Largest speed there in the sample | Largest speed leaving the four floors |
| --- | ---: | ---: | ---: | ---: |
| `corner` | 3722 | 3727 | 10.80614 | 57.477 |
| `rapid` | 3724 | 3729 | 10.80614 | 57.396 |
| `gap` | 3720 | 3726 | 12.96732 | 57.307 |
| `bank` | 3728 | 3733 | 10.80596 | 55.439 |

At each landing, every one of the 65,536 raw sticks with A already held and no additional button left Mario in a butt slide on 1023. The signed speed ranged from +2.096398 to +2.161235. These are **262,144 one-poll checks**. They cover the first update after landing.

In a separate sweep, the [verifier](verify.py) follows 293 steering sequences per landing with A inherited, including centered stick, 64 directions relative to slide yaw, changes of direction and seeded random sequences. All 1,172 trials first entered 1033 on the update in the table. The final column records speed on the first update leaving the set of floors 1023, 1033, 1032 and 1029 or leaving butt slide. The longest stay was 29 updates counting departure. Some runs slide onto 1028. The [recorded samples](steering.csv) preserve four representative continuations per route, with identical movement in the JP replay with A released or held. The US comparison in the [preceding study](../bypass-1192/README.md) covers the original neutral recoveries. The steering sweeps are JP experiments.

## What the Rocq result actually excludes

The lower 982 cycle repeatedly lands against a wall that holds Mario at a fixed distance while he moves just across a floor edge and back. [InsideRail.v](../../proofs/InsideRail.v) checks the following necessary geometric conditions for an isolated push to end a quarter-step **on** one of these four rail floors.

- The integer X/Z query passes the triangle’s three signed determinant tests. The [floor checks](../../proofs/FloorWindow.v) inspect these expressions in the generated US and JP collision code.
- The final wall is in the local mesh window. From all 1,126 generated triangles in each map, the exact-normal screen finds 606 walls. Of these, 28 have a horizontal bounding box within 181 units of the box enclosing the four floors. All 28 are vertical.
- The final position is in an expanded distance band of 22–52 units on the positive side of the wall’s plane. The test uses the raw integer normal and rounds its length outward. The interval includes the usual 24 and 50 radii with room for conversion of X/Z to integers.
- The projected coordinate is within the wall’s span, expanded by 75 in the direction of the push and 2 in the reverse direction. A single radius-50 push is at most 100 units. On the axis used for the triangle test its component is at most about 71.

**No integer X/Z query satisfies all those conditions.** The check considers the entire floor triangles, including their boundaries. The same floor and wall tests accept the working 982/768 query (−5742, −1828). Both maps feed `pss_speed_boundary`. The [guide](../../docs/guide.md) gives build and replay instructions.

This is a theorem about the generated geometry and stated envelope. It does not derive all tolerance margins from compiled game execution. In particular, simultaneous pushes can move Mario far from either wall’s individual radius. A return without a final wall push is also outside this exclusion. The measurements in the table are finite observations, without a claim of maximum reachable speed over arbitrary histories.
