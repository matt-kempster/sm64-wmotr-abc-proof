# Airborne butt slide with controller inputs

**Mario can steer above 100 in butt-slide air, bounce on 1220 and reach either rail face 888 or 889. A launch near 306 from the floor 982 charge remains open.** The upper-road flights below start at ordinary slide entry. They do not use the charge or establish a pickup at nim’s T11.

The [JP replay](../instrumentation/fast-reset/air_butt_access.py) starts after the window warp from the prepared castle approach. It holds A from before the warp or leaves it up for the entire slide. All in-stage changes use controller inputs. The upper-road tests count input polls after the entry helper returns. The floor 982 comparisons use sample numbers aligned to Kieran’s recording.

## Steering and the 1220 bounce

Use the first 494 polls of [corner-inputs.csv](../normal-entry/corner-inputs.csv). Hold raw stick (−36, 109) for 27 updates. On poll 521 Mario leaves the road in butt-slide air at **+106.343781**, yaw −29618. Keep all extra buttons released. The two following branches start independently from that point.

| Stick after 521 | Inherited A | A up |
| --- | --- | --- |
| (109, 45) for 13 updates, then (66, 98) for 19 | Lands on 888 at poll 553, +97.383942 and yaw +25594 | Lands on 1583 at 548, +97.534828 |
| (111, 46) for 31 updates | Lands on 889 at poll 552, +87.935753 and yaw +22235 | Lands on 1583 at 547, +90.553467 |

On the first branch Mario bounces on 1220 at poll 535. Both histories have vertical velocity +28. At 536 that velocity is **+24 with A held and +7 with A up**. By 546 the inherited-A position is 170 units higher. The extra height lets Mario clear the road and reach the top of the rail. The two late landings are in grounded butt slide. A second poll at the same speed or a useful turn from the landing does not follow automatically.

## Separating speed from turning

* Take 504 polls of the same file, then hold (−68, 93) for 19. At 523 the flight has +105.795273 and yaw −28347. Give (−120, 0) on 524 to get yaw −27835 at +104.511978 or (120, 0) to get −28858 at +104.378571. The headings differ by 1,023 yaw units. These are facing changes in the airborne action.
* Alternatively take 498 polls and hold (36, 109) for 25. On 523 Mario launches at +106.388359. With (0, 120) he is still in butt-slide air at **+110.888390** on 553. On 554 he is in ordinary freefall at +111.038391 over the death plane. Both histories match. This flight demonstrates speed retention without a useful landing.

In `src/game/mario_actions_airborne.c`, `act_butt_slide_air` calls `update_air_with_turn` and can bounce on a descending first landing with floor normal Y at least 0.9848077. It can switch to freefall after 30 airborne updates when more than 500 above the floor. See the [air-turn cost](yaw-costs.md) for the separate Rocq result. The input replays here are experimental.

## Trying the same action at 300 or more

The [982 charge](../instrumentation/east-charge/README.md) supplies enough speed. A high-speed freefall entering a slope can become a grounded butt slide. The first fast slide update then has to leave support to obtain the airborne action before the stored slide vector limit matters.

From the [air-1044 controller templates](../instrumentation/air-1044/starts.py), change sample 3603 and the C-up stick as below. Follow the template through its last input and center until freefall. Apply the landing stick once, then center twice. Both A histories match.

| Row and template | 3603, C-up, landing sticks | Freefall | Landing | First butt slide | Next |
| --- | --- | --- | --- | --- | --- |
| 7716 tight | (123, 18), (0, −120), (−127, 0) | 3614 at −373.751 | 782 at −371.422 | −363.193 | −97.068 |
| 1989 via1136 | (−13, −109), (16, 33), (127, 0) | 3619 at −371.217 | 778 at −369.178 | −360.989 | −97.068 |

In both cases the first air update gets back onto the road. The following slide stays grounded. The same obstruction appears after a neutral landing. Use [lip-1189.csv](../instrumentation/fast-reset/lip-1189.csv) with inherited A and change only the stick on 3634 to (62, 58). Three neutral updates reach 1785 at −355.307. The walk on 3638 reaches 778 at −354.207 and yaw −3106. The recorded 3639 gives −350.384 in butt slide. **All 65,536 raw stick pairs without extra buttons on 3639 stayed grounded on 778.** After centering on 3640, horizontal velocity magnitudes ranged from 97.096835 to 97.124825. The A-up comparison diverged earlier and did not reach this grid. This excludes one controller decision on one prefix. A different position before that decision remains open.

## Reproduction

From the workspace with the local JP runtime and movie available, run

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $python -B "$fork/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/air_butt_access.py" build/pss-tyler/into1044/fast44.m64 --grid
```

Omit `--grid` for the individual controller comparisons. The output gives poll or sample, action, floor, facing, signed speed, XZ velocity magnitude, vertical velocity and XYZ position.
