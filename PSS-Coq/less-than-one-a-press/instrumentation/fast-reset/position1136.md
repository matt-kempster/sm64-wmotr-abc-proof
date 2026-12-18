# Can a different approach to 1136 feed 1009?

**The new controller line avoids the turn on 1063/1064. It turns on 1062 one update later.** The direct transfer to 1009 worked only after supplying an earlier position or heading in these tests. A later change of direction after 1191 is still needed on the successful prepared route. No new controller-only box-star pickup or impossibility proof follows.

nim identified T11 and Kieran developed the reference recordings. These JP Wafel tests use the ordinary window warp after the prepared castle approach. The controller cases use pads alone inside PSS. A is inherited throughout or stays up throughout. All dates are completed samples. Speeds are signed forward speeds. The prepared experiments below are explicitly separate.

## A controller detour through 1062

Use the [calculator](../../docs/wall-orders.md#searching-controller-inputs) study **Delay the turn after 1136**. The [JP script](early1136.py) follows fast44 through 3609, varies the start of the east walk and the return to the lip and aims a C-up walk on 3634. The last two pads on the example are C-up with (−40, −112), then (0, −120). Center from 3636. Changing only that C-up stick to (−42, −119) selects +1116 and turns on 1063 instead.

| Sample | Event | Speed | Facing | X, Z |
| ---: | --- | ---: | ---: | --- |
| 3635 | Chute on 782 | −353.083801 | +1098 | −5922.448, 3798.367 |
| 3658 | 1136 after 1129 pushes | +330.083801 | +14416 | −6447.740, −3800.009 |
| 3662 | 1063 and 1064 push, no turn | +326.083801 | +14416 | −5283.823, −3692.855 |
| 3663 | Turn on 1062 | −325.083801 | −6576 | −5015.980, −3755.602 |
| 3692 | 1192 after 1211 and 1054 | +296.083801 | −2924 | 1011.340, −6654.681 |
| 3696 | 1034 without the pair | −292.083801 | −7500 | 812.111, −5769.732 |
| 3700 | 1191 | +288.083801 | −4770 | 1405.592, −6391.847 |
| 3704 | 1037 | −284.083801 | −13438 | 1108.548, −5554.090 |
| 3707 | 1189 | +281.083801 | −8212 | 1909.020, −5785.757 |

The last quarter controls the turn in `perform_ground_step` in `src/game/mario_step.c`. The 3662 pushes move Mario, but no wall remains at the end of the update. The next update ends on 1062. Mario reaches 1189 about 18.865 XZ units from the [working 5057 exit](reset-bypass.md#two-comparison-points), short by 33.696899 speed and off by 6,030 yaw units (33.12°). There is no T11 pair before freefall on 3727. Both A histories matched the measured movement on both examples from crossing through freefall.

Of 218 distinct (XYZ, speed, facing) chute entries on 3635 in this faster search, 202 turn on 1063 next and **16 on 1062**. All 218 touch 1063 and 1064 on 3662. The JP check follows one inherited-A controller history per entry until the first change from deceleration or 120 centered steps.

### Why the earlier 425-unit comparison was incomplete

The [earlier +671 walk](second-kick.md#a-target-for-a-shorter-route) goes 1136 → 1009 → **1200** → 1192. The assisted row goes 1135 → 1009 → **1205 → 1014 → 1201** → 1191. Both need a compatible last approach, but the yaw arithmetic differs. For incoming yaw h before 1135/1136, the first two outgoing facings are 15514 − h and 1532 + h. To get +19744…+19808 into 1191/1192 the longer order requires h in +1096…+1160 (20904 − h). The shorter order needs **+1756…+1820** (21564 − h). Raising +671 by 425 alone would enter the wrong band for that shorter order.

[Three other controller searches](position1136.py) vary one to four final walks or the last kick stick before the aimed walk. They group only by observed XYZ, speed and facing, keeping one actual history per entry. The following counts are separate from the 218 above. Every first turn was 1136.

| Facing into 1136 | Entries | Next 1063 | Next 1064 | Next 1008/1009 |
| --- | ---: | ---: | ---: | ---: |
| +1096…+1160 | 1,404 | 992 | 412 | 0 |
| +1756…+1820 | 1,483 | 250 | 1,233 | 0 |

### Where the transfer opens in geometry

1. **At chute entry.** [The ground screen](position1136.cpp) supplies X −6819…−5895 by 12, Z 3667…4067 by 20 and backward magnitude 330…390 by 4. It uses the road height, keeps floors 778 and 782, and tests all 65 headings in each band. Each band has 1,622,400 starts. The first two turns always use 1135/1136 then 1062/1063/1064. The farthest east first turn in the longer band is X −6386.104.
2. **Just before the turn.** Vary only X by 0…800 in whole units, matching the road Y and floor. On the +1098 controller line after 3657, **+586 east** is the first shift in this scan to reach 1008/1009 directly after 1135/1136. [JP confirms](shift-replay.py) the supplied case on both A histories. The turn now comes on 1135 at (−6012.908, −4200.009) on 3659 at +329.083801. It reaches 1009 on 3674 at −314.083801 and turns on **1200**, missing 1205. Three other starts at +1148, +1104 and +1097 first admit the transfer at shifts +623, +571 and +683 respectively. All four scans give only 1200 next after a direct transfer. These values are specific to each starting Z, speed and facing.
3. **After the turn.** The [calculator screen](post1136.cjs) supplies 405 positions on the shared 50-unit offset plane from X −6564 to −5756 by 2, with road height, positive speed 318…359 by 1 and all headings in either band reflected by the wall. These are hypothetical departures. Of 1,105,650 longer-band starts, 292,660 turn next on 1008/1009. Of those, 285,758 turn on 1200 and 6,902 on 1205. Only **6,592** reach 1191 via 1205 → 1014 → 1201. These came from X −6028…−5894 and speed +341…+354. For the shorter band, 3,354 of the same number of starts turn next on 1009. All go to 1204 or 1205, none to 1200. These are sampled extrema and counts. The grid does not bound every possible line.

Selecting the heading at the chute sends Mario west for the entire ascent. On the assisted line he first travels at yaw zero along X −5895. He starts moving west much later. This changes where on the shared wall he reverses and how much speed reaches the next turn.

## Should we still move the 1191 exit?

**Keep position as a search variable. Prioritize when Mario can turn.** At the original row 5057 exit on 3671, [all 65,536 alternative facings](../../docs/wall-orders.md#results-after-1191) missed the positive 1189/1190 sector within 13 supported movements. The following [shifted-start tests](shift1191.cjs) use the same approach speed and time horizon. They require the ground model to turn on 1191 or 1192 from a supplied point on the preceding sample. The early +1130 is still supplied.

- **Position alone.** Vary the 3670 point over X 600…1700 and Z −6900…−5600 by 4, resolve road Y, keep +320.780701 and yaw +19774. The 18,325 turns in the grid give **zero positive returns** on 1189/1190 with the resulting −32044 facing. Moving along the wall by (3k, 2k), integer k from −205 to +60, also gives zero among 226 turns.
- **Let the wall set the departure heading.** At the same 266 offsets, try incoming headings spaced by 16 throughout the circle. The 225,300 resulting turns give zero positive 1189/1190 returns. The separate 137-heading test yields 30,962 turns, also with zero such returns.
- **Supply a new heading immediately after the turn.** At each of the 226 departures, try the 609 yaws −14550…−13942 that would give the target band after five specified turns. There are 13,266 in-sector exits, all on movement 13 at +306.780701. Of these, 32 have the exact yaw −14242. The closest in-sector exit misses the working XZ point by 302.340445 units. The closest exact-yaw exit misses it by 397.557675. No movement push on 903 occurs within the 13 steps.

[JP comparison](shift-replay.py) confirms the distinction. Supply +24 X and +16 Z before the 1191 turn on 3671. This produces a departure at X 1539.406494, Z −6302.636719. With the ordinary −32044 facing, it keeps going without another turn through 3684. Supplying −14292 at that departure yields 1190 → 1037 → 1190 → 1037 → 1190. At 3684 it has the target −14242 but is at X 1661.030884, Z −6205.857910, 468.970 units from the target. Neither branch makes the pair through 3690. Both histories were checked.

## Connecting the two searches

**The successful preparations change direction three updates after leaving 1191.** They do not require a positional edit there. The [C++ timing search](position1136.cpp) starts with the controller state on 3628 from row 5057.

1. Supply a facing in +1096…+1160 at exactly one of 3628…3636 on the original yaw-zero line. Of 585 trials, **11** reach the full 1135/1136 → 1008/1009 → 1205/1195 → 1014 → 1201/1202 → 1191/1192 sequence. All 11 use sample 3629 and yaws +1120…+1130. JP confirms the exact order **1135 → 1009 → 1205 → 1014 → 1201 → 1191**. They end at four different XZ points on 3671, from (1511.064, −6321.531) through (1515.406, −6318.637). None makes the pair through 3684 on its own.
2. For each of those 11 starts, supply any one of the 65,536 facings after 3671, 3672, 3673 or 3674, then coast until the first unsupported step, first upper-query pair or 3684. In **2,883,584** trials there are 30 pairs, all on a drop with corrected X at least 919 and positive speed. All 30 use +1129 or +1130 after 3629, then **−7408 through −7394 after 3674**. No other combination produces the pair within this finite search.
3. In [JP](shift-replay.py), run all 30 with the same [5057 finishing pads](reset-bypass.md#row-5057). All 30 inherited-A cases reach the pair on 3680, land on 1033, break the box on 3741 and collect its own child on 3853. All 30 A-up controls land on 1033 and miss the box. This includes the four previously tested endpoint combinations for row 5057. Each case still requires both supplied headings.
4. For two consecutive polls vary B, Z, C-up and C-down independently, and each raw stick axis among −100, 0 and +100. In each A history, test 3629–3630 on the controller approach and 3673–3674 after each of the two supplied first headings. **20,736 schedules per case, 124,416 total** matched the centered samples on action, XYZ, velocity, signed speed, yaw, floor, wall, movement pushes, camera request and first-person input. This checks the observed fields only. It leaves earlier changes and longer histories open.

**Next controller target.** Reach the neighborhood of X −5895, Z −1575 at about −361.781 with a controllable transition near 3629. The current fast reset reaches that point facing zero with both first-person bits active. Look for an action that delays the turn until then, or a different approach reproducing its departure toward 1135. On a connected line, try to regain steering on open floor 1512 around 3674. The useful 3674 change is from roughly −32044 to −7408, much larger than one ordinary walking turn. Any such action also needs to preserve the speed and position for the return to 1189.

## Reproduction

From the workspace use the [guide](../../docs/guide.md) and the local opening movie. Scripts below are in `instrumentation/fast-reset`. The searches generate no proof modules.

- Run `early1136.py` with the project Wafel Python, `-B` and the local movie. Run `position1136.py` with the movie and an output JSON path, then `shift-replay.py` with the movie and `--pads`. The last script intentionally separates supplied states from pad tests.
- Build the [offline calculator](../../docs/wall-orders.md#reproduce-the-proof-and-calculator). Run Node on `post1136.cjs` and `shift1191.cjs`. The offline study **Delay the turn after 1136** includes the two observed routes plus two other stick combinations in each A history.
- In Ubuntu-24.04 use the existing [JP surface dump](../late-1042/search/README.md) and run the following from the workspace.

```sh
mkdir -p build/pss-tyler/position1136
g++ -O3 -ffp-contract=off -std=c++17 -Ireference-sm64-decomp/include \
  reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/position1136.cpp \
  -o build/pss-tyler/position1136/screen
cd build/pss-tyler/corner-study
../position1136/screen
```
