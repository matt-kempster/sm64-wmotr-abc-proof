# Which wall orders can still work?

**Start with the required exit and work backward.** The new [JP route](../instrumentation/fast-reset/reset-bypass.md) uses 1135 → 1009 → 1205 → 1014 → 1201 → 1191 → 1189. It skips 1041 and 1045. Six controller prefixes, two early facings and two late facings give 24 assisted pickups with inherited A. With A up the same inputs land on 1033 and miss the box. Mario generates the positions and speeds. The two supplied changes of facing remain open. nim identified T11 and Kieran developed the reference recordings.

[WallOrders.v](../proofs/WallOrders.v) checks the wall inventory, speed bounds, turning rules and specific exclusions below for JP and US. The [calculator](wall-orders.py) exports the table, checks a requested wall order backward, and finds single walls and pairs that give a requested facing. It runs locally. It does not simulate contact or certify new routes.

## Why a wall has several possible exits

Yaw is cyclic. +32767 and −32768 are neighbors. A maximum numeric yaw would tell us little. A wall’s normal, the incoming facing and the speed sign are all important.

1. At a proposed ordinary sign-changing reflection, take the signed 16-bit difference between normal and facing. An absolute difference of **10922 through 21845 inclusive** makes a glancing contact. A push can still move Mario.
2. For a true turn, the new facing is twice the normal minus the old facing, wrapped to signed 16 bits. The speed changes sign. The same calculation recovers the required incoming facing from the desired exit. The game uses the facing for the guard. Negative forward speed reverses the nominal travel direction.
3. A turn order lists only the walls that change facing. On the new route seven pushes on 997 can precede a turn on 1009 in the same update. Treating 997 as a turn in that update gives the wrong prediction.
4. Check speed and position separately. A passing order might require a wall behind Mario, a floor he cannot stand on, or more travel than his speed permits. An airborne or action-driven heading change needs a different analysis.

The [ordinary reflection](../proofs/EastTurn.v) and [glancing tests](../proofs/SecondTurn.v) are tied to the generated code by existing syntax checks. The new theorem proves the calculator's underlying forward recurrence equivalent to successive ordinary turns. It does not prove that Mario’s complete action selects those turns. The JavaScript is separately tested.

## Which orders fail

**The 997 target.** To leave 1201 or 1202 in +20452…+20560 after 997 → 1195 or 1205 → 1014 requires **+8408…+8516 into 997**. This includes +8472 for the assisted +20516 branch. These tests assume no other change of facing between turns.

| Earlier turns | Result for this target |
| --- | --- |
| 1150 or 1208 → 997 | Excluded. The earlier wall would glance. |
| 1053 or 1054 → 1148 or 1149 → 997 | Excluded. The required 1053/1054 turn would glance. |
| 1054 → 1156 → 997 | Angle example works. Enter at +3910, leave 1054 at −7738, leave 1156 at +8472 and leave 997 at +1920. |
| 1139 or 1140 → 997 | Requires −1902…−1794 going into the earlier wall. |

The [controller screen](../instrumentation/fast-reset/to997.md) found no target-speed turn and no target-range facing into 997 in 284,561 retained rows. The fastest turn entered at +320.883850, yaw +13061. The closest measured exit by position was within 0.005 units, short by 32.221954 speed and off by 402 yaw units. These are different runs.

**The 1009 alternative.** The newer [assisted bypass](../instrumentation/fast-reset/skip1041.md) uses a different 1201 sector, +19744…+19808. This requires +14354…+14418 into 1008/1009 and +2628…+2692 out. A preceding turn on 1139 or 1140 cannot provide it. A preceding turn on 1135 or 1136 requires +1096…+1160 going in. A [delayed walking route](../instrumentation/fast-reset/to997.md#the-separate-1009-shortcut) actually gets +1148 and leaves 1136 at +14366, but then turns on 1063. The 82 sampled starts in this heading range all turn on 1063 or 1064 next. This is a position and speed problem as well as a heading problem.

**The late turn after 1191.** For a first turning wall in 1199–1202, followed by 1191/1192, the following results allow either speed sign. Compare the final facing for positive speed with h, and for negative speed with h + 32768.

| Remaining turns | Excluded h |
| --- | ---: |
| Directly to 1189/1190 | −14592…−13984 |
| Through 1037/1042, then 1189/1190 | −16337…−7792 |

The first wall would have to turn at a glancing angle. For example, 1191 → 1037 → 1189 can give −14048 if 1191 is entered at −1664. A turn on 1201 cannot output −1664. This explains how an order can work in isolation but fail when joined to a particular prefix.

**Other nearby walls.** A separate finite theorem covers a negative-speed departure from 1191 in any of 137 facings. It uses +32706…+32750, −32078…−32014, −32006…−31996 and −31947…−31932. These include the [earlier glances](../instrumentation/fast-reset/after1191.md) and the new bypasses. All 60 static wall triangles whose vertex boxes intersect X 0…3300, Y −2750…−1700 and Z −7500…−4300 have one of 30 checked normal yaws. **Zero, one or two** intervening ordinary turns chosen from these normals before 1189/1190 cannot yield the travel sector −14592…−13984. This even allows repetitions and inaccessible orders. It leaves at least three intervening turns, other regions, other departure headings, other finish sectors and other actions open.

## Speed bounds for all walls

The proof decodes 1,126 mesh triangles and checks the complete ordered list of **606 static wall triangles** against the six collision groups. The JP and US lists and arctangent tables agree. Each row includes the normal yaw from the generated data, an endpoint region and six conditional upper bounds. A normal of +32768 represents the same direction as −32768. The endpoint must have X at least the triangle’s least X minus 100, and Z within its Z range enlarged by 100 on both ends. These are hypotheses, especially when several walls push in a single update.

The first movement crossing Z = 4067 is counted at magnitude at most C. Each later movement must lose at least one unit of magnitude. Allow total extra horizontal travel of at most 200 units over the path, including pushes and rounding beyond speed. These are the [steps assumptions](../proofs/Transport1042.v). The presets C = 360 and 377 are comparison budgets. Neither is a stage-wide maximum. No per-wall column requires that all controller histories meet its assumptions.

- **Direct** uses the straight-line distance lower bound from the crossing, assuming crossing X ≤ −5740. It is valid even with intervening turns if the endpoint chord is no longer than the path traveled.
- **Five cuts** uses the first five road cross sections through X = −4716, in the specified order. The checked triangle projections give a lower bound of 8283.65388 + 0.9927(X + 4716) + 0.1199(Z + 3712) on path length.
- **Nine cuts** uses the full [road test](../proofs/Transport1042.v) through X = 620. Its lower bound is 14132 + 0.97609(X − 620) + 0.21735(Z + 5702). Only apply it after those crossings. In particular, the earlier 997 approach does not normally qualify.

For each bound the proof takes the lowest possible displacement estimate D over the endpoint region. If k movements can cover at most k(C − (k−1)/2) + 200 and this is less than D, at least k+1 movements are needed. The endpoint magnitude is then at most C−k. The table tries k from 64 down to 1. If no value is certified it keeps the crossing cap. Unmet conditions invalidate the column, even if the displayed number looks useful.

| Wall | Road cuts assumed | Ceiling from 360 | Ceiling from 377 | Example magnitude on a prepared run |
| ---: | ---: | ---: | ---: | ---: |
| 997 | 5 | 329 | 348 | 339.777 |
| 1009 | 5 | 328 | 346 | 339.781 |
| 1205 | 5 | 330 | 348 | 336.781 |
| 1201 | 5 | 329 | 348 | 329.781 |
| 1191 | 9 | 319 | 339 | 319.781 |
| 1189 | 9 | 317 | 336 | 314.781 |

The rows bound separate endpoints. A higher later ceiling does not mean the route gained speed. Under the same loss assumptions, carry earlier limits forward and subtract the number of additional movements. These are upper bounds. None claims a controller witness at the upper endpoint.

**A sharper 997 test.** For X ≥ −1636 and Z ≥ −3340 after the five cuts, the length must exceed 11385.77. Preserving at least 339.776 magnitude with crossing cap 359.838 would need over 4039 additional units. With no excess the crossing must exceed 371.305. At cap 376.784 and excess ≤170 the remaining magnitude is at most 345.784. Adding the ordered contact constraints in `walking_order` for 1129 → 1209 → 1054 → 1156 → 997 raises the length floor to over 13730.76. At cap 376.784, keeping 339.776 now requires **over 115 units** of extra travel. This last calculation requires the explicit contact inequalities in the theorem. They are not guaranteed for arbitrary pushed positions.

## What the two supplied changes tell us

For row 5057 the [full input log](../instrumentation/fast-reset/reset-bypass.md#row-5057) has yaw 0 on 3629 at −361.780701. A supplied +1130 lets Mario turn on 1135 at +14384, then on 1009, 1205, 1014, 1201 and 1191. After 1191 he faces −32044. On 3674, on floor 1512 without a wall push, a supplied −7408 sets up the +314.780701 exit from 1189 at −14242 and +310.780701 at T11. He collects the box’s child star on 3853.

**Exact replacement by one or two ordinary wall turns fails anywhere on the static mesh.** The stronger `corrections` theorem checks all 150 distinct normal yaws on all 606 walls. The starting and requested facings are 0 to +1129 or +1130, and −32044 or −32045 to −7408 or −7394. Even letting Mario reach any wall, repeat it and ignore time and distance gives no match under the normal reflection guard. A third sign-changing reflection alone would leave the wrong speed sign. This does not exclude a different target, an earlier change to what reaches the window, or a different action.

For the exact reset at yaw zero, ordinary turns preserve even parity, so +1129 also fails by [parity](../instrumentation/fast-reset/before1184.md#what-rocq-rules-out) for any number of those turns. All 2,304 tested constant pads at each of the two windows per A history leave the measured motion unchanged. This JP test covers four updates in each window. It does not prove that no changing controller history could do better.

**Next investigation.** Prioritize the late change. Work backward from a different entry to 1189 or a direct T11 launch that avoids the 1191 exit range above. On 3674 Mario has speed but is in first-person deceleration away from a turning wall. A controller-accessible change of action before that point could enable steering, provided it preserves enough speed. Separately try shifting the delayed +1148 walking approach along 1136 toward the 1135 end so it avoids 1063/1064. Solving only the early direction still leaves the late change.

## Reproduce the proof and calculator

The PSS discipline audit checks all 47 modules in the import closure of `pss_speed_boundary`. In Ubuntu from the PSS project directory run

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.WallOrders wall_orders_checked
```

Building the module writes the computed table to `proofs/WallOrders.table.out`. If only this ignored output is missing while the object file is current, use `touch proofs/WallOrders.v` before the pipeline build to request recompilation. From the same project directory with Python 3 and Node available run

```sh
python3 -B docs/wall-orders.py
node docs/check-wall-orders.cjs
```

The outputs are `build/pss-tyler/wall-orders.html` and `build/pss-tyler/wall-caps.csv` under the workspace root. The script checks the integer speed calculation for each exported row. The calculator is a search aid. Only the orders and hypotheses in the Rocq boundary are certified. The [997 controller tests](../instrumentation/fast-reset/to997.md#reproduction), [bypass screens](../instrumentation/fast-reset/skip1041.md#other-screens-and-reproduction) and [paired pickups](../instrumentation/fast-reset/reset-bypass.md#reproduction) have separate reproduction steps.
