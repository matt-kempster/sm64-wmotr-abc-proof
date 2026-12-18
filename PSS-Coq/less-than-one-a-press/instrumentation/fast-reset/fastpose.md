# Steering the exact-speed rear reset toward 1041 and 1189

**There is a controller input for the closest 3674 position in this fixed reset model.** The best miss is still 708.754 units. The game can also reach the target speed **0.133 units from the requested XZ** on a different path after one supplied heading. That path uses **1042**. Supplying a second heading then completes the pickup with inherited A. Controller access to both heading changes remains open.

The [JP comparisons](fastpose.py) use Kieran’s opening, a normal PSS window entry after the prepared castle approach, the floor 982 charge and nim’s T11. No fresh A press occurs. Only the optional `--angles` replays supply motion in PSS.

## Controller result

Keep [13292](fast1001.md) through 3600. Replace the three air sticks and the first walking stick as follows. Leave the original landing inputs on 3604–3606.

| Sample | Buttons besides inherited A | Raw stick |
| --- | --- | --- |
| 3601 | None | (−128, −127) |
| 3602 | None | (−52, −41) |
| 3603 | None | (−55, −125) |
| 3607 | C-up | (−18, −128) |
| 3608 | None | (0, −120) |
| From 3609 | None | Center |

The air sticks trade forward acceleration for lateral movement on different updates. They reproduce −383.742706 on landing while changing X. At 3607 the walk stores yaw +31356 against 735. At 3608 the sidestep resets it to zero at X −5898.257324, Y −4587, Z 6093.357422 and speed −381.642700. The controller turns on 1135, 1007, 1204, 1015, 1201, 1026 and 1184. At 3674 Mario has +315.642700, X 1206.262695, Z −5667.058594, yaw +8508 on floor 1509. Both A histories agree. He misses the target at X 1903.3, Z −5795.4, yaw −14322.

The [ground calculation](fastpose.cpp) tests **every binary32 X** from −7586 through −5128 on the same 3608 reset. The spacing over that interval is 1/2048. Y, Z, speed and yaw stay fixed. The model reconstructs support and stops on an unsupported update or after 3684. It includes hypothetical starts. Of 5,033,985 starts, 1,038,287 reach the desired positive speed on 3674. The controller point above minimizes the XZ distance among those starts. No start turns on 1041 or 1189 or produces the upper pair. This finite screen covers only continued ground deceleration on the specified line.

Separately keeping the original 13292 air sticks and varying all 65,536 raw pairs on 3607 with C-up and inherited A gives 65,311 walking choices, 372 walk headings and 237 distinct X positions. The 225 dead-zone choices do not walk. Replaying one representative per X with each A history gives +315.642700 and +8508 on 3674 throughout. The closest representative uses (8, −54) and misses by 708.759. The tuned air sticks improve this by less than 0.005.

## Trying action changes

On the tuned line, try the [24 input variations](controller_transitions.py) beginning on every sample from 3601 through 3674. Resume the original pads afterwards and check through 3686 or area exit. Of 1,776 attempts per A history, 169 change position, speed or yaw and 130 change action. The latest first input that changes motion is 3608. Exactly 1,608 attempts per history preserve +315.642700 on 3674. None gives the requested departure or a T11 pair. The attempts include repeated pads.

Some changes did reach the walls, on different schedules. The same results hold with A up.

| First input change | Turn sample | Wall | Speed | Yaw |
| --- | ---: | ---: | ---: | ---: |
| 3601, keep the stick, then center, then (0, −120) | 3684 | 1041 | +301.845 | +14824 |
| 3602, (7, 0) or (8, 0), then (−34, −128) | 3684 | 1041 | +301.910 | +14824 |
| 3602, (120, 0), then center | 3680 | 1189 | −307.193 | +29392 |
| 3603, (120, 0) for four updates | 3684 | 1189 | −281.415 | +22042 |

## One supplied heading

After each sample from 3608 through 3673 of the tuned ground route, the static model supplies each 16-bit heading once. Continue through 3678 or the first unsupported movement. Of 4,325,376 trials, 1,598 turn on 1041 at −318.642700 on 3671 and 7,143 turn on 1189 at +315.642700 on 3674. None makes 1041 the immediately preceding turn for such a 1189 exit. None produces the paired upper pushes. The [working order](feed1191.md#using-the-earlier-1189-turn-to-collect) needs −7328 leaving 1041.

Both JP histories verify the following examples. Distances to 1041 use X 1366.56, Z −5119.65 as a representative point.

| Supplied after | Yaw | Observation |
| ---: | ---: | --- |
| 3651 | +32155 | 1188 → 1041 on 3671 with the right speed. Closest on-time XZ miss 36.702. Yaw −17751 differs by 10423 and the next turn is 1187. |
| 3654 | −6768 | 1189 → 1041 on 3674 within 0.0211 of the reference 1041 point, three updates late, yaw −20972. |
| 3652 | −12387 | 1037 → 1189 on 3674 at yaw −10819, the closest heading with the target speed on that wall. The remaining change is 3503. |
| 3634 | −11076 | 1042 → 1189 on 3674 at yaw −10420, the closest XZ with the target speed on that wall. The remaining change is 3902. |

## Finishing via 1042 with a second supplied heading

Supplying −11076 on 3634 gives 1210 → 1056 → 1014 → 1200 → 1190 → 1042 → 1189. On 3674 the controller-generated position after that change is X 1903.386841, Z −5795.299805 at +315.642700. The remaining yaw difference is about 21.43°. Trying all 24 movement variations starting on 3668 through 3675, 192 attempts per history, leaves the motion, action, pushes and two camera bits unchanged through 3678.

Supplying **−14322 after 3674** gives the paired drop on 3678 at X 919.416016, Z −5598.963867. The fixed follow-up sticks in `TAIL` are chosen for the changed camera using the intended directions from the earlier 13292 ending. Both histories land on 1033 on 3680. With inherited A the box breaks on 3739, its child appears on 3748 and Mario takes that star on 3851. A up misses the box. Using the same tail with just the first supplied heading gives no pair or pickup in either history.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace root in PowerShell. The first command runs the controller checks and the original 3607 sweep. The second runs only the explicit assisted comparisons.

```powershell
& $python -B "$pss/instrumentation/fast-reset/fastpose.py" $movie --sweep
& $python -B "$pss/instrumentation/fast-reset/fastpose.py" $movie --angles
```

For the static screens in Ubuntu-24.04 use the [JP surface dump](../late-1042/search/README.md) and run from the workspace root.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/fastpose
g++ -Ireference-sm64-decomp/include -O3 -ffp-contract=off -std=c++17 "$f/fastpose.cpp" -o build/pss-tyler/fastpose/scan
cd build/pss-tyler/corner-study
../fastpose/scan
../fastpose/scan --angles
```
