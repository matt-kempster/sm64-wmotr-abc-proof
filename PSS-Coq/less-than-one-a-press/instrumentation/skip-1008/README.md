# Approaching 1041 without wall 1008

**Open from normal PSS entry.** A bypass here means Mario never receives a push on 1008 during the return from floor 982. A push on 1008 followed by 1007 or 1009 on the same update still disqualifies it. We flag 1009 separately because it shares the wall plane. nim identified T11. Kieran developed the reference recordings.

## Why the 896 points are difficult to enter

The [earlier test](../even-1189/README.md#a-more-useful-target-before-1041) fixes X = 1622.33544921875, Y = −2234.055419921875 and tests 896 consecutive Z values from −5041.17431640625 to −5040.7373046875. Supplying +317.2113037109375 and yaw −20470 there carries Mario through 1041, 1189 and T11 to the box star with inherited A.

The [reverse check](reverse.py) starts from all 896 X/Z pairs. In the ordinary straight approach it allows the preceding turn to be on either 1185/1186 or 1187/1188, two updates back. Unwinding eight binary32 quarter steps yields X = 2205.955322 and Z between −4799.430664 and −4798.993652. The signed distances to the two wall planes are 45.445–45.459 and 46.890–46.981. Neither fits even a relaxed 49–51-unit departure.

In a separate JP check on floor 1621, Mario is pushed west by **4.539 to 4.552 units** before he starts moving at those reconstructed positions. None of the 896 tests returns to the target set. The positive control, the [upper replay](../incoming-1189/README.md), reverses exactly to its actual 1186 departure.

This exclusion concerns a last outward rail reflection at X ≤ 2275, the projected span and vertical bounds in [prior.py](../even-1189/prior.py), heading −20470, unit losses and floor normal Y in [0.97, 1]. The broad test grants a unit of error on each axis. The narrower test requires ordinary rounded steps on the specified static floors without intervening corrections. An earlier change of action, an extra push or a different start can violate those premises.

## A nearby finish that really comes off 1186

Start from the prepared upper history one update before 1186 at (2050.531982, −2175.085449, Z), signed speed **−320.211304**, yaw **−11646**. Change only Z on this history. Of the 4,096 binary32 values in (−4664, −4662], 890 consecutive choices from −4663.54296875 to −4663.10888671875 give 889 distinct pre-1041 positions. All 890 trials use the same controls and collect with A already down.

| Checkpoint | Speed | Facing |
| --- | ---: | ---: |
| After 1186 | +319.211304 | −20470 |
| Two updates later, before 1041 | +317.211304 | −20470 |
| After 1041 | −316.211304 | −7554 |
| After 1189 | +313.211304 | −14096 |
| T11 launch | +309.211304 | −14096 |

The corresponding pre-1041 endpoints are (1617.811279, −5040.127930) and (1617.824707, −5039.694336) in X/Z. These are paired observations, not independent tolerances. Mario lands on 1033 at launch +2, breaks the box at +61, sees its child at +70 and uses that child at +173. The recorded upper example traces back through 1044/1049 three updates before 1186 under the earlier corridor assumptions.

## Travel from the chute

[budget.py](budget.py) uses the nine ordered [road crossings](../into-1044/budget.py) plus the X = 919 section at Z ≤ −5544. It permits the entire mouth movement, requires at least one unit of speed loss per update and assumes no extra displacement beyond the speed budget. These are necessary conditions for the original 896 points under those premises.

* A free final direction needs mouth magnitude at least **362.211304**. The angled returns `side`, `bypass`, `positive` and `close` are respectively 40.055, 48.813, 50.106 and 3258.580 horizontal units short. Each avoids 1008 until the speed drops below the required value.
* Seven final unpushed quarters facing −20470 with grade Y ≥ 0.97 and a unit of coordinate slack require X ≥ 2119, Z ≥ −4836 before those quarters, after the crossings. This raises the mouth minimum to **365.211304**.
* Use the [six later crossings](../feed-1041/distance.py) and the additional projection in the script for checkpoints farther west. On `fork` the budget for those seven final quarters first fails at 3648, after 1062. On `high` it first fails at 3654, before 1009. At the latter run’s 1009 departure, even 333.211304 magnitude would be 182.747 units short. At least 334.211304 would be needed there. With free final direction the first failures in the compared intervals shift to 3652 and 3662.

## Flat rear departures

[room.cpp](room.cpp) checks the [static deceleration model](../late-1042/search/README.md) on all 4,829,185 binary32 X values in [−7536, −5178], Y = −4587, Z = 6475, facing zero. The first movement uses negative speed with magnitude 317.2113037109375 + n for each integer n from 38 through 65. Run n further movements to the target magnitude. Stop at any 1008 push, departure from the model, or a turn on the initial update. This is a grid of hypothetical starts.

Of 135,217,180 starts, 44,040,220 stop on the initial movement, 14,968,366 stop on 1008, and 67,201,894 otherwise leave the model early. 9,006,700 remain. Of those, 7,698,249 have the positive target speed. None of the positive arrivals faces −20470 or reaches the specified X/Z set. The closest positive arrival is about 1,908 horizontal units away. The [counts](room.csv) include a narrower clean group excluding 1007 and 1009 as well, and compare the negative sign separately. Distances use the full continuous Z segment and ignore Y. The last turn check in `near_then_1041` is limited to X > 1000, Z < −4300.

These are finite checks and conditional travel calculations outside the Rocq result. The model omits general action changes, dynamic objects and ceilings. No universal exclusion follows.

## Reproduction

From the workspace root with the [guide variables](../../docs/guide.md) and [surface dump](../late-1042/search/README.md), use the Wafel JP runtime.

```powershell
$study = "$pss/instrumentation/skip-1008"
& $python -B "$study/budget.py" $movie
& $python -B "$study/reverse.py" $movie
```

Use Ubuntu-24.04 from the workspace root for the static model.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/skip-1008
out=build/pss-tyler/corner-study
g++ -O3 -ffp-contract=off -fopenmp -std=c++17 -Ireference-sm64-decomp/include "$study/room.cpp" -o "$out/skip-room"
(cd "$out" && OMP_NUM_THREADS=7 ./skip-room > skip-room.csv)
diff --strip-trailing-cr "$study/room.csv" "$out/skip-room.csv"
```
