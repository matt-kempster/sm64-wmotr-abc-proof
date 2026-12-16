# Controller turns at 1010, 1018, 1027 and 1031

**All four can turn Mario on the return from floor 982.** They do so after changing the earlier reflections. On the most useful new sequence, Mario goes from 1027 at +306.784 to 1038 at +298.784 and then 1189 at −294.784. The route still misses nim’s T11. It costs too much speed, and the 1038 turn sends Mario east.

nim found T11. Kieran made the reference recordings. [These JP controller replays](inner-bend.py) use the prepared castle approach, ordinary PSS warp, the 982 charge, and no new A press. Both inherited A and A up reproduce the listed movements. No in-stage motion is supplied. Each turn is named for the last logged push when signed speed changes sign.

## How to reproduce the turns

Follow [fast44](../air-1044/starts.py) through sample 3622. Starting at 3623, use the listed raw sticks. Add C-up on the last one only. Follow with (0, −120), then center. The scripts test through sample 3730.

| Target | Raw sticks | Sample | Signed speed, yaw | Physical X, Z velocity |
| --- | --- | ---: | --- | --- |
| 1010 | (−128,−88) (−126,−105) (−127,−128) (−88,−127) | 3680 | +308.883850, −30618 | −63.046, −302.381 |
| 1018 | (−64,−127) (−49,−124) (−37,−127) (−24,−123) (−12,−116) (8,−54) (10,−37) (9,−20) (35,−74) | 3681 | −307.383820, +2835 | −82.438, −296.123 |
| 1027 | (−100,−121) (−87,−128) (−64,−115) (−55,−125) (−35,−127) | 3682 | +306.783844, +27135 | +158.122, −262.895 |
| 1031 | (−100,−121) (−87,−128) (−64,−115) (−55,−125) (−34,−116) | 3688 | +300.783844, +29034 | +105.663, −281.614 |
| Glance on 1027 | (−125,−119) (−109,−125) (−90,−125) (−70,−113) | 3682 | −306.883850, −12228 | +282.980, −118.743 |

The two previously glancing faces turn after **1007 → 1203**. The 1010 route next reaches 1197 at −304.884. The 1018 route goes through 1197 and then 1031 at −299.384. In the last row, **1007 → 1202** brings Mario to 1027 without a reversal. He leaves 1191 five updates later at +301.884, with only 1.389 units westward.

The 1027 route uses **1140 → 1002 → 1019 → 1198 → 1027 → 1194 → 1038 → 1189**. At 1027 Mario is still 1,038 units away horizontally from the [306 launch example](../../docs/t11-facing.md). He has already fallen short of the 307.045898 speed needed *before* a further unit-loss update for that example. On 3690, 1038 is 89.354 units from that position. Velocity is (+287.215, −82.336). The 1189 turn finally points west at (−208.444, +208.444). The 1031 route replaces 1019 by 1015 and goes via 1198, 1022 and 1197.

**Late buttons.** Vary one poll at the contact and one before it, separately, for all five routes. Also vary one poll at each of 1019, 1198, 1038 and 1189 and one before each on the 1027 route. Each of the 18 polls has 256 B/Z/L/R/C combinations and 9 stick pairs from −120, 0 and +120 on each axis. The 41,472 checks per A history (held, released on the changed poll, or always up) all preserve the position, velocity, yaw, signed speed, action, floor, first-person bits and push order on the changed update. These 124,416 trials do not exclude earlier changes, later effects or combinations over time.

## Why skip straight to 1027 fails with clearance

[SecondTurn.v](../../proofs/SecondTurn.v) covers a **third** ordinary turn after 1139/1140 and 1000/1002, with an initial negative speed and yaw between −16384 and 0 in the existing turn model. The controller cases above turn on additional walls. This distinction matters.

For first departure yaw ≤10790 the [angle test](second-turn.md#can-the-bend-at-1018-give-the-missing-reflection) would permit 1027/1031. In that case the second signed heading is between −8376 and −4200. The new proof checks both generated maps and the 262 relevant JP and US sine and cosine bins. Write a and b for the table sine and cosine. Then a ≥ −185/256 and b ≥ 177/256. These values constrain the direction for backward travel.

Start at (x,z) with x ≤ −78 and signed line expression −272(x+78) − 287(z+5725) ≥ 19000. This is about 48.1 units of clearance from the extended 1022/1026 line. For a later query at (X,Z) with X ≥ −78 write

```text
X = x − t a + u
Z = z − t b + v
t ≥ 0
0.95 u + v ≤ 13
```

The last inequality bounds the combined effect of pushes, rounding and any other deviation. Rocq proves **−94(X+78) − 378(Z+5725) > 20000**. Even 50 times the length of the 1027/1031 edge in XZ is less than 19500. A query with this clearance lies too far away in the exact line geometry. Applying this to a game collision also requires its plane computation to stay within the margin. The theorem does not establish the starting clearance, contact order or error budget for every route.

The [skip replay](second-turn.md) ends 3675 at (−216.455, −5670.251) with first expression 21947.010. On 3676 it reaches (−3.462, −5887.202) with no wall pushes. At t = 304, u = +0.02022 and v = −0.02040, comfortably inside the bound. The second expression is 54305.670. This checks one measured endpoint. A direct turn would need different clearance or motion at the actual wall query.

## Static comparison and validation

[arc.cpp](arc.cpp) supplies 318,228 mouth states on 778/782 at −360.783844 and tests 54 updates with the [static ground model](../late-1042/search/README.md). X starts at −6819 by 42 through −5895, Z at 3710 by 32 through 4062 and yaw at −10240 by 16 through +8192. The first upper contact group 1010/1018 occurs on 25,466 trajectories and 1027/1031 on 6,039. There are 6,869 turns on 1010, 1,070 on 1018 and 2,691 on 1027. All the 1027 turns in this window follow 1019 and 1198. No 1031 turn or same-quarter 903 then 1034 appeared. The controller 1031 case above takes longer. These are finite results with supplied starts.

Use the [guide](../../docs/guide.md) and the existing surface table. From the workspace root in PowerShell run

```powershell
& $python -B "$pss/instrumentation/fast-reset/inner-bend.py" $movie --inputs
```

For the optional static screen in Ubuntu-24.04 run

```sh
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
out=build/pss-tyler/corner-study
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$pss/instrumentation/fast-reset/arc.cpp" -o "$out/arc"
(cd "$out" && ./arc)
```
