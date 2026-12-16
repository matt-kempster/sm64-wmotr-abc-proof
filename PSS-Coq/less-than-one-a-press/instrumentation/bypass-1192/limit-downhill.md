# How far downhill can the 1038 → 1190 return go?

**Changing the supplied approach one update before 1192 moved the westbound crossing 39.296 units downhill.** At X = 993 it still misses the T11 corner by 273.050 in Z. It also loses westward velocity. A separate calculation below shows why aiming farther downhill by this route conflicts with the westward speed needed for the direct launch.

nim identified T11. Kieran made the reference movies. The [JP replays](limit-downhill.py), [static search](limit-downhill.cpp) and continuous calculation are outside Rocq.

## Holding speed fixed

Start with [controller route 40](../near-charge/approach.md). All rows have its unmodified speed +316.942718505859375 on 3671. Each row after the first supplies X/Y/Z, floor, floor height equal to Y and facing on that sample only. These are prepared tests. The action, speed and camera come from the original controller history. Use centered input afterward. The same results occur with A inherited and A up throughout.

| Sample 3671 | Position | Floor | Facing | Westbound Z at X = 993 |
| --- | --- | ---: | ---: | ---: |
| Controller | (783.796, −2356.615, −6662.222) | 1493 | 21564 | −5926.346 |
| Prepared, same facing | (778, −2364.781, −6622) | 1494 | 21564 | −5926.249 |
| Prepared, shifted facing | (760, −2344.266, −6738) | 1493 | 21336 | −5887.102 |
| Prepared, shifted facing | (742, −2373.424, −6604) | 1494 | 21336 | −5887.050 |

All four turn on 1192 at 3672, 1038 at 3676 and 1190 at 3679. Z is interpolated between push-free samples 3681 and 3682. The final row moves the 1192 exit west from X 1006.210 to 984.698 and increases its yaw from 31702 to 31930. The 1038 departure is at (1002.127, −5665.984) in X/Z. On 1190 the departure is at (1672.813, −6185.898), facing 20704 at −308.943. The change of facing moves the crossing downhill but takes it farther outside the usable launch angles. No replay obtained the wall pair.

## Static grid

The first screen grants points on the 1192 plane at signed distance +50, X 944 through 1683 by ones. For negative exit speed, try yaws with low nibble 6, 9 or 10. Filter for outward movement toward increasing Z, the non-glancing tests and east then west movement. This gives 2,110,480 samples per speed. These points need not be attainable contacts. Follow [static quarter steps](../late-1042/search/README.md) through the next two reversals, accepting either triangle of each plane. Require that the return cross X = 993 within six updates without another push or action change. The simulation omits objects, camera changes and ceilings.

| Magnitude after 1192 | Turns on both planes | Push-free crossings | Furthest downhill Z | Yaw leaving 1192 on that example |
| ---: | ---: | ---: | ---: | ---: |
| 310 | 2,322 | 358 | −5830.355 | 32282 |
| 315.942719 | 2,043 | 310 | −5828.924 | 32282 |
| 319 | 1,913 | 311 | −5832.873 | 32262 |
| 323 | 3,060 | 527 | −5843.443 | 32186 |

The second grid supplies a point **before** the 1192 turn. Use X 600–1000 and Z −6776 to −6296 in steps of two. Use the floor found from Y −2100, limited to IDs 1460–1540. Set speed +316.942719 and choose the incoming facing by reflecting each proposed departure yaw from 31002 through 33400 at intervals of 16. Of the 3,016,600 trials actually turning at 1191 or 1192, 9,905 turn on both later planes and 1,450 meet the push-free crossing test. Best Z is −5887.102. The fixed 21564 control gives 53 qualifying crossings among 20,277 turns, best Z −5926.249. The extra X = 742 JP case was selected by projecting a line at the 1190 exit before enforcing the static no-push filter. The JP verifier checks the actual crossing segment. The grids establish sampled results only.

## Continuous restriction independent of the 1192 approach

Use X/Z coordinates relative to (993, −5614), written U and V. The [direct floor 1510 test](late-west.md) starts at U ≥ 0, V ≤ 0. At magnitude ≤ 323, 2,432 facings per speed sign survive its necessary conditions. They all have positive Z velocity less than 120. The raw X exceeds 913. Even granting 120 positive Z velocity from Z = −5640 leaves the raw point outside the 903 plane band. Thus a direct launch needs **V > −26** at its start.

Assume an ordinary 1038 → 1190 turn sequence, including their coplanar twins 1034 and 1189. The following are explicit hypotheses on the last contacts and net motion. The code does not prove them for every combination of pushes.

- After 1038, take X ≤ 1041 and signed distance to 1038 ≥ 49.9. This admits a single radius-50 upper push from X ≤ 993 with up to 100 units of normal displacement. Alternatively, grant a later 1191/1192 correction ending at X ≤ 1683 with distance to that plane ≤ 50.1.
- At the westward turn require signed distance to 1190 ≤ 50.1. This upper bound includes an isolated ordinary upper push. Simultaneous contacts may require a separate check.
- Use the JP reflected direction and speed sign change. Let p be the magnitude of decreasing Z per eastward X before 1190, and q the positive Z per westward X afterward. On each leg allow a net increase up to E in its projected coordinate V + pU or V + qU respectively, including rounding and further pushes. This is a bound on the combined projection, not on each axis separately.

For each launch heading, [the calculation](limit-downhill.py) reverses the 1190 turn and checks p > q > 0. Let H be the larger of the two starting upper bounds on V + pU. Each is computed at the greatest allowed X and the corresponding plane-distance limit. The turn on 1190 must satisfy both V ≤ H + E − pU and V ≤ αU + β, where the second line is its distance-50.1 plane. Add qU to both bounds. One line then decreases and the other increases, so their intersection maximizes the smaller bound. Grant a further E for the westward return. This bounds V at X = 993 and at any earlier point with U ≥ 0.

| Speed cap at direct probe | Maximum allowed Z with E = 2 | Maximum allowed Z with E = 128 |
| ---: | ---: | ---: |
| 310 | −6022.393 | −5808.211 |
| 316 | −5974.421 | −5752.198 |
| 320 | −5943.748 | −5716.774 |
| 323 | −5902.836 | −5672.772 |

Values are rounded. Even the largest bound falls over 32 units short of the necessary starting band. The faster downhill crossings in the empirical table have headings outside the required set. Changing the approach to 1192 alone cannot fix the direct launch under these conditions. A useful different test would change the heading **after** 1190, or look for a simultaneous push that violates the projection bounds. A different launch floor or an intervening action also falls outside the calculation.

## What Rocq now establishes

[SecondTurn.v](../../proofs/SecondTurn.v) is part of the audited PSS theorem. It checks the wall normal yaws and the two sine table entries in both JP and US. It also checks these reflection calculations given the listed choices of turning walls.

- From yaw zero, 1136 → 1009 → 1200 → 1192 → 1038 → 1190 gives 15514 → 1532 → 21564 → 31702 → 23410 → **20476**. Either coplanar partner with the checked normal has the same yaw effect.
- From yaw 28606 leaving 1192, 1038 → 1191 gives 26506 → **26760**.

For the floor 1510 quarter-step, take X ≥ 993 and the project's finite position and speed ranges. At yaw 20476, **−325.551055908203125** (binary32 word 3282224777) reaches exactly X = 919 from X = 993. Every greater signed speed in the range, including all slower backward speeds, leaves X > 919. This uses the next representable speed and monotonicity of rounded multiplication and displacement. At yaw 26760 **every signed speed in [−512,512]** leaves X > 919. These are raw X tests before any wall correction. Passing one does not establish the full pair or an attainable setup.

### Allowing another heading

The next two results use **actual horizontal velocity magnitude** ≤ 323. The previous paragraph instead uses signed forward speed. For a direct 1510 probe from X ≥ 993, Z ≤ −5614, require the raw X and 903 plane tests in [T11Ground](../../proofs/T11Ground.v). The checked inequalities force VX < −300, VZ < 120 and starting Z > −5640. Write the displacement from the last turn to this start as a nonnegative multiple of (VX,VZ) plus (u,v). The residual includes all changes of direction, shifts due to walls and rounding.

1. For an arbitrary departure at (X,Z), `last_leg` requires **v + 0.4u > −5640 − Z − 0.4(X − 993)**. From any point with X ≤ 1683 and Z ≤ −6206 the required extra displacement is strictly greater than 290. Substituting the [measured departures](downhill.md#what-still-has-to-change) gives lower bounds of 294.5651 from the earlier 1190 return and 537.0638 from 1191.
2. For the return via 1190, let (x,z) be the earlier departure near 1038 and (a,b) the turn near 1190. In `two_legs`, assume z + 0.8(x − 1041) ≤ −5644, (b − z) + 0.8(a − x) ≤ 128 and b ≤ −6168 + (227/134)(a − 1683). The last leg requires **v + 0.4u > 135**. An allowance of 128 on that leg therefore fails.

These are explicit linear conditions. The second condition limits how much the approach to 1190 can stray downhill from a line losing 0.8 Z per eastward X. The final inequality for (a,b) approximates the 1190 wall with room for an ordinary push. The theorem assumes these bounds. The preceding heading-specific calculation uses different projections and stays outside Rocq. Neither result establishes the conditions on arbitrary play, including repeated pushes or a change of action.

The full PSS discipline check passed on Coq 8.16.1 and CompCert 3.15. All 39 modules are in the import closure of `pss_speed_boundary`, with six permitted foundations and no additional project axioms.

## Reproduction

From the workspace in PowerShell run

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$dir = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192'
& $py -B "$dir/limit-downhill.py" build/pss-tyler/into1044/fast44.m64
```

For the static search use the existing surface dump in Ubuntu-24.04.

```sh
src=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
mkdir -p build/pss-tyler/limit-downhill
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$src/limit-downhill.cpp" -o build/pss-tyler/limit-downhill/search
(cd build/pss-tyler/corner-study && ../limit-downhill/search)
```
