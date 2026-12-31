# Does the western bend give Mario a way into freefall?

**Update.** Two [later climbs through 785 and 1130](west-rhythm.md) reach Y −3906.934082 on the road. Both are higher than the east line by 34.062. The four earlier tests below address freefall.

**The four controller approaches stay on the slide.** The road west of X −5940 includes eight different supporting triangles in the checked region. Changing triangles never removes the slippery slope. The western rail has a real drop outside it, but its walls keep pushing Mario toward the road in the tests below.

The best new line reaches Z −1833.803, 0.743 units farther uphill than before. Both positions truncate to Z −1833, so both give exactly Y −4026.227539 on floor 1408. The [east climb](climb-height.md) remains 85.232 units higher. Neither climb gets onto the charging rail or collects the exposed box star.

## How we check a collision

There are three different questions here.

1. **Did the game report a wall push?** The [JP game-model replay](../instrumentation/fast-reset/west_bend.py) uses Kieran’s opening with the existing castle setup, then only controller inputs in PSS. A is held through entry. The rollout breaks the yellow box on 4245. The child star stays active during the climb. We record the ordered wall events around the bend, including the point before and after each push.
2. **Does the calculator reproduce it?** The [calculator](../instrumentation/fast-reset/west_bend.cpp) uses the local static surface table and [the shared collision routines](../instrumentation/late-1042/search/motion.h). For a ground quarter, the game first checks a radius of 24 at feet +30 and then a radius of 50 at feet +60. It tests the distance to the wall plane and the projected triangle. Each contact adds a displacement along its normal. Multiple faces can push from the same initial query. The next floor query truncates the corrected X and Z toward zero.
3. **What floor could the game accept?** [BendWest.v](../proofs/BendWest.v) checks the JP and US meshes and the binary32 height and drop tests at corrected coordinates. The theorem assumes the static list and its priority and does not execute the whole collision routine.

### A concrete example at the crossing

On sample 6711 the original stomach slide touches 772 on the first three quarters, then 785 on the fourth. The last wall test starts at X −6819.006836, Z −1778.486938, at Y −3974.094482 on the body. Wall 785 moves the point to X −6818.967773, Z −1778.485840. The floor query uses X −6818, Z −1778 and finds 1408. The modified input line touches only 785 on that poll.

The calculator matched **all 186 individual pushes** in the [recorded events](../instrumentation/fast-reset/west_bend_pushes.csv) on samples 6703–6741. The original line had 11 pushes from 772 and 89 from 785. The alternative had 5 and 81. The comparison uses each incoming point from the replay, resolves the radius-50 collision again, and requires the same wall ID and exact binary32 X and Z. This checks recorded positive contacts. It cannot detect an unlogged contact or certify a whole trajectory from the stick alone. We used the local JP game model, with no new hardware or full-emulator capture.

## Did another action let Mario leave the slide?

The two stomach-slide and two butt-slide entries share the [previous approach generator](../instrumentation/fast-reset/west_climb.py). We changed B, Z, C-up and A release timing without a fresh A press. We checked all 15 alternative button choices on each of 32 consecutive polls per approach, plus 288 four-poll sequences at each of the first six polls per approach. Neither action gained lift. All four touched 1408.

| Approach setting | Slide | Last approach sample before the 32-poll test | Highest Y in the test |
| ---: | --- | ---: | ---: |
| −16589 | Stomach | 6709 | −4026.228 |
| −16559 | Stomach | 6709 | −4026.369 |
| −16372 | Butt | 6742 | −4026.369 |
| −16355 | Butt | 6749 | −4033.293 |

On the original west climb we also tested 585 individual button changes, 11,232 four-poll sequences and all 65,536 raw sticks independently on each of 6710 and 6711. The first stick sweep always ended on 1417 and the second on 1408. On 6711, 13,651 sticks left a wall reference to 785 and 51,885 left none. All stayed grounded.

Three searches varied the preceding stick sequence, keeping several different facings and contact positions at each step. They started on 6705, 6703 and 6688 and tested 22,155, 23,457 and 29,723 individual updates respectively. Some updates share a history. The first produced the alternative inputs stored in the replay script. These are bounded searches.

**Why a stored upward speed does not carry through.** In both generated versions of `update_sliding_angle`, Rocq checks for a straight-line store of zero to `m->vel[1]`. Wall reflection restores horizontal slide speed. It supplies no new upward speed. The [stair rollout](return-freefall.md) can preserve +26 until the punch, but running an ordinary sliding update in between writes zero. The [slide flag and action checks](rail-783.md) explain why B does not start a rollout here and why the butt-slide jump needs a new A press.

The source review also checked the yellow coin near (−6290, −3937, −2545) in the level’s macro list. The coin handler changes the coin count and healing, with no lift or new movement action. We found no nearby source for the separate stomp, squish or water transitions. This is a source review, not a proof that every object history is harmless.

## How much of the bend is covered?

The earlier [770 → 784 result](seam-770.md) covered only 95 X cells per row on the east side of the bend. The new polygon extends to the line of the west wall and as far uphill as Z −2797. On the east it follows the rail until Z −2610 and then stops at X −5822. This leaves the continuation around 1067 outside the polygon.

The calculator checked 1,044,176 integer floor positions in the bend. Of those, **932,791 are west of X −5940**. The table shows which floor won the ordinary road-height query.

| Floor | Western positions | Floor | Western positions |
| ---: | ---: | ---: | ---: |
| 1389 | 283,613 | 1404 | 175,025 |
| 1405 | 56,783 | 1406 | 190,711 |
| 1407 | 1,063 | 1408 | 208,591 |
| 1411 | 2,262 | 1416 | 14,743 |

Across the whole polygon, 1,077 positions passed more than one road triangle. The largest difference in their computed floor heights was 0.000732421875. The highest western road query is Y −3890 at (−6841, −2797). That is a vertex on the boundary, 136.228 above the observed peak. The controller has not reached it.

### What the proof rules out

Start in the certified road height band on the straight or bend. Use the corrected floor coordinates and grant up to 48 integer cells sideways, 390 uphill or 32 downhill in one quarter. If the next query is still inside the checked area, the proof exhibits an accepted road floor. Every admitted static face of at least that priority remains slippery and in the road band. The strict 100-unit drop test fails. A raised rail cannot take over that floor query. The band can be reused on the next quarter.

For the exact bound, write `g(x,z) = 12x + 95z + 35 min(0,z+1778)`. The allowed change is −4800 through 52000 for old g minus new g. The height band uses −4291800 through −4270100 for `1000Y + g`, with an extra lower bound on the bend. The simple movement limits above imply this change. A flight starting at the earlier straight’s road height and gaining no height still comes up at least 0.070 low for a road query at Z ≤ −1779 anywhere on this bend.

### Outside the rail

At each of the 1,020 Z rows the first integer cell west of the road, queried at the edge road height, finds the death plane on 1653. This is a floor query with the wall step omitted. It does not demonstrate an escape.

To look for a missed wall at a seam, we used the road height at a point 50 units in from the western edge on each integer row from −2797 through −1776. For each row we swept every binary32 Z within two units, clipped to that interval. The four main wall faces use X projection, so this part of the test depends only on Y and Z. At both body heights every one of the 21,173,246 row/Z pairs passed at least one wall projection.

* At +60, five queries hit both 772 and 785 at Z −1778. One hit both 785 and 1130 near Z −2205.487793. That point is about 372 units farther uphill than the replay.
* We also applied the actual radius and correction tests at two incoming X offsets, 47 and 49.5 units in from the edge. The lower query missed at both offsets. The upper query pushed the center to at least 50 units inside in every tested case.
* The first version of the calculator expected only the four main wall faces. At Z −2797 the next wall, **1128**, also touches the endpoint. All six additional contacts pushed farther onto the road. The final calculation checks and counts them separately.

The sweep is exhaustive in its stated Z interval for those starting heights. It samples two X offsets for the actual push and does not establish wall coverage for arbitrary movement histories.

## Decision

Set aside ordinary west-side stick tuning as a source of lift. An exception would need to leave the road polygon, interrupt the slide before its vertical reset, or arrive from a higher surface. For the exposed star, the separate approach to a rebound on 1585 remains open. We have neither a full controller pickup nor a global impossibility result.

## Reproduce

From the PSS project directory with the [existing JP setup](uphill.md#reproduce), run the replay and optional searches in PowerShell.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$movie = '../../../build/pss-tyler/into1044/fast44.m64'
$replay = 'instrumentation/fast-reset/west_bend.py'
& $py -B $replay $movie --controls
& $py -B $replay $movie --entries
& $py -B $replay $movie --search 6705
& $py -B $replay $movie --balanced --search 6703 --width 48 --weight .015 --length 86
& $py -B $replay $movie --balanced --search 6688 --width 32 --weight .0004 --length 85
```

For the calculator use Ubuntu-24.04.

```bash
g++ -std=c++17 -O2 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/west_bend.cpp -o build/west_bend
project="$PWD"
(cd ../../../build/pss-tyler/corner-study && \
  "$project/build/west_bend" "$project/instrumentation/fast-reset/west_bend_pushes.csv")
```

For the proof use the Ubuntu pipeline under the existing memory cap. The selected audit passed with Coq 8.16.1 and CompCert 3.15. All 197 modules were in the main theorem’s import closure. The main result used six allowed foundations and each local result used four.

```bash
OCAMLRUNPARAM=o=18 bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/MainTheorem.vo
OCAMLRUNPARAM=o=27,i=2097152 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.BendWest bend_west_checked \
  PSS.Proofs.Seam770 seam770_checked
```
