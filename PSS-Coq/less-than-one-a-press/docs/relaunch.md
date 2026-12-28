# Where a fast slide can start again

[Open the offline atlas](relaunch.html) · [Floor coordinates and input plans](relaunch-floors.csv) · [Wall pairs](relaunch-overlaps.csv) · [Returns above +200](relaunch-landings.csv) · [Route report](t11-routes.md)

**Every one of the 465 ordinary PSS floor triangles has a local example. Only 14 have a demonstrated controller approach in this search.** The best evidence for a finish is a separate, prepared double relaunch through nim’s T11. There is still no complete controller-only box-star pickup.

## What counts

Start in airborne butt slide. Mario has to land in grounded butt slide, then re-enter airborne butt slide on the **very next update** with forward speed strictly above +200. The game must clear both the action timer and the used-bounce flag. A rebound while staying airborne fails this definition. The 0.5× runs inherit A through entry and never press it again.

There are three different locations to keep straight. The map labels **where Mario landed**. During the next ground movement he can cross several triangles. The proof uses the **last floor supporting him** and the floor found on the quarter-step that sends him airborne. A death plane under Mario at that point is a possible start of a flight. It is not safe ground. A later non-death floor query alone does not establish a landing.

## The useful connection to T11

**[Follow-up on reaching this descent](incoming1510.md)** The stored yaw in the original diagnostic falls between ordinary slide table values. The finish still works at −14216 with both velocity vectors corrected. The new distance proof and controller searches explain why the exact descent is a poor target. See also [what leaving over a death plane means](incoming1510.md#what-a-death-plane-departure-means).

**One prepared airborne state now leads through two resets and a box-star pickup.** Credit nim for T11 and Kieran for the reference setup and controller work. This test uses the existing finish inputs. It does not require a second supplied state on the road or at the box.

After 654 inputs of the slide approach, the unchanged run is at +41.099133. The separate test supplies a descending airborne butt slide at (1596.456177, −2270.000244, −5740.785645), speed +310.340485, facing and stored slide yaw −14224, vertical velocity −48 and timer 24. The stored slide components are (−302.388550, +63.531658). The camera, objects and earlier input history matter. The [replay](../instrumentation/fast-reset/relaunch_t11.py) records the exact setup. After that single initialization the game takes all movement and collision steps.

| Relative update | Input or result | Floor below | Speed |
|---:|---|---:|---:|
| −2 | Neutral stick, still in the air | 1506 | +308.990479 |
| −1 | Neutral, lands at X 993.000122 and Z −5614.000488 | 1510 | +307.640472 |
| 0 | Raw stick (9, 60), walls 903 → 1034 in quarter one, airborne again | 1653 | +306.167755 |
| +2 | Lands on the road in grounded butt slide | 1033 | +301.093201 |
| +3 | Second immediate relaunch | 1653 | +302.046539 |
| +62 / +71 / +174 | Box break, child star observed, star pickup | | |

The launch resets work whether the supplied first flight has already used its rebound or still has it. Both inherited-A cases collect. Both A-up cases make both resets but miss the box. Applying the same continuation to the unchanged, slow approach also misses for both A conditions. These six comparisons are separate from the map counts. No general speed minimum follows from this example.

The open question is whether an earlier controller trajectory can supply that first descent or a compatible one. The landing has to happen at the right time with useful **stored slide yaw**, vertical speed and camera. Matching just the direction of travel and speed is insufficient evidence.

## What inputs from entry achieve

The [JP controller replay](../instrumentation/fast-reset/relaunch_jp.py) uses the established PSS entry after castle setup, Kieran’s opening and the upper arch charge. It checkpoints only states reached by the current input history. The table counts distinct retained input plans in the main run. The speeds are measured peaks in this sample. They are not upper bounds.

| Landing | Plans | Peak at relaunch | Floor under first flight |
|---:|---:|---:|---:|
| 977 | 69 | +209.478 | 1427 |
| 984 | 1 | +202.535 | 1420 |
| 985 | 1 | +209.188 | 1420 |
| 1125 | 19 | +248.809 | 1653 |
| 1131 | 91 | +247.499 | 1653 |
| 1132 | 144 | +250.602 | 1653 |
| 1133 | 130 | +244.313 | 1653 |
| 1137 | 42 | +206.677 | 1653 |
| 1138 | 11 | +203.926 | 1653 |
| 1167 | 139 | +255.069 | 1653 |
| 1168 | 129 | +261.907 | 1653 |
| 1169 | 100 | +269.998 | 1653 |
| 1481 | 28 | +235.462 | 1653 |
| 1483 | 2 | +228.770 | 1653 |

Ten floors add to the previous 977, 984, 985 and 1169. Of 906 relaunches, 856 still let opposite stick inputs produce different airborne headings one update later. In 813 cases both choices still have more than +200. Of 71 launches over ordinary floors, 62 rebound on 1585 and land in grounded butt slide under the tested turn toward positive Z. The other nine end in knockback. Floor 985 remains the [demonstrated finish-room approach](../instrumentation/fast-reset/rebound1585.md).

All 835 departures above 1653 failed to regain a live floor during the three tested steering schedules. The 2,659 follow-ups after the initial airborne action, including B where tested, also found no recovery within 28 updates. A separate 10,400 ground inputs on 1133, 1481 and 1483 gave 8,909 fast relaunches, all over 1653. Those extra schedules are excluded from the table. These failures leave other inputs open.

**A real two-wall push on 1481.** Ten runs have 955 → 967 and one has 965 → 967. They move Mario about 186–189 horizontal units during the two corrections in quarter two. For the first pair, press B at poll 2076 with (−118, −23). Use relative angles +43748 through flight update 12, then +7903. Land at 2098 and use −8192 relative to stored slide yaw, raw (60, 108), at 2099. The reset gives +233.201, with opposite next inputs giving yaw −26685 and −25662. Both wall normals point broadly the same way, unlike T11. Mario needs a way back onto the course.

## What Rocq rules out

[Relaunch.v](../proofs/Relaunch.v) is imported by [MainTheorem](../proofs/MainTheorem.v). The checked statement covers JP and US static mesh data. It uses the strict Float32 ground departure test, comparing the current height with the queried floor height plus 100. Equality does not launch. The existing plane evaluation bounds and integer projections let us reject pairs conservatively without evaluating arbitrary game histories.

* If both selected floors are ordinary static triangles, both integer queries are in [−8192, 8192] on each axis and pass the triangle tests, the old Y is the old floor height and the quarter moves at most 200 on each horizontal integer coordinate, any successful drop must be in a list of **2,428 of 216,225 directed pairs**. The filter removes 213,797. It allows arbitrary prior history and any number of pushes within that net displacement.
* **204 last supports** have no possible ordinary destination under those hypotheses. The remaining 261 have at least one candidate. Examples of empty rows include 1481, 1509, 1510, 1783, 1785 and 1791. The two resets in the successful T11 replay leave over 1653. This explains how 1510 can launch despite its empty row.
* The displacement bound is independent of the +200 speed threshold. A larger displacement, an intervening support, a death plane, dynamic geometry or an old Y that differs from the floor height needs a separate check. The theorem does not certify controller reachability or arbitrary game execution.
* **250 triangles** meet the bounce normal threshold, normal Y at least 0.9848077297210693. The other 215 allow a descending airborne slide with an unused bounce to land directly under the ordinary action rule. The proof counts the static normals. The action transitions below are JP replays.

The map generator rechecks all 204 empty row IDs against the certified mesh indices and matches the pair count. Read its candidate rows as a necessary geometry test. The generated CSV and replays are outside the Rocq theorem.

## How broad was the location search?

The [static calculator](../instrumentation/fast-reset/relaunch_mesh.cpp) sampled 146,123 points on the 465 ordinary floors. At 112,063 points the initial floor selection, clearance and wall checks preserved the proposed position. It tried 128 base headings at speeds 205, 235, 273, 306, 330, 376 and 418 with a forward stick, plus extra cases on 1510. It models the four ground quarters with wall corrections, floor selection and ceiling clearance. It checks for the strict drop in each quarter. A missing floor is not counted as a drop.

Out of 100,455,552 trials, 100,230,395 had modeled speed above +200. The calculator found 25,466,822 departures including 8,309,239 over ordinary floors. These are many variations on the same areas, not distinct routes. A separate finish-room calculation is below.

The [JP local test](../instrumentation/fast-reset/relaunch_local.py) takes 5,834 retained calculator proposals plus one refinement on thin slope 1659. It supplies an airborne slide with timer 24 before contact. The game handles touchdown, action changes and takeoff. The short version starts 8 units above the intended floor with vertical speed −64. The longer version starts 59 units above it at −28 and requires a complete airborne update before the landing update. The state supplied near contact may be impossible to reach from earlier in the level.

| Supplied approach | Successful tests | Landing triangles |
|---|---:|---:|
| Bounce already used, one update to touchdown | 5,722 | 463 |
| Bounce already used, two updates to touchdown | 4,444 | 422 |
| Bounce unused, one update to touchdown | 2,592 | 215 |
| All three, counting each triangle once | 12,758 | 465 |

Of these, 4,842 launches on 183 triangles had a live floor underneath immediately. Another 1,342 launches on 244 triangles started over a death plane and regained a live floor query in a slide within three neutral updates. The two sets overlap by triangle. Their union covers 321. The other 144 have a relaunch example but no such short recovery in this sample.

## Which wall overlaps let Mario land again?

The JP log has to show two different walls in the same movement quarter. The first correction must end exactly where the second begins, including height. This distinguishes two pushes in the same check from unrelated contacts during one movement. We recorded **166 ordered pairs** in the main controller and local samples combined. Of those, 60 have a horizontal normal dot product below −0.9. This is a way to find walls facing nearly opposite directions. It does not establish that a pair behaves like T11. Pairs need not cause the departure by themselves.

The [longer JP follow-up](../instrumentation/fast-reset/relaunch_flights.py) reproduces all 1,390 prepared departures with paired pushes, including exact exit position, speed and yaw. Each gets four continuations for up to 65 updates or the first action change. We tested neutral, opposed turns, and turning toward positive Z. Of 5,560 runs, 421 reached grounded butt slide on ordinary floors and 413 landed above +200. We then tried 16 inputs relative to stored slide yaw on the next update. **153 of those 413** could immediately relaunch above +200 again, from 13 different second landing floors. All of the fastest retained second departures start over a death plane.

Eleven of the 60 nearly opposed pairs led to a real slide landing above +200. Eight also produced a second fast launch. Each row lists all high-speed second landings for that pair and the subset with a demonstrated second reset. One trajectory may use several pairs.

| Wall pair | Grounded again above +200 | Relaunched above +200 |
|---|---|---|
| 1729/1731 | 1169 | 1169 |
| 903/1034 | 1032 | 1032 |
| 903/1035 | 1028 | 1028 |
| 904/1035 | 1028, 1505 | 1028 |
| 912/1019 | 1478 | None found |
| 928/1060 | 1439 | None found |
| 933/1065 | 977, 985 | 977, 985 |
| 952/1148 | 1448, 1454 | None found |
| 957/1156 | 1154, 1460 | 1154 |
| 959/1204 | 1472 | 1472 |
| 960/1204 | 1472 | 1472 |

The four-wall correction from 1234 through 1727 → 1729 → 1731 → 1740 is worth separating from the short returns. Its first launch is +307.531 over 1652. A left turn lands 25 updates later on 1169 at +273.815, then the immediate relaunch reaches +272.210. This is a supplied approach. Reaching 1169 from the arch does not establish entry to this earlier 1234 setup.

The general grid includes 14 T11 departures across 1500, 1503, 1504, 1509, 1510 and 1511. The longer test reaches 1032 from 1510. The separate successful finish reaches **1033** using different inputs. A miss with four canned follow-ups cannot rule out a different stick sequence.

## The finish room has an important exception

The [room calculator](../instrumentation/fast-reset/relaunch_mesh_room.cpp) checked 55,030,110 trials on 1783, 1785 and 1791, from Z ≥ 4880, using 129 angles and 58 speeds. None of 6,641,565 trials in the 205–230 group launched. The first sampled incoming speeds that worked were 303, 303 and 291 respectively. These are sample results, not exact thresholds.

All 647,073 modeled departures leave over a death plane. The model finds a live floor contact within five neutral updates in every case, 127,422 before Z 5770. On one matched JP test Mario lands on 1783 at (−6182.251, −4587, 5080.249), speed +303, yaw +256. At the fourth quarter he is over 1653 at Z 5371.213 with +296.940. The platform top is 103 units above his Y and outside the 78-unit upward floor search. He passes **under** it. By update three he has an ordinary floor, 1796, below him while still airborne. This neither puts him on top nor breaks the box.

## How to repeat the checks

From the PSS project directory use the existing Ubuntu proof pipeline.

```bash
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Relaunch relaunch_checked
```

The audit passed with 122 of 122 modules integrated and only the allowed foundations in the two assumption checks. It checks the local theorem and its integration. It does not verify the calculator, the emulator or a complete game route.

Use the workspace root for these calculator commands in Ubuntu-24.04. They use the existing corner-study data and arch-launch table.

```bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
f="$p/instrumentation/fast-reset"
for n in relaunch_mesh relaunch_mesh_room relaunch_jp; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$f/$n.cpp" -o "$p/build/$n"
done
cd build/pss-tyler/corner-study
d="../../../$p/build"
export OMP_NUM_THREADS=3
"$d/relaunch_mesh" "$d/relaunch_mesh" 4
"$d/relaunch_mesh_room" "$d/relaunch_mesh_room"
"$d/relaunch_jp" ../rory890/arch-launches 1600 > "$d/relaunch_jp.txt"
"$d/relaunch_jp" ../rory890/arch-launches 2600 extra > "$d/relaunch_jp_ext.txt"
```

From the Windows workspace root the JP replay uses the existing Wafel runtime. The short controller check and separate T11 comparison can run without regenerating the calculator tables.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$f = "$p/instrumentation/fast-reset"
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$m = 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$f/relaunch_jp.py" $m --examples
& $jp -B "$f/relaunch_t11.py"
& $jp -B "$f/relaunch_jp.py" $m --follow
& $jp -B "$f/relaunch_local.py" $m "$p/build/relaunch_mesh.csv" "$p/build/relaunch_local.csv"
& $jp -B "$f/relaunch_flights.py" $m
python -B "$p/docs/relaunch_atlas.py"
```

The CSV index stores the fastest main controller plan on each confirmed floor and one prepared example on every floor. The landing table contains the initial state for each of the 413 high-speed returns. Its row number starts at one in the local results. The second launch columns give the fastest tested choice, with zero meaning none of the 16 tested sticks worked. Use the actual positions, stored angles and camera from the replay scripts when checking a continuation. The census covers all static landing triangles at the stated resolution. There is no exhaustive enumeration of points, speeds, wall sequences, controller histories or dynamic objects.
