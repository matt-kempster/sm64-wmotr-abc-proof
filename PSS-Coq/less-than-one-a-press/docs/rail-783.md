# Can Mario grab rail 981 before wall 1067?

**We reached the same spot on two different slides. Both stay on the road.** The shortest route to the charging rail may be 303 updates earlier, at wall 784. There the ledge check can find floor 982 directly if Mario has already entered a suitable freefall. We have yet to produce either grab through controller inputs.

The [two-wall follow-up](ledge-flight.md) checks the other seven rails as well. It separates the actual slide from the conditional freefall equations and works back through both previous wall checks.

## What changed in the playthrough

The [JP replay](../instrumentation/fast-reset/rail783.py) uses Kieran’s opening and the established setup outside PSS. Inside PSS it uses only the controller. A stays held across entry. The rollout breaks the box on sample 4245 and the same child star remains active through both climbs. These are JP game-model replays, with no new hardware or emulator confirmation.

On the new line, walk one more update with stick (72, 30) on 4447. Press B on 4448 for the jump kick. Mario faces +16611 on landing instead of +16099, so he slides on his stomach. He turns back to +16099 on 4459. This lets him keep the original uphill wall movement with a different action. The [input changes](../instrumentation/fast-reset/rail783_pads.csv) run through 4620. The replay then reuses the earlier climb five polls later, except for a short timing adjustment at 6281–6300.

| Event | Butt slide | Stomach slide |
| --- | ---: | ---: |
| Reach 1389 beside 784 | 6380 | 6385 |
| Reach 1409 | 6550 | 6555 |
| Last update against 783 alone | 6698 | 6703 |
| First contact with 1067 | 6699 | 6704 |
| Peak on 1412, Y −3940.995850 | 6704 | 6709 |

At the [last update against 783](../instrumentation/fast-reset/rail783_trace.csv) the two positions differ by 1/2048 in Z. Both give the same road lookup at integer X −5872, Z −2607, Y −3942.379639. Their facing is +24291, forward speed +2.815434 and vertical speed zero. **Clearance is exactly zero.** Even a rail high enough to grab is no help when the air step would land on the road first.

The action matters because an ordinary ground exit from stomach slide sets freefall. The equivalent butt-slide exit sets airborne butt slide, whose air step skips ledges. On these runs the slide flag stays set, blocking the stomach-slide rollout with B. In freefall a fresh B or Z takes a different action before the ledge check. Level vertical speed is allowed for a grab.

## Controller checks

At each of 319 polls per line we branched from the previous recorded state. We kept the stick, tried every combination of B, Z and C-up with A held or released, and omitted the unchanged input. All 9,570 single changes matched the recorded action, floor, final wall, position, velocity, speed, facing and slide values. Each release ended its own test. No branch pressed A again.

Each row below is a fresh sweep of all 65,536 raw stick pairs with inherited A and no other buttons. The two updates were varied separately. All 262,144 outcomes were still on 1409 in the original slide, with zero clearance and zero vertical speed.

| Update | Final wall 783 | Final wall 1067 | Final wall pointer empty |
| --- | ---: | ---: | ---: |
| Butt 6698 | 7,010 | 0 | 58,526 |
| Butt 6699 | 0 | 33,331 | 32,205 |
| Stomach 6703 | 7,010 | 0 | 58,526 |
| Stomach 6704 | 0 | 32,077 | 33,459 |

The final wall field can be empty after an earlier push. These counts do not classify whole histories.

## What the proof excludes

[RailApproach.v](../proofs/RailApproach.v) uses both generated maps and connects to the PSS main theorem. It also checks the slide and freefall call arguments and the input guard in the generated actions. These syntax checks do not execute an entire frame.

* **A hole in the bend.** For every one of the 79,135 integer floor queries in X −5940 through −5846 and Z −2610 through −1778, triangles 1389, 1404 and 1409 together give coverage. With the incoming heights below, at least one such floor passes the game’s height test. Every admitted static floor of equal or greater list priority is a slide slope with −4227927 ≤ 1000 Y + 109 Z ≤ −4224675. This includes binary32 error. The road varies by at most 93.940 vertically over the entire rectangle.
* **Ordinary takeoff there.** For a finite incoming height with −4227927 ≤ 1000 Y + 109 Z_old ≤ −4220000, the previous Z in that strip, and at most 600 units toward negative Z per corrected quarter, the rounded test Y > floor + 100 fails. A preceding road height fits the incoming band. This uses post-correction queries, so it allows wall pushes and changes of direction. Applying this to live play requires the static lists to be installed and queried with the stated priority, with no special floor replacement. It does not constrain quarters that leave the strip.
* **Granting freefall at road level on 1409.** The proof tightens the height error on this triangle to 0.008. With both cells on 1409 inside the strip and no upward displacement, the road intercepts Mario if 1767 ΔX − 9393 ΔZ ≥ 1400, with changes measured in integer query coordinates. Moving a cell east or uphill while holding the other axis fixed suffices. Even downhill, a first quarter dropping at least 0.99 is too much if the corrected query moves at most six cells west and six downhill.
* **One earlier ordinary flight.** Start at or below −4033 and Z ≥ −1778. Grant two units of height error, at most 32 units per update toward negative Z plus two overall, integer initial lift from 0 to 30, gravity four and terminal speed −75. Allow the higher of both endpoint heights for the last update. Without a rebound or extra lift, the flight is below the road for every target in the band at Z −2610 through −2261. With lift at most 25 this extends to −2193. The earlier part of the wall near 784 is outside that flight exclusion.

## What would fit if freefall were available?

The [quarter-step calculator](../instrumentation/fast-reset/rail783.cpp) keeps the observed position, facing and forward speed and asks what freefall steering would do. It tests the lower wall, absence of an upper hit, push direction, floor clearance and the ledge-height comparison. It does not establish the air action, ceiling clearance, complete floor-list traversal or a completed climb.

At sample 6703, raw stick (84, −33) produces a full-magnitude relative yaw in the −25616 trig bin on the following poll. During freefall this would send Mario **downhill into 783**, with horizontal velocity (+5.300, +3.703). Moving downhill lowers the road under him. With level vertical speed that leaves 0.111084 clearance. In the actual slide the same stick leads to 1067.

For a faster descent we varied the initial height above that sample in 1/256 increments from 0 through 8. Each row has 803 consecutive passing values. These are sampled bounds for that direction, with the freefall action supplied to the calculation.

| Vertical velocity | Lowest initial clearance | Highest initial clearance |
| ---: | ---: | ---: |
| −4 | 0.890625 | 4.023438 |
| −8 | 1.890625 | 5.023438 |
| −12 | 2.890625 | 6.023438 |
| −16 | 3.890625 | 7.023438 |

The [full-direction table](../instrumentation/fast-reset/rail783_quarters.csv) covers eight recorded positions, six vertical speeds and 4,096 full-magnitude direction bins each. Among 196,608 cases starting exactly at road height, 26,881 passed the geometric checks. All would still be over 981 after a 14-unit inward climb translation. None passed at vertical speed −1, −2 or −4. Directions are calculator bins, not a count of accessible sticks or successful grabs.

## Why look earlier at 784?

We also probed one point per unit along the rail, half a unit into wall contact with feet about one unit above the road. The 832 tests used Z = index − 0.5. Two gave no qualifying grab. The table shows the remaining 830. The last column projects the 14-unit movement at the end of a climb, assuming Mario keeps the grab position and facing until then.

| Z indices | Wall | Road | Ledge | Floor after translation |
| --- | --- | --- | --- | --- |
| −1780 through −1852 | 784 | 1389 | 982 | 982 |
| −1853 through −1865 | 784 | 1404 | 982 | 982 |
| −1866 through −1976 | 784 | 1404 | 981 | 982 |
| −1977 through −2030 | 784 | 1404 | 981 | 981 |
| −2031 through −2192 | 783 | 1404 | 981 | 981 |
| −2193 through −2607 | 783 | 1409 | 981 | 981 |
| −2608 through −2609 | 783 | 1409 | 981 | 983 |

**The original target was sample 6400 of the stomach slide.** The controller reaches (−5893.846, −4028.622, −1820.446) at +2.729463 facing +16099. Stick (70, 0) on 6401 selects exactly −16384 relative yaw at full magnitude. In the real replay Mario keeps sliding. In freefall at vertical speed −1 the same direction would give 0.134033 road clearance, grab floor 982 directly at Y −3926.698 and finish the climb over 982. Level and −0.5 also pass. The ordinary grounded drop is excluded here too. The [follow-up at the seam](seam-770.md) rules out a simple drop across the straight and a level or descending flight from it into the nearby grab under the stated conditions. Even a successful climb would still need to connect to the charge and return to the exposed star.

## Reproduce

From the PSS project directory in PowerShell, using the local JP setup from the [uphill report](uphill.md#reproduce), run the following.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B instrumentation/fast-reset/rail783.py ../../../build/pss-tyler/into1044/fast44.m64 --buttons --grid
```

For the calculator use Ubuntu-24.04. The segment and vertical results go to standard error.

```bash
g++ -std=c++17 -O2 -ffp-contract=off -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/rail783.cpp -o build/rail783
project="$PWD"
(cd ../../../build/pss-tyler/corner-study && \
  "$project/build/rail783" "$project/instrumentation/fast-reset/rail783_trace.csv") > build/rail783.csv
diff -u instrumentation/fast-reset/rail783_quarters.csv build/rail783.csv
```

The selected audit passed with Coq 8.16.1 and CompCert 3.15. It connected 195 of 195 modules. The main theorem used six allowed foundations, and each selected local result used four. To repeat it, use Ubuntu and the project pipeline.

```bash
OCAMLRUNPARAM=o=35 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RailApproach rail_approach_checked \
  PSS.Proofs.ClimbLedge climb_ledge_checked
```
