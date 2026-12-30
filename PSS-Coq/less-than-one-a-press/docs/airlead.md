# What could get Mario into the last air movement before 1541 or 1220?

**We have three more JP pickups after a supplied first rebound. We have no controller-only entry into any of them.** The first bounce can be on 1599, 1602 or 1606 as well as the original 1601. The floor-982 return can skip both groups of turns, but every fast positive departure in the survey starts too low for this particular flight.

## The landing has some give

In the [three original examples](aim-boxes.md), Mario reaches update −2 at Y −1908.5018310546875. On update −1 he moves down 18.75 units each quarter. His feet need to stay above the road on quarter one and meet it on quarter two. Once he lands, the game replaces his Y with the floor height.

Keep the original X/Z, airborne butt slide with the bounce spent, +292.61474609375 speed, −75 vertical velocity and the same final steering input. The calculator gives the following inclusive binary32 ranges. They assume the observed wall and floor queries.

| Landing | Facing at −2 | Y at −2, lowest | Y at −2, highest |
| --- | ---: | ---: | ---: |
| 1541, even yaw | −23728 | −1919.0660400390625 | −1904.8060302734375 |
| 1220 | −23727 | −1919.0660400390625 | −1904.8060302734375 |
| 1541, close to the 982 pass | −23721 | −1919.165771484375 | −1904.8060302734375 |

The lower endpoint is the first representable value strictly above the quarter-one floor plus 18.75. The upper endpoint is the quarter-two floor plus 37.5. [AirLead.v](../proofs/AirLead.v) checks both JP and US floor lookups at the three approaches and the vertical crossing inequalities for every finite binary32 Y in the shared interior **[−1919, −1905]**. The exact endpoints outside that interior come from the calculation. These claims assume ordinary uninterrupted quarters and the same support selection.

## The clock and the height

The [inverse calculator](../instrumentation/fast-reset/airlead.cpp) allows X [1588, 1593], Y [−1920, −1904], Z [−2696, −2694], the original speed and any facing from −23728 through −23721. It reverses the last four air movements, allowing independent speed and steering bounds, plus possible static wall pushes. At the poll four movements before the target it gives the outward-rounded enclosure X [2419, 2552], Y [−1661, −1603], Z [−2008, −1860]. This lies in the [gap checked by Rocq](late-1541.md).

There are two ways to fail here. If the clock is too old, Mario switches to freefall above that gap. If he starts too low, he cannot have spent his first bounce and accelerated back down to −75 at the target.

* **Clock.** Rocq uses the generated JP and US terrain, the accepted floor test and the rounded 500-unit gap comparison. Given a poll in that enclosure, an uninterrupted airborne butt slide with no timer wrap must reach the target by update 33. The poll increments the timer before testing it.
* **Gravity.** Let j count movements through the first contact, and n count later full air movements. With zero initial lift the rebound speed is min(2j, 37.5). Reaching −75 by j + n ≤ 33 leaves **65 timing pairs**. The first rebound must happen by update 9, with at least 20 full movements after it.
* **Minimum height.** The rounded post-bounce quarters require the first rebound above Y −1277. Even granting up to 80 units of snap at that first contact, the ordinary departure must be **above −1358**. For the exact original Y those bounds improve to above −1266 and above −1347 respectively. The result applies to the departure that starts this particular airborne action. It does not exclude an earlier climb or a later reset.

The [capstone](../proofs/MainTheorem.v) includes these conditional results and checks the five individual rebound heights below against the generated JP and US triangles, the normal test and binary32 vertical replay. The inverse horizontal enclosures, completeness of the candidate enumeration and controller histories remain outside Rocq. The selected audit passed with 172 of 172 modules connected and six allowed foundations on both checked statements.

## What happens if we insist on the original Y?

Five integer floor queries remain in the calculator. Each integer X/Z pair represents the entire positive unit square beginning at that pair, with the indicated floor height. A covering triangle alone does not guarantee the game will select it.

| Floor | Integer X, Z | Rebound Y | j | n | Result under ordinary movement |
| --- | --- | ---: | ---: | ---: | --- |
| 1599 | 5371, 5860 | −288.501831 | 1 | 32 | 53 of 129 heading bins survive flight. No supported entry. |
| 1601 | 4573, 5935 | −403.501831 | 2 | 31 | 52 of 125 survive, including the original supplied example. No supported entry. |
| 1615 | 3104, 6592 | −594.501831 | 3 | 29 | 0 of 117 survive flight. |
| 1619 | 2720, 5790 | −711.501831 | 4 | 28 | 0 of 113 survive flight. |
| 1615 | 3073, 6116 | −636.501831 | 4 | 29 | 0 of 117 survive flight. |

The [flight check](../instrumentation/fast-reset/airleadcone.cpp) groups initial headings in bins at most 256 units wide. It intersects the forward displacement with the backward reachable intervals at each wall check. It also bounds progress along 0.375 X − Z, or X − Z on 1619, using the [speed and steering inequality](../proofs/Rebound14.v). This prevents borrowing a helpful wall push from a position that cannot subsequently reach the target. It grants optional wall corrections and independent velocity choices. An empty intersection excludes the bin within this model. A surviving bin only merits another test.

The [earlier entry check](../instrumentation/fast-reset/airleadentry.cpp) tries all four contact quarters in the 105 surviving bins. Among the 420 cases, 29 force an earlier contact, 255 fail to clear the required 100-unit drop, and 136 lack a preceding support. The last ground quarter can move up to 100 units on each axis plus wall corrections. We allow the preceding support to be within one unit of the launch height. This excludes the ordinary supported approach to this exact target in the calculator. A different action, an unsupported start, a canceled quarter or a vertical correction can invalidate the premises.

## Widening the landing window

The [cuboid table](../instrumentation/fast-reset/airlead_regions.csv) records both searches. The upper X and Z limits are exclusive. The Y values bound the surface heights. Each row can contain holes. Timing is part of the row and a query can recur in different rows.

The wider interval gives 1,021,922 floor-query and timing combinations in 51 groups. The forward and backward flight test eliminates 32 whole groups. The remaining 19 cover at most 465,250 combinations on **1597, 1599, 1601, 1602, 1606, 1612, 1614, 1615 and 1619**. These are outer bounds. The [consistency check](../instrumentation/fast-reset/airlead_regions.py) confirms that all 4,414 forward examples are still inside the retained boxes and heading bins.

In [33,624,576 trials with two stick directions](../instrumentation/fast-reset/airsticks.md) the calculator produced 4,385 distinct supplied rebound states with successful continuations to 1585. All 17,540 possible earlier contact quarters failed the supported-entry screen. Of these, 5,242 would land too early, 7,291 fail the drop test and 5,007 fail the prior support test. This covers those specific states and leaves the wider regions open.

### JP replay from three other rebounds

Each replay begins with Kieran’s fast44 opening for context, followed by a single supplied state immediately after the indicated rebound. The [saved controller inputs](../instrumentation/fast-reset/airlead_jp.csv) then run with inherited A. The [JP Wafel check](../instrumentation/fast-reset/airlead_jp.py) verifies the exact horizontal state at −2, the landing on 1541, immediate departure, exact rebound on 1585 and the events for the star spawned by the box.

| Supplied rebound | j | Speed | Facing | Y at −2 | Box star |
| --- | ---: | ---: | ---: | ---: | --- |
| 1599 | 1 | +324.912628 | −25813 | −1918.280518 | Collected |
| 1602 | 1 | +363.042755 | +32751 | −1912.764282 | Collected |
| 1606 | 2 | +357.806702 | +29556 | −1904.911865 | Collected |

All three reach X 1592.407104 and Z −2694.607910 with facing −23728. The differing stored slide yaws work with different controller inputs. All three then land at exactly (1476.914429, −1942.306030, −2783.322266). Z on update 66 breaks the box at 70, its star appears at 79 and pickup registers at 182. The first bounce is still supplied on these three lines. Only inherited A was checked for these endings.

## Can the lower charge feed this flight?

The [six-bank calculator search](../instrumentation/fast-reset/beforepair982.md) varied the approach before 1194 and 1188, including paths that missed both. It projected 15,254,833 starts. Among 44,386,393 fast positive ground visits in the survey window, none had a heading within 1,024 units of −23725. Granting immediate access to a fresh slide gave zero first-movement launches in 25,301,157 sampled choices.

The highest of the 1,233,412 positive drops at ≥291.264 in the survey was Y −1938.015747. Compared with the proven −1358 departure bound, **even that drop starts more than 580 units too low** to begin the one-bounce flight. This is a comparison with a finite search. It does not bound every possible return from 982.

[JP controller replays](../instrumentation/fast-reset/beforepads.md) matched all 41 selected observations with inherited A and 40 with A released. These use 28 distinct histories. One route through 1140 → 1000 → 1015 → 1199 → 1192 → 1042 → 1187 reached floor 1513 at +295.784, yaw −9043, in deceleration. A second through 1140 → 1002 → 1015 → 1199 → 1192 bypassed both groups but arrived facing +1481. Neither yielded the incoming flight. The 13,350 short controller variations per A history on seven lines include camera changes, kicks, braking and neutral controls. No fast visit in the checked region had the required heading or slide action.

**Follow-up.** The [full-region support check](supported-1597.md) now excludes 18 of the 19 groups in the ordinary model. The one demonstrated entry is an uphill slide over the inner edge of 1597. It has no known continuation to the box or controller history from entry. For 982, require a way to gain height or reset into a different trajectory before spending more trials on the final reflection.

## Reproduction

From the PSS project in Ubuntu-24.04 use the existing local static geometry.

```sh
p=$PWD
for name in airlead airleadcone airleadentry; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "instrumentation/fast-reset/$name.cpp" -o "build/$name"
done
(
  cd ../../../build/pss-tyler/corner-study
  "$p/build/airlead" > "$p/build/airlead.log"
  "$p/build/airlead" -1919.165771484375 -1904.8060302734375 > "$p/build/airlead-wide.log"
  "$p/build/airleadcone" "$p/build/airlead.log" > "$p/build/aircone.log"
  "$p/build/airleadcone" "$p/build/airlead-wide.log" -1919.165771484375 -1904.8060302734375 > "$p/build/aircone-wide.log"
  "$p/build/airleadentry" "$p/build/aircone.log" > "$p/build/airjoin.log"
)
```

Run the [stick search](../instrumentation/fast-reset/airsticks.md) before the following comparison.

```sh
python3 -B instrumentation/fast-reset/airlead_regions.py >build/airlead_regions.csv
cmp build/airlead_regions.csv instrumentation/fast-reset/airlead_regions.csv
```

The [982 scan](../instrumentation/fast-reset/beforepair982.md) and [controller variations](../instrumentation/fast-reset/beforepads.md) have separate replay commands. For the three supplied-start comparisons, from the Windows workspace with the existing Wafel runtime run

```powershell
$base = 'reference-sm64-wmotr-abc-proof'
$src = "$base/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$py = "$base/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $py -B "$src/airlead_jp.py"
```

From the PSS project in Ubuntu with the repository proof pipeline run

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.AirLead air_lead_checked
```
