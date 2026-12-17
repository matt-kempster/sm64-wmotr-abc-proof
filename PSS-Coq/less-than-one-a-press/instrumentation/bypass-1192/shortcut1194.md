# Can an earlier approach make 1194 → 1038 → 1189 work?

**The turns are reachable with controller input. The turn on 1038 sends Mario the wrong way for the short, low-speed finish.** Changing only the approach to 1204 cannot fix that geometric conflict while the two legs obey the bounds below. A different exit through 1190 works at much higher speed from a supplied start. The connection from floor 982 remains open.

nim found T11. Kieran made the reference recordings. Controller tests start with the existing castle approach, use the ordinary window warp and never press A in PSS. The supplied-motion tests below are separate experiments. In particular, two points less than a unit apart can have quite different useful speeds.

## What the controller reaches

The [controller log and raw sticks](../fast-reset/into-1194.md) give two routes that avoid turning on 1204. Both work with inherited A and separately with A up.

| Approach to 1194 | Speed and yaw after 1189 | Outcome |
| --- | --- | --- |
| 1140 → 1000 | +285.218079, −6962 | Exact approach yaw −6858 after 1000. Reproduces the prepared headings through all three turns. Arrives on 3702, 31 updates later than the prepared example. |
| 1128 → 1209 → 1054 | +294.883850, −6514 | Fastest positive three-turn exit in the controller batches. Turns next on 1045. |
| Another 1140 → 1000 | +284.483765, −6888 | Only 0.179 from row 6249's XZ on 1189. |

At the original sample 3654 the [raw stick and button tests](early1194.md#can-controller-inputs-supply-the-first-turn) preserve the first-person request and deceleration. A different C-up stick on 3607 gives −333.557129 at yaw −6816 on 3654, but via 1061 and 2926.638 units away.

## Why the earlier speed comparison was misleading

- [Row 6249 on 3690](road-west.md) reaches (1889.306641, −5819.151855) at +297.557129, yaw −5792. Supplying +312.692230 and yaw −14033 gives a pickup.
- [The earlier −6858 test](early1194.md#a-conditional-minimum-from-the-older-6858-shortcut) reaches (1889.022583, −5819.633301) at +316.557129, yaw −6962. At this point, 0.559 units away, merely supplying −14033 takes Mario past the required last footing. In the uninterrupted binary32 screen, the first surviving launch above +305.95 is +335.088196. JP confirms pickup at +338.088196 leaving 1189, yaw −14064. This **21.531067** speed deficit is local to that straight crossing. It is a Python calculation outside Rocq.
- [Changing the two headings](early1194.md) at 3654 and 3672 instead preserves all the original speeds. The first example uses −6650, then replaces −7170 by −14352. Mario leaves 1189 at +315.557129 and T11 at +311.557129. The box's child is collected on 3849. All 160 supplied pairs collected with A held and all 160 A-up counterparts landed but missed. Neither heading change has been obtained by controller there.

## What Rocq establishes

[Shortcut1194.v](../../proofs/Shortcut1194.v) feeds [the PSS capstone](../../proofs/MainTheorem.v). The proof uses the generated JP and US collision data, arctangent and sine tables and the ordinary turn and direct floor-1510 quarter calculations used by [EastTurn](../../proofs/EastTurn.v), [SecondTurn](../../proofs/SecondTurn.v) and [T11Ground](../../proofs/T11Ground.v). It does not execute the whole game. It leaves contact selection, action history and the net correction bounds explicit.

**1. Exact requested heading.** The wall yaws are −1297, +27556 and −10825. An ordinary turn replaces facing by twice the wall yaw minus the previous facing, wrapped to signed 16 bits. For an exit yaw h from −14592 through −13984 the necessary incoming yaws on 1194, 1038 and 1189 are −13820 − h, 11226 + h and −21650 − h. Thus −14033 requires **+213 → −2807 → −7617 → −14033**. All three angle tests pass. Starting instead at −6858 necessarily gives **−6858 → +4264 → −14688 → −6962**. The issue survives choosing an even yaw in the working range.

**2. Position at the turn.** Take a point (x,z) after 1038 with x ≤ 1041 and z + 0.8(x − 1041) ≤ −5644. Write the displacement to 1189 as travel of any nonnegative length along the negative-speed table direction plus (u,v). These corrections include all rounding and pushes. For h in that same range, reaching X ≥ 1888 and Z ≥ −5820 requires **v + (47/43)u > 749**. This measures displacement along a weighted combination of X and Z. In particular a straight path along that direction in the XZ plane cannot reach the working part of 1189. The table lookup uses the actual incoming yaw, including its low four bits before binning.

**3. Other positive westward and downhill exits.** A separate result uses any facing h from −16384 through −1 after the final reflection and a direct 1510 launch at forward speed in [0,323]. Use the project's finite position and velocity ranges, the actual rounded products, last quarter starting X ≥ 993 and Z ≤ −5614, and the necessary raw X and 903 plane tests. Then h ≤ −12417. The proof obtains a slope of at least 0.8 toward decreasing Z per eastward X before the turn directly from the incoming sine and cosine. This removes the need to assume that slope.

From z + 0.8(x − 1041) ≤ −5644, take the turn at (X,Z) with Z ≤ −6168 + (227/134)(X − 1683). Allow **v + 0.8u ≤ 128** on the first leg. From the turn to the start of the final quarter, write displacement as a nonnegative multiple of the final velocity plus (w,y). Then **y + 0.4w > 135**. In particular a budget of 128 on each leg fails. Larger corrections, a different heading between contacts, other ground triangles, airborne transitions and higher speeds remain outside this conclusion. The 323 cutoff is a hypothesis on the launch. The maximum across PSS remains open.

## A much faster return through 1190

The [static screen](shortcut1194.cpp) grants a start on the radius-50 offset line of 1038. It does not require that a push there can actually end at that point. Test integer X from 656 to 1041 with the floor query at Y = −2180. Try each aligned 16-unit heading bin from −16384 to −9217 for the **outgoing** direction on 1189 or 1190. The first and last values of each bin cover the two incoming bins under the inverse reflection. Use negative speed on 1038. Stop at the next turn or exit from the ground model within ten updates. After a turn on 1189 or 1190, follow up to eight more updates until another turn or departure. Count a pair on successive 903 then 1034 or 1038 contacts in one upper movement query.

| Starting speed magnitude, spacing 2 | Trials | Turns on 1190 | Nearest XZ to 6249 | Airborne pairs |
| --- | ---: | ---: | ---: | ---: |
| 310.557129 through 324.557129 | 2,766,848 | 654,970 | 132.994 | 0 |
| 326.557129 through 380.557129 | 9,683,968 | 2,193,382 | 107.196 | 4 |

Use fractional part 0.55712890625 throughout. No next turn in these trials was on 1189. None of the 1190 exits had yaw in [−14592,−13984]. Every 1190 departure met the upper wall-line bound from the proof. The largest observed first-leg projection v + 0.8u was below 8.03. Here t is the sum of each quarter's nominal speed magnitude times its floor grade divided by four. These measurements describe the tested positions only.

### A pickup after landing on 1032

The [JP verifier and stick list](shortcut1194.py) take row 6249 through sample 3668. Supply the position on 1510, floor and height, speed **−360.55712890625** and facing once. Keep the camera, action and slide state. After that there are only controller inputs. The four starts turn on **1190** at +357.557129, then at +354.557129 receive 1038, 903 and 1038 pushes on the launch update. They land on 1032 after two neutral air updates.

| X after supplied placement | Z | Facing | Exit yaw | Pickup sample with inherited A |
| ---: | ---: | ---: | ---: | --- |
| 1032 | −5649.67383 | −10801 | −10849 | 3846 |
| 1035 | −5648.03516 | −10785 | −10865 | 3849 |
| 1038 | −5646.39746 | −10769 | −10881 | Miss |
| 1041 | −5644.75977 | −10753 | −10897 | Miss |

The first run lands at +351.857117. The first slide leaves the edge at +340.932800, and Mario bounces on 1585 at +288.871582 with vertical speed +37.5 at 3713. The inputs turn him back toward the box and use Z on 3732. Both successes break the box at 3734 and spawn the star at 3743. Pickup checks the box parent and the child actually used. All four A-up comparisons land and miss with the same sticks.

**Speed budget.** Even the [fast −376.783966 departure](../fast-reset/README.md) at Z = 3817.372 could afford only 16 complete updates losing one speed unit each before dropping below 360.557129 in magnitude. Granting the whole horizontal velocity along negative Z yields less than 5893 units of motion. Reaching either useful start takes more than 9465 in Z alone. Over 3572 additional units would be needed from pushes or departures from these motion assumptions. This budget comparison applies only to the specified return.

### Even yaw and the approach from 1194

The [refinement](shortcut1194-prior.cpp) tries X = 1024 to 1041 by 1/32 on that same offset line, starting magnitudes 359 to 362 by 1/64 and facings −10912 through −10656 by 16. Require two updates without a turn, then 1190, then an airborne pair in up to three updates before another turn. There were 9470 pairs in 1,788,145 trials. The JP verifier tests five of these at −359. The same sticks as above with a single adjustment on the fourth update after the pair, (−60, −70), give four more pickups.

| Starting X | Facing leaving the supplied point | Actual exit on 1190 | Launch | Held result |
| --- | ---: | ---: | ---: | --- |
| 1033.9375 or 1033.96875 | −10784 | +356, −10866 | +353 | Pickup on 3846 |
| 1036.96875 or 1037 | −10768 | +356, −10882 | +353 | Pickup on 3846 |
| 1040 | −10752 | +356, −10898 | +353 | Miss |

All five land on 1032 with either A history. All five A-up tests miss. Even yaw is compatible with a route that starts at yaw zero and uses ordinary turns, but the speed budget still gives at most 17 updates at unit loss from the same mouth departure.

The same program also grants an **earlier start** on the radius-50 offset line of 1194. Try speed 350 through 375 by 1/16 and facing a in bins starting at 0 through 800 by 16, with offsets 0, 9, 10 and 15. These sample both turning bin boundaries. For each, center the upper X at 993 minus three nominal updates of X motion and sample westward through 60 units by 0.5. Of 9,898,284 trials, 8,296,068 turned on 1038 on the third update and on 1190 three updates later. None gave the pair with a drop over the next three updates before a further turn. The scan neither derives the starting states from controller input nor excludes other timings.

## Where to look next

The [1041 approach](alternate1194.md) supports the right shape of return at much lower speed. Supplying motion and floor one update before 1044 leads to 1186 → 1041 → 1189, T11 at +308.895996 and pickup on 3867. The reverse check finds a drop from 1181 onto 1517 exceeding 104.89 across all 702 screened X = 1700 starts. Test whether the forced airborne update can lead to a landing with useful motion before 1044, or find a different entry to 1041. For the 1194 line, prioritize an action change or additional contact that provides a genuine second heading change. Matching the three wall names more closely will not by itself supply the turn.

## Reproduction

Use the [guide variables](../../docs/guide.md), the local JP replay setup and the [static surface table](../late-1042/search/README.md). From the workspace root in PowerShell run

```powershell
& $python -B "$pss/instrumentation/bypass-1192/shortcut1194.py" build/pss-tyler/into1044/fast44.m64
```

In Ubuntu-24.04 from the workspace root run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
out=build/pss-tyler/shortcut1194
mkdir -p "$out"
for name in shortcut1194 shortcut1194-prior; do
  g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
      "$study/$name.cpp" -o "$out/$name"
  (cd build/pss-tyler/corner-study && "../shortcut1194/$name")
done
```

In Ubuntu from the PSS proof directory run

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Shortcut1194 shortcut1194_checked
```

The full audit passed with all 42 proof modules connected, six allowed foundations for the capstone and four for this result. The static screens, the budget estimate above and JP replays are separate from the formal statement.
