# Where the fast approaches can join the T11 route

**Aimed walking solves the speed requirement at the chute. The next obstacle is the turn on 1014.** It cannot give the five ordinary reflections leading to any of the sixteen working headings at the exact 1189 position. A different controller line now reaches a point on 1190 where a prepared finish needs a 5.50° change in facing. The speed cost there is higher. The controller-only pickup remains open.

nim identified T11. Kieran made the reference movies. The JP controller runs use the prepared castle approach, ordinary window warp and floor 982 charge. A is held across entry or up throughout. No branch presses A in PSS. Each row below is a different controller history.

| Approach | Crossing speed | Later controller result | What the comparison shows |
| --- | ---: | --- | --- |
| [Fast sidestep, C-left on 3604](fast-join.md) | −376.783966 | 1184 at +321.783966, yaw +8508 | Enough magnitude for some late starts, wrong direction for the tested route |
| [Earlier air sticks](fast-join.md#a-faster-positive-exit) | −375.314941 | 1189 at +300.314941, yaw −5792 | 49.191 units from the 6249 position, 45.27° from the reference heading |
| [Longer walk, no kick](earlier-kick.md) | −359.683533 | 1055 at −323.683533, 1189 at +292.683533, 1190 at +286.683533 | At the final position the new assisted pickup needs 41.715881 more speed and 1002 yaw units |
| [Kick, land and walk](lip-walk.md) | −354.725433 | 1189 at +286.725433, yaw −10503 | Exact 6249 position. The assisted pickup needs 25.966797 more speed and a turn of 3530 units to −14033 |

The [earlier-kick tests](earlier-kick.md#what-the-earlier-kick-costs) include 6,758 fast crossings after a flat landing and a changed walking angle. Each lost that angle. The walk alone can keep −1637 at −359.684 or −1725 at −358.811. Those lines take 1062 instead of 1061. Aiming at −1884 restores 1061 and 1055. A chosen angle at the crossing gives no steering during the subsequent locked deceleration. In a separate [airborne crossing](earlier-kick.md#steering-in-midair-at-the-mouth), the stick changes the X velocity on landing while speed magnitude stays above 358. The following butt slide quickly consumes that speed.

## A second position with a verified pickup

Use the [−1884 controller walk](earlier-kick.md#aiming-without-the-kick). The turn sequence is 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190 → 1042 → 1189 → 1042 → 1190. At 3702 the position is **(1826.552490234375, −2260.350341796875, −5925.45947265625)** on floor 1507. The game reached this location under both A histories.

The [JP check](offset1189.py) keeps that position, action, floor, camera and stored slide yaw. The unmodified approach, changing only speed and changing only facing each miss the pair through 3706. Supply **both +328.3994140625 and facing −12784** in place of +286.68353271484375 and −13786 at 3702. Use centered inputs for the next three updates, then 57 aimed sticks, six Z polls and neutral. The sticks were adjusted from the [1042 finish](../late-1042/finish.csv) to compensate for the different camera and flight.

| Sample | JP observation |
| ---: | --- |
| 3705 | 903 → **1038** on movement three, fourth quarter in the model. Speed +325.399414. Corrected X 920.050476. |
| 3707 | Land on 1033 in both A histories. |
| 3765 | With A held the box breaks. |
| 3774 | The star appears with the box as its parent. |
| 3880 | Mario uses that child in pickup action 0x1904. A up leaves the box intact with these inputs. |

This result uses the other triangle of the inner wall. The [3707 comparison on the kick route](cheap10503.md) uses 903 → 1034. The new pickup does not establish a cheaper ride through 1042. Supplying motion **after** the last turn leaves its incoming geometry unresolved.

## What Rocq rules out

[LipTurns.v](../../proofs/LipTurns.v) checks generated JP and US wall data, arctangent and movement tables. It reuses the [ground reflection guards](../../proofs/SecondTurn.v), [rounded quarter-step bounds](../../proofs/T11Ground.v) and [plane rounding bound](../../proofs/T11Post.v). The following are conditional results.

1. **The 1014 turn.** Keep ordinary sign-changing turns on 1014 → 1200 → 1190 → 1037 → 1189 without intermediate yaw changes. 1042 has the same normal as 1037, and 1190 the same as 1189. Write `f` for incoming facing at 1014 and `h` for the exit in [−16384, −1]. Inverting the reflections gives `f = −23206 − h`. For −14033 this requires −9173. It differs from the 1014 normal −20277 by 11104, inside the glancing interval [10922, 21845]. In fact **h must be at least −13850**. The sixteen [prepared pickup headings](cheap10503.md#one-raw-stick-unit-recovers-five-pickups) −14048 through −14033 are all excluded. Entering this sequence at 1055 or simply carrying more speed through 1014 preserves the conflict.
2. **Speed after those turns.** Use that exit facing and a nonnegative speed no greater than 512 for the last movement. With the 1510 grade, starting X in [993, 7000] and no displacement modifying the quarter before the upper query, reaching X ≤ 919 needs **more than 310 on that movement**. This follows from the generated sine values and binary32 rounding. Four unit losses demand more than +314 leaving 1189. This excludes +312.692230 on a four-update continuation through those five turns even at another exit position.
3. **Keeping −10503.** With yaw in [−10912, −1], speed [0, 512], starting X ≥ 993, Z ≤ −5300, X + Z ≥ −4623 and both coordinates within ±7000, the direct 1510 quarter cannot hit both walls. Whenever X reaches 919 or farther west, the signed distance to the common 1034/1038 plane is below −50. The lower sum allows two units below the lowest vertex sum of 1510. A previous push changing the query, a different floor grade or a new turn can leave this scope. The [separate speed sweep](cheap10503.md) also follows later reflections from the exact 3707 position.
4. **Skipping 1014 and joining late.** Take the raw 1037 or 1042 contact at `z ≤ −5272` and `342(x − 1280) − 287(z + 5272) ≤ 51 × 447`. Allow a straight negative-speed approach to 1189 or 1190 at the yaw needed to exit with −14592 through −13984. To reach X ≥ 1888 and Z ≥ −5820 the net corrections must satisfy **ΔZ + 1.09 ΔX > 41**. These terms include every push from the raw inner contact onward and rounding relative to a nonnegative travel scale along the table direction. The proof does not assume an upper bound on the corrections.

### The speed budget for the 1190 position

[Lip1189.v](../../proofs/Lip1189.v) now also checks the 3702 endpoint. Assume the same [nine ordered road sections](../../docs/transport-1042.md), include the movement crossing Z 4067, and lose at least one speed magnitude per subsequent update. Sum positive horizontal travel beyond the per-update speed magnitudes as excess.

* Travel exceeds 15,261.134. With crossing magnitude at most 359.68353271484375, reaching +328.3994140625 or higher here needs excess above 4,247.
* With excess at most 193, the crossing magnitude must be at least **371.3994140625**. With a cap of 377 the travel and speed inequalities allow **43 to 49 movements** including the crossing. The −376.783966 route has enough starting speed to test that window.
* [Checking the walk](lip-cuts.py) separately in JP gives 74 movements, cut-to-cut length 16,755.519, total travel 22,693.377 and excess 3.427. At −376.783966 a route with the same loss rule would have to save at least 25 movements compared with this walk to retain the demonstrated speed.

The capstone does not derive the road, action, contact, speed-loss or correction hypotheses from every controller history. The replay calculations and search counts are outside Rocq.

## Testing earlier entries and other finish points

The [straight sidestep check](fast-join.md#scope) grants every binary32 rear X admitted by the earlier straight calculation. None of the 841,788 starts turns on 1055 or 1014. The west starts all turn on 1200 at positive speed. The east starts touch none of the six requested walls within the screen.

The [wider test](mouth-aim.cpp) deliberately grants position and yaw at the chute. Try X −6819 through −5895 by 11 and Z 3690 through 4058 by 16, keeping floors 778 and 782. Try yaws −8192 through +8192 by 16. Follow [ground deceleration](../late-1042/search/motion.h) until an unsupported step or drop, 96 movements or the first movement ending below 300 magnitude. Count every turn on 1189 or 1190, including repeated visits. When speed is negative, add a half-turn for the direction comparison only.

| Supplied crossing speed | Starts | Negative turns on 1055 | 1189 or 1190 turns | At least 312.692230 magnitude |
| ---: | ---: | ---: | ---: | ---: |
| −376.783966064453125 | 2,091,000 | 160,943 | 541,225 | 297,738 |
| −359.68353271484375 | 2,091,000 | 187,154 | 80,154 | 0 |

There was no upper 903 → 1034 or 1038 pair. In the fast grid the smallest travel-angle error from −14033 among the fast enough turns was 1853. Within 100 horizontal units of 6249 it was 2933. For example, supplying X −6819, Z 3706, yaw +3504 at the higher speed gives **1128 → 1211 → 1053 → 1007 → 1200 → 1190 → 1042 → 1189**. On movement 63 after the crossing the result is −313.783966 at yaw +21668, nominal travel yaw −11100. The speed sign differs from the working pickup. Controller access to the supplied start is unknown. Neither grid showed a turn on 1041 or 1045 immediately preceding a turn on 1189 or 1190 at magnitude ≥312.692230.

The [offset screen](offset1189.cpp) varies the starting point along the radius-50 line on the 1189/1190 plane. For each of 139 headings from −14816 through −12608 by 16, center Z by intersecting that line with the reverse ray from (919, −5600.5). Try ±6 by 1/8 and speeds 309 through 345 by 1/32. Follow up to five movements through the first turn or drop. Of 15,545,899 starts, 115,817 gave an airborne pair and 30,830 also had corrected X ≥ 919. The lowest sampled speed of the latter was +312.75 at −14048. Among bins containing a heading allowed by the 1014 limit, the lowest was +327.84375 at −12720. These grid minima do not resolve finer offsets or demonstrate pickup.

At the **actual walk position**, the second screen tries +320 inclusive to +340 exclusive by 1/2048 with headings −13200 through −12400 by 16. Three bins gave pairs. At −12800 all 115 left X below 919. At −12784 all 265 left X at least 919, as did all 124 at −12768. The JP pickup uses the first qualifying speed on this grid. No preceding 1042 or 1190 contact was supplied in the controller part of that test.

**Next investigation.** Try entering the 1041 or 1045 turn from the fast return while skipping 1014. Compare with the [known three-movement transfer from 1041](../bypass-1192/alternate1194.md#using-1041-instead). At 1041 the desired departure is around −315.692 and yaw −7617. This addresses both the glancing angle and the correction needed after 1037. The 1190 pickup above is a separate higher-cost target.

## Reproduction

Use the [guide variables](../../docs/guide.md) from the workspace. The linked [fast return](fast-join.md), [walk](earlier-kick.md) and [1189 finish](cheap10503.md) pages give their own commands.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/offset1189.py" $movie
& $python -B "$study/lip-cuts.py" $movie build/pss-tyler/corner-study/surfaces --walk
```

In Ubuntu-24.04 with the [local surface dump](../late-1042/search/README.md), run from the workspace.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/fast1055
for name in mouth-aim offset1189
do
    g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
        "$study/$name.cpp" -o "build/pss-tyler/fast1055/$name"
done
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../fast1055/mouth-aim -376.783966064453125
../fast1055/mouth-aim -359.68353271484375
../fast1055/mouth-aim -6819 3706 -376.783966064453125 3504
../fast1055/offset1189
../fast1055/offset1189 --reached
```

For the proof audit run in the PSS project in Ubuntu.

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.Lip1189 lip1189_checked
```
