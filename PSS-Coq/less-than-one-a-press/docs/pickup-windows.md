# Can Mario take the star later?

**Yes in a supplied JP setup. A delayed pickup does not save the low fourth-rise miss.** Once the yellow box is gone, a different approach can use a lower ground pound or skip Z entirely. Neither has a complete controller route. The ordinary 1220 approaches we checked still miss, even granting a waiting star.

This expands [BBMaths’s pickup region](box-star.md). The timer star is a different object. Unless otherwise stated, positions are Mario’s feet at the end of an update, before the next collision check. Use the full rounded disk of radius 117 around (−6385, 5770) in X and Z. Distance exactly 117 fails. The inner square has half-width 82.7314453125. The vertical tests below assume a 160-unit hitbox. The 100-unit short hitbox can only make the lower limit higher.

## Three distinct endpoints

| What is present | Required action or contact | Y at the indicated update | Height above deck at the low end |
| --- | --- | --- | ---: |
| Intact box, low attack | Before Z, stationary startup with ordinary clock | [−4424, −4370) | 60 |
| Box already broken | Before Z, unobstructed ordinary startup, star enabled by update 15 | [−4435, −4096] within the tested domain | 49 |
| Exposed star | At a live overlap, no attack needed | [−4325, −4115] | 159 |

The highest Y in the second row limits the question to starts up to the old box top. Higher falls can also work. To make a cuboid, combine each row with the inner square. For moving approaches the X and Z test belongs at the overlap, so an earlier position outside the disk is allowed.

The [timing calculator](../instrumentation/fast-reset/pickup_windows.py) exports [124 interval rows](../instrumentation/fast-reset/pickup_windows.csv). The first ten partition first box overlaps on the low line by rise number. The other 114 partition first star contacts for each enable age from 0 through 15. Age 0 covers a star already waiting. The interval endpoints use 1/2048 ticks. The rise sum, hold and first few falling steps use ordinary integer displacements. Some enable ages need an earlier break and a different action. The table does not claim all those histories exist.

[PickupWindows.v](../proofs/PickupWindows.v) extends the [PSS boundary](../proofs/MainTheorem.v). It checks the JP and US generated breakable-object mask, the hit-from-below case and its vertical speed write, the zero-speed ground-pound call and the star hitbox call. It uses the existing BoxStar hitboxes and clock, plus the generated road and floor data. The following timing and movement results are conditional mathematics. Object-update order, geometry corrections, controller access and unobstructed motion still require evidence for an actual run.

* **Intact from below.** A hit on rise four or later misses at the first live check under the existing clock. Every subsequent check at the same or lower height also misses, even if Mario changes X and Z. A new source of height would change the question.
* **Second press or return.** Ten rises add at most 110. The star needs feet at −4325 or higher. Therefore a new press below −4435 cannot suffice without another lift. With all rises available, the net offsets at updates 15–18 are +110, +60, +6 and −52. For every starting Y from −4435 to −4096, at least one of these heights overlaps a live star. The proof uses fixed X and Z and assumes the star remains available until the first overlap. Earlier collection is fine. The proof exhibits the difference at the horizontal coordinates of sample 3977 with hypothetical Y −4435.
* **Ordinary contact from below.** An upward air hit that dispatches the from-below case loses vertical speed immediately. From feet below −4200, twelve ordinary gravity updates starting at zero lose 264. No later check works on that falling arc. A jump kick with at most +16 vertical speed left after its first movement needs at least −4253 at the hit even to have enough height twelve movements later. These bounds exclude new impulses, floor snaps and action changes.
* **Direct collection.** Once the star is tangible, Mario can pass through it in an airborne slide. On a full-gravity rebound from the deck, height after n movements before terminal descent is v × n − 2n(n−1). The least real starting vertical speed to gain 159 is 101/3 at movement 9. At +34 the exact window is movements 8–10. This bound describes an arc. It does not supply the incoming drop, the first bounce, or full gravity when A is released.

## What the game records show

| Supplied JP trace | Star first enabled | First overlapping position | Grab |
| --- | ---: | ---: | ---: |
| [Low start at −4424](../evidence/side-pass.csv) | 156 | 156 | 157 |
| [Low start at −4425](../evidence/side-miss.csv) | 157 | Miss | None |
| [Top landing, second Z](../evidence/top-double.csv) | 172 | 180 | 181 |
| [Same top landing, neutral](../evidence/top-neutral.csv) | 172 | Miss | None |

The top break has a separate platform test. Mario lands on the box at Y −4096. On tick 62 he is in freefall at −4166 and the second Z starts a new ground pound. When the star enables, he is too high at −4058. He rises to −4056, falls to −4106, then reaches −4160 on tick 180. The script checks the box parent, child identity, and following grab. The neutral comparison lands on the deck.

The [upper-charge JP](../hsg/upper-charge/finish-jp.csv) and [US](../hsg/upper-charge/finish-us.csv) examples also collect on descent, at sample 3423 after the position at 3422 reaches −4124.7085. The JP position shifts from X −6460.596 before Z to −6487, so the stationary test cannot represent the entire approach. Eight of the [nine reference finishes](../instrumentation/fast-reset/finish_targets.csv) lie in the original low band. The higher T11 ending lies outside it.

The controller logs from [the near pass](../instrumentation/fast-reset/near-pound.md) and [the arch](../instrumentation/fast-reset/rebound1585.md) give three horizontal overlaps per A history and ten more in the arch log. These 16 rows include repeats. Every one is a grounded butt slide at Y −4484. This comparison reuses archived runs. No emulator was run for this calculation.

## Does the lower press save speed on 1585?

The [calculator](../instrumentation/fast-reset/pickup1585.cpp) starts at a first rebound on 1585 with +37.5 vertical speed. It scans 4,826 Z queries, follows four binary32 quarters per movement and checks five alternatives. It reuses the [static wall, steering and floor-gap allowances](back1585.md). Each value below is the **first speed cap on a 0.001 grid that leaves any candidate**. The starting range is +135 to +400. These are optimistic filters. They ignore the cost of producing the rebound and even grant the entire X width at the final Z test.

| Minimum absolute facing | Extra Z from walls allowed | Low Z, higher Z, or second-visit Z | Direct in freefall | Direct in slide |
| ---: | --- | ---: | ---: | ---: |
| 0 | No | 247.545 | 248.348 | 187.923 |
| 0 | Yes | 247.545 | 247.545 | 162.495 |
| 4000 | No | 249.921 | 250.892 | 189.989 |
| 4000 | Yes | 249.921 | 249.921 | 164.281 |
| 4384 | No | 250.744 | 251.774 | 190.705 |
| 4384 | Yes | 250.744 | 250.744 | 164.901 |
| 6800 | No | 260.776 | 261.323 | 199.083 |
| 6800 | Yes | 260.776 | 260.776 | 172.510 |

The three Z tests agree at the first passing cap in all eight comparisons. They admit different positions. The higher test grants all heights above the original lower cutoff. The second-visit test even grants all heights above its new cutoff. Both still need the switch to freefall before Z. Direct slide overlaps avoid that requirement. The wall test grants 356 units across the entrance, which can make the cheapest rows too optimistic.

The [236 candidate cuboids](../instrumentation/fast-reset/pickup1585.csv) preserve each contiguous band of floor queries at each first passing cap, with additional rows at +259.493 and absolute yaw at least 4384 with wall assistance. Coordinates enclose a sloped floor. The file records the number of queries, horizontal extents, floor heights, and lengths of the slide and total flight. All of those conditions still have to coincide. The geometric check grants a slide that lasts all the way to the star. A real trajectory must avoid an earlier automatic freefall.

## Why the existing 1220 flights still fail

The [optimized](../instrumentation/fast-reset/via1220counts.csv) and [distributed](../instrumentation/fast-reset/via1220tiles.csv) surveys total 865,362 calculated rebounds, including repeats. Both fit inside Z −1543 to −833, speed at most +250.125, facing −16384 to −4621. Checking all 711 integer Z queries in the enclosure, even allowing absolute facing down to 4150, gives no qualifying switch to freefall. A slide into a waiting star reaches at most Z 5506.456 at the right height, short of the strict Z > 5653 test. Keeping 4621 as the minimum absolute facing lowers that cap to 5489.098. The separate 224 and 5,942 row [precursor tables](../instrumentation/fast-reset/late1220.md) also have zero survivors in all five tests.

The Rocq result `through1585` is independent of these two surveys and **requires no heading condition**. Permit up to 29 movements after the +37.5 rebound, half a unit of upward error, plus 0.16 speed gain per movement and 358 extra units in Z including corrections and rounding. With projected rebound coordinates on 1585, feet can reach the exposed star only if the following hold.

* From Z at most −833 the starting speed allowance must exceed **+254.131**. With at most 23 moves the horizontal distance is too large. At 24 the floor slope and −4325 height test force the bounce to Z at most −852.1502. Later times only tighten the conflict.
* At or below +251 Mario has to rebound beyond Z −523.
* At or below +191 he needs Z above **1829** and at most 18 movements.

These implications require the stated upper bound on total travel from the projected Z, including any earlier wall help. They do not give every flight in the level that bound. The flight calculation checks that by movement 29 all the ordinary arcs have fallen below even the second-press target.

## A cheaper return to a waiting star

The [quarter-step calculation](../instrumentation/fast-reset/pickup_return.cpp) starts Mario on 1585 after a supplied first rebound. Assume an absent box, a live star, inherited A with ordinary gravity, an airborne butt slide at age 40, and ideal full forward stick relative to facing. It checks static wall, floor, ceiling and freefall tests. This is a check of geometric overlap, with no simulated award or approach from entry.

* At X −6385, Z 3004.999755859375, Y −4485.9365234375, facing zero, the [14-movement example](../instrumentation/fast-reset/pickup_return.csv) begins at +188.017868041992 and ends at Y −4324.9365234375, Z 5653.00048828125. The next lower binary32 speed reaches exactly Z 5653 and misses. Starting at Z 3005 selects a lower part of 1585 and misses vertically. This speed threshold refers only to the straight line on that starting query.
* A wider target uses integer X −6425 through −6345, integer Z 2920 through 2980, integer speed +197 through +201 and yaw −64 through +64 in steps of 16. Use the actual height on 1585 and the same +37.5 vertical velocity. **222,345 of 222,345** grid points overlapped on movement 14. Feet Y ranged from −4322.668458 to −4316.997558 and the greatest horizontal distance was under 95.255. No claim is made for every intermediate float or stick input.

The rebound requires an earlier flight. In particular, a zero-lift slide needs 19 movements to get the full +37.5 rebound under ordinary gravity. The 18 previous complete movements drop 612. If the last pre-impact position was above the rebound height in the straight example, the launch had to be above −3873.936524 before rounding. Walking back to the rebound coordinates and sliding from there cannot reproduce this descent. A different approach could also use a different rebound speed.

## What about returning from the finish room?

The new proof also works back to all 52 supports of the [near-box route](near-finish.md), including neighboring 1659. Grant zero initial vertical speed, at most one ordinary rebound, up to 79 units of upward correction, two units of height error and 34 units of departure progress. Progress is the existing clipped Z coordinate which gives away the entrance. The rate bounds include net corrections and are hypotheses, not level-wide speed caps.

* On the 44 earlier supports, each with its documented rate, Mario cannot even reach −4435 in the disk. This part does not need a timer condition.
* On the eight final supports (777, 778, 782, 1410, 1417, 1585, 1658, 1659), direct contact is impossible at up to 190 units of progress per movement, **even without waiting for freefall**. A Z attempt after at least 30 air movements also misses −4435 at up to 160. The +188 example begins after a supplied fast rebound. The road exclusion starts before the descent with zero vertical speed.
* An ordinary fresh slide starting locally in the finish room gains at most 32. A +26 upward punch release buys at most 11 useful movements even for a waiting star. Movement 12 gains 48, one short. The earlier fixed-facing steering proof still blocks a return from that edge.

**The remaining question is whether Mario can break the box, leave the room and return with a new source of height.** Before trying to match the fast rebound, check whether the first visit permits an uphill exit and a fresh airborne launch with the needed drop. The [original one-visit endings](reset-chain.md) avoid that extra journey. Both A histories remain open.

## Repeat the checks

The selected PSS audit passed with Coq 8.16.1 and CompCert 3.15. All 185 proof modules were in the main theorem’s import closure. The main statement reported six allowed foundations and the new pickup statement four. This checks the formal results under their hypotheses. The interval tables, finite movement tests and archived gameplay comparisons are separate evidence.

From the PSS project in Ubuntu, retain the ordinary memory cap. The selected pipeline checks the new theorem and its connection to MainTheorem. The optional OCaml setting makes collection more frequent.

```bash
OCAMLRUNPARAM=o=35 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PickupWindows pickup_windows_checked
```

In Ubuntu-24.04 use the existing PSS surface table and the [local 1220 table](../instrumentation/fast-reset/late1220.md). The optional controller comparison uses the two near-pound CSVs in the workspace build folder and `build/trace1585.csv`. Run without the flag for the tracked examples alone.

```bash
set -e
p=$PWD
src=$p/instrumentation/fast-reset
python3 -B "$src/pickup_windows.py" --controller-logs
for f in pickup1585 pickup_return; do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include "$src/$f.cpp" -o "build/$f"
done
(cd ../../../build/pss-tyler/corner-study &&
 "$p/build/pickup1585" "$p/build/pickup1585.csv" "$src/late1220.csv" "$p/build/late1220-local.csv" &&
 "$p/build/pickup_return" > "$p/build/pickup_return.csv")
for f in pickup_windows pickup1585 pickup_return; do
  cmp "build/$f.csv" "$src/$f.csv"
done
```
