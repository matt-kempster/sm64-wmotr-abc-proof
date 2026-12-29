# Can Mario turn before the climb to 1244?

**Mario can get there fast. The road is still much too low and too far from the rebound.** The [JP controller run](controls1244.md) reaches the [archived maximum](pin_feed_high.md) exactly. The tests here use the [static calculator](approach1244.cpp) to ask what extra freedom before reaching that point would buy us.

## The last flat strip

The starting row is 1112010, counting from zero in `inputs()` from [rory_approach.cpp](rory_approach.cpp). It comes from walking batch 2698, ID 19201. Starting with the last walk on 3627, the calculator takes Mario through 1140 → 1002 → 1015 → 1199 → 1192. On 3685 he's moving uphill at +303.783844, facing +1310. He stays at this angle through both visits to 1244 on 3710 and 3711. On 3711 his velocity is (+34.426579, +275.642303) and the downhill direction is −32768.

The quiet stretch on 1230 and 1231 looks useful. If the first-person restriction went away, there would be five updates starting on almost level ground. I tried the following changes, granting access to each action. The numbers are estimates of what the movement would do under that assumption. The [input tests](controls1244.md) check actual access separately.

| Change beginning on 3706 | Best speed on first reaching 1244 | Y there |
|---|---:|---:|
| Keep decelerating | +278.783844 | −1403.958 |
| Turn around or brake, losing 0.4 per update | +281.783875 | −1401.667 |
| Moving punch with A up, losing 0.1 per update | +283.283813 | −1399.375 |
| Jump kick with inherited A | +283.877563 | −1393.417 |
| Grant a slide kick from that same speed | +284.533813 | −1424.583 |

All five arrive on 3710 still facing uphill. The turn-around action keeps the original facing while slowing down. Mario is far too fast to finish the turn on that strip. Walking normally would cap the positive speed at 48. Once the slope starts, the slide check comes first and this facing selects a stomach slide.

For braking and punch I gave Mario the corresponding drag on every remaining flat update, starting separately on 3706 through 3710, without checking animation timing. For each kick I tried 4,096 constant relative stick directions at each of those five starts. A jump kick begins with normalized strength 0.5625 to avoid the strong B dive, then uses full strength. The slide kick gets full strength from the start and even skips the usual crouch-slide setup. All 40,960 variants landed below Y −1301 on first contact. This check stops at contact. It doesn't follow a new action or a slide-kick rebound.

## Would a different incoming reflection help?

I allowed a new facing just before any one of 84 updates from 3628 through 3711, then continued in first-person deceleration. I tried all 65,536 headings with the same speed and again with its sign reversed. The direction and sign changes are hypothetical. None of the 11,010,048 histories is being counted as a fresh controller result.

| Supplied change | Visits to 1244 at Y ≥ −1301 | Facing downhill | Facing downhill with positive speed |
|---|---:|---:|---:|
| Heading | 52,901 | 2,112 | 0 |
| Heading and speed sign | 52,901 | 50,789 | 0 |

These are visits, so a trajectory can count more than once. The fastest 1244 visit at any height had magnitude 282.783844 at Y −1427.333. At the old height threshold of −1301, the maximum was **279.783844**. One example supplied +19411 on 3676, reached 1244 on 3709 at Y −1251.333 and faced −31681. Mario was moving backwards, so he was still traveling uphill.

I also checked every surface visited at Y ≥ −1222. The best generous launch estimate was +280.384247 on 1253, even allowing any facing. That uses the same estimate as [the forward scan](pin_feed_high.md). It grants favorable alignment, no friction loss and 0.25 extra for rounding. The search stops at the first airborne departure, a missing floor, a blocking ceiling, a non-reflecting wall or speed magnitude at most 265. Any continuation from those events needs a separate check.

## Why even a faster start on 1244 falls short

The [backward calculation](pin_feed_inverse.md) for staying in airborne butt slide found 14 possible rebound triangles. The rebound has to happen by air update six. Two independent checks constrain a direct launch from 1244.

* **Height.** The highest vertex on 1244 is at −1244. An immediate takeoff spends one of the four ground quarters leaving the floor, with no upward snap on that quarter. Granting three ground snaps and a first rebound of 79 each gives −928 before rounding. The remaining rebound cases need at least −906. An ordinary launch needs to start at −1222 or higher even with all those allowances.
* **Distance.** Triangle 1244 ends at Z 779. The nearest candidate rebound triangle begins at Z 4566. Even after giving away 750 units around the arch and the entire final stretch beyond Z 4380, Mario needs 2850 units of progress. One departure and six air updates at 400 per update would give only 2800.

I checked the distance allowance against static wall contacts. The coordinate used is

```
clamp(Z, 780, 4380) − clamp(Z − 1650, 0, 750)
```

It never increases under the tested wall corrections. For each 64 × 16 cell I tested all positive-Z walls at probe heights −1900 through −800. Each potential hit gets up to 100 times its Z normal plus rounding slack, rounded up. All 1,352 candidate cells among 50 walls stay in constant parts of this coordinate even with the summed pushes. A new query repeats this test at its new position. Negative pushes cannot help. The method follows [the earlier wall check](near_bounce.md).

The height band covers ordinary launches from this triangle with up to three ground changes of −100 to +79, zero initial vertical speed, at most six air updates before rebound and probes 30 to 150 above the feet. The 400 allowance includes movement rounding and excludes the separately screened wall pushes. These limits concern a first-update takeoff into the listed rebound cases. Additional landings, nonstandard vertical changes, a different launch surface or another finish could change the result.

## Reproduce

In Ubuntu-24.04, from the PSS proof directory with the archived walk files and static surface table, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/approach1244.cpp -o build/approach1244
(cd ../../../build/pss-tyler/corner-study && "$p/build/approach1244" --full)
```

Omit `--full` for the quick comparison without the 11-million-trial heading sweep.
