# An immediate relaunch above 200

**Floor 985 works.** Mario lands on the narrow top, slides off on the very next controller update at **+209.188**, and starts a new airborne butt slide. A gentler turn keeps his forward speed at or above **+202.036** through the bounce and the landing in the finish room. He can climb the stairs and launch again. The second launch is low, on the far side of the box. No yellow box or star event occurred on the replays.

This is a [JP Wafel replay](arch_edge.py) from the normal window warp after the usual castle setup. The common opening comes from Kieran. The line uses the [upper arch](rory-arch.md), skipping Rory Coughlan’s guardrail pin and nim’s T11. All headings in the controller tests come from the game. The separate bend estimates below begin from supplied states.

## Watching the 985 route

The local videos in `build/pss-tyler/arch985-film` follow the **carry** inputs. `PSS-985-Route.mp4` includes the controls, action, speed, air timer and the floor under Mario. `PSS-985-Gameplay.mp4` keeps the game view alone. Both run continuously from entry at 30 fps with game audio. `PSS-985-Slow.mp4` shows samples 2015–2164 at one eighth speed with matching slower audio.

| Event | Sample | Full run | Slow replay |
| --- | ---: | ---: | ---: |
| Upper arch charge | 535 | 18.10 s | Already charging |
| First launch | 2032 | 68.00 s | 4.53 s |
| Land on 985 | 2068 | 69.20 s | 14.13 s |
| Leave over 1420 at +209.188 | 2069 | 69.23 s | 14.40 s |
| Bounce on 1585 | 2084 | 69.73 s | 18.40 s |
| Finish-room landing | 2110 | 70.60 s | 25.33 s |
| Top of the platform | 2125 | 71.10 s | 29.33 s |
| Second relaunch | 2136 | 71.47 s | 32.27 s |
| Bounce on 1788 | 2144 | 71.73 s | 34.40 s |

The JP emulator uses the level selector to enter PSS with A already held. No positions or headings were set inside PSS. The [recording inputs and verifier](arch_record.py) agree with the captured action, speed, XYZ, floor height and facing on every sample from 34 through 2190. The Wafel replay supplies the surface numbers and action timer. The picture sequence uses 2,199 consecutive emulator ticks. The first recording hit the 1,000-image limit, so the remaining frames come from the same inputs in two overlapping captures. All 12 overlap images matched byte for byte. The 40-second slow replay uses 150 of the original game frames. Neither the box nor its star is collected.

## How to play the 985 route

Use the arch charge through poll 2031. Its speed is +263.841. On 2032 press B with raw stick (111, 46). Aim +32146 relative to facing on the next five updates, then +15939 through 2068. The slide on 2069 needs a different reference. The game uses the old slide yaw of −25077 in its stick calculation even though Mario now faces −9044. Aim along that stored yaw, giving raw stick **(119, 26)**. Each landing and takeoff occupies a separate completed poll.

| Poll | What happens with inherited A | Speed | Facing | Y |
| ---: | --- | ---: | ---: | ---: |
| 2068 | Land on 985 and clear the old timer | +207.223 | −9044 | −3737.800 |
| 2069 | Leave over 1420, timer and rebound flag both zero | +209.188 | −9032 | −3737.800 |
| 2084 | Bounce on 1585 with vertical speed +30 | +204.846 | −3592 | −4108.662 |
| 2110 | Land on 1783 in the finish room | +204.436 | 0 | −4587 |
| 2111 | First movement across the flat floor | +193.401 | +468 | −4587 |
| 2112 | Second ground movement | +96.765 | +945 | −4587 |
| 2136 | Leave the box platform over 1794 | +43.984 | +12714 | −4484 |
| 2144 | Bounce on 1788 with vertical speed +16 | +33.188 | +16804 | −4587 |

For this `carry` line use +8200 relative while facing below −400, then steer toward zero through 2110. Aim +12288 relative through 2136, then +16384 through 2153. The [replay](arch_edge.py) records the raw stick values for all five lines with `--csv`. Flight speeds are forward speeds. Wall contact can reduce the distance covered.

**Why the speed survives.** The slide stores a velocity of magnitude 100 for the next ground update, while the velocity used on 2069 is still uncapped. Leaving the ground on that update lets airborne steering take over. On 1783 the steps are too far away to repeat this. At touchdown Z is 4160.291. The stairs begin at 5117. The speed after two ground movements is already below 100.

The `chain` continuation trades a little speed for a different position. Use +9728 for 22 moves after 2069, steer toward +1248 through 2109, then +4096 through 2126 and +16384 thereafter. This line lands at +198.737, leaves the platform at **+70.601** and bounces at +59.808. The rebound rises just 40 from the lower floor, peaking 63 below the platform. The platform departure is already about 418 horizontal units east of the box.

Both 985 continuations also relaunch at +209.188 with A up throughout. On the same sticks, releasing inherited A just after the +30 rebound or keeping A up gives +7.5 vertical speed on 2085 instead of +26. The earlier landing changes the rest of the path. In the held `chain` test 30 movement variants at each of 12 starts gave no pickup in 16 polls per variant. Two ended in freefall over 1653. With +16384 relative they hit backward knockback over the void within two more polls.

## How often did this work?

The [screen](arch_edge.cpp) sampled 4,000 two-part steering plans for each of 720 archived releases of speed at least 250. It retained 8,290 predicted exits from early-numbered supports to other supports below ID 1652. We took the 160 fastest by printed departure speed, the 25 fastest for poll 2103 and all outcomes landing over a floor other than 1427, then removed duplicate plans. The ranking filters favor fast cases. These counts do not estimate a probability.

Of 222 selected JP controller tests, **186** immediately left above 200 with both fields reset. The takeoff supports were 977 in 179 tests, 985 in six and 984 in one. Steering +16384 until facing nonnegative, then along the current facing, produced 181 bounces on 1585 and five knockbacks on 1133. The 985 continuations above use different steering.

* The fastest in that selection was **+209.478**. Release on 2076 with B and (111, −46), aim +29645 for seven updates then +15508 to 2111, and use the stored slide yaw on 2112. Mario leaves 977 over 1427 and eventually lands on 778.
* Waiting for the full +272.800 arch charge and using B with (100, −67) on 2103 gives **+207.325** on the immediate departure from 977. More charge did not improve the exit here.
* A separate search also found a **+269.449** departure from 1169 using B with (0, 120) on 2103. It leaves over 1653 with yaw −30117. Even with the tested turn Mario goes into backward knockback at Z −8185.74 on 2132. This is a faster reset with no useful landing demonstrated.

## What if the faster bends work?

**These are calculator results only.** The [upper](upper-bends.md) and [lower](lower-bend.md) controller tests did not establish braking access. We tried the end of the modeled charge separately to decide whether an entry would be worth pursuing.

The [release generator](../../docs/bend_releases.py) uses the [fourth-quarter setup](../../docs/bend-entry.md) on 1466 and supplies +200 at the other two bends. It takes every tenth completed update and the final twelve, with overlaps counted once. On each, the screen assumes a direct transition to a grounded butt slide and checks all 4,096 full-stick angles relative to slide yaw. It tries 17 constant air angles from −16384 through +16384 by 2048 and six first-ground angles on a subsequent landing. It stops the initial flight at 76 moves or the first modeled obstruction, action change or landing, allowing one rebound. Counts refer to sampled launch inputs, with repeated motion states possible.

| Bend | Last modeled braking speed | Release tests | Left the ground above 200 | Immediate relaunch above 200 after landing |
| --- | ---: | ---: | ---: | ---: |
| 828/829 | +380.175 | 135,168 | 19,657 | 0 |
| 840/852 | +380.989 | 192,512 | 22,775 | 1 |
| 1155/1195 | +378.807 | 147,456 | 16,558 | 0 |

At **840/852**, braking update 365 gives +380.005 at yaw +7152. The modeled stick relative to slide yaw is −9184. Mario leaves on quarter four at +378.161 and yaw +6718. Steering −14336 relative for 19 updates yields a landing on the very steep floor **868** at +358.071 near (−3958, 3659.5, 2034). Aim +16384 relative to the stored slide yaw. He leaves on quarter one above 1571 at **+349.418**, facing −2041. The replay of the modeled quarter-steps found no candidate static ceiling obstructing this particular segment. Mario spends just one ground movement on 868. This differs from starting a charge there.

**That reset sends him out of the level.** All 4,096 constant full-stick relative directions and 24,576 two-part schedules ended outside the floor query area with 1652 or 1653 as the last known support. For the second set use all pairs of 64 equally spaced relative angles with switches after 4, 8, 12, 16, 20 or 24 moves. These are scheduled inputs, some with a switch later than the exit. At 1155/1195 all sampled airborne departures above 200 started over the void. Neither observation proves that every other steering sequence fails.

The C++ screen uses local single-precision motion, ideal angles and approximate static surface selection. It does not model controller rounding, camera state, action dispatch, object interactions or general ceiling responses. It treats the first high-speed slide as forward-facing. The specific 868 check examines potential ceiling interference separately. A model landing on a steep triangle could still fail in the game. Only the arch lines in the first section have controller evidence.

## Where to spend the next tests

Try moving the **1585 rebound** closer to the finish while retaining height. On the slow-turn 985 line the advantage is the new steering window, but Mario comes down at Z 4160.291. The [older direct 2090 line](rory-arch.md#two-flights-from-the-arch) already reached Z 4792.488 on its first room landing at +220.566. Neither reaches the box in a useful airborne action. Rank new lines by the height and action they can carry toward the box, alongside speed. A charge at 840 alone has a second unresolved problem after takeoff.

## Reproduce

From the workspace run the JP Wafel Python with `-B`, [arch_edge.py](arch_edge.py) and `build/pss-tyler/into1044/fast44.m64`. Use `--csv` with an output file for the raw controls starting at each B release. The common prefix is in [rory_arch.py](rory_arch.py). Add `--screen` with the generated `edge-final.txt` table for the 222 selected controller tests.

For the calculator, use the existing [arch survey input](rory-archive/README.md#at-the-upper-arch) and JP surface table. From the workspace in Ubuntu-24.04, with the PSS build directory present, run

```bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$p/instrumentation/fast-reset/arch_edge.cpp" -o "$p/build/arch_edge"
python3 -B "$p/docs/bend_releases.py" > "$p/build/bend-series.txt"
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=3 "../../../$p/build/arch_edge" > "../../../$p/build/edge-final.txt"
"../../../$p/build/arch_edge" bends < "../../../$p/build/bend-series.txt"
```
