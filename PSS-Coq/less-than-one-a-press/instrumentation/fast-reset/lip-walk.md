# Jump kick, flat landing and a turn at the exact 1189 position

**The controller sequence works through the turn on 1189.** With A already held, Mario lands on flat ground beside the west edge of the opening. He gets another walking update, enters the chute without a facing reset and reaches the exact XYZ and floor of the [6249 finish](../bypass-1192/road-west.md). He is still 25.966797 speed units short of that example and needs a 3530-unit turn (19.39°). A separate replay supplies just those two changes, reaches nim’s T11 and collects the box’s own star. The complete controller connection is open. Kieran made the reference recordings.

## Comparing the same place

All three rows use **X 1889.306640625, Y −2253.903564453125, Z −5819.15185546875 on 1507**. The JP comparison replays both controller approaches and checks equality at game precision. The newer route improves the direction by 25.88° at a cost of 10.832 speed.

| At the 1189 exit | Sample | Signed speed | Facing | Difference from pickup facing |
| --- | ---: | ---: | ---: | ---: |
| Earlier controller row 6249 | 3690 | +297.557129 | −5792 | 45.27° |
| New controller route | 3707 | +286.725433 | −10503 | 19.39° |
| Supplied pickup on the new route | 3707 | +312.692230 | −14033 | 0° |

The inputs use a prepared castle approach, ordinary window warp and the existing floor 982 charge. There is no fresh A press. The [controller CSV](lip-1189.csv) starts at 3585 immediately after the charge, including the current A-down bit. The [controller replay](lip-walk.py) builds the whole prefix and verifies those pads. The [independent CSV replay](lip-cuts.py) uses the rows directly. The separate [assisted check](lip-finish.py) changes motion only after the last CSV row.

## Timing and pads

Use fast44 through 3606. Turn the backward walk toward the west wall, with R on 3614. Tap C-down with (−24, −121) on 3623. The camera changes which raw sticks give the desired walking angle. Use B + C-up with (7, 112) on 3624 and continue steering backward relative to facing for the kick. Center for three updates after landing. Tap C-up a second time on the aimed walk. Keep A down even when the stick is centered.

| Sample | Event | X | Z | Speed | Facing |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3623 | Walk on 1790 | −7498.432 | 4168 | −366.184 | −1058 |
| 3634 | Kick lands on 1790 | −7091.697 | 4168 | −356.825 | −1058 |
| 3637 | Third neutral landing update | −6982.373 | 4168 | −356.825 | −1058 |
| 3638 | C-up (83, −64), walk on 1783 | −6860.309 | 4143.686 | −355.725 | −1725 |
| 3639 | (0, −120), decelerate on 778 | −6775.324 | 3795.008 | −354.725 | −1725 |
| 3664 | Turn on 1139 | −5522.978 | −4508.077 | +329.725 | +8339 |
| 3676 | Turn on 1055 | −3258.625 | −3326.380 | −317.725 | −12703 |
| 3701 | Turn on 1190 | 1723.597 | −6099.869 | +292.725 | −7061 |
| 3704 | Turn on 1037 | 1200.890 | −5444.053 | −289.725 | −11147 |
| 3707 | Turn on 1189 | 1889.307 | −5819.152 | +286.725 | −10503 |

From 3640 onward use centered stick and inherited A. The sign-changing turns are **1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190 → 1037 → 1189**. On the last update Mario touches 1190 first. The [timing study](lip-timing.md) explains why the second C-up comes on the fourth poll after landing. Centering preserves backward speed but still moves Mario along the wall. The chosen walking update ends in action state zero, avoiding the saved sidestep angle. With A up for the entire replay, B gives moving punch at −358.184, then −238.184 walking on 3639 and zero speed by 3641.

**Where the kick lands matters.** The flat landing is on 1790 beside the opening. In another replay (`lip`) the final walking step reaches the narrow strip 776 at X −6815.196, Z 4083.907 and −355.717, then crosses onto 778 at −354.717 with yaw −3062 unchanged. This line turns on 1140 → 1000 → 1193. In the [earlier-input search](lip-early.md) none of 1,872 kicks landed directly on the narrow 776/777 triangles. Landing directly on 778 still starts a slide. The successful timing uses flat room for the three landing updates.

## What still fails

On the unmodified line Mario turns on 1042 and misses T11. Supplying just +312.692230224609375 or just −14033 also misses the pair over those four updates. Trying one supplied facing per 16-unit table bin at the unchanged speed leaves all 4,096 trials in deceleration on 3711. This is a finite four-update test. Low bits can matter after a reflection.

Supply both changes together. JP gives 903 → 1034 on 3711 at +308.692230, a landing on 1033 on 3713, the box break on 3772, its child star on 3781, and pickup on 3884. The check matches the star's parent to the box and the used object to that child in action 0x1904. It leaves camera, position, action, floor and stored slide yaw intact at 3707. The 58 follow-up sticks were adjusted to the camera and slide yaw of this arrival before pressing Z. These are working values, with no claim of minimum speed.

The earlier camera attempt was one binary32 step farther east at X 1889.3067626953125. It collected at supplied +312.692962646484375. Changing raw sticks at **3627 from (−20, 110) to (−22, 109)** and **3633 from (−73, 85) to (−71, 86)** brought X to the exact target. Position alone does not remove the speed and heading gaps.

An alternative (`angle`) uses −1637 on the first decelerating update. It leaves 1189 at +286.720 and yaw −10591. The extra 1037 → 1190 pair gives exactly **−14033** at +280.720 on 3713. The position (1740.342, −6071.503) is 293.038 horizontal units away. The [static grids](lip-grid.md) explore this tradeoff at other speeds.

## What Rocq checks

[Lip1189.v](../../proofs/Lip1189.v) applies the [nine-section transport bound](../../docs/transport-1042.md) to the target on both generated maps. The theorem allows other headings, wall orders and route lengths. Assume the projected road sections are crossed in order, charge the entire movement crossing Z 4067, and lose at least one speed magnitude per later update. Allow each movement to exceed its magnitude by a nonnegative amount. Sum those allowances without credit for shorter movements.

* The required horizontal travel exceeds 15,345.494 units.
* With crossing magnitude at most **354.725433349609375** and total excess at most 63, the arrival magnitude is at most **308.725433349609375**.
* To arrive at **312.692230224609375** or faster with that crossing speed, the excess would have to exceed 995.3. If excess is at most 239, crossing magnitude must reach at least **357.692230224609375**.

The [JP CSV calculation](lip-cuts.py) joins completed update positions with straight segments. It finds projected supports on all nine cuts, a sum of cut-to-cut distances of 16,701.478, and 21,142.793 total horizontal movement over 69 updates. Summing positive overruns gives 4.160008. This replay check is outside Rocq. The theorem does not establish that all input histories follow those cuts, obey the loss rate, or share this finish requirement.

**Next target.** Retain the measured approach to 1055 as a comparison and look for a faster entry to the 1190 → 1037 → 1189 portion from earlier in the charge. The new mouth speed would allow only 43 movements including the crossing to keep the demonstrated pickup speed. Even ideal steering on the checked corridor with small excess cannot do this. A faster mouth crossing would still need a shorter path or fewer speed losses. Keep an independent search for a cheaper finish at another position.

## Test coverage and reproduction

The final-stick sweep fixes the exact route through 3637 and all other inputs. Of 65,536 raw pairs at 3638, 225 give no walking update, 32,154 fail the fast deceleration check on 3639, 32,557 reset yaw and **600 keep the angle**. Those 600 lead to 80 distinct motions, one per retained facing between −1725 and −1172 with gaps. Follow a representative of each to the end of deceleration, magnitude below 220 or 3794. There are 29 turns on 1189, 18 positive. The best positive speed is +286.725433. None produces the pair.

The separate broad search records 1,343 distinct chute states, including 41 whose previous step was on 776. Refining the last kick stick gives 2,395 states. A camera search supplies 337, the single-stick refinement 354, and the paired refinement 2,240. These sets overlap. The [static return screen](lip-walk.cpp) predicts seven exact matches in the paired set. The fastest of these, row 117, is the JP replay above. The screen stops on the first unsupported step or drop, before the next update below 220 magnitude or after 155 movements.

Use the [guide variables](../../docs/guide.md) from the workspace root.

```powershell
$study = "$pss/instrumentation/fast-reset"
& $python -B "$study/lip-walk.py" $movie
& $python -B "$study/lip-walk.py" $movie sticks
& $python -B "$study/lip-finish.py" $movie --angles
& $python -B "$study/lip-cuts.py" $movie build/pss-tyler/corner-study/surfaces
```

For optional searches pass one of `search`, `refine`, `camera`, `nearby`, `paired` to `lip-walk.py` after the movie, then an output path. With the [local surfaces](../late-1042/search/README.md), run for example in Ubuntu-24.04 after saving `paired` to `build/pss-tyler/lip-walk/both`.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
    "$study/lip-walk.cpp" -o build/pss-tyler/lip-walk/screen
cd build/pss-tyler/corner-study
../lip-walk/screen ../lip-walk/both
```

Run the [project audit](../../docs/guide.md) in the PSS directory on Ubuntu.

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Lip1189 lip1189_checked
```
