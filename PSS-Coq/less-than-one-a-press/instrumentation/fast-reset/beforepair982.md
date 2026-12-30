# Changing the return from 982 before 1194 and 1188

**Changing the pair improves facing only lower down.** The fast uphill lines get close to the corner while facing uphill. We searched the [six earlier input banks](turn-drop1191.cpp) for alternatives to the usual 1194 → 1188 return, including routes skipping both walls. Of 44,386,393 fast positive ground visits in the screened area, none came within 1,024 yaw units of −23725. The three [successful incoming samples](../../docs/aim-boxes.md) span −23728 to −23721. We used −23725 as a scoring reference between the examples.

These are static [calculator](beforepair982.cpp) projections from controller histories, including final walking updates reconstructed from earlier positions and camera angles. They include repeats, and one projected trajectory can contribute many visits. Player access to movement changes and the actual action dispatch still need JP replay.

## Which turns got close?

The target horizontal enclosure is X [1588.195, 1592.408] and Z [−2695.186, −2694.327], rounded outward. The following are positive-speed visits at ≥291.264 on the ground. The distance column measures only positions in X [1050, 2350] and Z [−3600, −2300]. The yaw column measures all ground visits in the wider survey at Y ≥ −2060. Each column takes its own best case.

| Reflections so far | Closest X/Z distance | Smallest facing gap to −23725 | Highest Y |
| --- | ---: | ---: | ---: |
| Usual pair | 120.758 | 19529 | −1938.116 |
| Second group with a different predecessor | 758.629 | 29599 | −2010.089 |
| First group only | 643.035 | 18250 | −1938.415 |
| Neither group | 407.743 | 23659 | −1942.605 |

“Usual pair” includes 1193 or 1194 followed by 1187 or 1188, with no intervening turn. That label takes precedence for the remainder of a line. Otherwise any 1187/1188 turn places a visit in the second row. The first group means 1193/1194. Only reflected headings count, so wall pushes can also occur between turns.

The closest positive bypass of both groups, 1140 → 1002 → 1015 → 1199 → 1192, reaches X 1687.547, Y −1980.269, Z −3091.674 at +291.587 facing +1481 on 1584. That speed exceeds the successful ground landing speed, though it falls short of the +292.615 airborne sample. With either speed sign allowed, the best travel direction near the target still misses the reference by 11,513 yaw units.

The first drop matters separately. All 1,233,412 positive drops in the surveyed area at ≥291.264 begin at Y ≤ −1938.015747, already over 29.5 units below the required −1908.502. Negative-speed drops can start higher. One from 1186 → 1048 → 890 reaches Y −1871.965 at −299.022 facing +24790, X 1447.917, Z −2025.337. Its travel is uphill and it is already at the edge. These checks do not eliminate a new action that gains height, resets the bounce or supplies a different trajectory.

## If the camera allowed a fresh butt slide

For every positive visit at Y ≥ −2225 we checked the pre-action wall pushes and floor query. We looked for a live slope with vertical normal below 0.9998477 and absolute signed facing difference from its downhill angle below 16384. These are screening conditions. We granted control over the first slide even if the camera would suppress that action.

Exactly **196,133** visits survived this screen, 193,770 on 1513 and 2,363 on 1512. All used 1187 or 1188 with an alternative predecessor. The highest was 1140 → 1002 → 1015 → 1199 → 1192 → 1042 → 1187 at Y −2206.808, speed +295.748230, yaw −9070. The best facing was −9476 on a route through 1198. The highest still starts 298.306 units below the airborne target.

We tried neutral and 64 directions relative to the stored slide yaw at half and full strength. **None of the 25,301,157 trials yielded an immediate launch** in the static model. The test requires the road to fall away by more than 100 on that first grounded movement and rejects unavailable floors and obstructing ceilings. The first-slide calculation assumes the uncapped aligned velocity. A different stick angle or speed can give a different collision. This test excludes only the sampled choices.

[All measured extrema](beforepair982.csv) include the earlier controller archive indices. For example, the highest qualifying slope approach is bank 3, batch 20348, id 22785, sample 3693. It uses the controls reconstructed by [highLip.py](highLip.py). The archive search uses no supplied heading.

## Survey conditions and reproduction

The calculator follows 15,254,833 projected starts after their final recorded or reconstructed walking sample. It models ordinary first-person deceleration, with four quarter steps and the game's wall-angle test, stopping at the first drop, a step the model cannot continue, speed magnitude below 280, or sample 3795. It counts only visits at speed magnitude ≥291.264, X [−800, 3000], Y ≥ −2600 and Z ≤ −1300. No initial facing is supplied. A failed test here describes this family only. Slower approaches with a later charge, unmodeled action changes, and other histories remain open.

Run from the PSS project in Ubuntu-24.04 with the [original bank files](../../docs/aim-launch.md). The output records one best row per test, with deterministic tie breaking and its wall history. The minimized score for height and speed rows is the negative of the value. Coordinates, speed, heading and floor on each row describe the recorded sample before any optional movement change.

```sh
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/beforepair982.cpp -o build/beforepair982
(
  cd ../../../build/pss-tyler/corner-study
  OMP_NUM_THREADS=5 "$p/build/beforepair982" > "$p/build/beforepair982.csv"
)
cmp build/beforepair982.csv instrumentation/fast-reset/beforepair982.csv
```
