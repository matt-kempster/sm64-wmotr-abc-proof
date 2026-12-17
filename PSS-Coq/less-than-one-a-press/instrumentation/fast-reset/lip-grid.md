# Two headings from the flat lip

**A supplied west-lip start can match the working XZ position on 1189 within 0.003 units. Another can produce the desired −14033 facing, farther uphill.** The [grid](lip-grid.cpp) assumes Mario already has the specified position, speed and yaw immediately before his first deceleration movement. It does not simulate the kick, landing, walking action or camera transition. The [controller tests](lip-walk.py) check access separately.

The [reference 6249 finish](../bypass-1192/road-west.md) uses X 1889.306641, Z −5819.151855, +312.692230 and yaw −14033 at 1189. Distances below are horizontal. The reference speed is one successful example.

## Keeping the direction for a second turn

Both of these supplied starts use −355.721466, Y −4587, and floor 1783. At negative speed a slightly negative facing means travel eastward toward decreasing Z. Both get 1139 → 1061 → 1209 → 1055 → 1014 → 1200 → 1190 → 1037 → 1189.

| Initial X, Z, facing | Movement | Wall | X, Z | Speed | Facing |
| --- | ---: | ---: | --- | ---: | ---: |
| −6869, 4173, −1728 | 69 | 1189 | 1889.30774, −5819.14990 | +286.721466 | −10500 |
| Same | 75 | 1190 after 1042 | 1772.12122, −6017.66846 | +280.721466 | −13942 |
| −6830, 4138, −1637 | 69 | 1189 | 1863.34827, −5863.12646 | +286.721466 | −10591 |
| Same | 75 | 1190 after 1037 | 1740.55981, −6071.13379 | +280.721466 | −14033 |

The first line is 0.00224 from the target at movement 69. Its speed is 25.971 lower and facing differs by 3533 units. The second line takes advantage of the [extra −3442 turn](../bypass-1192/alternate1194.md). At 1055 on movement 38 Mario faces −12615, the angle supplied before 1014 in that study. After the final turn at exactly −14033 he is 292.610 from the target. Both examples turn on 1034 at movement 79 without the 903 contact.

## Static screen

Use X −6878 through −6800 by 3, Z 4068 through 4215 by 7 and yaw −4608 through +512 by 16. For the east side mirror X about −6357 and negate yaw. Add −1637 on the west only. Require a floor within 0.1 of −4587. At −355.721466 this gives 189,980 west and 189,390 east starts. All cross Z 4067 in the model. Some start within reach of a wall correction. No controller access or free movement on the previous update is presumed.

| Largest magnitude with specified sign | West | East |
| --- | ---: | ---: |
| 1044 negative | −285.721 | −282.721 |
| 1186 positive | +291.721 | +286.721 |
| 1041 negative | −283.721 | −288.721 |
| 1194 positive | +302.721 | +295.721 |
| 1038 negative | −290.721 | −294.721 |
| 1189 positive | +289.721 | +293.721 |
| 1190 positive | +292.721 | +294.721 |

Among positive 1189 or 1190 turns within 100 of the target, the smallest heading error was 3373 units on the west and 5783 on the east. There were 324 west turns with the exact heading.

A second grid uses only −1728 and −1637 on the west. Double both spatial increments and vary speed magnitude 345 through 384 by 0.25 for 47,728 starts. At X −6848, Z 4096, −354.25, yaw −1728, the 1189 position is only 0.00049 away but speed is +285.25 at −10500. With X −6848, Z 4068, −377.25, yaw −1637, the 1189 turn gives +312.25 at −10591. After 1042 → 1190 the result is +306.25 at −14033 and 317.678 away.

Neither grid produced a 903 → 1034 or 1038 pair in one upper movement query. The [ground model](../late-1042/search/motion.h) stops on the first drop or unsupported movement, after 85 updates, or before the next update below 270 magnitude. These are finite geometry results outside Rocq. Other motion, input histories, speeds and targets remain open.

## Reproduction

With the [local surface dump](../late-1042/search/README.md) in Ubuntu-24.04, run from the workspace.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/lip-grid
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/lip-grid.cpp" -o build/pss-tyler/lip-grid/grid
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=2 ../lip-grid/grid
OMP_NUM_THREADS=2 ../lip-grid/grid --speed
../lip-grid/grid -6869 4173 -355.721466 -1728
../lip-grid/grid -6830 4138 -355.721466 -1637
```
