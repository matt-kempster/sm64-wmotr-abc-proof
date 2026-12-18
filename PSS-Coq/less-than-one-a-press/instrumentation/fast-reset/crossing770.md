# Saving two movements between 770 and 779

**The controller arrival at yaw −5720 can follow all eight turns. It loses one movement in each of the first two crossings.** At the same speed a joint change to yaw −5841 and Z 2352.674805 after sample 3618 restores the two five-movement crossings in the [ground model](crossing770.cpp). It leaves 1191 on 3673 at −302.783844. That is still 15.610 short of [row 48](link1198.md) in magnitude. The changed arrival has no controller witness in this check.

## Where the time goes

Start after sample 3618 at X −6038.42041015625, Y −4471.38232421875, Z 2850.728759765625 on floor 1585. Facing is −5720 and forward speed is −357.783843994140625. Deceleration turns on 770 at X −5895, Z 2547.756104 on 3619, with +356.783844 and yaw −27048.

| Crossing | Target X | X after five movements | Shortfall | Actual turn |
| --- | ---: | ---: | ---: | ---: |
| 770 → 779 | −6819 | −6811.931641 | 7.068359 | 3625 |
| 779 → 770 | −5895 | −5915.355469 | 20.355469 | 3631 |

The following turns on 1130, 1139, 997, 1198 and 1191 take place on 3637, 3644, 3657, 3667 and 3675. The last gives −300.783844 and yaw −28856.

## Can one change recover that time?

**Speed.** Keep the same position and facing after 3618. Try all 727,980 binary32 magnitudes from 357.783843994140625 through 380, at spacing 1/32768 with negative sign. The first crossing takes five movements starting at 360.51104736328125, a gain of 2.727203. Both take five starting at 364.616943359375, a gain of 6.833099. At that second threshold the next turn is on 785. None of the faster crossings in this sweep retains the exact eight-turn order. A different line at −362.839111 uses 1140 instead of 1139 and gets through 997 → 1198 → 1191 at −306.839111 on 3674.

**Heading.** Keep actual speed and position and try all 65,536 facings. The first crossing takes five movements at −7455 through −5776. Both take five at −7455 through −5841. Only −5775 through −5703 retain the original eight turns, with 1191 on 3675 for all 73. The nearest heading saving both crossings, −5841, instead turns next on 785 and 1212. Facing −5830 saves just the first crossing and uses 1197 instead of 1198 to leave 1191 one movement earlier at −301.783844.

**Position.** Keep actual heading and speed and vary Z immediately after the 3619 turn on 770. All 25,601 points from 1850 to 2650 by 1/32 need six movements each way. Only the 2,705 grid points from 2500.90625 to 2585.40625 turn on 1191 within the search. Every one gets there on 3675 at −300.783844.

## Change the heading and contact point together

For each incoming yaw from −6080 through −5460 at the actual speed, require a 770 turn on the first movement. Vary its outgoing Z from 1850 to 2650 in whole units, recomputing floor and height. Among 495,018 tests, 24,243 preserve the eight turns. Exactly 543 also cross both ways in five movements.

| Incoming yaw | Z after 770, integer points | Matches |
| --- | --- | ---: |
| −5855 to −5847 | 2015 through 2049 | 315 |
| −5846 to −5841 | 2015 through 2052 | 228 |

All 543 turn on 1191 on 3673. The −5841 example was checked again starting before 770, keeping X and speed unchanged. It requires about 498.054 less Z and 121 fewer yaw units after 3618. The turn occurs at Z 2052. After 770 → 779 → 770, Mario turns on 1130 at 3635, 1139 at 3642, 997 at 3655 and 1198 at 3665 before leaving 1191 with yaw −28977.

These are local finite checks of first-person ground deceleration. The trace ends on the first 1191 turn, a departure from modeled movement or 80 movements after 3618. No late heading is supplied and there is no pickup claim. For reproduction in Ubuntu-24.04 use the [surface dump](../late-1042/search/README.md) and run from the workspace.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/window770
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$f/crossing770.cpp" -o build/pss-tyler/window770/crossing770
cd build/pss-tyler/corner-study
../window770/crossing770
```
