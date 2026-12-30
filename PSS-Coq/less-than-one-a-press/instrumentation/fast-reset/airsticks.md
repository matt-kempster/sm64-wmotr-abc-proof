# An earlier bounce with freedom in height

**The calculator found 4,414 ways to continue from a supplied rebound. None of the 4,385 distinct rebound states passed the ordinary entry check.** We changed the approach into [the three working landings](../../docs/aim-boxes.md), fixing X, Z, horizontal speed and facing on the last air update before landing. Mario may arrive there at a different Y.

At vertical speed −75 each quarter moves him down by 18.75. For the first two examples the first quarter crosses floor 1541 at height −1937.816162109375. Mario must stay strictly above this height. The other 1541 example has a slightly lower first floor at −1937.9158935546875. The second quarter must reach or cross −1942.3060302734375. The inclusive binary32 height intervals at update −2 are [−1919.0660400390625, −1904.8060302734375] for the even-yaw and 1220 examples and [−1919.165771484375, −1904.8060302734375] for the near 1541 example.

The [inverse search](airsticks.cpp) takes the floor ranges from the wide-height run of [airlead](airlead.cpp). It tries two consecutive runs of full stick relative to facing, in steps of 256 yaw units, splitting at every possible movement over 27–32 air updates. It undoes the motion to propose a starting point, then runs the collision calculator forward. Each counted hit reaches the exact horizontal target, lands, immediately relaunches at the reference speed and heading and reaches the recorded rebound on 1585. This assumes access to relative stick angles, including −3376 relative to stored slide yaw at relaunch. It does not check camera, raw stick access, or object interactions.

| Supplied first bounce | Via 1541 even | Via 1220 | Via 1541 near | Distinct post-bounce states |
| --- | ---: | ---: | ---: | ---: |
| 1599 | 4 | 3 | 0 | 7 |
| 1601 | 122 | 133 | 92 | 347 |
| 1602 | 399 | 382 | 383 | 1164 |
| 1606 | 879 | 1062 | 955 | 2867 |

For example, on 1602 set the **post-bounce** state at (4379.03320, −443.177429, 6197.25732), speed +363.115387, yaw 32691, vertical speed +2 and timer 1. The bounce is spent. Relative sticks 36864 for five air movements then 23296 for 25 movements give the even-yaw target with Y −1913.17749. A final sideways input (+16384) lands on 1541. This is a conditional simulation.

## Why the entries fail

The [entry screen](airsticksentry.cpp) checks all four contact quarters with zero initial vertical velocity, an ordinary uninterrupted airborne butt slide and static PSS surfaces. Allow ±0.125 in speed and ±16 in facing on the rebound movement. Grant 513 yaw units of steering per earlier update, the ordinary speed envelope, and reverse the static wall corrections. For the last ground quarter grant 100 units in either axis, additional ground and frame-start pushes, and a preceding support height within one unit.

* 5,242 cases would land before the intended rebound.
* 7,291 cannot get more than 100 units above the takeoff floor.
* 5,007 still have possible takeoff clearance but fail the preceding support check.

These totals count contact quarters across 4,385 unique states after 33,624,576 stick trials. The screen leaves remote starts without that prior support, altered movements, and other stick schedules open. These are calculator checks only.

## Reproduce

From the PSS project in Ubuntu-24.04, with the existing geometry files and wide-height log in place, run

```sh
p=$PWD
for f in airsticks airsticksentry; do
  g++ -O3 -std=c++17 -ffp-contract=off -I../../../reference-sm64-decomp/include \
    instrumentation/fast-reset/$f.cpp -o build/$f
done
(
  cd ../../../build/pss-tyler/corner-study
  "$p/build/airsticks" ../direct1597-rom/aim.csv "$p/build/airlead-wide.log" 256 > "$p/build/airsticks.log"
  "$p/build/airsticksentry" "$p/build/airsticks.log" > "$p/build/airsticksentry.log"
)
```

Each result line contains the target index, rebound movement, subsequent full movements, floor, X, Y, Z, speed, yaw, first stick duration, first and second relative stick angles and arrival Y.
