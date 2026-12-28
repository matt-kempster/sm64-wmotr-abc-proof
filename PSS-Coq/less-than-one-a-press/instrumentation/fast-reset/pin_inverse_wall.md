# Where would an eastern wall need to turn Mario?

**The right direction is possible on a real wall, but the road is missing on the way into that turn.** The [offline calculator](pin_inverse_wall.cpp) uses the existing static geometry and the [ordinary braking calculation](rory_strip.cpp). No emulator was run. Every starting pose in this study is supplied.

## A benchmark at X 2225

An inward wall at X 2275 would typically put Mario at X 2225. I tried starting the brake there with Rory Coughlan’s +295.799988 speed and yaw −24075. At every Z from −2116.3125 through −2090.75 in steps of 1/32, all 819 starts reproduced the **same six motion fields** as Rory’s prepared start after 154 braking updates. They end on 1541 at (1479.98083, −1942.60535, −2786.18481), +315.233276, yaw −24075. This checks position, speed, yaw and floor. Camera, timers, object state, release and collection are outside this test.

The catch is that the rail is absent where it would be useful. In each of those 819 cases, the upper query at X 2275, the same Z and the road height plus 60 finds no wall. The inward-facing side of the eastern post at 1661/1662 only spans Z −1719…−1668. Farther downhill, 890 and 1183 start at Z −2810. An earlier reflection followed by travel to this strip would have to be checked separately.

As a control, the straight line through the separate +288 pickup at yaw −24368 intersects X 2225 near Z −2066.309. I tried Z −2250…−1850 in 1/32 steps at both reference speeds and headings. The +288 line never held on this grid. A different search at −24368 using Z in quarter units and speeds 282…314 by eighths found +294.5 at Z −2083.75 as the closest working speed to +288. This is only a sustained charge.

## The east post

For a generous screen, start after a hypothetical ordinary reflection. Invert its yaw, enforce the glancing guard and allow an immediate brake or a delay of up to five first-person deceleration movements on 1220/1541. Stop the delay at a new reflection, air or a floor change off this road. A hold requires continuous braking for at least 12 updates, reaching +315.1 and ending on 1541 at 1478 < X < 1481 and Z < −2785. The 12-update condition prevents an already fast departure from counting before Mario reaches the corner.

| Supplied exit | Grid | Brake starts tested | Holds |
|---|---|---:|---:|
| 1661/1662 side at X 2225 | Every integer Z −1719…−1668, integer speed 281…419, yaw −32768…−16400 by 16, delays 0…5 | 16,387,305 | 0 |
| Same side | Same Z, speed 320…381 by 1/32, yaw −26880…−25920 by 16, no delay | 6,194,916 | 0 |
| 1663 end at X 2275, Z −1769 | Speed 281…419 by 1/8, yaw −28000…−23008 by 16, no delay | 345,865 | 1,794 |
| 1663 with the side displacement to X 2225, Z −1769 | Same as preceding row | 345,865 | 704 |

The two end positions give the brake enough room. But one must also reach the wall. Consider the +321.5, yaw −25760 hold from X 2275. A raw final-quarter query at X 2275, Z −1745, body Y −1841.134277 misses the lower wall. The upper query at Y −1781.134277 chooses 1663 and pushes Z to −1769. The required incoming speed is −321.5 with yaw +25760. This moves Mario west. Projecting one ordinary quarter backward at the road grade puts him at X 2324.783203, Z −1807.594727 over 1652 at Y −8191. The query works in isolation. Its calculated predecessor is off the road. The X 2225 result also assumes the combined displacement is available, without checking the lower probe or a predecessor.

The static survey enumerates all 606 wall triangles, selecting those whose bounds overlap X 1256…2476, Z −3011…−1277. For each it samples the retained coordinate in whole units, signed plane distance −50…50 by fives and probe heights by fives in the wall range intersected with −2000…−1650. It reports only upper queries returning that triangle and selecting 1220/1541 without a drop. The scan has 15 last-wall labels. It gives candidate ranges, not exhaustive coverage. The broad screen omits the lower pass and allows independent probe heights. The separate 1663 example above includes both probes. None of these tests proves a global exclusion.

Run from the PSS proof directory with the existing workspace geometry.

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_inverse_wall.cpp -o build/pin_inverse_wall
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_inverse_wall")
```
