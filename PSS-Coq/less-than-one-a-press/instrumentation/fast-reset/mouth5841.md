# Reaching the faster 770 contact through 779

**The [543 faster entries](crossing770.md) fit a previous turn on 779.** In the [ground calculator](mouth5841.cpp), Mario can start on flat floor 1783 and turn on 779 on sample 3614 before the eight turns beginning on 770 on 3619. This test supplies the starting state. It leaves controller access and the box-star pickup open. All samples count completed updates.

## Why the straight approach runs out of room

Consider uninterrupted first-person deceleration from the flat end of the chute, with the first turn on 770 on 3619, outgoing speed +356.783843994140625 and Z from 2015 through 2052. Incoming yaws −5855 through −5841 share one sine and cosine entry. Assume ordinary movement on the road, no Z correction towards the chute and the usual 50-unit wall pushes.

* Six updates through 3619 can reduce Z by at most 1824.808. Thus Mario already needs Z below 3877 on 3613, inside the chute. Starting at Z 4067 or higher on 3613 is too late.
* At that depth the two walls allow X from −6819 through −5895, a width of 924. The **first five** updates through 3618 would move Mario east by at least **953.324** without a wall. A quarter advances less than 48.155 along X, and each further quarter pushes him back against the east wall once reached. The approach is steep enough for the last quarter to turn him. He cannot save this first turn for 3619.

The bounds use the actual trig entries, 0.001 margin per quarter for float rounding, and floor normal Y between 0.9954 and 1. The calculator checks the lower bound at every integer floor query across that width and Z 2015…3877. As a separate check, all 349,650 integer starts on 3613 with Z 3500…3877 and the required speed turn on 770 by 3618. This is a conditional argument and a finite model check. A walking update that changes yaw, a different wall correction, or an airborne segment needs separate testing.

## A way to arrive on time

Supply X −6500, Z 4175.62451171875, speed **+363.783844** and yaw **−26927** on 3612. The new 779 turn supplies the requested yaw. The difference in X from the original [target](crossing770.md) disappears at 770.

| Update | Turn | X | Z | Speed | Yaw |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3614 | 779 | −6819 | 3563.782 | −361.783844 | −5841 |
| 3618 | | −6057.271 | 2352.675 | −357.783844 | −5841 |
| 3619 | 770 | −5895 | 2052 | +356.783844 | −26927 |
| 3624 | 779 | −6819 | 559.832 | −351.783844 | −5841 |
| 3629 | 770 | −5895 | −909.831 | +346.783844 | −26927 |
| 3673 | 1191 | 1534.180 | −6306.122 | −302.783844 | −28977 |

The remaining turns after 3629 are 1130, 1139, 997, 1198 and 1191. Varying the initial yaw and Z (4138.293…4175.625) gives 48 exact post-770 Z matches and 495 within 1/8192. All 543 actual trajectories with those small errors still reach 1191 on 3673. Starting seven movements earlier at X −5178, Z 6313.742…6351.074 and +370.783844 on 1788 also works for all 543 to that precision.

**For a negative-speed approach**, reverse speed and add half a turn to facing. All 543 counterparts also follow the same wall order to 1191. The example above leaves 1191 at **+302.783844, yaw +3791**. This changes the signed state that matters for later actions. For yaw +5841, these are independent start points for the example with post-770 Z exactly 2052. Every integer X in each listed interval worked.

| Update | Speed | Z | X |
| ---: | ---: | ---: | ---: |
| 3605 | −370.783844 | 6351.073730 | −5263…−5178 |
| 3610 | −365.783844 | 4792.944824 | −6239…−6049 |
| 3611 | −364.783844 | 4483.860840 | −6433…−6243 |
| 3612 | −363.783844 | 4175.624512 | −6626…−6436 |

## What if the approach were faster?

At X −6500 on 3612, try yaw +5616…+5888 and Z 4072…4600 by four, 36,309 tests per speed. Try magnitudes 361.783844…379.783844 by one plus the specific 376.783966 rear departure magnitude. Require 779 on 3614 and the next three turns as above, then the other five in order by 3685. Two more movements must reach 1508 without turning. Supply a new yaw +25088…+25616 by 16 and require 1189 immediately, then [the T11 pair](pair1198.h) on a drop at X ≥ 919 within five movements.

At −363.783844, 141 tests reach 1191 in order and none produces this drop. The lowest tested magnitude allowing the drop is 375.783844. At −376.783966, 2,275 reach 1191 in order and **162** allow the drop. For example Z 4180 with yaw +5678 gives +317.783966 on 1191. At X 1848.528, Z −5652.950 on 1508 supply +25376. The drop comes at X 920.271, Z −5598.423 with **negative** speed −310.783966. Neither positioning at that speed nor changing the later facing has been demonstrated with the controller here. The model ends at the drop, before landing or collection.

From the workspace in Ubuntu-24.04 with the existing JP surfaces table, run

```bash
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/mouth5841
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$f/mouth5841.cpp" -o build/pss-tyler/mouth5841/check
(cd build/pss-tyler/corner-study && ../mouth5841/check)
```
