# Can a different 1191 approach put the last 1037 turn near X 1852?

**The last turn on 1037 is the spatial obstacle.** For a single radius-50 correction in the local box, the corrected X stays below 1347 regardless of how Mario reached the wall. Aiming along the working negative-speed directions and coasting does not close the gap. The [earlier comparison](late7328.md) at X 1852.358521, Z −5645.944824 requires both an appropriate velocity and an appropriate place to use it.

nim identified T11. Kieran developed the reference recordings. The following calculation uses static JP terrain. The theorem checks the corresponding coefficients and direction tables for both JP and US.

## What the proof covers

[Return1191](../../proofs/Return1191.v) takes the **raw upper query** on wall 1037 in X 0…3000, Z −6000…−4800 and probe Y −2500…−2000. It requires only two of the three projected edge tests and the radius condition. This includes the contact region and also permits spurious contacts. The last two edge expressions sum to 102 × (5272 + Z) before rounding. The proof bounds their binary32 arithmetic and derives raw Z < −5271. It then applies the rounded, isolated push using the wall normal and offset from the generated geometry. **Corrected X < 1347 and Z < −5270.**

Now take any distance at negative speed with yaw **−7666…−7058**, including −7328. Write u and v for the total X and Z displacement beyond this travel. These include all rounding, additional pushes and any other changes. The generated sine and cosine tables give the necessary condition

```text
X ≥ 1850 and Z ≥ −5648  ⇒  v + (47/43) u > 170.
```

This covers the working 1508 position even after allowing coasting of arbitrary length. A correction by another wall in the same probe, a different final heading, an action change, or a different pickup position can fall outside the exclusion. The theorem places no upper bound on u and v in general. It does not claim that Mario reaches the starting state.

## Positive departures from the 1191 plane

The [ground calculation](return1191.cpp) grants positive outgoing speed on the radius-50 offset of 1191. Vary X from 943 through 1683 by 0.5, use the corresponding plane Z and retain floor heights from −2450 through −2100. Sample the outward yaw cone from −17056 through +4786 by 16 and include every yaw from −7453 to −7438 for the 1037 repeat. Some points on the offset are unreachable. No incoming reflection is required here.

Follow at most twenty decelerating updates, starting each above 305 magnitude, stopping at a drop or unsupported step. Compare **travel direction**, allowing the opposite facing at positive speed. Count visits within one XZ unit of the working point separately from visits in the −7328…−7313 direction bin. The nearest distance includes coasting after getting that direction.

| Supplied speed | Within one unit | Visits in bin | Of those, at the repeated 1037 turn | Nearest XZ distance in bin |
| ---: | ---: | ---: | ---: | ---: |
| +318.642700 | 7 | 8,403 | 2,208 | 523.947 |
| +319.642700 | 6 | 8,419 | 2,206 | 524.222 |
| +322.642700 | 7 | 8,550 | 2,174 | 525.094 |
| +325.642700 | 8 | 8,625 | 2,142 | 526.027 |
| +328.642700 | 6 | 8,568 | 2,111 | 527.032 |
| +333.642700 | 6 | 8,154 | 2,062 | 528.760 |

None of **12,271,566** starts gave the same-quarter upper pair 903 → 1034 or 1038. The closest point with the direction was X 1492.027, Z −6026.315, speed −307.643 and yaw −7328. These are finite tests of a continued ground action. They leave other starts, actions and recoveries open.

## Reproduction

Use the [project pipeline](../../docs/guide.md) for the proof. With the [JP surface dump](../late-1042/search/README.md) in Ubuntu-24.04 from the workspace root run

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/return1191
g++ -Ireference-sm64-decomp/include -O3 -ffp-contract=off -std=c++17 "$f/return1191.cpp" -o build/pss-tyler/return1191/scan
(cd build/pss-tyler/corner-study && ../return1191/scan)
```
