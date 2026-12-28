# Moving the 1585 rebound

**The farther bounce works. The flight still ends before the stairs.** Changing the stick on 985 and turning earlier gets Mario past the entrance corner. He lands **358.859 units farther down the room** than in the [video](arch-edge.md#watching-the-985-route). A separate line lands within the width of the stairs. Mario passes directly under the box on the ground and never hits it.

These are JP Wafel controller runs from the normal PSS window warp after the standard castle setup. Kieran supplied the opening. The upper arch path skips Rory Coughlan’s pin and nim’s T11. No in-level position, heading or speed was assigned. The main runs start with inherited A and have no new A press.

## What changed in flight

The stairs span X −6588 to −6178 and start at Z 5117. The top starts at Z 5321, Y −4484. Higher Z means farther downhill. Count airborne moves from the completed immediate relaunch, which is move zero.

| JP line | Rebound move | Rebound Z | Rebound Y | Upward speed | Landing X | Landing Z | Speed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Video from 985 | 15 | −988.936 | −4108.662 | +30 | −6819 | 4160.291 | +204.436 |
| Farthest from 985 | 15 | −528.704 | −4152.135 | +30 | −6819 | 4519.150 | +204.778 |
| Aimed at stairs from 985 | 15 | −530.790 | −4151.946 | +30 | −6586.033 | 4495.735 | +203.775 |
| Later from 977 | 16 | −745.984 | −4131.626 | +32 | −6819 | 4415.213 | +201.433 |
| Higher from 977 | 14 | −1523.513 | −4058.100 | +28 | −6819 | 3101.073 | +199.628 |

The farthest line moves the rebound 460.232 units downhill. The road drops 43.473 units over that distance, so Mario loses one movement before landing. The later 977 bounce peaks at Y −3987.626, higher than the farthest 985 line’s −4024.135. It starts too far back to make up the difference. Moving the contact even farther to Z −502.881 in a separate 985 test only reached Z 4402.284.

## Playing the two 985 lines

Follow the [recorded inputs through 2068](arch-edge.md#how-to-play-the-985-route). On 2069 aim relative to the stored slide yaw. On the following moves aim relative to current facing. The last column gives the absolute facing target. Every target is converted to a raw stick using the current camera and facing. The game computes the result.

| Line | 2069 stick | Ground offset | First air input | Then turn by at most this relative stick angle | Target |
| --- | --- | ---: | --- | ---: | ---: |
| Farthest | (89, 86) | +6144 | +9728 for 12 moves | +4608 | 0 |
| Aimed at stairs | (96, 77) | +5120 | +9984 for 11 moves | +5120 | +1264 |

For the stair line, hold the stick along Mario’s facing after the room landing. The [controller script](rebound1585.py) exports every raw input from the B release. It checks the actual button edge on each update.

| Poll | Event on the stair line | Z | Speed |
| ---: | --- | ---: | ---: |
| 2069 | Relaunch over 1420, facing −8789 | −3145.637 | +208.713 |
| 2084 | Bounce on 1585 | −530.790 | +203.256 |
| 2092 | Peak at Y −4023.946 | 1058.212 | +203.043 |
| 2108 | Last airborne update, already below platform height | 4293.454 | +203.626 |
| 2109 | Land on 1783 | 4495.735 | +203.775 |
| 2110 | First ground movement | 4691.090 | +197.961 |
| 2111 | Second ground movement | 4787.801 | +98.000 |
| 2115 | Reach stair 1799 | 5155.680 | +90.392 |
| 2117 | Reach the top on 1803 | 5328.764 | +86.812 |
| 2122 | Pass 37.972 horizontal units from the box center on 1805 | 5732.067 | +78.472 |
| 2127 | Launch again beyond the box | 6096.653 | +70.932 |

With the same sticks and either A up throughout or A released immediately after the rebound, the next vertical speed is +7.5 instead of +26. In both comparisons the stair line lands on 1585 at Z 2881.192. The full checks include the four new lines with all three A histories. Another 780 controller variations from 26 points on the stair line tested the movement transition menu for 16 polls each. The fastest new airborne slide after a ground action in these comparisons was +70.932. No box break, spawned box star or pickup was observed.

## How wide was the search?

The [local flight calculation](rebound1585.cpp) starts with 186 controller-confirmed launches, 179 from 977, six from 985 and one from 984. It runs 8,352 steering schedules per launch, including a broad set of initial turns and a more detailed set that eases off toward the finish. Counts include schedules which can give the same motion. It corrects the archive’s rebound velocity for gravity applied before the bounce. Its approximate floor and wall tests, ideal stick angles and simplified action handling only rank candidates.

- Out of 1,553,472 simulations, 732,548 bounced on 1585 and landed. Their bounce counts were 5,604 on move 14, 527,672 on move 15 and 199,272 on move 16. The best simulated landing was Z 4492.091.
- Of 1,215 selected plans replayed as JP controls, 1,187 landed after a 1585 bounce and 28 went into knockback. The initial best reached Z 4491.748.
- Another 16,608 JP plans varied the one grounded input and the air turn on six openings. They produced 61 additional distinct launches, 16,293 landings and 315 knockbacks. Of 3,116 further attempts to line up with the stairs, 29 landed inside their X range. The full replays above checked the route events. The shorter screens stop at the first change out of the airborne action.

## What the calculator rules out

The [independent bound](../../docs/rebound_bound.py) lets Mario change his stick on **every** move and ignores the need to align X. It uses the per-update speed and turn inequalities from [RorySteering.costs](../../proofs/RorySteering.v) and the static floor geometry from [RoryApproach](../../proofs/RoryApproach.v). This is a conditional numerical exclusion. The new calculation has not been certified in Rocq.

| Maximum extra downhill travel per leg | Upper bound on landing Z, original 186 | Upper bound on landing Z, all 247 | Other eligible static floors, all 247 |
| ---: | ---: | ---: | ---: |
| 40 | 4974.394 | 5001.783 | 3910.354 |
| 80 | 5054.394 | 5081.783 | 3950.354 |
| 120 | 5134.394 | 5173.836 | 3990.354 |

At 80 per leg even reaching the stairs in flight is excluded by 35.217 units. At 120 the bound leaves the stairs open, but still misses the platform by 147.164. A bound above the stairs does not establish a route. In the finite simulation the largest cumulative downhill wall contribution at a completed pair of wall tests was 0 before the bounce and 10.381 afterward. These measurements motivate the allowances. They do not guarantee them for other inputs.

The calculation uses the following conditions.

- Start at a measured launch with zero vertical speed. Stay in the ordinary positive high-speed airborne slide branch, speed 36 to 512 and normalized stick magnitude at most one. After i moves with total absolute turn D, the cost bounds give D ≤ 513i and speed ≤ min(initial + 0.16i, initial + 1.16i − D/256). For each 64-unit turn interval use the most favorable speed and cosine, separately, with table-index slack and outward rounding. Each quarter gets another 0.001 unit for arithmetic.
- Bound cumulative extra Z at every prefix of each leg, including the initial wall tests and timer checks. The second leg starts immediately after contact. Assume ordinary gravity, one rebound, no height-changing collision or action reset, live static support at each query, and no missed earlier landing. Before contact allow 0.002 vertical rounding in addition to rounding the exported start. Use the full held-A rebound of min(2 times the bounce move, 37.5).
- All live static floor vertices satisfy Y ≥ P(Z) − 2905/4825 and Y ≥ −4587, where P(Z) = −4034 − 456(Z + 1778)/4825. Faces 1585, 1410 and 1417 lie on P. Give the support and rebound heights two units of slack about the ideal plane or floor limits, including integer query and vertical rounding effects. Allow one unit of Z slack at triangle edges. For other bounce faces use their separate maximum heights and Z extents with up to 81 units of upward floor snap.
- Enumerate bounce quarters and possible final quarters. The previous quarter must still be above support. A later contact downhill shortens the remaining flight, so invert P for the largest contact Z compatible with staying up that long. Include the entire final quarter of travel. No qualifying static face outside the three road triangles extends past Z −1777 in the possible contact region. For the 80-unit case the largest clearance bound at a freefall timer check is 367.909 on the road lines and 419.802 for the other faces, below the 500 condition.

## Can a second immediate relaunch save the landing?

The Z ≥ 5116 condition below applies to crossing the **top** of the platform and leaving it. A [separate high-speed test](../../docs/relaunch.md#the-finish-room-has-an-important-exception) on 1783 gets a death-plane query under the platform after landing at Z 5080.249. That launches Mario below the box at +296.940. It supplies a faster approach than the 985 route has delivered.

The first [ground step](arch_edge.cpp) needs a drop of **more than 100** on a quarter-step. The calculator checks the lower finish-room floors from Z 4118 onward, excluding the roof, void and objects. Until Z 5321 the only levels are −4587, −4561, −4535 and −4510. Even the largest drop here is only 77. The top at −4484 offers a 103-unit drop to the room floor.

To go up and off that top in one update, Mario must reach it by quarter three. Give him 220 units of ordinary movement per update and another 40 downhill by the third quarter, including rounding and pushes. The landing then needs **Z ≥ 5116** because 5321 − 3 × 55 − 40 = 5116. This is only a necessary condition. He still needs to clear the steps, reach an edge and leave it. The measured 985 landings miss this condition by hundreds of units.

**I would apply that target to the direct arch release at poll 2090.** The [original line](rory-arch.md#two-flights-from-the-arch) landed at Z 4792.488 and [another controller test](arch-restart.md) reached Z 4988.969. Test whether the direct approach can reach the upper steps near a platform edge, or rule it out with a bound on landing position and direction. The [existing ordinary flight proof](rory-arch.md#could-better-stick-choices-save-the-1585-bounce) already limits freefall after its rebound. Different launch states, exceptional corrections and intervening actions remain open. No complete controller-only box star has been found.

## Reproduce

Use the [arch survey build](arch-edge.md#reproduce) to make `edge-final.txt` first. From the workspace run the JP Wafel Python with `-B`, `instrumentation/fast-reset/rebound1585.py` inside the PSS project, the workspace movie `build/pss-tyler/into1044/fast44.m64` and `--export`. This writes `starts1585.txt` inside the PSS build directory.

In Ubuntu-24.04 from the workspace run

```bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$p/instrumentation/fast-reset/rebound1585.cpp" -o "$p/build/rebound1585"
(cd build/pss-tyler/corner-study &&
  OMP_NUM_THREADS=3 "../../../$p/build/rebound1585" \
    < "../../../$p/build/starts1585.txt" > "../../../$p/build/bounces1585.txt" \
    2> "../../../$p/build/counts1585.txt")
```

Run the same JP Python command without `--export` to recreate the controller results, `extra1585.txt` and `trace1585.csv`. Use `--verify-only` to replay just the four lines, their A comparisons and action alternatives. Finally run

```bash
python3 -B "$p/docs/rebound_bound.py" "$p/build/starts1585.txt" "$p/build/extra1585.txt"
```

Omit the last argument for the original launch set alone.
