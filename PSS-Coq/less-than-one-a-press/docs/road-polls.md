# Where can Mario keep steering after air update 30?

**A different first bounce can keep the road under Mario long enough for a high-speed relaunch.** A supplied slide on 1597 leads to 1591, then 1175, and another launch at +329.543396. His direction sends him out of the playable area. A separate flight reaches 1170 and leaves westward at +313.440765. Neither start has been reached from normal entry. No new pickup or global impossibility follows.

## What the cuboids tell us

[BBMaths’s box-star cuboid](box-star.md) gives sufficient local overlap under stated conditions. The [landing cuboids](../instrumentation/fast-reset/latealt.csv) go the other way. They contain the positions that a successful approach **could** use. Some contain points off the road. Timing, velocity, heading, action and the first bounce still matter. The [private landing lookup](https://pss-route-wiki.tra38.chatgpt.site/#spot/spent1541) filters by heading, floor and quarter.

The [earlier test](rebound19.md) excluded all 164 ordinary entries into 41 rebound regions at the scheduled times. Allowing a new downward start and delaying the landing left [86 cases](variable-lift.md). We now work backward from potential landings for those 86 cases. Above 30 on the timer, the game compares Mario’s feet with the floor **before steering**. A gap over 500 forces freefall. This permits whole boxes to be rejected before looking for a stick sequence.

| Landing test | What the calculator kept |
| --- | --- |
| Original +288.390625 to +292, yaw −23632 to −23201 | 995 of 2,187 boxes, on 75 of 106 floors. Counting the four contact quarters separately, 3,615 of 8,748 cases survive. |
| 1541 across that heading and two adjacent bands | 0 of 924 box/quarter cases. This extends the old rectangle to all 77 tiles on the floor in this sweep. |
| 1220 in the original band | 8 of 81 boxes, with possible landing updates 37–45. Combined X 1456–1608, floor Y about −1855.403 to −1817.188, Z −1913 to −1529. |
| 1510 in the original band | All 60 cases survive. They face the wrong way and lack speed for the established T11 departure. |
| Floors 1507–1515 at +305 to +315, yaw −14800 to −13700 | 0 of 820 cases. This covers the tested return into nim’s T11 neighborhood from those delayed rebounds. |

The [landing sweep](../instrumentation/fast-reset/latealt.md) gives the search boundaries, adjacent headings and reproduction. Both surface tables agree on the counts. No Wii VC capture was used.

## Eight places that pass the timer test

In the [1597 → 1591 → 1175 example](../instrumentation/fast-reset/latefirsttrace.txt), Mario needs steering eight times after the easy part of the flight. These **inner** cuboids guarantee that the static geometry can supply a nearby floor at each check. X and Z are integers after the game's truncation. Y is Mario's foot height before the movement. Each row is independent.

| Air update | Supporting face | X | Y | Z | Gap on the calculated flight |
| ---: | ---: | --- | --- | --- | ---: |
| 31 | 1518 | 1526–1567 | −2097 to −1604 | −4063 to −4031 | 481.598 |
| 32 | 1518 | 1431–1473 | −2097 to −1648 | −4385 to −4344 | 450.287 |
| 33 | 1043 | 1343–1388 | −1995 to −1602 | −4702 to −4661 | 317.815 |
| 34 | 1040 | 1294–1319 | −2087 to −1750 | −5037 to −4995 | 294.286 |
| 35 | 1515 | 1231–1266 | −2279 to −1837 | −5366 to −5331 | 379.111 |
| 36 | 1509 | 1192–1229 | −2256 to −1870 | −5697 to −5660 | 357.637 |
| 37 | 1500 | 1160–1208 | −2324 to −1960 | −6028 to −5989 | 296.920 |
| 38 | 1501 | 1155–1203 | −2271 to −1960 | −6358 to −6317 | 197.705 |

[RoadPoll.v](../proofs/RoadPoll.v) verifies an accepted floor on both generated meshes throughout each box. Any covering static face with at least the witness's first-vertex height also satisfies the rounded gap test. This is conditional on the game considering that witness and selecting a face with at least that priority. The theorem does not execute the spatial list search, derive the trajectory between boxes, or establish raw inputs.

Rocq also bounds reverse vertical motion to 17.62–18.76 per accepted quarter for the delayed starts after timer 30. At integer X 2379–4900, Z −8191 to −970, or X 2328–4900, Z −2809 to −970, with Y −7600 to 0, any accepted static floor is below −8190. This covers the [failed checks on 1510 and 1515](../instrumentation/fast-reset/latealt-polls.csv) and the two eighth-check failures on 1541. [Late1541.v](../proofs/Late1541.v) covers the two fifth-check failures there. The calculator supplies the timing and position enclosures.

## How much of a route is left?

* [Floor 1220](../instrumentation/fast-reset/late1220.md) has a concrete outgoing segment. Changing the steering schedule produced 224 rebounds on 1585, then 5,942 more nearby. Granting all remaining velocity toward positive Z still leaves at least 240.403 units to BBMaths’s cuboid before Mario drops too low. This comparison excludes extra pushes and height changes. No incoming and outgoing flights have been joined.
* [Other first bounces](../instrumentation/fast-reset/latefirst.md) lead to fast landings. On 1175 every ordinary first relaunch from the tested arrival runs out of map by the fifth air movement. On 1507 a first-quarter push from 973 enables a +292.298035 relaunch toward the east. On 1170 the westward alternative still goes too far toward negative Z. These examples use different supplied starts from the 86 delayed cases.
* [Lost quarters and other actions](../instrumentation/fast-reset/lateinterrupt.md) do not rescue the old direct transfer under its conditions. A rising ceiling contact can preserve the action, but all 1,000 rising quarter boxes miss the ceilings. The four final cancellation windows on descent have floor support and no blocking ceiling. An intermediate landing and a new launch remain different possibilities.

I would prioritize a later or higher **1585 rebound after 1220**, testing the incoming and outgoing boxes together. The useful target is a state from which Mario can still reach Z 5687.269 by the last update with Y at least −4424. Test the speed and direction at that same rebound, including any additional wall correction. Separately, the first supplied slide on 1597 needs a controller approach.

## Verification

The PSS audit passed with 162 of 162 modules connected and six allowed foundations on both checks. Reproduce from the PSS project with

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RoadPoll road_poll_checked
```
