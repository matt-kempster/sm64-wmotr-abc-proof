# Can a different vertical launch speed rescue a rebound?

**None of the 41 regions works at its scheduled 1541 landing time**, even if Mario can begin an ordinary airborne butt slide with any finite vertical speed. This is an inverse calculator result. The game still has to report a greater-than-100 drop on the launch quarter. We grant that there need be no earlier support and allow any steering after the first bounce, subject only to the ordinary vertical motion and the landing deadline.

The distinction is important. A downward launch can put Mario high enough *before* the first bounce. The same downward speed makes the bounce much stronger and keeps him high *after* it, when he needs to touch 1541.

| Launch condition | Cases surviving the inverse test, out of 164 |
| --- | ---: |
| Exact prescribed bounce speed, accounting for binary32 rounding | 0 |
| Any upward or zero launch speed, even without a 1541 deadline | 0 |
| Any vertical speed, keeping only the scheduled 1541 landing window | 0 |
| Downward speed through −75, discarding both the bounce speed and the 1541 deadline | 86 |

The last row counts unresolved intervals on 25 distinct targets. It does not demonstrate a route. The mildest remaining descent starts at a magnitude of at least **30.9814453125** on row 15, quarter 4. Across all rows, even the most generous later deadline allows at most **1.430914** downward on launch. For the [supplied JP pickup](spent1541_jp.md) alone, row 19, the corresponding limits are at least 39.2944 downward against at most 0.37195.

## What the calculator checks

The [table](lift41.csv) uses the same 41 centers, ±1 X/Z, ±0.125 horizontal speed, ±16 yaw and four possible first contact quarters as [the earlier inverse](remote19air.md). Each vertical launch interval is propagated through the entire reverse wall and floor test. The last ground movement can come from any direction. We require the usual launch drop at its endpoint.

1. **Keep the exact rebound.** With the ordinary gravity rule, each air update moves with its old vertical velocity, then subtracts 4 with a lower cap of −75. On landing, that same update includes gravity *before* the first bounce negates and halves the velocity. The age-1, 2 and 3 examples require +2, +4 and +6 respectively. We find both ends of the complete input interval by binary search on ordered binary32 values. The allowed initial velocities are tiny. At age 1 they lie in [−2⁻²², 2⁻²³]. At age 2 they lie in approximately [−7.153 × 10⁻⁷, 3.577 × 10⁻⁷], and at age 3 in approximately [−7.153 × 10⁻⁷, 5.961 × 10⁻⁷]. Zero is the only integer in each interval.
2. **Allow a different rebound.** We test initial vertical speeds in [0, 4 × age] and [−75, 0]. Higher speeds cannot produce a negative velocity at bounce time. The broad `up` and `down` columns start with eight slices of possible unsnapped Y at contact. The two `min_magnitude` columns refine each sign separately with 32 height slices and recursive bisection in launch velocity, smaller magnitudes first. A blank means the interval has been rejected. A number is a lower bound on the first unresolved bin, no wider than 1/16. Of 99 broad descent openings, 86 survive refinement, 59 on 1606 and 27 on 1601.
3. **Require the later landing time.** Read each plan’s `full_updates` and `landing_q` from the [first 19](rebound19forward.csv) or [remaining 22](rebound19extra.csv). Compute the possible post-snap heights on the initial triangle and the floor height range on 1541 at X 1493–1495, Z −2787 to −2785. Widen the latter downward by 79.05 to cover the 78-unit test with truncated Y. Simulate only vertical movement to that deadline. Greater launch velocity produces a lower or equal rebound velocity and thus a lower or equal final height. Two binary searches bound compatible initial speeds. All lower bounds exceed −75, so more negative starts fail the final height test too. Feeding these bounds back through the inverse with 32 height slices rules out every case. In 63 cases every slice lands too early. The other 101 lack a sufficient launch drop. The maximum remaining drop is 30.24808 on row 41, quarter 4.

### Why strict integer endpoints matter

An earlier loose test left six apparent openings on rows 21, 23 and 24 at first-contact quarters 1 and 2. They disappeared when we removed the vertical rounding pad. For negative integer Y bucket `j`, the real interval is open at `j−1` and closed at `j`. The smallest allowed binary32 value is the successor of `j−1`. To invert each Y movement we find the first and last binary32 operands whose rounded addition can reach the interval. A small outward pad near a one-unit ascent had added an extra possible integer floor query. The horizontal movement still uses the earlier conservative pad.

These checks assume an uninterrupted ordinary airborne butt slide before the first bounce, a fresh clock and unspent bounce, ordinary gravity and no other vertical change, wall and floor queries on the static mesh, no canceled quarter or reset in flight, and no extra vertical change before the scheduled 1541 contact. They do not exclude starting the air action without passing the ground drop test, changing the downstream timing or using a different rebound family. The inverse and the landing-time bounds are calculator checks, separate from Rocq and from controller replay.

## Reproduction

In Ubuntu-24.04 from the PSS proof directory, use the existing mesh export and [two-group input log](spent1541.md#reproduce).

```sh
p=$PWD
src=$p/instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/lift41.cpp" -o build/lift41
cd ../../../build/pss-tyler/corner-study
"$p/build/lift41" "$src/spent1541-1606.csv" "$p/build/spent1541check.log" "$src" > "$p/build/lift41.csv"
cmp "$p/build/lift41.csv" "$src/lift41.csv"
```
