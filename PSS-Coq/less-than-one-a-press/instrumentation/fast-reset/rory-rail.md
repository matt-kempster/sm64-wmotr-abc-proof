# Can the upper arch send Mario onto either tunnel rail?

**The outer rail is reachable, but it carries Mario out over the void.** The inner rail looks more useful because Mario would be moving back toward the road. [Rocq](../../proofs/RoryRail.v) excludes the inner landing from a whole family of fast approaches. It leaves room for a different angle, an earlier change of action or a bigger wall push.

These are flights from the [upper arch](rory-arch.md) on 1220. They skip Rory Coughlan’s original pin on 1541. Kieran supplied the opening. No additional A press is used.

## Four landings from the ordinary warp

Follow the arch inputs through the poll before B. The [JP replay](rory_rail.py) converts each target relative to Mario’s facing into raw stick coordinates for the current camera. The same sticks are replayed with A up throughout. Count the launch as update zero.

| Rebound | B poll and stick | Relative yaw targets, with the last update for each | Speed and facing on the rebound |
| --- | --- | --- | --- |
| 1131 on 2076 | 2040 (100, 67) | 8710 to 3, 7568 to 7, 12220 to 16, 9001 to 37 | +247.028 at −10513 |
| 1133 on 2077 | 2040 (111, 46) | 8821 to 11, 13516 to 17, 10651 to 26, 11609 to 37 | +240.108 at −8914 |
| 1389 on 2078 | 2040 (118, 23) | 41 to 4, 16384 to 38 | +215.897 at −7671 |
| 1404 on 2109 | 2071 (67, 100) | 29179 to 7, 16384 to 38 | +207.613 at −7795 |

After each list, aim 16384 while facing is negative and zero otherwise on the A-held run. On 1131 and 1133 the timer finally gives us freefall just two updates after the bounce. By then X is −7336.589 or −7190.706, west of the tunnel. The flight from 1389 hits 767. The flight from 1404 passes inside but peaks at 414.368 above the floor with A held and 165.794 with A up. It lands on 1585 in both cases.

The replay also tries 30 movement choices at each of five points per flight and A history. None of those 1,200 twelve-update branches rebounded on 981 or 982 or triggered a box, child star or pickup event. Branches stop early if Mario leaves the level.

## Why the other rail is hard to land on

Look at the 2071 launch after 34 air updates. At this point Mario is above 1421 at (−5683.441, −3647.341, −3192.847), facing −9843 at +213.020. He has to fall at least another 191 units to land on the rail. He is already moving so far west that one update later his X is −5848.701, past the entire rail. He comes down on 1404 instead.

The proof permits a different stick every update. It applies to both the JP and US mesh and direction tables. Take a checkpoint with the following properties.

* Mario’s Y is in [−3650, −3635], with a projected upward static floor at most five units above him or 505 below. His facing is between −22000 and −8192. No specific starting X or Z is assumed.
* From there use the airborne steering relation of [RorySteering](../../proofs/RorySteering.v), with speed after each update in [175, 281]. The velocity uses the new facing. The final update can contribute any fraction between zero and one.
* Use ordinary terminal descent of 75 per update, allowing the landing plane from one unit below the predicted height to 80 above. Allow up to six extra units each toward positive X and positive Z in total, including wall pushes, rounding and floor projection.

Every one of the 1,126 triangles in each build was checked. The floor condition forces X ≤ −5599, Z ≤ −3660, or X + Z ≤ −8700. In the first case Mario must travel at least 257.5 units west in the time required to fall. In the other cases the bounds on forward travel and travel along the diagonal stop him reaching either face in time. A change of action, a different checkpoint, a slower approach or corrections outside those budgets can change this conclusion. The replay checks the numerical assumptions on the way to all four actual rebounds, including the fractional final step.

## How often did those conditions come up?

The [geometry screen](rory_rail.cpp) samples 7,000 steering plans per archived departure of speed at least 180. Of 5,040,000 profiles, 727,105 still had an airborne slide and the required floor gap after 34 full updates. Of those, 705,457 had speed 190–280 and Y in the checkpoint band. Every one of those 705,457 had yaw in the proof’s range. This tests the checkpoint, not all subsequent proof premises. Profiles need not be distinct.

No first rebound on 981 or 982 appeared in the late western group (update 31 or later, X ≤ −5300). All 25,585 rebounds on 1131 and 23,010 on 1133 saw the void floor on the next update with the 16384 steering policy. Of four follow-up policies, the largest observed gap inside the tunnel was 457.305 after a 1585 rebound. The best on 1408 was 456.871. This screen uses ideal relative inputs, no ceiling handling, and only the simplified first rebound and slide logic. The gap counts full simulated airborne updates through 24 after the rebound. It is a search result.

## Run the checks

Use the JP Wafel Python with `-B` on [rory_rail.py](rory_rail.py), followed by `build/pss-tyler/into1044/fast44.m64` and `build/pss-tyler/corner-study/surfaces`. Use the [archived survey instructions](rory-archive/README.md) to generate the 996 launch rows and compile [rory_rail.cpp](rory_rail.cpp) with the same settings. Run the PSS audit from the project directory with `bash pipeline/discipline-check.sh --full-build`.
