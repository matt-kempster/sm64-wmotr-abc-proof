# Can horizontal overlaps on 1511 and 1515 lower the launch minimum?

**No cheaper box-star pickup emerged.** In the local ground model, Mario cannot keep the relevant horizontal overlap at road height. In JP, putting him **below** floor 1511 produces a real 903 → 1038 drop as slowly as +195.947723. That preparation lands back on 1511. A different slide reaches the same corrected X and Z as the [successful 1510 slide](slide-components.md) but misses the rail because the height and motion differ. The [verified 1510 minimum](../../docs/t11-minimum.md) stands under its assumptions.

nim identified T11. Kieran made the reference recordings. The new tests supply starting states inside PSS. There is no known controller route to the low Y values.

## What the JP game does

The [JP comparisons](neighbor.py) replay the same deceleration or butt-slide approaches as the [earlier slide study](slide-components.md). Each case compares the actual road height at the supplied X and Z, the lowered Y listed here and one binary32 step above that Y. The game tests the initial position for walls before moving. Both the road height and the one-step-higher control fail to produce the pair in every case.

| Action | X, Z on 1511 | Lowered Y | Below the floor | Launch speed | Launch yaw | Corrected X |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Deceleration | 942.0625, −5642 | −2442.603516 | 59.955566 | +195.947723 | −5280 | 919.016113 |
| Deceleration | 956.9375, −5664 | −2438.631104 | 54.417236 | +305.567902 | −5600 | 919.131714 |
| Butt slide | 953.872986, −5666 | −2439.449463 | **54.369629** | +305.986938 | −13597 | 919.000305 |

All three lowered starts produce the pair on the first quarter and leave Mario airborne over the death floor. With inherited A and no other buttons, the next update gives the following outcomes across **65,536 raw stick pairs per case**.

* The two deceleration drops always land back on 1511, in freefall land.
* The butt-slide drop always gets a single push from 903 and remains over the death floor.

The A-up comparisons with the same single continuation stick give the same outcome in each case. These next-update checks do not cover alternate buttons, later recoveries or all possible facing angles.

The deceleration inputs supply one more unit of speed before the movement. The butt slide retains the control's original yaw −14109, supplies +311.25 and slide components −144.9512939453125 and +277.415557861328125, then uses a neutral stick. Here the movement components are −143.663666 and +270.164307. Mario leaves at X 919.000305 and Z −5597.579102, matching the successful slide horizontally, but over 70 units lower.

## Which cells could work?

[Rocq checks a stronger bound on 1515](../../proofs/T11Neighbors.v). For this direct quarter, even allowing an initial overlap, horizontal length must exceed 307.53. The rounded slide speed under the component bounds is at least 307.5. On 1511 a direct exit with horizontal length ≤ 307 starts at X < 993 in the horizontal radius of the inner plane. That theorem leaves Y and the previous movement open. The following checks investigate those two issues.

The [static calculation](neighbor-envelope.cpp) uses the same JP triangles as the [Rocq neighbor result](../../proofs/T11Neighbors.v). These additional checks are outside Rocq. They consider a ground quarter with horizontal velocity length at most 307, raw X ≤ 919 at the upper query, the two radius-50 contacts 903 → 1034 or 1038 and corrected X ≥ 919. There must be no other pushes in that upper query.

The [correction bound](../../proofs/T11Sharp.v) requires raw Z above −5600.42041015625. The two contacts can increase X by less than 48, so their query is well within the X range used by that bound. For integer floor cell (i, j) with positive X and negative Z, allow X from i to i+1 and Z from j−1 to j, including both endpoints for screening. The distance needed to reach X ≤ 919 and Z above the cutoff must fit within one quarter of 307 multiplied by the floor normal Y. Add 0.002 units for binary32 rounding, more than twice the combined coordinate allowance used by the direct-step proofs.

* **1515** has no qualifying cells. Even its most favorable cell (993, −5614) needs about 307.528 horizontal speed by this conservative calculation. A JP control at (994, −5613) also misses the pair.
* **1511** has 2,224 candidate cells. All lie within the radius of wall 1038. Plane distances over the cell rectangles range from 0.028809 to 28.388672. At the floor height plus 60, the upper probe falls inside the wall projection in every case. The smallest vertical margins are 54.2214 above the bottom and 9.0959 below the shared diagonal.

At horizontal length ≤ 305.9871, limiting X further by the distance left after the necessary Z movement gives a minimum downward gap of about **54.3682** to the bottom edge before rounding the projected-edge test. The JP butt-slide example gets within 0.0015 of this estimate. This measures clearance under the wall at the starting point. It does not assign a minimum displacement to all possible routes.

## Could another quarter or a lower push help?

[The initial probes](../../../../../reference-sm64-decomp/src/game/mario.c#L1314-L1322) run upper then lower. [Each ground quarter](../../../../../reference-sm64-decomp/src/game/mario_step.c#L258-L337) runs lower then upper, using the previous Y for both. The next floor height is assigned afterward.

The rectangle check uses the local JP static wall list in surface order, upper or lower query inputs inside X 460…1580, Z −6080…−5000 and query heights −2590…−2100. It branches over subsets of potential wall pushes, retaining a wall whenever its projected horizontal extent and plane-distance interval permit a hit. It relaxes the edge tests and uses the same original query point for the offsets within one call. Surviving rectangles are subdivided from side 2 to 1/16. Counts are tests of possible lists, not counts of real contacts.

| Question | Model result |
| --- | --- |
| Could a lower push directly feed the final upper pair? | No surviving nonempty list among 116,064 checks. |
| Could the previous upper push leave Mario in a candidate cell? | No surviving nonempty list among 250,878 checks. |
| Could a lower push end at one of these positions? | Only 1034, 1038 or both could survive the relaxed test. |
| Could a nonempty initial upper push feed such an initial lower push? | No surviving list. For an uncorrected road start, the upper probe already hits the combined projection at all 2,460 candidate road cells for that lower probe. |

For quarters 2 through 4, allow the previous lower pushes above. Together they add less than 47 to X and subtract less than 85 from Z. A quarter moves less than 77 along either axis and Z must be increasing for this launch. For every candidate cell, the calculation takes the minimum and maximum earlier road heights over the resulting enlarged rectangle. The previous floor table covers upward triangles 1450…1650 at heights −2500…−2200. The local table finds 1503, 1504, 1510, 1511 and 1515.

Even at those extremes the previous upper probe is at least 19.2629 above the lower edge and 18.4392 below the upper edge of the combined 1038 and 1034 projection. For 466 cells, the earlier height range reaches the shared diagonal. The calculation checks the two nearest binary32 heights around that diagonal at **all 2,670,593 binary32 X values from 830 through 993**. The two directed edge tests are monotone in opposite directions and leave no gap. Thus the previous upper probe still pushes Mario out of the candidate strip under these conditions.

These exclusions assume ordinary ground quarters sharing velocity within one update, the listed local static surfaces and probes, and an on-floor road height at the relevant previous quarter or initial start. They do not handle a different probe sequence, a height mismatch, a different surface family or a recovery with corrected X below 919.

## Additional lowered-start search

For each candidate cell the model samples X in sixteenths above 919, Z at the cell's upper end and Y immediately below the initial lower edge of 1038. It varies facing around the direction to (919, −5600.42041015625) in table increments and sets speed to reach X near 919. Of the resulting trials below +305.9869995, 438,822 produce the paired drop with corrected X ≥ 919. For each, the [approximate air screen](../late-1042/search/air.h) tests 16 evenly spaced first directions and a fixed second direction. Among 7,021,152 checks there are 3,953,918 landings on 1511, 2,406,542 without a landing in two updates and 660,692 early wall stops. None lands on 1033. Air estimates omit full action selection and camera handling.

## Reproduction

Use the [guide variables](../../docs/guide.md) and the existing [JP surface dump](../late-1042/search/README.md). The optional sweep checks every first stick after the three supplied drops.

```powershell
& $python -B "$pss/instrumentation/contact-306/neighbor.py" $movie --sweep
```

In Ubuntu-24.04 from the workspace root run

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/contact-306
mkdir -p build/pss-tyler/neighbor1511
g++ -O3 -ffp-contract=off -std=c++17 -Ireference-sm64-decomp/include "$f/neighbor-envelope.cpp" -o build/pss-tyler/neighbor1511/envelope
(cd build/pss-tyler/corner-study && ../neighbor1511/envelope)
```
