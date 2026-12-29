# Can a late wall turn feed the freefall above 1541?

**I couldn’t find a place for the last turn.** Work one movement back from the [closest JP pickup](../../docs/pin-landing.md#the-closest-pickup-so-far). At X 2172.887, the right speed is already pointing so far west that the previous position needs X between 2386.38 and 2400.26. The road stops at 2275. At the height of that flight, the east edge wall is too low, and the arch is too far uphill. The starting position for the earlier movement would still be over the void.

The [calculator](pin_turn_geometry.cpp) runs backward using the static mesh and movement tables from [motion.h](../late-1042/search/motion.h). This is a conditional interval calculation. It does not replay new controller inputs or verify execution of the game in Rocq.

## Try the three supplied starts

I screened the whole box X 2172…2200, Z −2126…−2097, Y −1876…−1863, speed +290…+320, yaw −24368, vertical speed −20 or −16. At each quarter I checked whether **any** wall query could output the position required for the remaining flight. No possible last push appeared in the two histories below. This includes simultaneous triangle contacts, the two air queries and the body checks between updates.

| Supplied start | Lowest X one update earlier | Lowest X at ordinary drop | Lowest X at earlier rebound |
|---|---:|---:|---:|
| Closer pickup, −20 | 2386.38 | 3239.20 | 4007.48 |
| Four-unit shift, −20 | 2392.88 | 3249.53 | 4021.52 |
| Sideways throughout, −16 | 2413.66 | 3056.32 | 4001.43 |

For an ordinary drop from zero vertical speed, gravity takes five or four updates respectively. The other idea was to steer first in airborne butt slide and then let the timer transfer Mario into freefall. With A held, a launch from vertical speed zero and a rebound on update *j* give upward speed min(2*j*, 37.5). To be in freefall at either exact vertical speed above, the timer needs at least 30 prior updates before switching. The only qualifying uncapped rebound is on update 18, followed by 14 or 13 movements. A capped rebound leaves a half-unit fraction. Even allowing up to 512 yaw units per update back toward that rebound, no support extends nearly that far east at the required height.

## Skip those starts entirely

The second screen aims at the **landing**. It allows X 1460…1466, Z −2787…−2782, intended Y before snapping −1948…−1942, forward speed +301…+303, and yaw −24496…−24240. I let Mario land on any quarter of the last update. Each earlier wall query can move the predecessor box. To survive the test, the final box has to meet at least one possible supporting triangle.

| Approach | Vertical velocity used on the landing movement | Cases with a possible origin |
|---|---|---:|
| Ordinary freefall from vertical speed zero | −20 through −72 by 4 | 0 of 56 |
| Timer transfer after an uncapped bounce | −20 through −36 by 4, with enough prior updates to switch | 0 of 40 |
| Timer transfer after a +37.5 bounce | −18.5 through −34.5 by 4 | 0 of 20 |

The cases count timing choices. Each covers ranges of positions, headings and speeds. A shallower final step at vertical speed −16 through zero also fails if the preceding position must be above the road. Inverting the last quarter leaves Mario at least 0.2817 **below** the queried road. No eligible final push or initial body push bridges that discrepancy.

## How strong is this?

The test uses independent component intervals, allowing sideways speed up to 10 and speed changes of −2.86 to +0.16 per update. Freefall uses a fixed facing. After a bounce the earlier headings may spread by up to 512 per steering update. Static wall tests use the original query point and sum the pushes in mesh order. Uncertain contacts retain both possibilities. The inverse keeps entire unresolved boxes after subdivision. For a drop I also reverse the last ground wall passes and allow ±130 movement per horizontal axis from the last support. The support check expands X and Z for truncation, allows ±1 in Y and ignores floor selection order. The bounce must be on a floor with normal Y at least 0.9848077.

The screen assumes ordinary uninterrupted air motion between the drop or rebound and landing, with quarter increments applied, no vertical correction until touchdown, no horizontal velocity reset and no wind or other objects. A stopped quarter, a ceiling, a different action or impulse, a different landing, deeper floor penetration or vertical speeds outside the lists can change the result. The calculation does not give a global impossibility result. Wider target boxes can retain spurious predecessors because the horizontal intervals lose correlations.

From the PSS proof directory in Ubuntu-24.04 with the existing local mesh, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_turn_geometry.cpp -o build/pin_turn_geometry
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_turn_geometry")
```
