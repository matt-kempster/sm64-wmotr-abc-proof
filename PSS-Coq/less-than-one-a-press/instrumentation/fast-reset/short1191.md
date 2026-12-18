# Three movements from 1191 to 1189

The JP simulation collects the box star from two **prepared** positions on
floor 1502. Both starts keep the incoming facing of the earlier row 5057 test.
Neither is a controller route. In addition to the earlier supplied yaw +1130
after 3629, these examples change position and subtract two speed units after
3670, then supply yaw −7408 after 3673. The earlier 5057 example used that
last change on 3674 and took five movements after 1191 to turn on 1189.
The new line takes three, so it can enter two units slower and leave 1189
with the same +314.780701.

| Sample after update | What happened for the first position | Speed | Facing |
| --- | --- | ---: | ---: |
| 3670 | Supply X 1385, Z −6109 and corresponding ground height | +318.780701 | +19774 |
| 3671 | Push on 1190 then 1191, leave at X 1664.420, Z −6197.187 | −317.780701 | −32044 |
| 3673 | Coast to X 1707.619, Z −5572.384 on floor 1508 | −315.780701 | −32044 before change |
| 3674 | After supplying −7408, turn on 1189 at X 1899.353, Z −5802.133 | +314.780701 | −14242 |
| 3678 | Contact 903 then 1034 at nim's T11 and enter freefall | +310.780701 | −14242 |
| 3680 | Land on 1033 | +307.901367 | −14242 |

The other start uses Z −6108. For both, play row 5057's remaining inputs two
samples earlier and change just the stick on 3685 to (78, −78). With A held
from entry, the box responds on 3739, the child appears on 3748, and Mario
collects that star on 3851. The same timing without the stick change misses
the box. Both A-up comparisons reach the pair and miss the box through 3853,
with and without the stick change.

## Finite screens

The C++ model uses grounded first-person deceleration, ending each test at a
drop or lost floor. Initial ground is queried at Y −2100 with floor IDs
1450–1550. Only a turning first update on 1191 or 1192 counts as a start.
A pair means adjacent 903 and 1034/1038 contacts in one upper-wall query
during movement. A candidate drop also requires positive speed and X ≥ 919.

* With yaw +19774, test every integral X from 1320 through 1460 and Z from
  −6320 through −6000. After the first turn require two steps without a
  turn, X in [1600, 1800] and Z in [−5700, −5400]. Supply −7408. At
  +318.780701, 23,046 starts yield 5,079 immediate 1189/1190 exits. From
  exits within 45 horizontal units of (1899.43042, −5802.00293), four more
  movements yield two candidate drops. At +320.780701 there were 22,893
  starts, 5,156 exits and zero pairs in the same screen.
* With **no heading change supplied after 1191**, also test negative incoming
  speeds. Use X 1400–1575 by 3, Z −6080 to −5820 by 5, and incoming yaw
  twice the 1191 normal angle minus each value from −8352 to −6768 by 16.
  Look up to 12 movements beyond the first turn. At −289.083801, 93,529
  starts produced no positive-speed 1189/1190 turn at yaw −14592 through
  −13984. At −320.780701, 129,093 starts produced 4,130 such turns but
  neither grid reached the pair. The closest qualifying exit was 390.439
  horizontal units from the reference. JP reproduced its four turns on
  1037, 1190, 1037 and 1190, ending at +307.780701, yaw −13988 on 3683.
* A separate stress test supplies −395, X 1470–1552 by 3, Z −6010 to −5800
  by 5 and the same yaw formula with −9000 to −7320 by 24. Among 50,881
  starts there were 330 pair updates and 49 candidate drops. JP confirmed
  one starting at X 1521, Z −5945, yaw −4422 with no later edits. It turns
  on 1191, 1037 and 1190, leaves via 903/1038 at +385 on 3680 and lands on
  **1032**, so this is evidence of a geometric connection only. The replay
  ends on 3683. Controller access to this negative speed here is unknown.

These finite searches give neither a minimum speed nor an impossibility
result. The more promising target for a controller search is the earlier
turn on floor 1508. A way to select that facing during deceleration and
a way to reach its precursor still need to be found.

## Reproduce

Use the existing local corner-study geometry tables and the private movie.
Run the following from the workspace root in Ubuntu-24.04.

```sh
f=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/shorter1191
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$f/short1191.cpp" -o build/pss-tyler/shorter1191/scan
(cd build/pss-tyler/corner-study && ../shorter1191/scan)
```

Run the JP checks with the local Wafel interpreter in PowerShell.

```powershell
$f = "reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
& reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe -B "$f/short1191.py" build/pss-tyler/hsg/private-cases/exact-incoming-room.m64
```
