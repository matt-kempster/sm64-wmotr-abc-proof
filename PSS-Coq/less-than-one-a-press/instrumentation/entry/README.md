# Charging from slow landings in PSS

Seven of the ten [survey candidates](../../hsg/upper-alternatives/mesh.md) support repeated backward departures and returns in Wafel JP with **zero signed forward speed** on the supplied first landing. Three start with both horizontal velocity components zero. Four start with a small sideways component. The trials supply the landing position, action, orientation, floor and motion. They leave open how slowly a player can reach those states from the normal spawn.

| Floor and front wall | Initial X velocity | Most negative signed speed | Most negative return | Complete returns |
| --- | ---: | ---: | ---: | ---: |
| 1220 and 1687 | −0.0055 | −200.863 | −199.989 | 1,500 |
| 1541 and 1667 | +0.005 | −200.965 | −199.973 | 1,325 |
| 1220 and 894 | −0.0055 | −200.863 | −199.989 | 1,500 |
| 1541 and 881 | 0 | −200.923 | −199.931 | 1,325 |
| 1131 and 767 | 0 | −400.949 | −399.570 | 735 |
| 982 and 768 | +0.02 | −400.966 | −399.846 | 1,437 |
| 981 and 768 | 0 | −200.925 | −199.832 | 765 |

The initial Z velocity is zero throughout this table. The fastest readings are departures. On floor 981 the first freefall step sees floor 1409 about 103 units below Mario. Each return finds 981 again. On the other six successful lines the freefall step sees the death plane. Separate tests starting at −100 with 0.35 sideways speed gained magnitude in 30 returns at each of these seven spots.

The two placements apiece on 1133, 1408 and 1409 missed their candidate fronts on the first update. The 1409 trials contacted side wall 784. Each test used one particular stick. Other approaches remain open. The table gives observed speeds for fixed inputs, with no claim of optimality.

## All unbuttoned sticks from seven fixed landings

[The final-stick sweep](sweep.py) restores the landing immediately before the most negative departure in each zero-forward run. It compares every signed-byte stick pair on that one update, with all buttons released. The [results](sweep.csv) count freefalls, then freefalls that contact a front triangle, then departures keeping the same narrow edge conditions as the replay. These checks require unchanged Y, X within one unit of the setup, Z within 0.03 of the setup and a floor more than 100 units below. The floor must be 1409 for the 981 trial and the death plane for the other six.

| Floor and front wall | Update | Front freefalls | Edge departures | Fastest edge speed | Stick (X, Y) | Fastest speed in any action |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1220 and 1687 | 2859 | 27,237 | 9,165 | −200.928589 | (16, −76) | −200.967651 |
| 1541 and 1667 | 2651 | 30,706 | 9,551 | −200.965591 | (−8, −128) | −200.966324 |
| 1220 and 894 | 2859 | 27,237 | 9,171 | −200.928589 | (16, −76) | −200.967636 |
| 1541 and 881 | 2651 | 30,723 | 9,569 | −200.924255 | (−8, −128) | −200.924957 |
| 1131 and 767 | 1471 | 30,940 | 4,990 | −400.949097 | (−8, −128) | −400.950256 |
| 982 and 768 | 2875 | 30,553 | 5,098 | −400.966339 | (8, −128) | −400.967316 |
| 981 and 768 | 1531 | 9,549 | 9,368 | −200.925247 | (−8, −128) | −200.925766 |

The fastest result at every site was a stomach slide. Requiring an edge departure lowered the available magnitude by less than 0.040 in every case. No stick produced positive forward speed on these seven updates.

The minimum signed value is the fastest backward speed. The stick coordinates following each minimum identify the first tied pair in ascending X then Y order. The test does not vary the earlier inputs, press buttons or require that the next air update returns to the edge.

## Replay

Run [probe.py](probe.py) in the workspace Wafel JP Python runtime with the local `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` file as its positional argument. The [common setup](../../hsg/upper-charge/charge-replay.py) verifies the prefix of Kieran’s movie and supplies a freefall landing. The probe replaces the position, floor, velocity and yaw fields for each trial, preserving the landing action and vertical velocity of −4. Slide yaw points toward the wall and facing yaw points away. The input sequences were selected by steering the ground step just outside the support edge and searching for a landing close to the edge on the next update.

[Stick data](sticks.csv) uses consecutive pairs of signed bytes in hexadecimal, X followed by Y. All buttons are released. The verifier checks each update for a wall push, edge position, action, floor and button state, and compares the results with the [measurements](measurements.csv). The movie and savestate are local inputs. Kieran developed the reference recordings. nim previously identified T11.

Run `sweep.py` with the same movie argument to repeat the 458,752 final-stick checks. To test only selected spots, append `--spots` followed by their numeric IDs from the CSV.
