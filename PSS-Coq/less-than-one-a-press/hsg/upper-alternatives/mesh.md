# Searching for a second upper charging station

The entrance to the right rail at Z ≈ −2760 supports the same kind of repeated backward landing as the crossbeam at Z = −1618. In a **prepared JP test**, Mario gained about 101 speed there. The perpendicular rail face interfered near 200, as it did at the crossbeam. The tests on this page supply the initial position and motion. They are independent of the controller approach from normal entry.

## Geometry screen

The [survey](mesh-survey.py) reads the [PSS collision file](../../../../../reference-sm64-decomp/levels/pss/areas/1/collision.inc.c). It identifies 467 upward-facing floor triangles and 606 wall triangles. Of the floor edges, 359 occur only once when matched by their two 3D endpoints. Those are candidates for leaving the floor. The screen skips floors with normal Y below 0.2923717 because the [landing code](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L1763) would push Mario off.

For each remaining edge, intersect it with the plane 50 units in front of each wall. Measure wall distance at floor height, then use broad projection bounds. The wall’s vertical range, padded by four units, must intersect the interval from 30 to 150 units above the floor. The wall’s horizontal projection gets 101 units of extra room on each end. The survey groups intersections by floor, position rounded to 0.01 units and downhill projection rounded to five decimals. This gives [96 clusters](mesh-centres.csv).

The downhill projection is the negative horizontal dot product of the floor and wall unit normals. This estimates how much of the downhill slope assists travel straight at the wall. On a very slippery surface, the [ground update](../../../../../reference-sm64-decomp/src/game/mario_actions_moving.c#L238) applies ten times the slope component before drag. In a straight high-speed backward [air update](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c#L216), full backward input still costs 0.35 + 2 − 1.5 = 0.85 speed. A projection of 0.085 would just offset that loss in this approximation. The survey retains clusters starting at 0.08 for closer inspection.

| Location | X at geometric edge | Z | Downhill projection | Result |
| --- | ---: | ---: | ---: | --- |
| Two earlier crossbeams | 1456 or 2275 | 1765 and 133 | 0.00517 and 0.00423 | Too little slope for this straight high-speed cycle |
| Last crossbeam | 1456 or 2275 | −1618 | 0.09928 | Two candidates, including the [known right edge](../upper-charge/README.md) |
| Rail entrances | 1456 or 2275 | ≈ −2760 | 0.09928 | Two more candidates, with front faces near 894 and 881 |
| Lower rails | Six floor and edge combinations | −1828 | 0.10935 to 0.13992 | Includes Kieran’s charging rail and its eastern counterpart |

Four of the ten retained clusters are on the upper road. All four lie at the two ends of the same road section. The centers above are geometric coordinates, not controller targets. The game truncates X and Z before testing the floor. For example, the right edge extends to just under X = 2276. This screen can include false positives and miss other techniques. It assumes one front plane at a 50-unit offset, an unpaired edge and motion near the wall normal. It does not cover all multiple-wall pushes, shared seams, oblique cycles, lower-radius-only contacts or other actions.

## Prepared test at the right rail entrance

Start on floor 1541 at (2275.949951, −1940.011230, −2760.006836) in a backward freefall landing at −100 with yaw 0. Front wall 881 has horizontal normal proportional to (1, 103). Its push shifts Mario slightly toward +X. A small component of velocity toward −X offsets that shift.

| Update | Signed speed | Observation |
| ---: | ---: | --- |
| 1422 | −199.908 | Landing on the edge after 711 complete cycles |
| 1423 | −200.901 | Ground probe at Z = −2809.981934. Only front face 881 pushes Mario. He enters freefall. |
| 1424 | −200.050 | Stick (10, −108) puts the air probe at Z = −2810.017578. Faces 881 and 890 move him to X = 2225.485596. |
| 1425 | −197.022 | Neutral input starts a stomach slide. |
| 1426 | −99.207 | The next update uses the capped slide components. |

A second test starts at the same position with **−360.845 and yaw 0**, giving Mario the desired magnitude in the charging direction. This differs from the westward +360.845 launch. All 65,536 unbuttoned next sticks entered a stomach slide. X ranged from 2211.821533 to 2225. With (40, −66), the first probe reached Z = −2850.019043 and hit wall 890. Speed briefly reached −361.838 and fell to −99.207 on the next neutral update. Changing the stick on this supplied landing cannot maintain the charging cycle.

Run [mesh-survey.py](mesh-survey.py) to check the geometric clusters. Run [mesh-probes.py](mesh-probes.py) in the workspace Wafel JP environment with the local `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` as its positional argument. Add `--all-sticks` to repeat the second sweep. The verifier uses the [earlier setup](../upper-charge/charge-replay.py) for the landing action and then supplies the values described above. [Repeated charging inputs](mesh-inputs.csv) · [JP measurements](mesh-jp.csv). Kieran made the reference recordings. nim identified T11.
