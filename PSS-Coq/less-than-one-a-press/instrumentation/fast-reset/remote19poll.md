# When Mario is above the floor at the first slide update

These three local checks use the static PSS calculator. Each supplies a starting state. None demonstrates inputs from level entry. No contact in the table has an overhead obstruction. The ceiling query returns the sentinel 20000 throughout.

| Supplied start | What the calculator checks | Gap to the floor |
| --- | --- | --- |
| On 1088 at (−3930, 3113, 1672) | The poll hits 822 then 866 at radius 50. The radius-24 pass is clear. Mario moves to (−3892.613, 3113, 1722.386) above live floor 1571. | 109.038 |
| Airborne butt slide toward 1493 | An unobstructed air quarter lands at (220, −2405.000, −6820). The next poll hits 1184 then 1194 at radius 50, with the radius-24 pass clear. Mario starts the slide update above 1490 at (227.844, −2405.000, −6722.390). | 19.170 |
| Freefall landing action at (2000, −1740, −2400) | With no walls in either pass, the selected floor is 1541. The first ground quarter also sees no walls and queries 1541 at X 2000, Z −2489.225341796875. | 164.092 at poll, 172.972 at the first quarter |

**Why the three checks differ**

1. The 1088 example shows that the frame-start geometry checks can move Mario off his support by more than 100 units. Supply +356 at yaw +16384, a freefall landing and neutral stick. The new floor faces +15097. The first quarter carries +350.429 to X −3806.124 and Z 1722.433, now 122.808 above 1571. The [inverse check](remote19last.cpp) rules out arriving at the starting point by an ordinary resolved landing in the tested height band. See the [route report](../../docs/remote-slide.md).
2. The 1493 example includes the incoming quarter. Supply position (135.36441, −2418.25, −6847.52832), timer 20, speed +357.35, yaw +13104, vertical velocity −75 and neutral stick. The selected floor at the start is far below on 1653. The air update takes the speed to +356. **No prior bounce is required.** The first landing has floor normal Y 0.969872, below the 0.9848077 bounce threshold in `act_butt_slide_air`. The action changes to butt slide at contact. The next poll opens the gap. With ideal full stick along stored slide yaw, the slide velocity has magnitude 355.412 and quarter one settles back onto 1493. This is a gap at the first movement, below the threshold for `INPUT_OFF_FLOOR`.
3. The 1541 example supplies the **landing action already above the road**, with forward speed +365, matching stored velocity, yaw −32768 and neutral stick. It assumes the ordinary PSS very slippery class and no competing action or button transition. In `common_landing_cancels` sliding takes priority over the off-floor check. Zero analog magnitude leaves the loss factor at 0.98 even if the stored slide yaw differs. The slope and loss give Z velocity −358.672974 for this movement before the stored velocity cap matters. The first quarter leaves the ground. How Mario could acquire the initial remote landing action remains open.

**Reproduce** from `PSS-Coq/less-than-one-a-press` with the existing local `surfaces` export and `build` directory.

```sh
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp \
  -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/remote19poll.cpp -o build/remote19poll
check="$PWD/build/remote19poll"
(cd ../../../build/pss-tyler/corner-study && "$check")
```

The program checks mesh contacts and binary32 movement for these cases. The action conditions above follow the source branches in `mario.c`, `mario_actions_airborne.c`, `mario_actions_moving.c` and `mario_step.c`. The calculator does not execute the full game or certify those branches in Rocq.
