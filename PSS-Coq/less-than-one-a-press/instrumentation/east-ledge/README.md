# A ledge grab can start the floor 982 charge

The [normal-entry charge](../east-charge/README.md) now reaches 982 by grabbing a different ledge much earlier on 895. The experiment below isolates a shorter approach from the road by 981. Only that specific approach still needs a way in.

**One prepared freefall on the road side of the east railing leads to a slow climb, a backward stomach slide, 1,394 returns to floor 982 and a departure at −401.114807.** The same run goes through the finish room and back uphill. The open step is reaching a compatible descending approach through normal play. The [normal rail route](../east-rail/README.md) reaches the same corner in a different action.

## Where preparation ends

[The verifier](verify.py) runs samples 34 through 794 of Kieran’s local high-speed reference movie after the stage setup. It keeps the freefall action, camera and old slide yaw of −1096. It supplies Mario’s position (−5889.504883, −3981.511475, −2230), velocity (+36, −4, 0), forward speed +36, facing yaw 16384, horizontal slide velocity (+36, 0), road floor 1404 and its height −3984.513916. The graphics position agrees with Mario’s. From this point the main line uses only controller inputs, with A released throughout.

On update 0 a neutral input catches floor 981. In `src/game/mario_step.c`, the lower wall check pushes Mario west and `check_ledge_grab` looks 60 units back across that wall. The top must be more than 100 units above the displaced position. The slow climb puts Mario at rest before he starts sliding backward. The [stick sequence](sticks.csv) steers him to the outer edge at X near −5742. Wall 768 repeatedly holds him at Z = −1828. Odd updates from 67 through 2855 see the death plane below him, and even updates return to floor 982.

| Update | Event | Signed forward speed |
| ---: | --- | ---: |
| 10 | Slow climb starts | 0 |
| 38 | Stomach slide on 981 | −1.088588 |
| 67 | First freefall at the edge | −26.685703 |
| 68 | First return to 982 | −25.755604 |
| 2351 | Departure | −333.140747 |
| 2447 | Departure | −346.076843 |
| 2557 | Departure | −360.902893 |
| 2854 | Last return | −399.994324 |
| 2855 | Final departure | −401.114807 |
| 2874 | Finish-room landing on 1794 | −384.838562 |
| 2879 | Moving uphill from the rear wall | −382.738556 |
| 2901 | Back on road 1404 | −360.738556 |
| 2908 | Reflected on floor 1415 | +353.738556 |

The [observations](observations.csv) include positions, velocities, actions and yaws. The exit uses stick (0, −117) once, (−17, −117) for 18 updates, three neutral updates, then (0, −120) twice with C-up on the first of those two. The last 29 updates are neutral. These measured speeds leave both the maximum and the connection to nim’s T11 open.

## Sensitivity and replay

At the prepared approach, pressing B immediately dives onto floor 1409. Pressing Z instead ends on floor 1404 after 18 updates. Varying only the prepared height from −4 through +4 units relative to the listed value in steps of 1/8, the first neutral input catches the ledge at every tested offset from −1.875 through +4. This tests the grab alone. Replacing the old slide yaw with 16384 still allows the climb, but the same steering leaves Mario in stomach slide at update 67.

Run `verify.py` in the Wafel JP Python environment with the local `build/pss-tyler/hsg/private-cases/exact-incoming-room.m64` as its positional argument. Each hexadecimal pair of signed bytes in the CSV gives X then Y with buttons released. The verifier supplies update 0 and the exit after update 2855. It checks the controls separately and restores the prepared approach before the main replay. The movie stays local. Kieran made the reference recordings and nim identified T11.
