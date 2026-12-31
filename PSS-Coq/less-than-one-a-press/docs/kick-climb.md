# Can Mario keep jump kicking uphill?

**He can kick up the stairs. The ordinary chain ends on the slide.** These JP calculator runs start at the PSS window with A held. Every run breaks the box on sample 4245, leaves its star waiting and uses zero fresh A presses.

## Three tests

* **Flat floor.** Center the stick on 4411 and tap B on odd polls. Mario kicks on 4411, 4425, 4439, 4453 and 4467. Every arc peaks at −4527, exactly 60 above the room floor. The fifth kick lands on slope 778 at −4585.375 on 4477. He starts a stomach slide on 4478. The next successful B action is a backward rollout on flat 777 at 4491.
* **Turn back toward the stairs instead.** From 4411 aim at world yaw zero through 4467, then center. Tap B on 4437, 4455 and 4469. Mario lands on the room floor, walks up to −4535 and kicks onto the −4484 deck. The last kick reaches **Y −4424 just 8.524 horizontally from the star** on 4473. Tap Z on 4474. The game sees the press but stays in jump kick. He is 99 too low for [direct pickup](return-freefall.md) and cannot start the ground pound here.
* **Both wall climbs.** Keep each recorded stick sequence and add B on alternate polls after the opening kick lands. Repeat on the opposite parity. Each of the 2,247 east butt-slide updates and 2,623 west stomach-slide updates gets a fresh B in one of the two runs. Every update has `INPUT_ABOVE_SLIDE`. Position, velocity, action and the other recorded observations apart from input flags match the unmodified climbs through 6704 east and 7111 west.

## Can another button interrupt the kick?

The [button test](../instrumentation/fast-reset/kick_buttons.py) replays from the window and branches one poll at a time. For each stick pair it tries all 16 combinations of holding or releasing inherited A, pressing B, pressing Z and pressing C-up. All other buttons are up. The two exhaustive polls are on different routes.

| Changed poll | State immediately before input | Result for every one of 1,048,576 inputs |
| --- | --- | --- |
| 4474 on the stair route | Kick at Y −4424 inside the star disk | Jump kick |
| 4478 on the flat route | Freefall land on slope 778, B released on 4477 | Stomach slide |

Every signed stick pair from −128 to 127 is included at those two polls. At eight other polls, a smaller nine-by-nine grid with the same button choices also gave only one action per poll. The east inputs on 4458, 6701 and 6702 gave butt slide. West 4489, 7109 and 7110 gave stomach slide. Stair inputs on 4473 and 4475 gave jump kick. The result concerns the action at the end of that update. Later trajectories, other input histories and outside interactions remain separate.

## Why the chain breaks

PSS uses `TERRAIN_SLIDE`. Above water a floor normal Y below `0.9998477f` triggers sliding. Of 1,126 static triangles, only 63 pass that normal threshold. None of those spans any height strictly between −4484 and −3057. The next nearly flat triangles are 1391 and 1393–1395, **1,427 higher** than the deck. This leaves no ordinary staircase of nearly flat supports across either wall climb.

In `mario.c` a kick sets vertical speed to 20. In `mario_actions_airborne.c` the kick neither retriggers nor checks Z. Ordinary touchdown selects freefall land. In `mario_actions_moving.c` the landing, walking and moving punch check sliding before the held-A kick can happen. Stationary punching exits early too. B in ordinary freefall dives. During stomach slide B can roll only off the slippery terrain, and jumping from butt slide would require a new A press.

These are source rules, a static scan and finite replays. Other interruptions and other climbing actions remain separate questions. Run [kick_climb.py](../instrumentation/fast-reset/kick_climb.py) with the JP calculator from this project directory using the verified `build/climb-continuous.csv` export.

[ReturnHeight](../proofs/ReturnHeight.v) checks both maps and gives a separate bound for any number of kicks from the deck or below. Each kick gets the usual +20 initial lift, two extra units of vertical allowance and up to 78 more at landing. If each restart uses a static support passing the normal test, no such landing gets above the deck. The next arc peaks no higher than −4422 with the allowance. A different action between kicks or a dynamic support can fall outside the argument.
