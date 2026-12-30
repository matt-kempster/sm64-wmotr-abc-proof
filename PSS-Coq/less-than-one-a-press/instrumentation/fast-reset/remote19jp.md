# Remote sliding on the Japanese game

**The launch works from both supplied landing states.** In four Mupen64Plus runs Mario started the next airborne butt slide with zero vertical velocity. Even supplying −75 or +37.5 to the incoming landing did not carry that vertical speed into the launch.

| Supplied floor | Initial vertical speeds tested | First airborne floor | Forward speed | Gap above floor | Vertical speed at launch, then two updates later |
| --- | --- | --- | ---: | ---: | --- |
| 1088 | 0 and −75 | 1571 | +350.429016 | 122.808 | 0 → −4 → −8 |
| 1541 | 0 and +37.5 | 1541 | +358.672974 | 172.972 | 0 → −4 → −8 |

The [game trace](remote19jp.csv) gives the supplied state and five consecutive updates per run. Within each pair, all recorded movement fields common to both runs matched for all five updates. The zero-velocity runs additionally logged the air timer advancing from zero and the bounce state remaining zero. Blank timer and action-state cells mark fields not logged in the two additional runs. Input on row zero is omitted because the poll that produced it preceded setup.

## What was supplied

Use the JP PSS area with A already held, neutral stick and a freefall landing action (04000471) after freefall (0100088c). Set position, floor, height, facing and slide yaw as in the corresponding update-zero row. Use the same horizontal movement and slide vectors, (+356, 0) on 1088 or (0, −365) on 1541. Set peak height to feet Y and clear the action state, argument and timer. The camera settled before the measured sequence. Only held A with a centered stick followed. No attempt to enter these states from normal play is included.

On update one the game reported airborne butt slide (0300088e) with previous action butt slide (00840452) and input 172. This includes both the slide and off-floor bits. Neither the intermediate grounded action nor the wall pushes have their own displayed frame. The [109.038 gap](../../docs/remote-slide.md) right after the pushes on 1088 comes from the calculation. The emulator checks the resulting state after movement.

## Gameplay clip

The silent local clip `PSS-Remote-Sliding.mp4` uses the two zero-velocity runs recorded using the JP ROM and Rice video. It holds the first two displayed frames to make the telemetry legible, shows the next nine at one-eighth speed, then replays twelve consecutive frames at normal speed. Values are aligned to the emulator's screenshot and controller log. The animation is still changing to the seated pose when the action first reads airborne butt slide. The file contains no ROM or savestate. The [calculator and proof report](../../docs/remote-slide.md) explains the separate question of approaching 1088.
