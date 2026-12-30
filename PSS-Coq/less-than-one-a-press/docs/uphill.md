# Can Mario punch back up the slide?

**We can climb the tunnel with one jump kick and repeated wall contacts.** Two controller replays with inherited A get from the broken box to floor 1409 with its star still waiting. Both use the established castle setup and Kieran’s opening. From the PSS window warp onward they use only controller inputs in the JP game model. Neither demonstrates a climb to the top or a return pickup.

## Where the B press helps

We follow the [first visit](two-visits.md) through sample 4410. The box breaks on 4245 and its own star becomes tangible on 4356. The old exit dives uphill on 4435 and rolls back after reaching Z 2785.413. On this branch Mario keeps walking, turns right on the flat and faces the wall. On 4447 he presses B with the stick centered and A already held. This gives a jump kick. The same B input with A released gives a moving punch.

Ten airborne stick inputs steer Mario along the wall. He hits wall 758 on 4456, losing his forward speed. When he lands on 4457 the forward speed still reads zero, yet the stored slide velocity is (0, −10). That difference gets the climb started.

| Sample | What the stomach slide does | Floor | Y | Z |
| --- | --- | ---: | ---: | ---: |
| 4457 | Lands against the wall at X −5895 | 782 | −4579.831 | 3992.230 |
| 4458 | Starts sliding uphill | 782 | −4578.971 | 3983.403 |
| 4461 | First recorded restoration to (0, −4) | 782 | −4577.441 | 3967.837 |
| 6385 | Ends 1,928 movements with the stick centered | 1410 | −4034.567 | −1772.899 |
| 6389 | Farthest point if we **keep** the stick centered | 1389 | −4033.744 | −1780.958 |
| 6569 | With steering **from 6386** instead, reaches the next change of slope | 1409 | −3988.536 | −2194.577 |

The steered run advances uphill on all 2,112 sliding updates, gaining 591.295 in height and covering 6,186.807 along Z. The path follows floors 782 → 1659 → 1658 → 1585 → 1417 → 1410 → 1389 → 1404 → 1409. Adding a B tap on every other sliding update gives identical recorded actions, positions, velocities, yaws, floors, contacts and star events.

## Why it keeps moving

In `src/game/mario_actions_moving.c`, `update_sliding_angle` leaves one exact difference alone. Mario faces +16384, his slide points −32768 and the signed difference is −16384. He can face into the wall while moving parallel to it. The game continues reporting contact with walls 758 and 770 at X −5895. The slope and friction slow him to around three units of forward speed per update. On a slippery wall hit, `common_slide_action` multiplies the sliding speed by 0.9 and raises it to **at least four**. Reflecting a velocity parallel to the straight wall leaves it pointing uphill. That restores the stored velocity for the next update, over and over.

At wall 784 the alignment changes. Neutral steering loses contact and Mario slips back. Alternating the stick gives 184 more uphill updates, with facing alternating between +15872 and +16384 and contact renewed on alternating updates. The last sample is at X −5883.503, with stored velocity (−0.202399, −3.994876). Here even full lateral steering contributes only about +0.199744 to X. The slope on 1409 also pushes Mario away from the wall. The tested continuation turns back around Z −2199.7.

A second approach changes the landing facing by just 285 yaw units (1.57°) to +16099. It starts a **butt slide** on 4458 and needs steering on the straight. It reaches 1404 on 6408 and 1409 on 6550, after 2,093 uphill sliding updates. It ends at (−5883.660, −3988.536, −2194.500), with stored velocity (−0.075075, −2.919905) and no wall contact that update. The steering bound for the first run does not apply to this different vector.

## What about repeated punching?

On the dry inclines here, `mario.c` sets `INPUT_ABOVE_SLIDE`. Because PSS uses slide terrain, `should_begin_sliding` accepts that flag even facing uphill. Walking, crawling and moving punch check for sliding before their useful attack transitions. Stationary punching also exits on the flag in `mario_actions_object.c`. Dive and stomach slide require the flag to be clear for a B rollout. The ordinary butt-slide jump needs a fresh A press. First-person deceleration can defer the slide test while losing speed, but also skips the attack check. Releasing first person restores the slide check before the attack. This explains why the ordinary repeated-punch plan fails on this continuous slope. Other action sequences, flatter ground and other wall alignments remain open.

## What the evidence covers

[Uphill.v](../proofs/Uphill.v) checks the 0.9 and minimum-four calculation in both JP and US generated Clight, the straight-wall angles and the neutral slide arithmetic on seven triangles (including neighboring 778). It also checks the transverse slope term on 1409 and proves the first run's next X steering operation stays negative for every normalized stick magnitude and lateral sine. These checks assume the specified incoming velocities. They do not establish continued contact, a universal obstruction at 1409 or an unlimited climb. The controller evidence is JP only.

Floor 1393 is still 931.536 higher than either recorded arrival on 1409. The [working prepared return](two-visits.md) lands there at +257.650. We have yet to reach that height with the needed motion and a fresh launch, or find a different way back to the waiting star.

## Reproduce

[Replay script](../instrumentation/fast-reset/uphill.py) · [selected stomach-slide observations](../instrumentation/fast-reset/uphill.csv) · [butt-slide controller inputs](../instrumentation/fast-reset/uphill_butt.csv). The button column omits inherited A. Run from the PSS project with the existing JP setup.

```powershell
$py = '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B instrumentation/fast-reset/uphill.py ../../../build/pss-tyler/into1044/fast44.m64
```

The selected audit passed the build, proof-hole, link, assumption and integration checks (187/187 modules at this revision).

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Uphill uphill_checked
```
