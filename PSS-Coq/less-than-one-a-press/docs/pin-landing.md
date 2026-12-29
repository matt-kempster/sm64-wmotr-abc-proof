# Landing just inside Rory’s corner

**The JP replay collects the box star without a single braking update.** Start Mario in a supplied freefall and land four units east and four downhill of [Approach B](pin-last-wall.md). The automatic butt slide catches Rory Coughlan’s two walls for one quarter-step. It launches him on the next one. Getting into that freefall from normal entry is still open.

[Guardrail overview](rory-pin.md) · [Rocq](../proofs/PinLanding.v) · [JP landing checks](../instrumentation/fast-reset/pin_land_jp.py) · [Pickup replay](../instrumentation/fast-reset/pin_launch_jp.py) · [187 raw inputs](../instrumentation/fast-reset/pin_launch_pads.csv)

## Why a few units matter

At X 1460, Z −2782, four neutral freefall updates land Mario on 1220 at Y −1942.206299 with exactly +301.6285400390625 and facing −24368. This reproduces the position, speed and facing of Approach B. His action is freefall land. The old route needs braking for 43 updates.

On this dry slope the game sets input mask 0x0008, `INPUT_ABOVE_SLIDE`. In the ordinary landing handler, the positive sliding check comes before C-up and ordinary landing slowdown. The downhill yaw is −32768. Mario faces within 8400 yaw units of it, so beginning a slide selects butt slide. The game applies the full velocity on the first slide and caps the stored slide vector for the next update. That gives Mario one chance to leave the road fast.

I tried all 65,536 raw stick pairs on the update after that neutral landing with inherited A and no other buttons. Of these, 44,348 went airborne and 21,188 stayed in butt slide. None entered braking. The fastest airborne result was +302.316223 at (−126, 51). The fastest grounded result was +302.317383 at (−128, 54), with four pairs of pushes from 894 and 1050. Separate centered C-up, B and Z tests all gave the same +296.270905 launch as centered input alone. These observations cover one landing context.

The successful landing adds +10 sideways on the last freefall update. That changes the horizontal vector even though the displayed forward speed and facing agree with Approach B. Here is what the same inputs do at two different positions with that sideways component.

| Landing X, Z | Contacts on the first slide | Airborne X, Y, Z | Box star |
|---|---|---|---|
| 1460, −2782 | 893 and 894 on quarter one | 1402.739380, −1942.206299, −2760 | Miss |
| 1464, −2786 | 894 and 1050 on quarter one, 894 twice on quarter two | 1448.598389, −1940.011230, −2760 | Collected |

Both launch at **+300.660400, yaw −23856**. The pair pushes Mario back onto the road long enough to start his flight 45.859 units farther east and 2.195 higher. There is no need to hold the corner for a charge or press B.

## The JP replay

The starting context comes from Kieran’s opening. The test supplies freefall, position, velocity, facing, stored slide yaw, support and camera conditions once. All later movement comes from controller inputs. Each row below starts at +307.028564453125, with facing and initial slide yaw −24368. The first three sticks in the second row point sideways as the camera turns.

| Initial X, Y, Z | Vertical speed | Inputs at −4, −3 and −2 |
|---|---:|---|
| 2178.4287109375, −1863, −2102.978515625 | −20 | Centered throughout |
| 2199.21484375, −1875.6053466796875, −2124.6103515625 | −16 | (−123, −128), (−102, −128), (−82, −125) |

Both then use the same fixed inputs. A was already held and stays held. The only added button is Z for one update. The replay checks for a new A press on each update. The [object observer](../instrumentation/fast-reset/controller_observe.py) checks the star’s parent and the object Mario actually collects.

| Update | What happens |
|---:|---|
| −1 | (−68, −128) adds the sideways component. Touchdown at (1464, −1942.605347, −2786) on 1220 at +301.628540 and facing −24368. |
| 0 | (−127, −59) gives +8198 relative to stored slide yaw. Mario leaves the road on quarter two. |
| 40 | Rebound on 1585 at (−6819, −4152.040527, −529.578247). Speed +258.347534 and vertical speed +37.5. |
| 56–57 | The gap reaches 500.760742 over 778. Above 500 with the airborne timer past 30, the next update enters freefall. |
| 65–66 | Mario reaches (−6385.662109, −4414.540527, 5769.242676), about one horizontal unit from the box center. Press Z. |
| 70, 79, 182 | Box action 3, its child star detected, then the child collected. |

With A up for the same 187 updates, Mario makes the same landing, launch and rebound. He has only 138.885742 clearance at +56, stays in airborne butt slide on +57 and misses the box. This comparison leaves other 0× inputs open.

## The closest pickup so far

The [second fixed replay](../instrumentation/fast-reset/pin_launch_close.csv) starts at (2172.88720703125, −1863, −2103.712646484375), +305.70245361328125, vertical speed −20, facing and stored slide yaw −24368. Three centered updates, (−128, −8) on the landing and (−127, −60) on the slide give this line.

| Event | X | Y | Z | Speed | Facing |
|---|---:|---:|---:|---:|---:|
| Touchdown | 1462.250122 | −1942.405762 | −2784.938477 | +301.628540 | −24368 |
| Second-quarter launch | 1449.470825 | −1940.011230 | −2760 | +300.518402 | −23856 |
| Before Z | −6385.753906 | −4414.540527 | 5767.814453 | +255.250488 | +1445 |

That touchdown is **3.701 horizontal units from Approach B**. The calculator’s ideal final air angle +5056 needed a small adjustment to the supplied starting position and speed for the available pad. The original +15488 steering target on updates 1–28 missed. Aiming at +15472 instead led to the same box, child and pickup events at +70, +79 and +182. This is a separate JP result. The local two-quarter Rocq witness and the band below use the (1464, −2786) line.

### Normal-speed footage

The workspace recording `build/pss-tyler/pin-landing-film/PSS-Rory-Airborne-Box-Star.mp4` shows the closer landing at 30 fps. Mupen64Plus starts the segment from the supplied +305.702454 freefall. The camera is still catching up during the first few frames. The first rendered update shows +304.352448. The overlay marks the launch at 0.13 s, the 1585 rebound at 1.47 s, the ground pound at 2.33 s and the star pickup at 6.20 s.

All 301 consecutive recorded updates from −4 through +296 matched the JP reference for action, forward speed, X, Y, Z, floor height and facing. The stick and button display follows the [saved inputs](../instrumentation/fast-reset/pin_launch_close.csv) through pickup. Mario then finishes the star dance with the stick centered and A held. Access to the supplied start remains open.

## What the calculator and proof establish

The [touchdown calculator](../instrumentation/fast-reset/pin_touchdown.md) works backward through freefall and checks forward. The [flight calculator](../instrumentation/fast-reset/pin_air_tail.md) screens trajectories for clearance and geometric overlap. Only the JP replay checks the objects. Moving the supplied start over integer offsets from Approach B in X −2…+10 and Z −10…+2 gave 21 pickups in 169 trials with the saved controls. A second grid in sixteenths, X offsets 48…64 divided by 16 and Z offsets −64…−60 divided by 16, gave 20 in 85. The closest success in these grids was (1463.4375, −2785.9375). Trials screened out lines missing the scheduled launch, freefall or box break. The calculator’s closer (1463.125, −2785.8828125) missed in a full fixed-input replay. These are finite comparisons.

`PinLanding` checks the generated JP and US input and landing branches, a local Clight step sequence up to the action setter, the slopes, the neutral landing, and the shifted landing and first two slide quarters using binary32 arithmetic. The two raw stick calculations use the JP camera yaws −3072 and −4096. The local model assumes the ordinary dry landing path, the indicated supports and wall tests, and no other interference. The proof stops short of full frame execution and star collection.

The timing also has a geometric restriction. For this pair followed by a front-only catch, require the first proposed Z at or below −2834, the push at or below −2760 and the second proposed Z at or above −2810. With a common Z step and the 0.01 allowances in `phase`, the landing must have **Z ≤ −2783.95**. That excludes −2782 for this timing alone.

## Stored slide yaw is flexible

The last freefall stick aims relative to facing. The first slide stick aims relative to **stored slide yaw**. These can differ. At the shifted landing, the JP replay collected with every relative launch angle from +8176 through +8463. In those 288 tests I varied the supplied old slide yaw before freefall and kept the raw pads fixed. A second test took 64 initial slide yaws spaced by 1024 over the full circle and changed only the launch stick to aim into the band. All 64 collected as well.

Rocq proves a separate statement. In the JP stick calculation, **for every stored slide yaw and camera yaw there is a legal full-strength stick in that band**. The proof checks 480 raw pairs around the perimeter of a square, with dead zone, rescaling, atan table and wraparound. Every required direction is within 287 yaw units of the next witness. This covers the launch input alone. A different camera history could still require different sticks on the other updates. The pickup evidence is finite replay evidence.

## What still has to come from normal entry

The missing part is a fast freefall heading west and downhill above 1541. Among 402,571 archived controller starts extended by the ground calculator, 54,781 modeled first drops had Y ≥ −2024 and signed speed ≥ +290. None faced downhill. The separate 32 previously checked JP drops had four fast enough at that height, again none downhill. The large screen assumes uninterrupted first-person deceleration until the first drop and includes repeated histories.

For live projected support at Y ≤ −1450 the mesh bound gives X ≤ 2378. At yaw −24368 with forward speed 290…512 and sideways speed from −10 to +10, Rocq bounds each ordinary freefall velocity contribution by −202 in X. All corrections to that sum, including wall pushes and position rounding, must be counted separately. Reaching the first supplied X after five such updates therefore needs at least **810.428** eastward correction. Even allowing yaw −25088…−7680 requires 700.428. The second start after four fixed-heading updates needs at least **629.21484375**. These are conditional displacement bounds. They leave different prior headings, other actions and later changes of direction open.

The [late turn study](pin-late.md) obtained the correct facing above 1541 and, separately, the exact landing coordinates and action on 1220 through controller inputs. The speed gap remains. The working finish skips all 43 braking updates.

## Reproduction

Use the existing local JP setup and run the two scripts from the workspace root with the project’s Wafel Python. The first needs Rory’s local reference recording for its comparison. The second reads the committed controller CSV.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$python = "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$tools = "$repo/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
& $python -B "$tools/pin_land_jp.py" --grid
& $python -B "$tools/pin_launch_jp.py" --stored --grid --verbose --fraction
```

In the PSS proof directory under Ubuntu, run the selected audit.

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinLanding pin_landing_checked
```
