# Can an earlier turn put Mario into the 1541 or 1220 launch?

**[Can the same heading use a different rebound?](aim1541-span.md)** Even granting the 855 fast visits a fresh aligned slide, they overshoot the permitted Z by at least 9.698 units. The check includes 1410, 1417 and 1585, repeated wall pushes, and changes to the bounce and freefall timing. A different incoming direction is still open.

**Follow-up.** [Alternative earlier rebounds and changes before 1194](airlead.md) checks the incoming flight and shows why the recorded positive drops from floor 982 start too low.

**Yes from the supplied rebound on 1601. Entry from the PSS window is still open.** We changed the stick during the earlier flight and got three JP box-star pickups, including the first one on this line through 1220. From floor 982 we reached positions just as good for launching. Mario was moving uphill in deceleration at every one of them.

## The closest comparison

Both positions are on 1541. One is a controller visit from the ordinary window warp and the other is a successful landing after [one supplied rebound on 1601](../instrumentation/fast-reset/spent1541_jp.md). We never joined the two histories.

| At the last grounded sample | Floor 982, sample 3689 | Successful landing, update −1 |
| --- | ---: | ---: |
| X | 1476.83056640625 | 1476.8304443359375 |
| Y | −1942.3060302734375 | −1942.3060302734375 |
| Z | −2783.900146484375 | −2783.900146484375 |
| Speed | +297.0871276855469 | +291.2647399902344 |
| Facing | −4196 | −23209 |
| Action | Decelerating | Newly landed butt slide |

The X difference is one binary32 step, **1/8192**. Facing differs by 19,013 yaw units (104.44°). The slower landing works because the incoming velocity is already pointing west and downhill. Its next movement is the first ground slide update, which leaves the road and renews airborne steering. On the controller line Mario takes six pushes from 1050, then falls off the road at 3690. The first-person and request flags clear at 3691.

## Fifteen landing cuboids

The [coordinate table](../instrumentation/fast-reset/aimboxes.csv) gives the inclusive binary32 limits and exact feet Y for each integer floor query. Here are the same regions grouped by X. The intervals describe **binary32** positions. The Y enclosure is [−1943, −1942] throughout. On the ground the game chooses a specific Y for each cell after truncating X and Z toward zero. Picking any other Y in the interval does not certify a launch.

| Floor | X | Z | Cells | Visits from 982 per A history |
| --- | --- | --- | ---: | ---: |
| 1541 | [1476, 1477) | [−2788.7607421875, −2783] | 6 | 855 |
| 1220 | [1470, 1471) | (−2788, −2783] | 5 | 0 |
| 1220 | [1471, 1472) | (−2786, −2783] | 3 | 0 |
| 1220 | [1472, 1473) | (−2784, −2783] | 1 | 0 |

For the position scan we supplied a fresh aligned slide at +291.264739990234375, facing −23215, with stored slide yaw +32573. The full stick is aimed −3376 relative to that stored yaw. We require clear entry, a first-quarter exit touching 894 on both checks without touching 1050, and the recorded rebound after 40 airborne movements. The two subsequent relative stick directions are +13344 for movements 1–18 and +11760 for 19–40.

The [calculator](../instrumentation/fast-reset/aimboxes.cpp) checked all **503,316,480** X/Z pairs in the 15 original cells. It tested the launch at each pair, reusing the flight result where the outgoing state was identical. **495,296,512** pairs pass. The other 8,019,968 are the farthest 979 Z rows of the (1476, −2788) cell. They are outside this particular first-quarter result. Other contact orders or inputs may work. This is a finite calculator result. Rocq checks the narrower claims below.

## How the three pickups work

We used Kieran’s fast44 opening for context, then supplied the [same post-bounce state](../instrumentation/fast-reset/spent1541_jp.md) on 1601 each time. Mario starts at (4573.7958984375, −403.5018310546875, 5935.4306640625), speed +305.3633117675781, facing and stored yaw +32573, vertical speed +4, airborne butt slide timer 2 with his first bounce spent. The [ordinary takeoff test](spent1541.md) already fails for that specific bounce. Reaching a compatible incoming flight is the missing step.

We searched 157,475,208 combinations of three earlier stick angles and timings, solving for a fourth turn to recover the landing speed. The calculator found 13,973 schedules in five cells with the exact rebound on 1585. Of these 12,456 went via 1541 and 1,517 via 1220. This search only varies a subset of inputs. Schedules can share a landing. Three chosen schedules worked with raw controller inputs in JP Wafel, replayed independently from the supplied start. No direction, speed or action was set again.

| Saved inputs | Air X, Z at −2 | Air facing | Landing X, Z at −1 | Landing facing |
| --- | --- | ---: | --- | ---: |
| [1541](../instrumentation/fast-reset/aimboxes1541.csv) | 1592.407104, −2694.607910 | −23728 | 1476.914429, −2783.322266 | −23216 |
| [1220](../instrumentation/fast-reset/aimboxes1220.csv) | 1588.195190, −2694.327637 | −23727 | 1472.702515, −2783.041992 | −23215 |
| [1541 near the 982 line](../instrumentation/fast-reset/aimboxesnear.csv) | 1592.323120, −2695.185791 | −23721 | 1476.830444, −2783.900146 | −23209 |

At −2 all three have Y −1908.5018310546875, vertical speed −75 and forward speed +292.61474609375. These are three specific examples. Points between them still need testing.

1. At −1 the stick (−123, −12) with camera yaw 8512 turns Mario by +512. He lands on quarter two at Y −1942.3060302734375.
2. At 0 the stick (70, 32) with camera yaw 8800 produces a fresh slide that leaves on quarter one at Z −2760, +291.579803466796875 and yaw −23408. The timer and bounce allowance reset.
3. All three reach 1585 on update 40 at (−6819, −4155.064453125, −497.40478515625), speed +259.492950439453125, yaw −4384 and vertical speed +37.5.
4. Mario changes to freefall at 57 and enters [BBMaths’s pickup region](box-star.md) at 65 at (−6400.984375, −4417.564453125, 5770.740234375). Z at 66 starts the ground pound. The box breaks at 70, its star appears at 79 and the pickup registers at 182. The check tracks the star spawned by the box separately from the timed star.

Each replay covers 215 updates with inherited A, no new A press and no other added button besides Z. These successful endings have only been verified here in JP Wafel with inherited A.

## What comes from normal entry?

The [archive replay](../instrumentation/fast-reset/aimboxes_return.py) starts from the ordinary PSS window warp after the project's castle setup. Kieran's opening carries Mario to the charge on 982. We reproduced **all 855 observations** in [the earlier calculation](../instrumentation/fast-reset/aimfast.csv) once with inherited A and once with A released. Every recorded X, Y, Z, speed, facing and floor matched in both passes. There are 316 distinct positions, all on 1541. All 855 per history leave 1188 nine updates before the visit at +305.732727 to +306.132996 and yaw −4196. On arrival they have +296.732727 to +297.132996 with both first-person flags set.

The closest comparison uses batch 350, id 35678 in the [saved inputs from sample 3585](../instrumentation/fast-reset/aimboxes982.csv). C-up with (11, −34) on 3614 and (0, −120) on 3615 precede the centered return. The last turns are 1135 at 3645, 1008 at 3660, 1200 at 3666, 1194 at 3673 and 1188 at 3680. Wall 1050 then moves Mario without changing his heading.

We tried the [30 short input sequences](../instrumentation/fast-reset/controller_transitions.py) including the neutral threshold, B plus C-up, delayed C-up, braking with B, crouch turns, rollouts and camera changes. Each trial replaces one short part of the inputs and then resumes the original sequence.

| Change on the closest line | Trials per A history | Facing changed within five updates at speed magnitude ≥291.264 | Reached a target X/Z interval with matching floor and positive speed ≥291.264 |
| --- | ---: | ---: | ---: |
| 3601–3614 | 420 | 186 | 2 |
| 3615–3689 | 2,250 | 0 | 2,249 |

These counts agree for both A histories. We followed each trial through 3691 or the end of its attempt. None reached either target floor with the positive speed and heading window together, or the required fresh butt slide in the cuboids. Reaching an X/Z interval here only tests the floor query and horizontal position. A player can be above that floor.

A second pass used one line per batch, changing each poll from 3585 through that line's C-up. This includes some of the trials above. Of **4,830 trials per A history**, 912 changed facing within five movements while retaining at least 291.264 speed magnitude. From 3668 through two updates after the original arrival or earlier level exit, 133 reported 1541 or 1220 with positive speed ≥291.264 and 36 were inside the X/Z limits. None reported that positive speed on those floors with either a facing in [−23920, −22896] or a grounded butt slide. These are separate counts and only cover the tested input patterns and times.

## What Rocq establishes

* [AimBoxes](../proofs/AimBoxes.v) checks the generated JP and US tables for all three final airborne steps and immediate relaunches with the recorded camera yaws and raw sticks. It checks the reference relaunch at all 15 cell midpoints. In addition it verifies strict ordering of the [316 archived position triples](../proofs/AimVisitData.v), their 855 total visits, and **every single JP position** with its exact floor Y and the successful even-yaw slide substituted. Each exits on quarter one with the same Z, speed and facing. The archived X, Y and Z are observations. The substituted state is a condition.
* The same proof bounds the vertical approach on 1585 across the entire Y enclosure. With ordinary uninterrupted descent, Mario is above the first-quarter height and at most ten units below the second-quarter height before snapping. It computes the final yaw, speed and Z through 40 air movements, conditional on the observed Z corrections from 893 and 767. The contact order, final X correction to −6819, floor selection, action dispatch and star events still rely on the calculator or JP replays.
* [AimTurns](../proofs/AimTurns.v) allows any order of the 58 nearby wall triangles whose bounding boxes intersect X [1150, 2500], Z [−4697, −1300]. Count ordinary sign-reversing reflections that pass the glancing check and start and end at positive speed. From −4196, even allowing −4249 through −4057, it takes **at least 38** reflections to get within 512 of −23408 and **at least 40** to reach the narrower bin −23216 through −23201. Even the wider family of exits through the −1297 and −14177 wall normals from incoming yaw 16384–32767 needs 30. Assume a total budget of 306.38592529296875, a cost of at least one per reflection and ≥291.264 left at the end. That allows **at most 14**. Parity alone would miss the even-yaw success.
* [AimWalls](../proofs/AimWalls.v) excludes a different shortcut across all 606 static wall triangles per version. Assume a supported final wall exit with the modeled 50-unit offset at Y [−1965, −1600], up to three units of error per axis there, and subsequent travel headings staying between −25408 and −17121. Reaching even the enclosing rectangle X [1464, 1510], Z [−2801, −2770] requires **more than four** additional units of net correction on at least one axis. Large pushes, unsupported exits and movement outside that sector remain open.
* [AimAir](../proofs/AimAir.v) grants a conversion to airborne butt slide within 512 of −4196 and a free stick each update. Reaching the release sector takes at least **36** air updates. It takes at least **47** when starting at ≤308 and retaining ≥291.264. With zero initial vertical velocity and even one generous rebound, the necessary launch Y is ≥−1731 or ≥−1149.5 respectively. Without that rebound the corresponding bounds are ≥−124 and ≥+701. All nonpositive static supports in the checked X [850, 2500], Z [−5800, −2600] query window are at or below −1811. This rules out the ordinary turns from those supports. Different starting headings, extra launches and other vertical motion remain open.

The controller inputs, measured cameras and supplied start are outside the Rocq execution boundary. The proof does not derive a complete game run or exclude arbitrary controller histories. The 495 million pair count comes from the independent C++ calculation.

**Next useful test.** Work back from the three airborne points at −2. Search for an earlier source of westward and downhill travel with the first bounce spent. On the 982 side change the approach before the 1194 → 1188 pair or avoid that pair. Further precision at the 1050 pushes cannot fix the observed action and facing on its own.

## Reproduction

In the PSS project, use the existing [calculator inputs](aim-launch.md) and Ubuntu-24.04. Keep assertions and binary32 rounding enabled.

```sh
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/aimboxes.cpp -o build/aimboxes
(
  cd ../../../build/pss-tyler/corner-study
  for mode in turn dense; do
    "$p/build/aimboxes" ../direct1597-rom/aim.csv "$mode" > "$p/build/aimboxes-$mode.log"
  done
)
python3 -B instrumentation/fast-reset/aimboxes_check.py >build/aimboxes.csv
cmp build/aimboxes.csv instrumentation/fast-reset/aimboxes.csv
python3 -B instrumentation/fast-reset/aimboxes_check.py --visits >build/AimVisitData.v
cmp build/AimVisitData.v proofs/AimVisitData.v
```

Run the JP comparisons from the Windows workspace root with the existing Wafel runtime, opening movie and local route archive. The six early comparisons use the committed pads from sample 3585. The full 855 replay additionally reads the original drop-direction and air1044 input lists. The three supplied-start replays use the committed pads without planning new inputs.

```powershell
$base = 'reference-sm64-wmotr-abc-proof'
$src = "$base/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$py = "$base/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $py -B "$src/aimboxes_return.py" --all
& $py -B "$src/aimboxes_return.py" --early
& $py -B "$src/aimboxes_jp.py"
```

In Ubuntu, from the PSS project, the selected audit passed with Coq 8.16.1 and CompCert 3.15. All 171 modules are connected. The capstone uses six permitted foundations, each new theorem four.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.AimBoxes aim_boxes_checked \
  PSS.Proofs.AimWalls aim_walls_checked \
  PSS.Proofs.AimTurns aim_turns_checked \
  PSS.Proofs.AimAir aim_air_checked
```
