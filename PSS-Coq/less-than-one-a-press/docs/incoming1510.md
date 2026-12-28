# Can the T11 descent come from a controller approach?

**No complete connection found.** The original suggestion specified the wrong stored angle. Correcting that value preserves the pickup in a local replay, but a westbound flight of the required duration would have to lose thousands of units of westward movement. The two controller searches found speed and position on different paths.

[Route index](t11-routes.md) · [Original double relaunch](relaunch.md#the-useful-connection-to-t11) · [Upper arch tests](../instrumentation/fast-reset/arch_incoming.md) · [Rocq statement](../proofs/Incoming1510.v)

## First check the target

The original test supplied the airborne slide at (1596.456177, −2270.000244, −5740.785645), speed +310.340485, vertical velocity −48 and both yaws −14224. Three details matter.

1. The grounded slide stores the result of `atan2s(slideVelZ, slideVelX)` in `slideYaw`. The JP and US arctangent tables cannot yield **−14224** in any octant. Adjacent outputs are −14225 and −14216. A later airborne turn can still make Mario **face** −14224. The turn updates both horizontal slide velocity components while leaving the stored slide angle alone.
2. The old supplied horizontal slide components differed from the velocity implied by the stated facing and speed. The next air update overwrote them. In the new tests we initialize both vectors consistently and keep the rebound unused. A standard no-bounce descent from zero vertical velocity reaches −48 at timer **12**. The old timer 24 with an unused rebound is inconsistent with that history.
3. With both yaws −14216, Mario uses the same sine and cosine table bin as facing −14224. Both angles −14225 use the adjacent bin. A change of one yaw unit across a bin boundary can make Mario hit 1038 instead.

The [JP comparison](../instrumentation/fast-reset/incoming1510.py) preserves the previous opening through input 654. Two tests changed only the stored angle relative to facing −14224, using the corrected velocities and clock. Both collected. Nine more tests set both yaws to −14216, with flight ages 10 through 18 and incoming vertical velocities −40 through −72. Each uses a compatible starting Y from the script. All nine collected. All nine paired tests with both angles −14225 missed. The unchanged controller state missed with both input continuations.

For a separate clearance test we started three updates earlier, **already airborne over the void** at (2511.548828, −2032, −5933.045898), speed +314.390472 and vertical velocity −60. Five neutral inputs clear the rail and land on 1510. Re-aiming the raw sticks for the changed camera gives 903 → 1034, a +306.116486 relaunch, a landing on 1033 and a +302.005096 relaunch. The box breaks at +62 and its star is collected at +174 relative to the first relaunch. Mario has inherited A the entire time. That earlier position itself requires an explanation. None of these local successes counts as controller access from entry.

## The missing distance

A normal first flight at vertical speed −48 has spent 12 updates moving vertically by 0, −4, …, −44. It has fallen 264 units. To reach Y −2270, it would have had to start near **Y −2006**. At that height the slide does not extend nearly far enough east.

[Incoming1510.v](../proofs/Incoming1510.v) checks both static meshes, sine tables, the grounded slide assignment and the arctangent table membership tests. Its conditional distance bound uses the following assumptions.

* The last supporting or rebound floor is a live static PSS triangle. Its integer X/Z query is in range, passes the triangle tests and gives a Float32 height from −2400 through −1500. The starting X is no greater than that query’s integer X plus one. Count any additional motion from the launch quarter in the correction below.
* For each of at most 21 air movements, the positive speed used for the horizontal vector is finite and between +300 and +512. The last movement faces between −14736 and −13712. Going back j movements, allow an extra 513 yaw units on either side per movement. This includes the ordinary 512-unit turn and a unit for truncation. The proof takes that envelope as a premise.
* The destination has X at least 1575, giving a little extra room around the desired X 1596.456. The calculation uses each Float32 X velocity from the game’s sine table. It charges every difference between summed full velocities and actual displacement to one net correction, including wall pushes, incomplete movement, launch displacement and rounding.

The maximum qualifying support query X is bounded by 2378. Allowing one extra unit gives at most **804 units** of ordinary westward travel to X 1575. The proof bounds how much of the intended travel must disappear or be offset eastward.

| Movements since support | Minimum westward sum | Minimum net correction |
|---:|---:|---:|
| 10 | 2,408 | 1,604 |
| 12 | 2,826 | 2,022 |
| 16 | 3,206 | 2,402 |
| 18 | 3,396 | 2,592 |

The last row applies the checked per-movement cost function. The integrated theorem gives the first three thresholds, each through 21 movements. Thus a clean ordinary 12-update approach cannot work with less than 2,022 units of net correction under the assumptions. A different action, velocity sign, large collision sequence, changed vertical history or different landing can fall outside this result. The proof does not impose a universal cap on corrections or establish impossibility of T11.

## Controller checks from entry

### Floor 982

The [forward calculator](../instrumentation/fast-reset/rear_incoming.cpp) scanned 402,571 archived prefixes across six groups, which can overlap. It follows the existing first-person deceleration rule until the first air transition or the search cutoff. It compares **travel** heading, including the half-turn when speed is negative. Of 3,453 fast visits to 1510 at speed magnitude at least 306, the smallest heading error was 29,850 yaw units, about 164°. The closest fast first freefall missed the target by 2,814.847 in 3D. No first freefall at that speed had Y at least −2270 in this sweep.

| JP observation | Sample | Result |
|---|---:|---|
| fast1205 plan 6828 | 3677 | Grounded on 1510 at +313.283905, yaw +15626, heading east |
| air1044 plan 7203 | 3679 | 102.955 units from target on 1508 at +306.238312, yaw +14494 |
| short1190 camera plan 13 | 3701 | Grounded on 1507 at +287.783844, yaw −13775, 449 yaw units from target |
| access1181 plan 3425 | 3680 | First freefall at +307.504517, Y −2701.268 |
| fast1205 plan 789 | 3686 | First freefall over 1653 at +304.383942 |

The [movement tests](../instrumentation/fast-reset/rear_incoming.py) used 26 controller approaches with qualifying windows. The 12,570 near-target tests begin at sample 3650 or later within 1,200 horizontal units and speed magnitude at least 265. Only 808 changed observed action or motion in the next 12 updates. **All 2,790 at magnitude at least 306 left the observed motion and action unchanged.** An additional 1,920 tests near eight first freefalls changed 1,592 trajectories. No tested window entered grounded or airborne butt slide. Hidden state changes and later updates remain open.

### Upper arch

The [two-post search](../instrumentation/fast-reset/arch_incoming.md) screened 1,614,336 steering plans and replayed 363 on JP. It reproduced 35 fast immediate relaunches. No tested flight went over 1510 or landed there. The fastest direct launch in the starting set was +273.629425. At vertical speed −48 before a rebound the available yaw change and speed are both insufficient.

## What a death-plane departure means

The two large invisible triangles under PSS, 1652 and 1653, lie at Y −8191. In a ground quarter, Mario can move beyond the road and find one of these as his floor. With headroom and a drop strictly greater than 100, the step returns `GROUND_STEP_LEFT_GROUND`. In butt slide that can start a new airborne slide. Mario remains at the height of the road as he leaves.

The death check is separate. With the death plane selected, `check_death_barrier` tests whether Mario is below its height plus 2048, or Y −6143 here. At T11 Mario is around Y −2369, with plenty of time to get back above the road. In the working replay, the floor under him changes from 1653 to 1504 on the next update. He actually lands on 1033 one update later.

## Reproduction

Run the [upper arch commands](../instrumentation/fast-reset/arch_incoming.md) from the workspace. For the floor 982 screen use the same Ubuntu-24.04 workspace and existing input archives.

```bash
p=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include \
  "$p/instrumentation/fast-reset/rear_incoming.cpp" -o "$p/build/rear_incoming"
cd build/pss-tyler/corner-study
"../../../$p/build/rear_incoming" --archive
```

From the Windows workspace root use the JP interpreter. The second command includes the supplied controls for comparison.

```powershell
$p = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press'
$jp = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $jp -B "$p/instrumentation/fast-reset/rear_incoming.py" 'build/pss-tyler/into1044/fast44.m64'
& $jp -B "$p/instrumentation/fast-reset/incoming1510.py"
```

The full PSS audit passed with 123 of 123 modules integrated, no proof holes, and only the permitted foundations in both assumption checks. Run it from the PSS project directory in Ubuntu.

```bash
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.Incoming1510 incoming1510_checked
```
