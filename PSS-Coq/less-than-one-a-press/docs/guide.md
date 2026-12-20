# PSS research guide

The [route report](../README.md) distinguishes controller replays, trials that supply a game state, and collision geometry. A normal PSS entry here starts with the castle window warp and the ordinary idle spawn. The castle approach itself can be prepared. For the half-press case A is held before the warp. A fresh press within PSS would invalidate either case.

## Offline movement reference

Open `build/pss-tyler/techniques.html` from the workspace. The page is a single portable file with its own floor diagram, 61 embedded study texts and a searchable 233-action index. No server, game data or network connection is needed to read it. Select a technique for its inputs, direction changes, speed and limitations. Check up to three entries to compare them. Print includes all currently filtered entries. The unfiltered list remains readable without JavaScript.

The page covers the [techniques](techniques.md) used or considered in this project, including local tests that failed to connect. A controller badge covers the described movement. A prepared badge marks an in-stage intervention. Calculations and source rules have separate labels. In particular the +390 facing correction after 770, the speed at a 1189 exit and the launch speed at T11 are three different requirements. The [route report](t11-routes.md) tracks the remaining connections.

To rebuild and check from the workspace, run the following in PowerShell.

```powershell
$docs = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/docs'
python -B "$docs/movement-guide.py"
node "$docs/check-movement-guide.cjs"
```

The [catalogue](movement-guide.json) supplies the summaries and report paths. The [builder](movement-guide.py) combines the [template](movement-template.html), the named studies and the local collision tables. A-history values h, u, b and x indicate inherited, released, compared and unspecified. The speed flag marks a high reading in the example even if brief. The precision flag identifies controller techniques with a demonstrated 390 or 512 adjustment. These flags are search aids. No new Rocq result follows from the catalogue.

## Standard route search

Use the [technique inventory](techniques.md) to check which action can change facing, velocity or position. The [wall 1201 example](yaw1201.md) works backward from a target and tests the inferred angles in JP. Review [which steering actions preserve speed](yaw-costs.md) before using a walk, a slide correction or a hard air-wall hit.

Include [movement checks](wall-orders.md#automatic-movement-checks) in every route investigation. Begin with inherited A and compare A up separately. Keep a legal controller prefix for each history. If only a supplied state or a ground calculation exists, record the missing controller check and keep the route open.

1. Run the original inputs with the [JP searcher](../instrumentation/fast-reset/controller_search.py). Its automatic pass tries alternative actions on one schedule per history, including when all the original inputs miss. For standalone scripts use the same runner or [input sequences](../instrumentation/fast-reset/controller_transitions.py) from a full JP checkpoint.
2. Before drawing a conclusion from lost speed, heading or control, check starts before the action change or wall reset and repeat after any useful landing. Test earlier timings explicitly if the automatic selection missed them. Extend through at least the next action to detect a speed cap, knockback or a stalled wall contact.
3. Score position, heading, signed speed, XZ velocity and actual travel together where relevant. Report which inputs, starts, A histories and updates were covered. Keep untested actions open. Confirm the box's own child on a continuous replay before calling a route solved.

The [worked examples](../instrumentation/fast-reset/transition_routes.md) follow three approaches through an initial miss, a second action change and an airborne speed comparison.

## Checking the speed proof

The [speed report](speed.md) explains which parts of the slide are covered. The [capstone](../proofs/MainTheorem.v) is `PSS.Proofs.MainTheorem.pss_speed_boundary`. Run the following commands in `PSS-Coq/less-than-one-a-press` in Ubuntu WSL.

```sh
bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/MainTheorem.vo
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary
```

The pipeline uses the SSL-Coq toolchain, memory cap, generated movement, level update and surface modules and audit implementation. The local inputs and generation script produce the JP and US PSS maps and stock camera translation units. The audit verifies them byte for byte against SM64 revision `9921382a68bb0c865e5e45eb594d9c64db59b1af` in the sibling decomp repository. Set `SM64_SOURCE` to its checkout path if needed. Run `bash pipeline/build.sh verify-generated` to check the maps and camera units or `bash pipeline/build.sh generated` to regenerate them. The [writer check](../pipeline/check-camera-writes.py) scans the generated camera and collision files plus all shared units listed in the PSS Makefile. The camera, level update, Mario and cutscene action units contain 66 direct writes in 27 functions per edition. See [the C-up request](../instrumentation/fast-reset/flags.md#the-intro-cutscene-clear) for the scope of the proof.

The full build and discipline audit passed with the `sm64-item-proof` switch, Coq 8.16.1 and CompCert 3.15. All 61 proof modules feed the capstone, including the [neutral landing execution](neutral-position.md#what-rocq-verifies), the [entrance sign approach bounds](sign-access.md), the [discrete slide and airborne steering bounds](yaw-costs.md), [walking, sliding and inverse wall headings](yaw1201.md), the [five-update corridor after 1184](../proofs/Crossing1026.v), the [3605 corridor bound](../proofs/RearTiming.v), the [1037 position bound](../proofs/Return1191.v), the [two heading changes](../proofs/Aim1001.v), the [direct T11 minimum, neighboring floors and 1001 return](t11-minimum.md), the [wall inventory, conditional speed ceilings and turn-order exclusions](wall-orders.md), the [1191 extra reflection and travel bounds and 1205 entry bounds](../instrumentation/fast-reset/after1191.md#what-rocq-establishes), the [1026 and 1191 angle exclusions, parity and distance bounds](../instrumentation/fast-reset/before1184.md#what-rocq-rules-out), the [early 1190 and 1041 distance bounds](../instrumentation/fast-reset/window1190.md#where-the-fast-line-must-change), the [1014 angle and 1510 approach bounds](../instrumentation/fast-reset/lip-turns.md#what-rocq-rules-out), the [1190 travel budget](../instrumentation/fast-reset/lip-turns.md#the-speed-budget-for-the-1190-position), the [flat landing route’s transport bound](../instrumentation/fast-reset/lip-walk.md#what-rocq-checks), the [1181 drop, steering and landing checks](../instrumentation/bypass-1192/rail1181.md#what-rocq-checks), the [1194 shortcut and direction bounds](../instrumentation/bypass-1192/shortcut1194.md#what-rocq-establishes), the [rail 1177 exclusions and double-contact heights](rail-1177.md), the [1000/1002 turns and return distance](../instrumentation/fast-reset/second-turn.md#what-rocq-proves), the [four-turn exclusion](../instrumentation/fast-reset/east-turn.md#what-rocq-proves), the [1129/1136 corner bounds](../instrumentation/fast-reset/slide-corner.md#what-rocq-proves), the [grounded steering and neutral input checks](../instrumentation/fast-reset/flags.md#what-rocq-proves), the [airborne approach bounds](../braking-speed/access-and-transfer.md#clearance-at-the-tunnel-mouth), the [climbs and height limits beneath 868](../braking-speed/access-and-transfer.md#what-the-height-proof-establishes), the [868 entry, charge and flight bounds](../braking-speed/access-and-transfer.md#what-rocq-proves), the [approach to 1135](../instrumentation/fast-reset/early-ground.md#what-rocq-proves), the [camera request history and action poll](../instrumentation/fast-reset/flags.md#what-rocq-proves), the [fast reset input guard](../instrumentation/fast-reset/README.md#what-rocq-checks), the [rear turn limit](../instrumentation/rear-walk/README.md#what-rocq-checks), the [1186 travel bounds](../instrumentation/exit-1186/README.md#what-rocq-checks), the [3695 approach constraints](../instrumentation/before-1190/README.md#what-rocq-checks), the [approach to 1185](../instrumentation/into-1185/README.md#what-rocq-checks), the [1044 transport bounds](../instrumentation/into-1044/README.md#what-rocq-checks), the [1042 transfer](../instrumentation/transfer-1042/README.md#what-rocq-checks), the [ordinary](../instrumentation/oblique-limit/README.md) and [delayed](../instrumentation/delayed-limit/README.md) 982 limits, the [direct 1042 calculation](../proofs/Direct1042.v), the [facing-table minima and correction bound](t11-facing.md), the [direct T11 ground-step bounds](speed.md#the-last-ground-quarter-step-into-nims-t11), [both projected T11 triangles](../proofs/T11Pair.v), [rail release bounds](charging-limit.md) and [1042 transport calculation](transport-1042.md). The audit lists six allowed foundations. These are classical logic, dependent functional extensionality, two classical Dedekind real decision principles and CompCert’s external function and inline assembly semantics. The last two enter through the Clight step relation. The local poll and guard executions use neither kind of external operation. The latter stops before the speed call. There are no project-local axioms.

## Replaying the study

The [floor 868 study](../braking-speed/access-and-transfer.md#reproduction) checks the controller path under the face and the prepared charge and landing examples separately. Its six JP replay scripts use no reference movie. The climbing runs and early launches use only the controller in PSS.

The [controller study](../instrumentation/controller-routing/README.md) follows the movement code from the 982 release through the rear turn. Its JP checks replay the steering inputs and its separate geometry script tests short wall sequences. The [route inventory](t11-routes.md) distinguishes assisted finishes, local exclusions and the open controller problem. The [heading guide](heading-control.md) includes a stick lookup for any integer facing, a strict displacement comparison and [matched jump kicks](../instrumentation/fast-reset/aim-kick.md). See [controller access to 1181](../instrumentation/fast-reset/access1181.md) and the [assisted landing](../instrumentation/bypass-1192/air1181.md) for separate tests before 1044. The [flat kick landing](../instrumentation/fast-reset/lip-walk.md) gives [controller inputs](../instrumentation/fast-reset/lip-1189.csv) to the exact position of a known 1189 departure. The pickup still requires supplying speed and facing. The separate [aimed walk and sidestep comparisons](../instrumentation/fast-reset/lip-turns.md) give faster controller crossings and an assisted 903 → 1038 pickup on the walk. The [1041 and 1190 comparison](../instrumentation/fast-reset/window1190.md) records a separate position match, a controller speed match, prepared pickups including one via 1045 and 1041, and the cost of reaching them on time.

For [the turn before 1184](../instrumentation/fast-reset/before1184.md), use the [fast controller inputs](../instrumentation/fast-reset/bend-inputs.md) and [walking alternatives](../instrumentation/fast-reset/side1026.md). The [two facing changes](../instrumentation/fast-reset/twice.py) give an assisted pickup at controller-generated speed. The script also tests earlier preparations and controller input windows around both contacts.

The [1026 crossing study](../instrumentation/fast-reset/air1026.md) compares a single stick change, a faster approach and a detour through 1196. Its three calculator entries run both A histories. The separate early freefall comparison supplies a heading at 1201.

For the [returns through 997 and 1205](../instrumentation/fast-reset/after1191.md), see the [controller inputs](../instrumentation/fast-reset/walk1205.md), [fast reset comparison](../instrumentation/fast-reset/fast1205.md) and [replay commands](../instrumentation/fast-reset/after1191.md#reproduction). Both prepared 997 approaches collect with inherited A after the supplied change on 1041. Neither intervention has a controller replacement on these runs.

The [new bypass](../instrumentation/fast-reset/reset-bypass.md) reaches the star while avoiding 1041 and 1045. It depends on two supplied headings. See the [other preparations](../instrumentation/fast-reset/skip1041.md), [controller comparisons near 997](../instrumentation/fast-reset/to997.md) and [wall calculator instructions](wall-orders.md#reproduce-the-proof-and-calculator). Its ceiling columns have different crossing and path assumptions. The [longer-order search](wall-orders.md#searching-longer-orders) checks up to 64 turns with position, time, facing, speed and distance limits. The [post-1191 replay tests](wall-orders.md#results-after-1191) distinguish prepared headings from controller witnesses.

Use [Controller inputs](wall-orders.md#searching-controller-inputs) for live JP searches from the charge, rear walk, kick, lip, slide, braking, freefall and 1191 checkpoints. The prepared T11 comparison has two supplied facings. The [saved studies](wall-orders.md#results-from-the-controller-searches) include the repeated jump kick and the difference between velocity and actual displacement against wall 698. The [second-kick comparison](../instrumentation/fast-reset/second-kick.md) clears 698 directly or switches to 696 for a flat landing. The quarter-step finder separately identifies T11 contacts and drops.

The [1186 departure study](../instrumentation/exit-1186/README.md) includes JP replays from controller positions on six walls, the 648-point assisted finish band, a lower-speed alternative and the conditional Rocq results for the 1135 bend. Its [reproduction commands](../instrumentation/exit-1186/README.md#reproduction) use the same local files as the other JP tests.

The [approach before 1190](../instrumentation/before-1190/README.md) includes the improved 982 controller run, the reverse test over 4,552 speeds, the isolated 1040 drop in JP, and three assisted approaches through 1041. The report gives reproduction commands and separates the conditional Rocq results from the movement search.

The [1190 return](../instrumentation/air-1190/README.md) separates the controller arrivals from four assisted pickups at those positions. Use `arrivals.py` for the held and released A comparisons, `sweep.py` for the single-variable checks and `window.py --all` with the movie for all 4,552 successful speeds at the fixed 30480 position. The JP and static checks leave the Rocq boundary unchanged.

The [airborne 1044 study](../instrumentation/air-1044/README.md) separates controller-only changes before 1044 and near T11 from the prepared drop, landing and descent checks. The reproduction instructions include the JP controller trials and static filter. These experiments do not change the Rocq boundary.

The [bend study](../instrumentation/bend-1802/README.md) compares eight floor 982 returns, the prepared pickup interval at X = 1802, the drop from rail 888 and an approach via 1185. Its JP replays and conditional movement checks are outside the Rocq result.

The [pre-1186 study](../instrumentation/pre-1186-890/README.md) checks the 890 original targets, twelve controller arrivals on 1044, four additional routes, assisted pickups, earlier approaches and conditional distance bounds. See its reproduction section for the static tests and the optional controller stick search.

The [1008 bypass study](../instrumentation/skip-1008/README.md) separates six controller returns, two assisted finishes from reached positions, nearby approaches through 1186 and the conditional travel bounds. Its replay, stick comparisons and model checks are outside the Rocq result.

The [even-yaw 1189 study](../instrumentation/even-1189/README.md) includes the controller replay, both A histories on all 255 prepared finishes, a 1041 approach sweep, reverse geometry checks and the static rear-turn and heading scans. Use the Wafel variables below and the reproduction commands in that study.

To reproduce the latest JP comparisons, use the [3605 walking inputs](../instrumentation/fast-reset/walk3605.md#reproduction), [controller approaches without 1198](../instrumentation/fast-reset/front1191.md#finite-search-and-reproduction), [positive departure calculation](../instrumentation/fast-reset/return1191.md#reproduction) and [prepared upper-road pickups](../instrumentation/fast-reset/feed1191.md#reproduction).

To reproduce the earlier JP comparisons, follow the [fast reset](../instrumentation/fast-reset/reset5673.md#reproduction), [−5673 west walk](../instrumentation/fast-reset/alt5673.md#reproduction), [−7328 turn](../instrumentation/fast-reset/late7328.md#reproduction) and [neighboring-floor](../instrumentation/contact-306/neighbor.md#reproduction) instructions. Each distinguishes controller input from supplied state changes and static calculations.

The [rear walk tests](../instrumentation/rear-walk/README.md#reproduction) vary the final two walking inputs and the C-up timing, replay the delayed east turn and check the projection bounds on the JP sine table. The [fast reset study](../instrumentation/fast-reset/README.md#reproduction) tests both moving continuations, pause timing and the rear X intervals at fixed speed. The [early freefall checks](../instrumentation/fast-reset/early-ground.md#reproduction) compare reconstructed quarter steps to replay endpoints, vary headings as a diagnostic and test controller approaches to the corner. [West gap replays](../instrumentation/fast-reset/west-gap.md) confirm two exits in deceleration and check the first airborne inputs. The [eastward replay and angle checks](../instrumentation/fast-reset/east-turn.md#reproduction) compare the 997 and 1189 continuations. The [second-turn tests](../instrumentation/fast-reset/second-turn.md#reproduction) compare 1000, 1002 and 1054 with the earlier 1001 reflection.

The former `experiments/pss-box-star` study now lives directly in `PSS-Coq/less-than-one-a-press`. Its relative paths stay together. Run the following commands from the active directory.

```sh
python3 verify.py evidence
python3 hsg/upper-alternatives/stock-check.py
python3 hsg/upper-alternatives/mesh-survey.py
```

The first two commands check archived observations. The survey also needs the sibling decomp checkout. See [mesh assumptions](../hsg/upper-alternatives/mesh.md) for the scope of its geometry filter.

- [Normal entry](../normal-entry/replay.py) uses the shared SSL-Coq Wafel JP pilot. Run Wafel scripts with the pilot's Python runtime.
- [Rail entry](../rail-entry/) and [braking](../braking-speed/) include tests with supplied motion. A reference finish alone does not establish a route.
- [Upper road](../hsg/upper-charge/README.md) and [alternate charges](../hsg/upper-alternatives/) contain replay instructions, selected US and JP observations, and control trials. Some replays require a separately supplied prefix from Kieran’s movie. The scripts check the prefix they use.
- [Earlier reflections](../hsg/earlier-reflection/) and the [approach to wall 1186](../hsg/pre-1186/) distinguish reaching a wall from leaving it with the required speed, heading and action.

ROMs, original movies, emulator states, runtime installations and temporary search output stay local. The retained observations are experimental evidence. They cannot establish a universal speed limit.

## Reproducing the speed measurements

Use the Wafel JP runtime with the local `exact-incoming-room.m64` variant. The lower route retains Kieran’s first 1,987 inputs. The upper routes branch earlier. From the workspace root in PowerShell, run

```powershell
$fork = 'reference-sm64-wmotr-abc-proof'
$python = "$fork/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
$pss = "$fork/PSS-Coq/less-than-one-a-press"
$movie = 'build/pss-tyler/hsg/private-cases/exact-incoming-room.m64'
& $python -B "$pss/instrumentation/normal-speeds.py" $movie
& $python -B "$pss/instrumentation/charge-conditions/verify.py" $movie
& $python -B "$pss/instrumentation/charge-conditions/sideways.py" $movie
& $python -B "$pss/instrumentation/oblique-982/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/oblique-limit/verify.py" $movie
& $python -B "$pss/instrumentation/alternate-1042/verify.py" $movie
& $python -B "$pss/instrumentation/direct-1042/verify.py" $movie
& $python -B "$pss/instrumentation/delayed-limit/verify.py" $movie
& $python -B "$pss/instrumentation/into-1042/verify.py" $movie
& $python -B "$pss/instrumentation/contact-306/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/positive/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/entry/probe.py" $movie
& $python -B "$pss/instrumentation/entry/sweep.py" $movie
& $python -B "$pss/instrumentation/east-charge/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/early-turn/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/early-turn/budget.py"
& $python -B "$pss/instrumentation/sequence-entry/verify.py" $movie --all-yaws
& $python -B "$pss/instrumentation/sequence-entry/budget.py" $movie
& $python -B "$pss/instrumentation/sequence-entry/speeds.py" $movie
& $python -B "$pss/instrumentation/early-east/verify.py" $movie --sweeps
& $python -B "$pss/instrumentation/early-east/budget.py"
& $python -B "$pss/instrumentation/lower-t11/verify.py" $movie --sweeps
& $python -B "$pss/instrumentation/lower-t11/budget.py"
& $python -B "$pss/instrumentation/incoming-1189/verify.py" $movie --controls --yaws
& $python -B "$pss/instrumentation/incoming-1189/approach.py" $movie
& $python -B "$pss/instrumentation/feed-1041/verify.py" $movie --yaws
& $python -B "$pss/instrumentation/feed-1041/distance.py"
& $python -B "$pss/instrumentation/feed-1041/survey.py" $movie --headings --room --corners
& $python -B "$pss/instrumentation/bypass-1192/verify.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/geometry.py"
& $python -B "$pss/instrumentation/bypass-1192/taps.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/downhill.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/charge-downhill.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/angled-downhill.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/limit-downhill.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-controls.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-branches.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-planes.py"
& $python -B "$pss/instrumentation/bypass-1192/late-finish90.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-finish91.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-neighbor.py" $movie
& $python -B "$pss/instrumentation/bypass-1192/late-join.py" $movie
& $python -B "$pss/instrumentation/rail-1023/verify.py" $movie --steer --sweep
& $python -B "$pss/instrumentation/late-1042/verify.py" $movie --sweep
& $python -B "$pss/instrumentation/transfer-1042/verify.py" $movie
& $python -B "$pss/instrumentation/transfer-1042/assisted.py" $movie
& $python -B "$pss/instrumentation/into-1044/verify.py" $movie
& $python -B "$pss/instrumentation/into-1185/verify.py" $movie
& $python -B "$pss/instrumentation/skip-1008/verify.py" $movie
& $python -B "$pss/instrumentation/pre-1186-890/verify.py" $movie --limits
& $python -B "$pss/instrumentation/east-rail/verify.py" --pillar $movie
& $python -B "$pss/instrumentation/east-ledge/verify.py" $movie
& $python -B "$pss/hsg/replay-alternate-seams.py" $movie
```

The [982 charge](../instrumentation/east-charge/README.md) is the controller route. Its verifier accepts the original first 482 inputs and checks the released-A and inherited-A lines. Use `--stock` and `--gate-stock` with the local US traces to repeat the cross-version comparisons. The [butt-slide comparison](../instrumentation/east-rail/README.md) uses an independent opening. The [shorter ledge test](../instrumentation/east-ledge/README.md) supplies a freefall near the lower rail.

The [finish-room turn verifier](../instrumentation/early-turn/README.md) branches after sample 3584. It checks seven continuations in both A histories. Its `--all-sticks` option repeats the sample 3603 landing sweep. Use `--stock build/pss-tyler/earlier` with the five local released-A traces. The separate budget check reads the recorded states and the PSS collision mesh.

The [sequence entry study](../instrumentation/sequence-entry/README.md) checks eight controller routes, then runs five distinct diagnostics that supply motion after a reached wall contact. Its `--stock build/pss-tyler/earlier` option checks the seven released-A US returns. Omit `--all-yaws` to skip the facing sweeps. The distance calculation and the speed sweep on the prepared eight-reflection line run separately.

The [early east turn](../instrumentation/early-east/README.md) checks four routes through sample 3710 and two separate inherited-A finishes with supplied motion. Add `--stock build/pss-tyler/shortcut` to compare all four released-A US logs. Omit `--sweeps` to skip the single-input and departure-heading grids. The separate budget check uses the PSS mesh, saved observations and eight-reflection trace.

The [lower-speed T11 verifier](../instrumentation/lower-t11/README.md) checks three controller routes through sample 3724 and five assisted JP pickups. Add `--stock build/pss-tyler/direct-low` for the three released-A US traces named `rearfast-us.csv`, `positivefast-us.csv` and `matched-us.csv`. Omit `--sweeps` to skip the 12,288 departure headings. The separate calculation uses the PSS mesh and retained observations.

The [incoming 1189 verifier](../instrumentation/incoming-1189/README.md) checks three controller returns through 3720 and three assisted JP pickups. Add `--stock build/pss-tyler/newin` to compare the released-A US traces `turn-us.csv`, `near-us.csv` and `angle-us.csv`. The optional `--controls` tests single inputs and `--yaws` tries every facing at the fast return’s sample 3670. The separate `approach.py` checks 255 prepared positions through the T11 launch and computes how long the 1041 target still passes a straight-line travel check.

The [1023 replay](../instrumentation/rail-1023/README.md) follows the four ground-pound recoveries. Omit both options for the recorded examples. Add `--steer` for the longer steering trials and `--sweep` to check every raw stick on each first poll.

The [1192 verifier](../instrumentation/bypass-1192/README.md) checks ten routes through 3755 in both A histories, two assisted JP pickups and their unchanged comparisons. Add `--stock build/pss-tyler/via1192` for the ten released-A US logs named `<route>-us.csv`. The optional `--yaws` enumerates facings at the fast 1192 departure and the direct corner. The optional `--sticks` checks both first-air button choices for every raw stick on two falls. The geometry script reads the saved observations and the local PSS collision mesh.

The [downhill study](../instrumentation/bypass-1192/downhill.md) replays the walking-stick split at 1037, the earlier 982 release and the angled branches. The limit script also compares supplied states one update before 1192. The report separates those preparations, the static search, the JP controller histories and the audited Rocq bounds.

The [late turn study](../instrumentation/bypass-1192/late-aim.md) tests motion after 1190 and 1191. The controls and branches scripts replay inputs. The planes script checks local geometry. The finish and neighbor scripts supply motion at two samples, while the join script supplies subsets of X, Z, speed and facing at one sample. The [conditional four-update bound](../instrumentation/bypass-1192/late-controls.md#what-rocq-checks) concerns the direct 1510 launch.

The [1008 to 1041 verifier](../instrumentation/feed-1041/README.md) checks seven controller routes through 3720 and two assisted JP pickups. Add `--stock build/pss-tyler/feed1008` to check the released-A US logs named after the routes with the suffix `-us.csv`. The optional `--yaws` checks every facing near 1041 on two routes. The distance check accounts for the bend. The separate survey tests every facing at the direct 1008 exit with `--headings`, a prepared finish-room grid with `--room` and sampled headings near the corner with `--corners`.

The alternate-seam verifier accepts either the original movie or the local variant by full SHA-256. It uses only controller indices 34 through 809. The positive test can additionally compare the stock US observations with `--stock` as described in the [replay notes](../instrumentation/positive/README.md).
