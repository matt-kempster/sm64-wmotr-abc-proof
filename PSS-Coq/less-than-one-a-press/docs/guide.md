# PSS research guide

The [route report](../README.md) distinguishes controller replays, trials that supply a game state, and collision geometry. A normal PSS entry here starts with the castle window warp and the ordinary idle spawn. The castle approach itself can be prepared. For the half-press case A is held before the warp. A fresh press within PSS would invalidate either case.

## Checking the speed proof

The [speed report](speed.md) explains which parts of the slide are covered. The [capstone](../proofs/MainTheorem.v) is `PSS.Proofs.MainTheorem.pss_speed_boundary`. Run the following commands in `PSS-Coq/less-than-one-a-press` in Ubuntu WSL.

```sh
bash pipeline/build.sh audit-build AUDIT_VO_TARGETS=proofs/MainTheorem.vo
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary
```

The pipeline uses the SSL-Coq toolchain, memory cap, generated movement and surface modules and audit implementation. The local inputs and generation script produce the two PSS maps. The audit verifies them byte for byte against SM64 revision `9921382a68bb0c865e5e45eb594d9c64db59b1af` in the sibling decomp repository. Set `SM64_SOURCE` to its checkout path if needed. Run `bash pipeline/build.sh verify-generated` to check just the maps or `bash pipeline/build.sh generated` to regenerate them.

The full build and discipline audit passed with the `sm64-item-proof` switch, Coq 8.16.1 and CompCert 3.15. All ten proof modules feed the capstone. Its four foundations are classical logic, dependent functional extensionality and the two classical Dedekind real decision principles. There are no project-local axioms.

## Replaying the study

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
& $python -B "$pss/instrumentation/positive/verify.py" $movie --all-sticks
& $python -B "$pss/instrumentation/entry/probe.py" $movie
& $python -B "$pss/instrumentation/entry/sweep.py" $movie
& $python -B "$pss/hsg/replay-alternate-seams.py" $movie
```

The alternate-seam verifier accepts either the original movie or the local variant by full SHA-256. It uses only controller indices 34 through 809. The positive test can additionally compare the stock US observations with `--stock` as described in the [replay notes](../instrumentation/positive/README.md).
