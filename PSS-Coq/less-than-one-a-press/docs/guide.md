# PSS research guide

The [route report](../README.md) distinguishes controller replays, trials that supply a game state, and collision geometry. A normal PSS entry here starts with the castle window warp and the ordinary idle spawn. The castle approach itself can be prepared. For the half-press case A is held before the warp. A fresh press within PSS would invalidate either case.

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
