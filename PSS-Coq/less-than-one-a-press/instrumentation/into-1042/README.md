# From floor 982 to the 1042 departure

**Controller inputs reach the working position to within 0.000782 horizontal units.** The missing speed and facing still matter. Changing just one to its reference value fails to produce the pair at the intended update in both tests. nim identified T11. Kieran developed the reference recordings.

## Controller runs

Both runs use the ordinary PSS spawn from the prepared castle approach and the [east charge](../east-charge/README.md) through sample 3584 at −401.120728. The [new inputs](inputs.csv) take over on 3585, with neutral stick after the last listed input. All sample numbers count completed inputs. The following departures use 1042 as the final pushing wall and reverse the sign of forward speed.

| Route | Magnitude at the chute mouth, 3627 | Departure sample | X, Z | Signed speed | Facing |
| --- | ---: | ---: | --- | ---: | ---: |
| close42 | 359.258118 | 3699 | 1325.458008, −5295.612793 | −287.258118 | −8029 |
| fast42 | 361.883850 | 3693 | 1265.639648, −5366.895020 | −295.883850 | −11518 |
| [Prepared turn](../late-1042/README.md) | — | — | 1325.458618, −5295.612305 | −335.896027 | −8306 |

On close42 the final pushes are 1042, 1042, 1041 and 1042. Y matches the reference at −2281.073730. The gap is 48.637909 in speed magnitude and 277 facing units (1.52°). The faster example exits earlier with a different direction. Neither controller sequence produced the pair or broke the box through sample 3755.

Both released-A US runs agree with JP on action, position, velocity, signed speed and yaw for samples 35 through 3755, 7,442 comparisons total. In JP the recorded controller rows also agree with A inherited. On both runs the interpolated path between completed samples crosses all nine [transport sections](../../docs/transport-1042.md) in order on projected triangles 1389, 1406, 1405, 1426, 1432, 1457, 1489, 1497 and 1505. Each update after the mouth through departure loses exactly one speed unit, and each horizontal displacement is at most the magnitude that update. The [verifier](verify.py) checks these conditions with exact rationals. This tests the applicability of the bound to two examples.

## Separate assisted tests in JP

Keep the actual close42 position after 3699 and A inherited. Change the indicated fields once, then use neutral stick for six updates.

| Change | Result at 3705 |
| --- | --- |
| None | Still on 1510 at +281.258 |
| Speed only | Pushes on 1038 |
| Facing only | Still on 1510 at +281.258 |
| Speed and facing | After 1189 at 3702, pushes on 903 and 1034 at +329.896 and enters the air |

With both changes the [continuation](finishes.csv) lands on 1033 two updates later. The target box reacts at 3765. Its child star appears at 3774 and Mario uses that same object in action 0x1904 at 3880. The [observations](observations.csv) retain these events. This isolates a working continuation from a controller position. The experiment does not show that those exact changes are necessary for other continuations.

## Replay

With the [guide](../../docs/guide.md) variables, run the following from the workspace root.

```powershell
& $python -B "$pss/instrumentation/into-1042/verify.py" $movie
```

To compare the local stock US logs as well, append `--stock build/pss-tyler/into1042`. They use the [observer](../../hsg/observe-hsg.lua) for the released-A variants with the prefix through 3584 and the inputs above. The local movie, emulator states, logs and ROM stay outside this repository.
