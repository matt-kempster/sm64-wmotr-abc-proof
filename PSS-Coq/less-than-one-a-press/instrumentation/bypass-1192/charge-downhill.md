# Releasing floor 982 one cycle earlier

**The earlier release still reaches the 1192 → 1038 → 1190 turns.** The best crossing in this sample is at Z ≈ −5926.245 when X = 993. That moves about 0.10 downhill from [start 40](../near-charge/approach.md), leaving 312.245 to the corner at Z = −5614. The controller approach to nim’s T11 remains open.

## What to play

Use Kieran’s high-speed opening with the [east charge](../east-charge/README.md) through 3580. At 3581 use (−8, −128), then (8, −128) on 3582. Mario leaves at −400.993011. Using the first 18 inputs of the usual `via1136` return unchanged after this early release leaves just −3.699489 speed on 3600. To keep speed, use the `via1136` template starting on 3583 with these replacements, then center the stick after 3611.

| Sample | Stick | Button in addition to the chosen A history |
| --- | --- | --- |
| 3583–3596 | (−30, −120) | None |
| 3601 | (−86, 36) | None |
| 3608 | (56, 49) | None |
| 3610 | (86, −2) | C-up |

The [JP replay](charge-downhill.py) verifies controller inputs from the usual prepared castle approach, first with A inherited across the warp and separately with A up. The two histories agree at the measurements below. Neither presses A inside the stage.

| Sample | Event | X | Z | Speed | Yaw |
| ---: | --- | ---: | ---: | ---: | ---: |
| 3611 | Rear turn | −6805.317 | 6100.018 | −374.983 | 0 |
| 3670 | 1192 | 1006.268 | −6658.062 | −315.983 | 31702 |
| 3674 | 1038 | 1003.654 | −5665.150 | +311.983 | 23410 |
| 3677 | 1190 | 1662.980 | −6202.557 | −308.983 | 20476 |
| 3679 | Before westbound crossing | 1103.107 | −5971.656 | −306.983 | 20476 |
| 3680 | After westbound crossing | 825.784 | −5857.282 | −305.983 | 20476 |

The crossing Z is a straight-line interpolation between those last two samples. The launch requires a specific quarter-step position. The interpolation only compares trajectories. Even aside from location, yaw 20476 is outside the [direct 1510 window](late-west.md) at this speed. The JP replay checks for the pair through 3705 and finds none.

## What was searched

The generator tries 62,740 inherited-A variants using the earlier release. Vary the first 14 air inputs as a block, the landing stick, C-up stick and optionally one walking input. Retain first-person deceleration at 3611, yaw zero, Y = −4587 and signed speed at most −365. Deduplicating by position and speed leaves 44,269 starts.

The [static filter](charge-downhill.cpp) follows neutral inputs through 3705 or the first exit from its supported ground model. It finds no 903 → 1034 pair. It counts clear westbound X = 993 crossings with increasing Z, no pushes that update and interpolated Z between −6600 and −5000. Of 7,853 such crossings, 5,315 have 1192 → 1038 → 1190 as the last three turns. None of those 5,315 retains speed magnitude ≥306 on the crossing update. Only the highlighted trajectory was replayed through the crossing in both JP histories. The sample does not cover all earlier releases, controls or actions.

## Reproduce

Use the [guide variables](../../docs/guide.md) and the [local surface dump](../late-1042/search/README.md). The first command below runs the replay. The remaining commands regenerate the optional search.

```powershell
& $python -B "$pss/instrumentation/bypass-1192/charge-downhill.py" $movie
$out = 'build/pss-tyler/charge-downhill'
New-Item -ItemType Directory -Force $out
& $python -B "$pss/instrumentation/bypass-1192/charge-downhill.py" $movie --out "$out/combined"
```

From the workspace root in Ubuntu-24.04, run

```bash
pss=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$pss/instrumentation/bypass-1192/charge-downhill.cpp" -o build/pss-tyler/charge-downhill/filter
cd build/pss-tyler/corner-study
../charge-downhill/filter < ../charge-downhill/combined
```
