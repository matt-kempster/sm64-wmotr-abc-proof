# Angled controller returns to the end of 1038

**The closest line crosses X = 993 within 0.017 of Z = −5614, between collision checks.** It bypasses 1192. The closest unpushed crossing in this sample after an actual 1192 turn misses Z by 12.56. Both runs enter freefall east of the overlap. No controller launch or box-star pickup was found.

The [JP replays](angled-downhill.py) use the [982 route](../east-charge/README.md) from the ordinary PSS spawn after a prepared castle approach. Both inherited A and A up give the same listed results. There is no A press or supplied motion inside PSS. nim identified T11 and Kieran made the reference recordings.

## Two different ways to cross

Start with the named [input templates](../air-1044/starts.py) at sample 3585. Keep the template stick if adding a camera button. Use (0, −120) without C-up at 3627, then center the stick.

| Template | Changes | Mouth at 3627 | Grounded quarter 1, X and Z | Freefall at quarter 2, X and Z |
| --- | --- | --- | --- | --- |
| `short` | (90, −75) at 3603, C-right at 3604, C-up (−41, −113) at 3626 | −359.753723, yaw −5844 | 995.665100, −5615.173340 | 934.147461, −5588.467285 at 3714 |
| `east` | (77, −31) at 3603, C-up (−50, −98) at 3626 | −360.004700, yaw −7758 | 1002.163879, −5615.529297 | 965.021973, −5558.437988 at 3710 |

**Bypassing 1192.** The last eight turns on `short` are 1018 → 1198 → 1027 → 1194 → 1038 → 1190 → 1037 → 1190. The first quarter of 3714 starts on 1510. The second crosses X = 993 at interpolated Z = **−5614.016366**. There are no pushes on this update. Mario has +272.753723 at yaw −12112 and horizontal velocity (−250.195, +108.615). The second quarter ends 15.147 units east of the X = 919 projection limit. At the same floor scaling the required westward component for that quarter alone would be about 311.8 before corrections. Even redirecting the entire speed west would fall short. The next neutral update touches only 903.

**Using 1192.** On `east`, Mario leaves 1192 at −289.004700 and yaw +28606 on 3698, turns at 1038 on 3702 and 1191 on 3705, then gets further pushes from 1037 and 1038 on 3709. On 3710 he moves at −277.004700, yaw +26760, horizontal velocity (−151.058, +232.192). The second quarter crosses X = 993 at interpolated Z = **−5601.443379** with no push. The next neutral update touches only 900.

The first quarter endpoints use the observed initial floor normal, JP velocity and binary32 movement. The second endpoints and absence of pushes come from the JP replay. The 1510 coefficient reproduces both second endpoints. Their heights are −2368.881 on `short` and −2367.996 on `east`. The interpolation locates the path between probes. The game checks discrete points. See the [direct probe bounds](limit-downhill.md#what-rocq-now-establishes) for what the two headings after 1192 can achieve.

## Turning farther west after 1192

Two additional JP runs turn on 1192 → 1038 → 1191 → 1037 → 1190 → 1042 → 1190 at samples 3697, 3700, 3703, 3708, 3711, 3714 and 3717. These take more turns than the proposed three-turn entry. Keep the templates' final input at 3627, then center.

* `positive` with (−33, −97) at 3621 and C-up (−66, 58) at 3626 leaves 1192 at −291.660492. At 3720, X = 1068.033 and Z = −5671.380 with −268.660492 and yaw +19889. The next movement pushes on 1038 six times.
* `fast44` with (−70, −6) at 3624 and C-up (−51, −101) at 3626 leaves 1192 at −291.883850. At 3720, X = 1053.092 and Z = −5696.581 with −268.883850 and yaw +19870. The next movement pushes on 1038 five times and then 1034.

Both yaws are inside the [necessary heading band at magnitude up to 320](late-west.md). Both trajectories are too far uphill and too slow. None of the four replays has the paired push through 16 updates after its listed crossing.

## Search scope and reproduction

The [static model screen](angled-downhill.cpp) retained 24,353 nonzero-yaw starting samples from the original 40,854, plus two inherited-A batches of 2,419 and 6,547. The first varied the C-up stick, earlier camera button and templates, including the opposite rear turn. The second varied the earlier sticks and C-up near promising departures. Batches can overlap. The model stops at the first unsupported movement, magnitude below 200 or sample 3795.

Across the batches, 4,645 updates begin at X ≥ 993 and −6800 < Z < −4800 and end with X < 993. Of these, 3,241 have a prior 1192 turn. None has the last three turns 1192/1191 → 1038/1037/1034/1042 → 1190/1189 before that crossing. None of the searches gets the quarter's 903 then 1034 upper pushes. The screen ranks unpushed crossings by interpolating between full update endpoints. The JP checks above use the individual crossing quarter. These are finite searches outside Rocq.

Use the [guide variables](../../docs/guide.md), [original starts](../air-1044/starts.py) and [surface dump](../late-1042/search/README.md). In PowerShell at the workspace root run

```powershell
$study = "$pss/instrumentation/bypass-1192"
$out = "build/pss-tyler/angled-downhill"
New-Item -ItemType Directory -Force $out
& $python -B "$study/angled-downhill.py" $movie
& $python -B "$study/angled-downhill.py" $movie --starts "$out/gen.starts" --refine "$out/all.starts"
```

In Ubuntu-24.04 from the same workspace root run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/bypass-1192
out=build/pss-tyler/angled-downhill
g++ -std=c++17 -O3 -ffp-contract=off -Ireference-sm64-decomp/include "$study/angled-downhill.cpp" -o "$out/screen"
cd build/pss-tyler/corner-study
../angled-downhill/screen < ../air1044/starts > ../angled-downhill/known.out
../angled-downhill/screen < ../angled-downhill/gen.starts > ../angled-downhill/gen.out
../angled-downhill/screen < ../angled-downhill/all.starts > ../angled-downhill/all.out
```

Each `cross` row lists start ID, update, three preceding sample/wall pairs, current turn or exit code, any push, estimated Z, incoming XZ velocity, the before and after XYZ/speed/yaw/floor records, and last prior 1192 turn sample and speed. The `short` and `east` replays correspond to rows 457 and 6169 by start ID in the refinement batch.
