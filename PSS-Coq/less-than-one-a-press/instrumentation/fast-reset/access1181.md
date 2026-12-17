# Can the controller reach rail 1181 before 1044?

**The closest approach to the rail stays on the road. The nearby airborne routes leave from the wrong end of the railing.** The [working preparation](../bypass-1192/alternate1194.md#jp-pickup-from-before-1044) uses X 1700, Z −4294.915527, speed +322.895996 and yaw −19890 on floor 1518. Its [reverse calculation](../bypass-1192/alternate1194.md#why-the-ordinary-approach-cannot-feed-this-exact-start) leads to X 2305.13, Z −4082.58 on 1181. These are comparison points. A different approach need not visit either point.

The [JP tests](access1181.py) use ordinary PSS entry from the prepared castle approach and the floor 982 charge, with A inherited or A up throughout. No new press or in-stage motion change occurs. nim found T11 and Kieran made the reference recordings.

## What went wrong in the air

The [static ground screen](access1181.cpp) found 89,949 drops from 157,623 controller starts counting overlap. Even the closest was 1322.228 horizontal units from the 1181 point. Filter to drops within 5500 of that point with Y ≥ −2100 and velocity toward decreasing Z. **197** rows remained. All leave floor 1541 near X 2325, Z −2760, moving east at about 197–201. Their X position lines up with the rail at departure. They need approximately 1322 more units toward decreasing Z to reach the 1181 point.

JP reproduced all 197 drops on both A histories. On the next poll test each of nine stick pairs with axes −120, 0 and +120, with and without B. Also test centered Z. Center the next nine polls. In 7,486 paths, no sampled end-of-update floor was 1180, 1181, 888, 889 or 1043. Each A history gave the same first-poll spans.

| First airborne control | X | Z | Signed speed |
| --- | --- | --- | --- |
| Stick only | 2514.850–2533.087 | −2910.519 to −2898.182 | +272.282 to +277.975 |
| B and stick | 2351.750–2366.888 | −2760.890 to −2760.743 | +45.209 to +48.091 |
| Centered Z | 2324.638–2326.362 | −2760.496 to −2760.479 | 0 |

With the stick alone Mario passes the Z edge of rail 889 but already overshoots its easternmost X of 2378. B selects a dive. With this incoming positive speed the [dive initialization](../../../../../reference-sm64-decomp/src/game/mario.c) sets 48 before [air steering](../../../../../reference-sm64-decomp/src/game/mario_actions_airborne.c). Mario stays east of the road but short of the rail in Z. The best XZ gap on any of the ten polls was still 993.514, on the third airborne update without B, from [angled-downhill](../bypass-1192/angled-downhill.md) row 1432.

For a new example (`uphill`, row 6615) take the [short template](../air-1044/starts.py), replace 3603 with (23, −50), add the right C button at 3604, tap C-up with (−24, −42) at 3626, use (0, −120) at 3627, then center. The 3711 departure is at (2324.638184, −1939.911499, −2760.479248) at +275.733002, yaw +24453. For sample 3712 the `--sticks` test checked every raw stick with inherited A. All **65,536** leave Mario in freefall over 1653 at X 2514.434–2528.532. Add B and all **65,536** give a dive over 1653, Z −2760.875 to −2760.739, speed +45.15 to +48.15. These exhaustive results cover that one poll and the two button choices.

## The road approach

The nearest XZ match to the 1181 comparison point is 81.348 away on 3721. Wall 1185 keeps Mario at X 2223.825, Y −2102.978, Z −4079.922 on 1518, about 102 below the rail. With motion toward both decreasing X and decreasing Z, a new route gets to X 2223.597, Z −4087.214 on 1517, speed +259.113586 and yaw −16531. It turns on 1049 three updates later.

At the other end, three controller approaches to the position before 1044 all reach floor 1518. Distances use XZ at completed updates.

| JP case | Sample | Distance to target | Speed | Yaw | Next turning wall |
| --- | ---: | ---: | ---: | ---: | --- |
| Closest, moving east | 3767 | 0.765 | −219.169250 | −14318 | 1185 on 3770 |
| Positive speed, moving toward increasing Z | 3722 | 6.680 | +263.360779 | −15667 | 1049 on 3723 |
| Closest with both components negative | 3735 | 24.642 | +250.444824 | −17115 | 1049 on 3736 |

The last route (`west`, new row 1378) uses `east` through 3625 with (−128, −13) at 3602, C-up (−31, −77) at 3626, (0, −120) at 3627 and then neutral. It reaches (1721.955811, −4283.727051), improving the previous 42.434 gap with the right signs. The speed is 72.451172 short of the comparison and the facing differs by 2775 units. On 3736 it turns at −249.444824 and yaw −14453.

For the two approaches nearest the rail and `west`, try 72 holds each from two updates before the checkpoint through two after. Combine the nine stick pairs with no extra button, B, Z, B+Z, C-up, B+C-up, Z+C-up or L+R. On both A histories the same positions, speeds, yaws, actions, floors and push lists recur for all 432 holds.

No model endpoint within 800 of the X 1700 target had positive speed ≥315. The fastest negative-speed exit from 1044 or 1049 with Z velocity negative was −274.883850. An earlier turn on 1044 does reach +301.265442 but with yaw +12742 and positive Z velocity. The [11 JP cases](access1181.py) cover these examples and alternatives on both A histories. The tests leave other approaches, earlier action changes and later air controls open.

## Reproduction and scope

The first screen uses the twelve [existing batches](into-1194.md#reproduction) and three more generated there. The second uses 18,000 new trials from five choices of prefix, camera and C-up center in `generate`. Each varies a prior stick and the final C-up stick. Deduplicating retained starts on XYZ, speed, facing and floor leaves 8,303. Batches may overlap. The model checks neutral ground action until a drop, unsupported step, sample 3795 or starting magnitude below 180. No movement quarter started on the five rail floors and no 903 → 1034 or 1038 upper-wall pair occurred. The screen does not model subsequent actions. The air results are separate JP checks. These are finite results outside Rocq.

Use the [guide variables](../../docs/guide.md) from the workspace root. Fixed JP checks and the single-drop stick screen need only the local movie. Generate the extra batch for the optional broad screen.

```powershell
$study = "$pss/instrumentation/fast-reset/access1181.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $study $movie
& $python -B $study $movie --sticks
$out = "build/pss-tyler/access1181"
New-Item -ItemType Directory -Force $out
& $python -B $study $movie --generate "$out/fresh"
```

With [surfaces](../late-1042/search/README.md) and the earlier batches in Ubuntu-24.04 run

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
    "$study/access1181.cpp" -o build/pss-tyler/access1181/screen
cd build/pss-tyler/corner-study
../access1181/screen ../air1044/starts ../angled-downhill/gen.starts ../angled-downhill/all.starts \
    ../charge-downhill/combined ../downhill/triple ../downhill/walk ../before1190/variants \
    ../late-branches/short ../positive-join/kicks ../positive-join/varied \
    ../fork-kick/direct ../fork-kick/kick ../into-1194/new ../into-1194/delay \
    ../into-1194/exact > ../access1181/drops
../access1181/screen ../access1181/fresh > ../access1181/more
```

Then in PowerShell from the workspace root run

```powershell
& $python -B $study $movie --approach $out
```
