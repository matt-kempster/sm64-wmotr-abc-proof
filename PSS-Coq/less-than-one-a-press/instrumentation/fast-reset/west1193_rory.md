# Which way does Mario leave 1188 after 1193?

Changing the landing stick earlier in the run bought a little more speed. Mario still leaves the road going uphill. A separate check explains why changing just the angle into the same two reflections cannot fix that.

## Controller tests

Start with Kieran’s normal window opening and [the +304.311 route](rory_approach.md) from floor 982. The script uses the first case in [rory_approach.py](rory_approach.py). Each row changes that case independently. Both A histories agree. No new A press or in-level state edits are used.

| Change | Sample | Result | Velocity (X, Z) |
| --- | ---: | --- | --- |
| 3602 (−23, −118) | 3686 | Freefall at +304.363586 after 1136 → 1009 → 1200 → 1193 → 1188 | −119.488, +279.928 |
| 3604 (8, 0), 3605 (−34, −128) | 3689 | Same wall order, decelerating on 1541 at +286.073 and 8.000 horizontal units from (1480, −2786.16) | −112.307, +263.106 |
| 3603 (111, 46) | 3685 | Takes 1192 → 1037 → 1188 → 1041 → 1187 instead. Still below the target at Y −2201.532 | −271.093, +135.416 |
| 3604–3607 (−120, 0) | 3674 | Takes 1194 instead of 1193 | +215.779, +199.219 |

The JP replay compares 30 movement variations at each of 3602–3667 and 65 extra sticks at each of 3602–3611. Per A history, 833 of 2,630 trials changed physical state during the input window through at least 3613. Only one changed movement when started on 3612 or later. The near-neutral (7, 0) input on 3612 entered first person and stopped Mario.

From changes through 3611 we kept 161 distinct starts already in first-person deceleration with both camera flags active. The two start tables agreed. The ground calculator followed each until the first drop or unsupported step, sample 3800 or a preceding speed magnitude below 240. Of 329 observations in X 1100–2500, Z −3000 to −1300, Y at least −2024, none headed downhill. These are modeled steps, including repeated observations and 150 drops. The table above gives the separate JP checks. Other action branches were not all continued to the corner.

## The two-turn limitation

Check every 16-bit facing with both speed signs. Keep incoming directions with positive X and negative Z velocity. Assume ordinary sign-reversing reflections at 1193 then 1188, without an intervening heading or sign change. The test uses the wall calculator’s incidence checks, quantized sine-table headings and [wall normals](../../docs/wall-ranges.csv). It makes no assumption about which of those directions a controller can produce.

For each initial speed sign, 1,956 facings pass both guards. **All leave 1188 heading between −5216 and −3264.** That sends Mario west but uphill. The same calculation permits no immediate ordinary turn on 1048, 1050 or 890. A turn on 1049 can occur in the angle calculation but would send him east and uphill. All 1,956 facings per sign permit a third turn pointing west and downhill on each of 881, 894 and 1690 in the angle check. The geometry makes 881 a poor choice. Its X range starts at 2275, whereas 1188 ends at X 2251 and pushes toward negative X. After a lone 1188 correction Mario is moving away from 881. Reaching it would require extra eastward motion. The [follow-up](third-turn.md) found no direct contact with 894 or 1690 in the tested approaches. Extra turns through 890 made both walls reachable, but neither turned Mario downhill. The angle calculation does not handle exceptional collision results, different wall orders, steering actions or airborne motion. This is a finite calculator check.

## Reproduce

From the workspace root use the JP Wafel Python runtime and existing local wall-order calculator.

```powershell
$src = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset'
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
& $py -B "$src/west1193_rory.py" build/pss-tyler/into1044/fast44.m64
& $py -B "$src/west1193_rory_angles.py"
node "$src/west1193_rory.cjs" held up
```
