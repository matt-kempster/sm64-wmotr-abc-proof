# Twelve JP replays from the supplied floor 1597 starts

**The calculator reproduced all 408 recorded updates exactly when given the stick directions JP actually used. No replay landed on 1541.** These are local checks of the [direct flight search](earlyDirect.md). Each starts by supplying the ground position, speed, facing and slide action once. The replay then uses saved raw stick inputs with A inherited, checking that A is held and never pressed again. Getting to a supplied start from normal entry is still open.

## Passing above the right floor

Four replays briefly had 1541 under Mario at the end of an update. In the two +330 freefall attempts this happened on updates 28 and 29, in the +350 yaw −32000 freefall attempt on update 28, and in the +330 yaw +32000 slide attempt on update 29. The six gaps above the static floor range from **291.353 to 374.742**. Mario was still in airborne butt slide then. On update 33 all twelve runs were airborne over 1653.

## What JP did with the stick

The [saved schedules](direct_jp_inputs.txt) cover the closest qualifying update 33, quarter four sample for each start and action from the 64-direction search. Each `start` line gives the supplied ground speed, ground yaw and flight choice. The next 34 lines give raw stick X, raw stick Y, requested relative angle and observed relative angle. Row zero is the grounded takeoff. Rows 1 through 33 are air updates. Every measured intended magnitude was 32.

The [JP Wafel replay](direct_jp.py) repeats those raw stick choices without correcting Mario's trajectory. The [trace comparison](checkDirect.cpp) independently computes the ground slide with `slide303` and `roll`, then uses `earlyDirect.cpp` for the airborne flight. It runs one trajectory with observed angles and another with the ideal requests. Neither trajectory imports later positions from the replay. It compares the bits of X, Y, Z, forward speed and vertical speed, plus the integer yaw, floor ID, action, action timer and action state after each update.

* With observed stick offsets, every field agreed on all 408 updates. The raw replay also reproduced the original angle-selection run line for line.
* With requested offsets, 16 inputs fell in different sine and cosine table bins. The resulting trajectories differed on 128 updates. Only X, Z, forward speed and yaw ever differed. The largest discrepancies were 1.355039 horizontal units, 0.022522 speed and 3 yaw units, much smaller than the miss at the corner.

The table gives the JP result on update 33. The freefall runs switched on that update, with timer zero. The slide runs stayed in airborne butt slide with timer 33. All had vertical speed −75 and action state zero. Gap is the horizontal distance to (1500, −2776). “Changed bins” names the individual inputs. “Different updates” covers every subsequent update where the ideal calculation disagreed with JP. The calculation using observed directions had zero differences throughout.

| Ground speed | Ground yaw | Final action | JP speed | JP yaw | Gap | Changed bins | Different updates |
|---:|---:|---|---:|---:|---:|---|---|
| +330 | +32000 | Freefall | 289.322021 | −23518 | 783.276 | 7 | 7–33 |
| +330 | +32256 | Freefall | 289.347900 | −23545 | 785.910 | — | — |
| +350 | −32000 | Freefall | 290.191986 | −23507 | 1006.793 | 22, 28, 31 | 22–33 |
| +350 | −31744 | Freefall | 290.454620 | −23510 | 1031.483 | 24, 31 | 24–33 |
| +350 | −31488 | Freefall | 289.419800 | −23511 | 1065.330 | 1, 18 | 1–33 |
| +350 | −31232 | Freefall | 289.566956 | −23507 | 1080.603 | 16, 24, 26, 28 | 16–33 |
| +330 | +32000 | Air slide | 291.738190 | −23211 | 753.222 | 8, 18, 25 | 8–33 |
| +330 | +32256 | Air slide | 291.016602 | −23208 | 784.760 | — | — |
| +350 | −32000 | Air slide | 291.788910 | −23210 | 1000.703 | — | — |
| +350 | −31744 | Air slide | 291.596375 | −23215 | 1031.432 | 32 | 32–33 |
| +350 | −31488 | Air slide | 291.536560 | −23201 | 1079.307 | — | — |
| +350 | −31232 | Air slide | 291.610077 | −23209 | 1078.790 | — | — |

## Reproduce the comparison

The local JP Wafel installation, PSS opening and surfaces export are prerequisites. No search log is needed. In PowerShell from the workspace root, run the raw schedule replay.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$pss = "$repo/PSS-Coq/less-than-one-a-press"
& "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe" -B "$pss/instrumentation/fast-reset/direct_jp.py" | Set-Content -Encoding ascii "$pss/build/direct_jp_raw.log"
```

From the same workspace root in Ubuntu-24.04, compile and compare with the existing static mesh. The `all` argument prints every signed difference as JP minus calculator. Each `measured` or `ideal` line lists update number, difference mask, then X, Y, Z, speed, yaw, floor ID, vertical speed, action, timer and action state. Mask bits zero through nine follow the same order. The checker exits unsuccessfully on a measured-angle mismatch.

```sh
pss="$PWD/reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press"
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include "$pss/instrumentation/fast-reset/checkDirect.cpp" -o "$pss/build/checkDirect"
cd build/pss-tyler/corner-study
"$pss/build/checkDirect" "$pss/build/direct_jp_raw.log" all > "$pss/build/checkDirect.log"
tail -2 "$pss/build/checkDirect.log"
```

The final counts are `frames 408 measuredDiff 0 idealDiff 128 changedBins 16`. Agreement here does not establish that every other input or collision has the same behavior.

## Independent JP ROM check

Mupen64Plus 2.5.9 (dynamic recompiler, Rice video, HLE RSP) ran the JP ROM from stage select with inherited A. Each of 17 sessions played Kieran’s opening to sample 3584 and supplied the local start once. The first twelve used the 34 raw input samples per row in [the schedule file](direct_jp_inputs.txt). The other five used movements 31–35 from the first height in the [landing comparison](direct_tail_jp.md). They cover the unused bounce, spent bounce, just inside the road, just outside the road and already in freefall. No position, action or velocity was supplied after each start.

The [emulator measurements](direct_rom.csv) matched fresh JP Wafel runs on all **433 updates** across ten fields. X, Y, Z, forward speed and vertical speed agree as binary32 values. Facing, floor, action, timer and action state agree as integers. The floor column uses the project's surface IDs after converting the static pool indices. The first 408 updates also have the calculator comparison above. The last 25 include the +37.5 bounce and +285.751495 relaunch. The 65,536-stick branch check was Wafel only.

To compare those saved measurements with fresh Wafel runs, execute from the workspace root in PowerShell.

```powershell
$repo = 'reference-sm64-wmotr-abc-proof'
$pss = "$repo/PSS-Coq/less-than-one-a-press"
& "$repo/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe" -B "$pss/instrumentation/fast-reset/direct_rom.py"
```

The local stage-select recorder and individual traces are in `build/pss-tyler/direct1597-rom` at workspace level. The comparison needs only the CSV, the usual Wafel dependencies and the opening. These are tests from supplied game states.
