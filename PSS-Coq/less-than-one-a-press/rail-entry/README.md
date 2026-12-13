# Replaying the US reference

Use Mupen64-RR 1.5.0-8, its Pure Interpreter CPU setting and a US SM64 ROM (MD5 `20b854b239203baf6c961b850a4a51a2`). Place the original M64 and paired ST together under their original filenames. Mupen resolves the state by the prefix before the first dot in the movie filename.

From PowerShell, set the paths below for your machine. The Lua script reads the emulated game and writes a local tab-separated log.

```powershell
$env:PSS_RAIL_LOG = Join-Path (Get-Location) 'pss-rail-reference.tsv'
& $emulator --rom $usRom --movie $referenceMovie --lua $observer --close-on-movie-end
```

Set `$observer` to the full path of [observe-reference.lua](observe-reference.lua). The first `sample` row is sample 0, the supplied starting state. Rows after a sample record collision calls made while computing the next sample. In sample 8, the fourth `ground-upper` row should contain two triangles. Their nine vertex coordinates, in game order, identify lines 903 and 1034 in the PSS collision mesh. The next `geometry-upper` row at sample 9 should contain only the latter triangle. Compare the `box`, `boxAction`, `child` and `used` fields to follow the spawned star through collection. This observer uses US addresses and stack slots specific to this replay.

The reference recording is credited to Kieran. The earlier discovery is credited to nim.

## Controlled speed comparison

To vary only the final ground quarter, set `$env:PSS_Q4_SPEED` to a value in the table and set `$observer` to [probe-reference-speed.lua](probe-reference-speed.lua). Use the same command with a new log filename. This experiment sets forward speed and scales Mario's horizontal velocity and slide velocity in memory once, at sample 8 quarter 4. The quarter always starts at (998.388123, −2368.902588, −5618.999023), with the recorded direction. Each replay loads the original saved state afresh.

| Event | Lower neighboring test | Upper neighboring test |
| --- | --- | --- |
| First contact with both historical walls and the death-plane floor | 332.097900390625 stays grounded | 332.097930908203125 enters |
| Immediate landing after entry | 332.613861083984375 stays airborne at sample 10 | 332.6138916015625 lands |
| Immediate landing after entry, high side | 337.375 lands | 337.3828125 stays airborne at sample 10 |
| Two-wall contact at the fourth quarter, high side | 345.135009765625 contacts both | 345.135040283203125 contacts one |

The lower immediate-landing pair differs by one binary32 step. Both runs at 332.613861083984375 went through the full 299 recorded inputs without hitting the box. Both runs at 332.6138916015625 hit the box at sample 66, spawned its star at 75 and collected that star at 181. The input stream after the comparison point is Kieran’s original. The first double contact occurs at a lower tested speed and can leave Mario airborne at sample 10. The [full-movie measurements](speed-cutoff.csv) record source mesh line numbers in contact order. Empty event fields mean the event did not occur through the final observed sample.

These measurements bracket local changes on this one approach. Other starting positions and directions can change the speed required. The original fourth-quarter speed was 333.845001.

## Reducing speed at the saved starting position

Set `$env:PSS_START_SPEED` to `342.744354248046875` or `342.74432373046875` and run the same movie command with [probe-start-speed.lua](probe-start-speed.lua) as the observer. The first speed reaches faces 903 and 1034 on the fourth quarter and collects the box star at sample 181. At the second speed the fourth quarter hits only face 1034, Mario stays grounded, and the box remains intact through sample 299. These speeds differ by one binary32 increment. The [start-speed replay results](start-speed-cutoff.csv) record the original run and each distinct reduced speed tested.
