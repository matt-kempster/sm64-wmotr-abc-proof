# Which nearby rebounds still work?

**All 19 have room to move.** The [table of inner regions](rebound19forward.csv) contains one box around each [1606 example](spent1541-1606.csv) in the original order. The last row is the [1601 pickup](spent1541_jp.md). Fourteen boxes cover a full unit each way along both X and Z. Five use smaller margins on at least one face. These are sufficient regions in the static flight calculator. The procedure does not optimize volume.

## How to read a row

Read every decimal as binary32. Start in airborne butt slide just after the first bounce, with the timer set to `age` and the bounce spent. Use the exact forward speed, facing yaw and upward velocity in that row. Choose any X and Z within the closed limits. **Y must be the selected floor height at that X and Z.** The two Y limits report the range of those heights. Mario cannot choose a height independently after a snap to the floor.

Use the full stick at the first listed angle relative to current facing for `split` updates. Keep recalculating the direction from facing each update. Then use the last listed angle until Mario lands. The landing comes after `full_updates` complete updates and quarter `landing_q` of the next one. All 19 schedules deliver a spent bounce to floor 1541 at +291.265625 and yaw −23216 with zero lateral speed. A different speed or heading at the same position can invalidate the calculation.

On the ground aim −3376 relative to **stored slide yaw**. After relaunch, aim relative to facing at +13344 for updates 1–18, +11760 for 19–40, +7904 for 41–56 and +12240 for 57–65. These are ideal angles. A camera and raw stick sequence that realizes them still needs checking. The [existing JP replay](spent1541_jp.md) uses nearby angles and gets the star from its supplied start. Its actual 1541 landing differs slightly in both position and velocity from the ideal one.

## What happens at the excluded corners?

The ordinary point test missed the intended continuation in four of the 76 corners of the untrimmed ±1 rectangles. Row 6 failed at X 4083.69189, Z 6186.39893. Row 12 failed at X 3911.61621, Z 6157.09131. Row 18 failed at both X extremes with Z 6165.96387. These misses concern the listed directions and timing. They leave other controls open. For rows 1 and 4 all four original corner checks worked, but the conservative interval test trimmed X slightly.

## How the check works

1. Recover the two angles and switch time by repeating the [inverse calculation](spent1541check.cpp) for the three applicable landing timings. Check each center with the existing point simulator.
2. Partition the starting rectangle by the game's integer X/Z floor queries. Each patch has a single Y, vertical motion and horizontal speed and heading history. Refuse a patch if a wall might push Mario. Check all possible integer floor and ceiling queries at each stage, including the timer condition. With no wall corrections, each quarter adds a fixed binary32 increment to each axis. Rounded addition is monotone here, so advancing both endpoints encloses every start. Recheck all 672 corner cases of the resulting 168 patches through the ordinary point calculator.
3. All patches land within X 1493–1495 and Z −2787 to −2785. Test all 16,385 × 8,193 binary32 X/Z pairs in that landing square. The initial 894/1050 pair and subsequent wall corrections yield just 97 distinct airborne exit states in the calculator. States are merged only after relaunch, matching XYZ, speed, facing and floor. The new timer, upward speed and bounce count are all zero.
4. Every exit bounces on 1585, transfers to freefall and enters [BBMaths’s inner cuboid](../../docs/box-star.md) before the Z input. Require overlap by the third rise and check the ten rises, roof clearance and immediate pickup geometry with the timing of [box_star.cpp](box_star.cpp).

The initial rectangles cover 587,549,931 X/Z pairs in total, including 16,785,409 on 1601. These counts measure binary32 grid coverage. They do not estimate chances of reaching the boxes. The calculation neither produces a controller route into a rebound nor simulates object interaction. It is separate from the Rocq entry analysis.

## The other 22 aimed rebounds on 1601

The [additional rows](rebound19extra.csv) follow the order of floor 1601 contacts in the aimed part of the calculator log, skipping the JP example already listed as 19. All 22 have positive area. Sixteen rebound on the first air update and six on the second. Fourteen cover the entire ±1 rectangle. Rows 20, 21, 23, 29, 35, 36, 39 and 40 have at least one trimmed face. Of the original 88 corners, nine missed the prescribed continuation. After trimming, all 712 corner tests at integer cell boundaries passed.

Those 22 additional rows cover 344,506,883 X/Z pairs. Including row 19, the 23 aimed 1601 rows cover 361,292,292 pairs. Both floors together give 932,056,814 pairs across 41 rows. The common 1541 test and the same limits on what we can conclude apply throughout.

## Reproduce

From the PSS proof directory on Ubuntu-24.04, with the existing static surface export, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  instrumentation/fast-reset/rebound19forward.cpp -o build/rebound19forward
cd ../../../build/pss-tyler/corner-study
"$p/build/rebound19forward" "$p/instrumentation/fast-reset/spent1541-1606.csv" > "$p/build/rebound19forward.csv"
cmp "$p/build/rebound19forward.csv" "$p/instrumentation/fast-reset/rebound19forward.csv"
```

To reproduce the other 22 rows, continue in the same directory with the [two-target log](spent1541.md#reproduce) available.

```bash
"$p/build/rebound19forward" "$p/instrumentation/fast-reset/spent1541-1606.csv" \
  "$p/build/spent1541check.log" > "$p/build/rebound19extra.csv"
cmp "$p/build/rebound19extra.csv" "$p/instrumentation/fast-reset/rebound19extra.csv"
```
