# A way to check Wii VC rounding in Princess’s Secret Slide

**We have a testable prediction. The Wii VC result on the slide is still unknown.** A US Wii VC game package is available locally. There was no corresponding runtime or measured Wii VC trace for this check. The package alone does not tell us how the console will execute the arithmetic. I left it untouched.

## A check using published Wii gameplay

[Dolphin’s developers](https://dolphin-emu.org/blog/2018/07/06/dolphin-progress-report-june-2018/) traced the platform drift in Bowser in the Fire Sea to a double-to-single conversion that loses low bits even when the CPU has round-to-nearest selected. [Marbler’s description of the Wii VC run](https://kotaku.com/mario-64-sm64-speedrun-record-button-challenge-wii-1851497252) gives about six hours of waiting followed by another 72. He used the accumulated rise to get past the pole.

I used those waiting times as a separate check of the rounding rule. The [control program](vc_control.cpp) takes the starting Y of −3065 from `levels/bitfs/script.c`, the game’s sine table, and the update in `bhv_bitfs_sinking_platform_loop`. Once per update the platform subtracts 0.58 times the current sine in double precision. Both calculations then narrow to binary32 and advance the angle by 256. Only that narrowing changes. The first complete cycle is 256 updates.

| Elapsed updates | Nominal time at 30 updates/s | Alternate Y minus nearest Y at the same phase |
| ---: | ---: | ---: |
| 256 | 8.53 seconds | +0.031005859375 |
| 648,000 | 6 hours | +78.484375 |
| 2,592,000 | 24 hours | +313.934326 |
| 8,424,000 | 78 hours | +1,020.110596 |

The [computed series](vc_control.csv) compares the same phase of the oscillation. For example after 78 nominal hours the ordinary Y is −3088.340332 and the alternate Y is −2068.229736. The change relative to the original −3065 starting point is about +996.77 in the alternate calculation. Nearest rounding returns to the same Y after every full cycle. The alternate calculation reproduces the direction and sustained nature of the drift in the published console gameplay. Those precise Y values are predictions. The report of elapsed wall time supplies neither a count of game updates nor a measured platform coordinate.

## A test on the slide itself

The PSS collision mesh is loaded once. Its floor normals do not keep accumulating a new rounding difference each frame as the platform does. The question here is whether the **surface reciprocal** takes the same conversion path. [CastWitness.v](../../proofs/CastWitness.v) checks the JP and US triangles, the relevant generated code for the baseline, and both adjacent binary32 values bracketing the double reciprocal. It checks the resulting floor heights on 788 and both opposite 100-unit departure outcomes on 1541. The alternate arithmetic is a hypothesis. The [grounded controller comparison](cast_routes.md) supplies the route to the early test.

Hold raw stick (0, 80) from the first controllable movement. In JP Wafel this reaches the diagnostic cell on the 94th movement, with A either inherited or released. The stock US route independently reaches it on sample 107. Match the floor and integer position, since camera, input scaling and timing can differ. Use the floor height, or feet Y on a frame already snapped to that floor.

| Floor 788 at integer X 3033, Z −5631 | Height | Binary32 bits |
| --- | ---: | --- |
| Nearest, also observed on stock US and JP | 6135.029296875 | `45bfb83c` |
| Reciprocal narrowed toward zero | 6135.0302734375 | `45bfb83e` |

The difference is two representable steps at this height. Both numbers display as 6135.03 at two decimals. A visual comparison without precise coordinates cannot resolve it. A matching observation on Wii VC would support one model at this site. A value matching neither would call for inspecting other arithmetic or confirming the query cell.

The [trace checker](vc_readback.py) compares any logged floor-788 samples with the two predictions and rejects inconclusive traces. It uses the same surface ID scheme as the PSS study. The fields are `floor,x,z,floor_y` and optionally `sample`. Supply enough digits to reconstruct each binary32 value, preferably the full value. The built-in tests used ten N64 rows including both A histories. All ten favored nearest. They also check that the program recognizes a supplied alternate value, flags a mismatch and skips an unrelated face.

## Reproduction

From the PSS project in Ubuntu-24.04, use the [plane table](lift41cast.md#reproduction) and [route logs](cast_routes.md#reproduction).

```sh
set -e
src=instrumentation/fast-reset
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
  "$src/vc_control.cpp" -o build/vc_control
build/vc_control | cmp - "$src/vc_control.csv"
python3 "$src/vc_readback.py" --self-test
```

For a future measured recording, the corresponding check is `python3 instrumentation/fast-reset/vc_readback.py --trace build/wii-pss.csv`. No Wii observation was substituted for the missing trace.
