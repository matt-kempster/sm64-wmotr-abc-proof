# Can Mario enter the rebound cuboids on 1606 or 1601?

**No ordinary launch survived.** The calculator worked backward from 41 post-bounce regions, covering four possible contact quarters apiece. Rocq checks the terrain and movement exclusions for the 164 resulting cases, conditional on the calculator’s enclosures. The controller-only box star remains open.

[Original 18 and the JP pickup, with steering schedules](../instrumentation/fast-reset/rebound19forward.csv) · [Other 22 on 1601](../instrumentation/fast-reset/rebound19extra.csv) · [Entry calculations](../instrumentation/fast-reset/rebound19entry.csv) · [Rocq proof](../proofs/Rebound19.v)

## What would happen inside?

Take row 19, the [JP pickup](spent1541.md). Mario can move a unit west or east and a unit toward either end of the road in the static calculation. His feet still have to be **on** 1601. The game looks up the floor using integer X and Z, so each horizontal rectangle consists of small patches with individually determined heights. A Y value borrowed from the other end of the same box can be wrong.

Start immediately after the first bounce. Mario must still be in airborne butt slide with the bounce already spent. His upward velocity is twice the timer in these rows. The forward speed and facing are fixed per row. He needs inherited A and the [listed stick schedule](../instrumentation/fast-reset/rebound19forward.md), including the ground stick relative to stored slide yaw. This is a steering plan. The original JP example uses slightly different raw inputs from the ideal plan. Only its supplied center has a verified in-game pickup here.

All 41 regions give the calculator a landing on 1541 inside X 1493–1495 and Z −2787 to −2785 with +291.265625 speed and facing −23216. Every one of the 134,242,305 binary32 X/Z pairs in that landing square was checked. Wall corrections reduced them to 97 distinct relaunch states. All 97 reached [BBMaths’s inner box-star cuboid](box-star.md) via 1585 and freefall, with the required rise and clearance checks. The calculator stops at pickup geometry. Camera inputs and object interaction still need a replay.

## Why steering alone cannot fix this entry

| First bounce | Boxes | Possible timing cases | Drop too small throughout | Death plane possible, no prior support | Left |
|---|---:|---:|---:|---:|---:|
| Floor 1606 | 18 | 72 | 6 | 66 | 0 |
| Floor 1601, row 19 | 1 | 4 | 4 | 0 | 0 |
| Other 1601 examples | 22 | 88 | 84 | 4 | 0 |
| Total | 41 | 164 | 94 | 70 | 0 |

**Row 19 fails at the edge.** The four possible departures are over 1602. The largest drop in the calculator is 21.394 units. Mario needs more than 100. Even if a different static face came first in the usual floor order, Rocq bounds the drop by less than 52 in that departure region.

**The 18 on floor 1606 fail earlier than we thought.** The old check let Mario reach 130 units on each axis during the last grounded quarter. At the speeds required here he can attempt at most 94 units per axis. That is before wall corrections, which the reverse calculator considers separately. Granting any travel direction still leaves the potential takeoffs too far from a supporting surface. In particular, rows 10 and 15 no longer justify a search for a larger difference between facing and travel under these conditions.

On a live floor, Rocq bounds the drop by less than 83 across the checked departure corridor. Some floor queries can instead select the death plane far below the road. We allowed those queries, then reversed the ground wall checks, the final movement and an optional pair of frame-start wall pushes. Every resulting region for the earlier support misses every static floor on both generated meshes. This second obstruction also covers a quarter each in rows 23, 25, 29 and 39.

## What this settles

The reverse calculation allows ±1 in X and Z, ±0.125 in rebound speed and ±16 in facing around each original example. These larger ranges are for ruling out entry. The tables below give the smaller ranges checked in the forward direction. Twenty-eight boxes retain the entire horizontal square. Thirteen have at least one shortened edge. Across the rows the checked regions contain 932,056,814 binary32 X/Z pairs, counted with their respective movement states.

The exclusion covers a fresh, zero-lift departure on ordinary static geometry. It requires the preceding supporting surface within one unit of Mario’s feet, the same uncapped slide vector for the ground attempt and the positive speed calculation, and one to three ordinary air updates without a canceled quarter, extra vertical correction, second action or pre-bounce velocity rewrite. The proof checks binary32 ground movement, the air-speed bound and the terrain tests. Its `bridge` assumption leaves the reverse flight, wall enclosures and candidate floor selection to the calculator. [Reproduction notes and proof boundary](../instrumentation/fast-reset/rebound19.md)

**Follow-up on [remote sliding](remote-slide.md).** Mario can start sliding above the queried slope under the right action conditions. Removing the nearby support assumption still leaves zero of these 164 timing cases in the [revised calculator](../instrumentation/fast-reset/remote19air.md). Among the original 70 with a possible drop, 63 force an earlier landing and seven lose the drop after checking the flight more closely. [The variable-velocity check](variable-lift.md) subsequently rejected all 164 scheduled cases even with initial lift or descent. It also checked the local kick transitions. Other timings, intermediate contacts or a different first rebound remain open.

The selected PSS audit passed for `pss_speed_boundary` and `rebound19_checked` with 154 of 154 modules linked and only the six allowed foundations. The entry CSV reproduced byte for byte. The data check confirmed all 41 forward regions fit within the tested inputs and that all 164 records match the Rocq table.

## Floor 1606

Use the decimal values as binary32. Both endpoints are included. Y gives the range of floor heights across the box, with the actual height fixed by X and Z.

| ID | Timer | X | Floor Y | Z | Speed | Facing |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 3901.30664 … 3903.30615 | -517.508606 … -517.180664 | 6149.99805 … 6151.99805 | +358.517517 | 29025 |
| 2 | 3 | 3901.37012 … 3903.37012 | -517.728577 … -517.400757 | 6178.50635 … 6180.50635 | +359.64389 | 29353 |
| 3 | 3 | 3903.35327 … 3905.35327 | -517.461426 … -517.133545 | 6184.20801 … 6186.20801 | +359.681305 | 29381 |
| 4 | 3 | 3869.89697 … 3871.89673 | -522.519897 … -522.191956 | 6150.81738 … 6152.81738 | +357.291595 | 29625 |
| 5 | 3 | 3830.80884 … 3832.80884 | -528.731995 … -528.404053 | 6165.49316 … 6167.49316 | +357.787994 | 29369 |
| 6 | 2 | 4083.69189 … 4085.69189 | -489.315674 … -488.987793 | 6184.39893 … 6186.0415 | +360.041412 | 29898 |
| 7 | 2 | 4088.25806 … 4090.25806 | -488.56424 … -488.236267 | 6188.46826 … 6190.46826 | +360.224365 | 29903 |
| 8 | 3 | 3824.58105 … 3826.58105 | -529.510803 … -529.182922 | 6144.18848 … 6146.18848 | +357.241791 | 29157 |
| 9 | 3 | 3826.44092 … 3828.44092 | -529.251221 … -528.923279 | 6151.91504 … 6153.91504 | +357.536224 | 29157 |
| 10 | 3 | 3823.20044 … 3825.20044 | -529.765869 … -529.437927 | 6157.38037 … 6159.38037 | +357.965454 | 28952 |
| 11 | 3 | 3905.05957 … 3907.05957 | -516.921082 … -516.593201 | 6154.80664 … 6156.80664 | +358.570709 | 29045 |
| 12 | 3 | 3909.61621 … 3910.99976 | -516.318359 … -516.146912 | 6157.0918 … 6159.09131 | +358.356171 | 29257 |
| 13 | 3 | 3880.87109 … 3882.87109 | -520.83783 … -520.509888 | 6155.06445 … 6157.06445 | +358.362488 | 29019 |
| 14 | 3 | 3896.57324 … 3898.57324 | -518.335999 … -518.007996 | 6155.30713 … 6157.30713 | +358.498474 | 29037 |
| 15 | 3 | 3894.88037 … 3896.88037 | -518.519714 … -518.191895 | 6138.6499 … 6140.6499 | +357.896027 | 29042 |
| 16 | 3 | 3893.18506 … 3895.18506 | -518.736816 … -518.408936 | 6146.48096 … 6148.48096 | +358.152924 | 29037 |
| 17 | 3 | 3895.896 … 3897.896 | -518.446838 … -518.118896 | 6149.16553 … 6151.16553 | +358.263153 | 29039 |
| 18 | 2 | 4274.23047 … 4276.23047 | -459.290558 … -458.962677 | 6163.96387 … 6165.92871 | +358.855682 | 30080 |

## Floor 1601

Row 19 is the supplied JP pickup. Rows 20–41 follow the order in the aimed landing search after removing row 19.

| ID | Timer | X | Floor Y | Z | Speed | Facing |
|---:|---:|---:|---:|---:|---:|---:|
| 19 | 2 | 4572.7959 … 4574.7959 | -403.725555 … -403.278137 | 5934.43066 … 5936.43066 | +305.363312 | 32573 |
| 20 | 1 | 4392.37256 … 4394.37256 | -441.295868 … -440.925537 | 6080.55811 … 6081.99951 | +341.3815 | 30403 |
| 21 | 1 | 4389.21289 … 4391.2124 | -441.505127 … -441.057739 | 6076.77637 … 6078.77637 | +333.375946 | 32027 |
| 22 | 1 | 4413.43701 … 4415.43701 | -436.829254 … -436.381927 | 6061.15039 … 6063.15039 | +339.347229 | 30463 |
| 23 | 1 | 4362.50928 … 4364.50928 | -445.389374 … -445.019043 | 6076.17871 … 6077.99951 | +355.802307 | 32103 |
| 24 | 1 | 4427.0542 … 4429.0542 | -436.468781 … -436.021454 | 6083.87695 … 6085.87695 | +357.207886 | 31750 |
| 25 | 1 | 4462.13623 … 4464.13623 | -429.178436 … -428.731018 | 6055.26953 … 6057.26953 | +324.651123 | -32321 |
| 26 | 1 | 4487.71826 … 4489.71826 | -420.968903 … -420.521484 | 5996.22021 … 5998.22021 | +321.310028 | 32583 |
| 27 | 1 | 4490.32031 … 4492.32031 | -422.530182 … -422.082794 | 6022.9624 … 6024.9624 | +351.187805 | -32271 |
| 28 | 1 | 4478.42822 … 4480.42822 | -425.830292 … -425.382965 | 6042.89062 … 6044.89062 | +352.415436 | -32707 |
| 29 | 2 | 4394.77393 … 4395.99951 | -437.846405 … -437.62265 | 6039 … 6040.50732 | +319.018005 | -32328 |
| 30 | 1 | 4595.37207 … 4597.37207 | -400.812988 … -400.365601 | 5940.76172 … 5942.76172 | +314.137299 | -31328 |
| 31 | 1 | 4534.13965 … 4536.13965 | -411.225128 … -410.77771 | 5959.70801 … 5961.70801 | +314.74585 | -31686 |
| 32 | 2 | 4368.77588 … 4370.77588 | -443.662384 … -443.214966 | 6064.41846 … 6066.41846 | +328.562927 | 30524 |
| 33 | 2 | 4382.77979 … 4384.77979 | -441.454437 … -441.007019 | 6062.78516 … 6064.78516 | +329.778015 | 30352 |
| 34 | 1 | 4547.14795 … 4549.14795 | -409.086914 … -408.639526 | 5956.91016 … 5958.91016 | +346.54599 | -32364 |
| 35 | 1 | 4566.41016 … 4568.41016 | -404.143921 … -403.77359 | 5929 … 5930.74219 | +313.222168 | -32007 |
| 36 | 1 | 4630.52197 … 4632.52197 | -398.141327 … -397.693909 | 5972.74072 … 5974.74023 | +348.298737 | -32386 |
| 37 | 1 | 4585.71631 … 4587.71631 | -401.664276 … -401.216888 | 5932.45312 … 5934.45312 | +314.314362 | -32665 |
| 38 | 1 | 4596.59668 … 4598.59668 | -402.590759 … -402.143372 | 5965.6626 … 5967.6626 | +317.59314 | 32355 |
| 39 | 2 | 4410.14355 … 4412.14355 | -438.039246 … -437.668823 | 6072 … 6073.39062 | +352.500916 | 31313 |
| 40 | 2 | 4521.63574 … 4523.63574 | -414.210114 … -413.839691 | 5974.26953 … 5975.99951 | +306.21936 | 32717 |
| 41 | 2 | 4560.99414 … 4562.99414 | -408.411285 … -407.963867 | 5972.55176 … 5974.55176 | +310.639099 | 31468 |
