# Before 1184 · Two facing changes connect the fast line to the pickup

**Open from normal entry.** A change to the air stick on 3602 and a different C-up stick give the speed and position needed for a new route on 1201. In the JP replay, supplying **only facing** on 3661 and 3675 leads to a verified pickup. The game computes all positions and speeds. The second change is at a glancing contact on 1041. It cannot come from reflecting there with the observed approach.

nim identified T11. Kieran developed the reference recordings. The runs use the ordinary castle window warp after a prepared castle approach, Kieran’s opening and the floor 982 charge. A is inherited from before entry or stays up. No branch presses A in PSS.

## Controller results

- The [fast return](bend-inputs.md) reaches 1201 at +329.697815 with the previous speed fraction. All 215 turns on 1201 in that exact-speed screen face +18402. The two observed 1184 exit headings in the broader screen are +8508 and +5434.
- The [walking bypass](side1026.md) really turns on **1201 → 1192 → 1038 → 1191 → 1041**, avoiding 1026 and 1184. It touches 1014. At 3704 it is 3.517 XZ units from the [previous target](window1190.md#the-exact-controller-point-on-1041), at −275.951355 and yaw −24915. It turns on 1185 next. Another line avoids all four of 1014, 1201, 1026 and 1184 and turns on 1041 at −293.529938, yaw −18269.
- The [six-walk return](bend-inputs.md#timing-and-progress) avoids turning on 1184. It gets within 18.426 units of the rectangle containing the four prior starts at +307.280823. This measures the distance to the rectangle after contact. The four working preparations are measured before contact. Mario is already moving east.

The earlier turn through 1191 gives a real shortcut. The proof below explains why repeating its final two ordinary turns cannot give the desired 1189 angle.

## The two facing changes

Use [fast44](../air-1044/starts.py) through 3606, replacing the 3602 stick with **(−5, −121)**. Tap C-up with **(11, −42)** on 3607, use (0, −120) on 3608, then center. This is row 146 of the [air-stick search](bend-inputs.py). In the unassisted run the turns are 1135 → 1007 → 1204 → 1015 → 1201 → 1022 → 1184. The normal on 1022 is the same as on 1026.

The [JP check](twice.py) compares neither change, each alone and both together. The table shows the assisted branch. Facing changes apply **after** the indicated sample. No position, floor, speed, camera, action or stored slide yaw is supplied in this comparison.

| Sample | Event | X | Z | Speed | Game facing | Supplied facing |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 3658 | 1015 | −701.061 | −4720.067 | −332.776733 | +9448 | |
| 3661 | 1201 | −1468.100 | −5324.584 | +329.776733 | +18402 | **+20560** |
| 3665 | Pass the inner bend | −285.376 | −5825.148 | +325.776733 | +20560 | |
| 3669 | Pass 1184 | 871.812 | −6314.905 | +321.776733 | +20560 | |
| 3671 | 1192 pushes, final turn on 1191 | 1358.295 | −6423.378 | −319.776733 | +32706 | |
| 3675 | Glance on 1041 | 1353.731 | −5175.118 | −315.776733 | +32706 | **−7602** |
| 3678 | Turn on 1189 | 1889.549 | −5818.741 | +312.776733 | −14048 | |
| 3682 | 903 → 1034 at T11 | 921.289 | −5599.120 | +308.776733 | −14048 | |

Without the second change Mario continues toward 1044, reaching Z −4269.839 at 3678. Only the double change gets the pair by 3682. The required changes are 2158 yaw units (11.85°) and 25228 units (138.58°) along the shorter arc. The comparison with only the second change applies it at the same time on the original line, which is elsewhere.

With both changes the replay lands on 1033 at 3684 in both A histories. With inherited A the box at X −6385, Z 5770 breaks on 3743, its star appears on 3752, and Mario uses that exact child in pickup action 0x1904 on **3855**. The same inputs with A up leave the box intact. The flight sticks differ between the three preparations and are included in the script.

### What the input tests cover

The first-person input bit is active at both contacts. The [deceleration action](flags.md) skips the ordinary transition checks while that bit is active. For each window below the JP test tries all 256 combinations of B, Z, L, R and the four C buttons, crossed with all nine raw sticks having each axis −100, 0 or +100. It holds each combination constant through the window.

| Samples inclusive | Starting history | Matching trials per A history |
| --- | --- | ---: |
| 3649–3661 | Controller route | 2304 / 2304 |
| 3661–3663 | Controller route | 2304 / 2304 |
| 3662–3675 | After supplying +20560 on 3661 | 2304 / 2304 |
| 3675–3677 | After supplying +20560 on 3661 | 2304 / 2304 |

Matches cover XYZ, speed, facing, floor, action, first-person input bit and ordered wall IDs on every update. The test leaves changing button histories, other analog values and other starting states open. It makes no claim that the camera states themselves are identical.

## Moving the first turn earlier

Two additional [JP pickups](twice.py) keep the actual signed speed at an earlier sample. Supply position, floor with height, and facing at that sample. Leave Mario alone through 1201 and 1191, then supply −7602 at 3675. Both variants retain the second intervention. Both collect on the same schedule with inherited A. Both A-up comparisons miss.

| Supplied sample | X, Y, Z | Floor | Speed kept | Facing | Subsequent turns and game facing |
| ---: | --- | ---: | ---: | ---: | --- |
| 3655 | −1432, −2996.151, −4267.065 | 1468 | +335.776733 | +17692 | 1014 at +7290, 1201 at +20560, 1191 at +32706 |
| 3653 | −1720, −3077.161, −3962.750 | 1462 | −337.776733 | +1920 | 1205 at +17648, 1014 at +7334, 1201 at +20516, 1191 at +32750 |

The first variant reproduces the original 1201 exit exactly. The second reaches a different useful point. It touches 1041 at X 1353.728882, Z −5175.125977. On the unmodified row 146 the 3653 position is X −1248.814209, Z −4133.046875 with yaw +9468, **501.016** units away. Among the 44,113 rear starts the static comparison gets within 500.451 at negative speeds of magnitude at least 337.69. None in that batch turns on 1205 or 1195 with positive speed while the incoming magnitude is at least 300 in the tested 90 movements.

The [older 1014 exclusion](lip-turns.md#what-rocq-rules-out) assumes 1200 → 1190 → 1037 or 1042 → 1189 after 1014. These preparations use 1201 and 1191 and need a subsequent facing change.

## What Rocq rules out

[LipTurns.v](../../proofs/LipTurns.v) checks the normals from both generated PSS maps and arctangent tables. It reuses the [ground reflection guard](../../proofs/SecondTurn.v). An ordinary turn here passes the incidence test, changes the sign of forward speed and replaces facing by twice the wall normal yaw minus the old facing, wrapped to signed 16 bits. These results assume no other changes of yaw between the listed turns.

1. **Parity after the rear reset.** Any number of ordinary turns from yaw zero leaves yaw even. The [old 1041 comparison](window1190.md#one-movement-earlier-including-1045) needs the table bin −7632 through −7617 before the 1189 reflection and −14048 through −14033 afterward. Together they force exactly −7617 and −14033. No even heading can duplicate both bins. This leaves other successful bin pairs open, including −7602 → −14048.
2. **Skipping 1184 from 1026.** A turn on 1026, then 1186 or 1187, then 1041, then 1189 cannot finish at any yaw from **−18967 through −11806**. The first turn would be glancing. The same proof covers 1022, the corresponding 1185 or 1188, 1045 and 1190 because their respective normals agree.
3. **The shortcut through 1191.** The three ordinary turns 1191 → 1041 → 1189 cannot produce that same final sector. The outgoing angle required at 1191 violates its guard. This also covers 1192 instead of 1191. In the new assisted run, +20560 reflects to +32706 on 1191. On 1041 the magnitude of the incidence difference is 13950, in the glancing interval [10922,21845]. Mario keeps his facing and speed sign. An ordinary reflection at 1201 giving +20560 requires exactly +7290 beforehand.

[Lip1189.v](../../proofs/Lip1189.v) separately bounds the travel to the [earlier 1187 turn](window1190.md#an-alternative-from-1048). Take the target region X ≥ 2198 and Z ≥ −4820 at magnitude ≥318.69. From X ≤ −1440, Z ≤ −4820 with the next speed ≤328.784, it needs **over 76** extra horizontal units. From X ≤ −78, Z ≤ −5520 with the next speed ≤324.784, it needs **over 126**. These comparisons cover the measured 1201 and 1026 positions on the original −376.783966 schedule. They assume magnitude falls by at least one per movement. Excess means displacement beyond the sum of the allowed speeds. No global upper bound on pushes is assumed or proved.

The full build and assumption audit passed. All 46 modules feed the capstone. Rocq checks the angle and distance claims. The controller histories, prepared pickups and finite searches remain external evidence.

## Next controller test

The 1041 contact already has enough speed. Repeating the same 1191 → 1041 reflections cannot give the desired exit direction. Look for a different action or extra contact **between 1191 and 1041** that changes the sign or heading while retaining speed. Compare against the four-update path from (1358.295, −6423.378) at −319.776733 to the glancing contact on 1516. Only four units of speed are available to lose on that timing. A separate issue is reaching the earlier 1205 preparation from the 1008 side.

## Finite searches and reproduction

The [bend search](bend.cpp) grants a point on the radius-50 offset and a facing compatible with the turn guard. It steps along one axis by 1 and through yaws by 8. It does not establish the prior hit. In 1,605,240 supplied exits on 1201 and 786,240 on 1026 the earliest negative 1041 turn was 3685 on either grid. One 1201 preparation at X −1475.68677, Z −5293, yaw +20616, +329.697815 came within 0.006 of the old point at 3675, with yaw +32650 and no turn. This motivated testing a glance instead of a reflection.

The [two-angle search](twice.cpp) starts at the rear positions from [bend-inputs](bend-inputs.md#scope-and-reproduction). It reached 1201 on movement 54 from the rear reset at speed ≥329.3 in 3013 rows. For even yaws +20160 through +21184 step 2 it kept 180,294 visits within 16 XZ units of the previous target after turning on 1191 or 1192. Of the tested subsequent angles, 64 combinations across 16 starting rows reached the 903 → 1034 airborne pair with corrected X ≥ 919. Each used +20560 or +20562 and −7616 or −7602. The separate 257-row exact-speed batch gave none. Only row 146 with +20560 and −7602 was taken through the pickup in this comparison.

The [one-angle comparison](pivot.cpp) supplies every signed 16-bit facing in turn at each sample 3614–3684 on row 146. The 4,653,056 static trials produced no positive-speed airborne pair at corrected X ≥ 919. They stop on a 1014 contact or unsupported movement and require incoming magnitude ≥306. This does not prove a minimum of two changes.

[incoming](incoming.cpp) and [to1014](to1014.cpp) work backward from 1201 to reproduce the new departure. [upstream](upstream.cpp) tests the preceding 1205 turn, the approach from X −1720 and controller rows separately. On the supplied X −1720 grid the last screen counted 680 candidates at yaws +1912 through +1984 step 8 after supplying −7602 on 3675. This is a launch filter. The JP script checks the +1920 example above. In its controller mode the program separately tried one late yaw change in the X 1250–1500, Z −5350 to −4850 region with negative speed. No tested row passed its specific 1189 and T11 filter.

With the existing [guide variables](../../docs/guide.md) run in PowerShell from the workspace root.

```powershell
& $python -B "$pss/instrumentation/fast-reset/twice.py" $movie
```

For the geometry screens use the existing [surface table](../late-1042/search/README.md) and both bend-inputs row files. In Ubuntu-24.04 run from the workspace root.

```sh
study=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
out=build/pss-tyler/window1190
mkdir -p "$out"
for name in bend pivot twice incoming to1014 upstream
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
        "$study/$name.cpp" -o "$out/$name"
done
cd build/pss-tyler/corner-study
export OMP_NUM_THREADS=3
../window1190/bend
../window1190/bend 1201 3661 1 8
../window1190/bend 1026 -3665 1 8
../window1190/bend 1015 -3658 1 8
../window1190/bend 1200 3661 1 8
../window1190/bend 1027 -3665 1 8
../window1190/pivot 146
../window1190/incoming
../window1190/to1014
../window1190/upstream
../window1190/upstream before
for file in starts exact
do
    ../window1190/twice "../bend-inputs/$file"
    ../window1190/upstream "../bend-inputs/$file"
done
```

For the proof audit use Ubuntu from the PSS project directory.

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.Lip1189 lip1189_checked
```
