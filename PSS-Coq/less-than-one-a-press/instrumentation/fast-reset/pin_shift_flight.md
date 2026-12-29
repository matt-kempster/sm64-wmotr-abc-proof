# Does the lower collision reach the box?

**The calculator gets geometric box contact from a supplied +291.015625 landing.** The interesting part is the room to move. Exactly 576 of 1,500 integer landings passed the check with the same velocity, facing and controls. Those successes cover every integer X from 1489 through 1512 and Z from −2788 through −2765. The search rectangle was X 1486…1515, Z −2809…−2760. This is a finite grid. We have no controller route to that patch with this velocity, and object interaction and star collection need a replay.

## A line worth replaying

Land on 1541 at X 1494, Z −2786, speed +291.015625, facing and stored slide yaw −23572, with +10 sideways from the last freefall update. This is 10.613 less forward speed than the [earlier supplied pickup](../../docs/pin-landing.md). The [calculator](pin_shift_flight.cpp) uses a full-strength stick throughout.

| Update | Relative stick angle | What happens |
|---|---:|---|
| Final freefall | +16384 | Supplies the sideways component |
| First slide | −3376 | The smaller wall test catches 894 and 1050 together on quarter one. Quarter two hits 894 twice and launches. |
| 1–18 | +13344 | Airborne butt slide |
| 19–40 | +11760 | Bounce on 1585 at (−6819, −4154.87549, −499.05887) with +259.416 speed and +37.5 vertical velocity |
| 41–56 | +7904 | Reach 500.698242 clearance above 778, enough for the timer to switch action |
| 57–65 | +12240 | Freefall to (−6404.90625, −4417.37549, 5766.81885) |
| 66 | Z | The third rise of a ground pound would give vertical overlap. Horizontal distance to the box is 20.159. |

All directions are relative to current facing except the slide input, which is relative to stored slide yaw. With the earlier assumed cameras −3072 and −4096, the raw pairs (−55, −124) and (−128, 93) give +16397 and −3368 respectively, inside the desired table bins for the first two rows. Later sticks are ideal directions. The program does not simulate the changing camera.

The first proposed position is (1437.358643, −2831.280029) in X and Z. The 24-radius pair shifts it to (1479.876709, −2786.244141). The next proposal reaches (1423.235352, −2831.524170). Only 894 pushes on that quarter. Mario leaves the road at (1423.235352, −1942.605347, −2760), speed +291.503235, yaw −23421. This places the landing farther east than the earlier one, with room for the leftward movement before 1050.

## What was screened

The broad search tried 100,000 choices per 25-unit interval from +40 up to but excluding +340. It sampled directions, timing, velocity and a position aiming for both lower walls. Below +240, 400,008 of 800,000 trials had the pair and 206,415 launched. None had the required bounce at update 40. These counts include 4,862 early stops when air speed went below +36, outside this calculator’s high-speed drag rule. The next four intervals produced 11, 68, 176 and 13 scheduled rebounds. None of those initial choices cleared the timer check on schedule.

Local changes to four seeds, including a three-quarter launch at the old speed, improved the angles. The lowest supplied forward speed seen with geometric overlap was +288.390625 at X 1494.174805, Z −2773.126709, yaw −23506, with +9.8125 sideways and slide direction −1744. The air directions are +12800 through 18, +11120 through 40, +7856 through 56 and +13936 through 65. That candidate has only 0.008301 clearance to spare and uses an adjustable sideways component. A separate 50,000-trial search held sideways at +10 and required at least 0.25 spare clearance. Fourteen passed, including the line above.

The [existing flight model](pin_air_tail.md) fixes the bounce, transfer and ground pound timings. It rejects other landings and ceiling conflicts, and screens a geometric overlap with the static box. It gives no minimum over all landings or schedules. In particular, a cheaper launch may need an entirely different bounce.

From the PSS proof directory with the local mesh in Ubuntu-24.04, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_shift_flight.cpp -o build/pin_shift_flight
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_shift_flight")
```

Pass `local` to the executable for just the +10 search, detailed trace and landing grid. Use `vary` for the sensitivity test below.

## How tight is this line?

The `vary` run fixes X 1494 and Z −2786. I changed one parameter at a time on the +291.015625 line and kept the timetable above. The counts refer to geometric overlap on a ground pound.

| Varied parameter | Range checked | 1585 on update 40 | Overlap | All passing values on that grid |
|---|---|---:|---:|---|
| Forward speed | +270…+312, step 1/64 | 106 | 53 | +290.578125…+291.390625 |
| Facing and stored yaw together | −26000…−21000, step 1 | 32 | 32 | −23600…−23569 |
| Sideways speed | −10…+10, step 1/64 | 33 | 33 | +9.5…+10 |
| Fixed camera after landing | Every 16-bit angle | 65,536 | 65,536 | All |

Those rows are separate tests. They do not license every combination of the passing values. The last row holds the incoming velocity exact, then uses the nearest available full stick at each update starting with the slide. It tests a camera held constant for the whole flight. A changing camera may give a different sequence of rounding errors. No camera motion, incoming controller history or star interaction is certified by this test.
