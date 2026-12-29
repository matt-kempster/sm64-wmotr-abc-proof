# Moving the landing closer to the rail

**The first pair can work at +30.57. The flight still falls short.** This is a [static calculation](pin_shift_pair.cpp). It starts by supplying a landing on the road. It does not establish a flight into that landing, controller access from the warp or a box-star pickup.

## What changes at lower speed?

On the [working line](../../docs/pin-landing.md), the larger upper wall check catches 894 and 1050. Mario ends the first quarter near X 1506. The smaller lower check can catch the same pair nearer the road edge. It returns Mario to about X 1480. He now needs only 24 units of westward travel to leave the road, and he can spread that travel over the three remaining quarters.

Here are examples with a lower pair on quarter one. Each starts on 1541. Side means sideways speed on the landing update. Turn is relative to stored slide yaw. The slide input is full strength except for the centered example.

| X, Z | Landing speed | Facing | Side | Turn | Quarter leaving the road | Launch speed |
|---|---:|---:|---:|---:|---:|---:|
| 1462.25, −2809.875 | +30.57 | −19712 | +10 | 0 | 4 | +32.182 |
| 1462.25, −2806 | +36 | −24368 | +10 | Centered | 4 | +37.087 |
| 1462.25, −2806 | +54.159672 | −24368 | +10 | +8192 | 4 | +55.272 |
| 1460, −2808 | +54.159672 | −19000 | 0 | +4096 | 3 | +54.314 |
| 1462.25, −2806 | +100 | −18000 | 0 | 0 | 2 | +100.158 |
| 1460, −2808 | +130 | −24368 | +10 | +8192 | 2 | +130.222 |

For the first row I tested speeds from 30.00 in steps of 0.01 with all other parameters fixed. The first success was 30.57. The 30.60 example also works. This leaves the continuous minimum open. On the +36 line, Mario remains on 1541 for two quarters, changes to 1220 on quarter three and leaves on quarter four. On the +130 line the very next quarter after the pair is enough. Both exit facing −23856.

For each of the six examples I used +15488 relative to facing for 28 airborne butt-slide updates and +11520 thereafter, at full stick. They pass 30 airborne updates without knockback or landing. At the next timer check they are over the void with more than 500 clearance and transfer to freefall. The +130 line has reached only X −1597, Z −2699. For comparison, the supplied +301.62854 landing at X 1464, Z −2786 reaches floor 1585 on air update 40.

## How much landing room is there?

I moved each landing on a grid spaced 1/8 unit apart, using each example’s fixed facing, sideways speed and slide input. All 65,536 points per example lie in X 1456.125…1488 and Z −2809.875…−2778. The table gives every passing grid point. Each rectangle is filled, with no other successes in the sampled square.

| Forward speed | X | Z | Pairs followed by a launch and one airborne update |
|---:|---|---|---:|
| +30.57 | 1456.125…1464 | −2809.875…−2809.750 | 128 |
| +36 | 1456.125…1464 | −2809.875…−2805.500 | 2,304 |
| +130 | 1457.625…1481.5 | −2809.875…−2790.250 | 30,336 |

Every smaller pair in these three fixed-input grids led to a launch. At +30.57 there are just two rows in Z. The +36 example allows 36 rows. The grid does not bound the exact continuous edges, and a previous air quarter may still prevent the landing.

## Does changing position alone fix the controller line?

Each row tests 168,960 combinations. X runs from 1456.25 to 1488.25, Z from −2809.875 to −2770.875, both in unit steps. Slide angles run from −32768 through +32256 in steps of 512 at full magnitude. Each position must lie on 1220 or 1541 and pass the static body and air clearance checks. Counts include only pairs within one lower check on quarter one. All listed exits remain airborne through the next full update with the test stick.

| Speed | Facing | Side | First pairs | Quarter 2 exits | Quarter 3 exits | Quarter 4 exits |
|---|---:|---:|---:|---:|---:|---:|
| +54.159672 | −28708 | +1.455008 | 9,008 | 0 | 0 | 0 |
| +54.159672 | −28708 | +10 | 11,476 | 0 | 0 | 0 |
| +54.159672 | −24368 | +10 | 11,739 | 0 | 0 | 7,836 |
| +36 | −24368 | +10 | 5,230 | 0 | 0 | 2,932 |
| +100 | −18000 | 0 | 13,324 | 6,868 | 6,456 | 0 |
| +130 | −24368 | +10 | 64,005 | 41,881 | 2 | 930 |

The first row uses the [controller approach](../../docs/pin-late.md) velocity. Sliding the landing downhill does produce the pair. The heading still leaves too little westward movement in the sampled cases. The third row changes facing as well as the incoming sideways component. Both depend on the earlier flight.

The screen assumes a dry butt slide, the stated velocity and independent relative slide angle, static surfaces, and no object interactions. It uses the existing ground and wall calculator. The check at touchdown uses floor height for the air probes. A preceding quarter with a different Y or an intervening wall could change that result. Air simulation stops at the first landing, bonk, timer transfer or unresolved geometry. It does not evaluate other steering schedules.

## Reproduction

From the PSS proof directory in Ubuntu-24.04, using the existing local surface file, run

```bash
p=$PWD
g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_shift_pair.cpp -o build/pin_shift_pair
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_shift_pair")
```

The opening rows include decimal binary32 bit patterns for the +36, +130 and +30.57 calculations. In the survey rows, each fraction gives the number still airborne after one update over the number that left the road on the indicated quarter.
