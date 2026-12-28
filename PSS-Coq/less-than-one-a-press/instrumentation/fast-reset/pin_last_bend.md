# Can one earlier turn fix the approach to 1050?

[The recorded controller line](pin_backward_inputs.md) reflects on 1203, 1193, 1186 and 1050. Mario arrives on 1541 facing roughly toward Rory’s pin but moving backward away from it. The [calculator](pin_last_bend.cpp) reconstructs that line from the sample-3626 checkpoint and checks the exact position, speed, facing and floor recorded at 3704.

## Grant one turn

Take the state after each sample from 3674 (1203) through 3698 (one update before 1050). Change only the facing to each of 65,536 values. Repeat with the speed sign reversed as a separate diagnostic. Keep the speed magnitude at that sample. Follow the calculator’s first-person deceleration and collision rules until a drop, unsupported step or the next magnitude would be below 281.6334228515625. Count each branch once per column if it ever satisfies that condition at the **end of a supported update on 1220 or 1541**.

| Starting speed | Branches | Road | Road following a new 1050 reflection | Downhill | West and downhill |
|---|---:|---:|---:|---:|---:|
| Original sign | 1,638,400 | 365,190 | 82,110 | 292 | 0 |
| Reversed sign | 1,638,400 | 365,152 | 82,087 | 292 | 0 |

Direction uses the outgoing velocity implied by signed speed and yaw, with west meaning decreasing X and downhill meaning decreasing Z. A reflection is a change of facing and speed sign. The model also processes wall pushes that leave facing unchanged.

**Every downhill observation had 881 as the last reflection and pointed east.** The only starting samples producing any were 3685, 3686, 3689 and 3695. For example, granting yaw −8022 after 3695 gave 1048 → 881 and reached 1541 on 3702 at X 2275.476, Z −2760.002, speed +286.689056 and yaw +24828.

## How much would another turn have to do?

For original-sign branches, group positive road arrivals by X, Y, Z, speed and floor. At each of the 62,031 distinct states, grant immediate braking with the same speed and one of 1,023 downhill-west facings (−32752 through −16400 every 16). This samples one exact facing per interior trigonometric table bin. Wall angle checks can distinguish other facings within a bin.

Of 63,457,713 trials, 1,644 distinct starting states had at least one working angle. They account for 10,132 arrival observations including duplicates. The [strip test](rory_strip.cpp) requires continuous braking on 1220/1541 to at least +315.1, ending on 1541 with 1478 < X < 1481 and Z < −2785. These are examples of the minima in this grid. Equal-cost examples can vary by run.

| Criterion | First granted change | Reflections | Arrival on 1541 | Granted braking change |
|---|---|---|---|---|
| Smallest first turn | After 3674, +23983 → +24160 (177) | 1194 → 1183 | 3700, +288.689056 | −6014 → −24768 (18,754) |
| Smallest second turn and smallest maximum turn | After 3698, −5539 → −12768 (7,229) | 1048 → 890 | 3705, +283.689056 | −12890 → −24512 (11,622) |
| Smallest sum | After 3692, −26577 → −22948 (3,629) | 1186 → 1049 → 890 | 3705, +283.689056 | −10368 → −24512 (14,144) |

Even the smallest second turn is 63.84°. Mario is already at X 1479.8623, Z −2786.2332 in that example. Grant the turn and braking and he reaches +315.110413 in 249 updates. The difficult part is getting that turn and action together.

This is a finite calculator result. It gives no controller method for either turn or the transition into braking. Earlier changes of position, different speeds, other actions, airborne approaches and mid-update contacts remain open. The speed cutoff selects a search region and makes no claim about the global minimum.

## Reproduce

From the PSS proof directory with the local corner-study geometry available, run

```bash
p=$PWD
g++ -O3 -std=c++17 -fopenmp -ffp-contract=off -I../../../reference-sm64-decomp/include instrumentation/fast-reset/pin_last_bend.cpp -o build/pin_last_bend
(cd ../../../build/pss-tyler/corner-study && "$p/build/pin_last_bend")
```
