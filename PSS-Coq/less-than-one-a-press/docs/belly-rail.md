# Can an earlier stomach slide get Mario off the road?

**We got the action at all 67 east windows. We still need a takeoff.** This was a controller-only test from the JP PSS window, with A already down. Kieran’s opening breaks the box at sample 4245. Its star remains present during the climb. No in-course action, position or speed was supplied. The 67 count is by route and sample. It counts places where a fall could reach a rail, not successful grabs.

## One stick unit makes the comparison possible

Walk one extra update on 4447. Press B on 4448 to jump kick. Mario lands, then starts sliding on his stomach on 4459. Follow the east climb and change (−50, 109) to **(−49, 109)** on 6302. That removes the last 1/2048 unit of Z difference. Five updates later than the original butt slide, 1,548 comparisons along the main climb and 13 alternative continuations now match in position, velocity, facing, slide yaw, camera yaw and the sequence of contacts. The action stays different. See the [input instructions](belly-inputs.md) and [70 measured arrivals](../instrumentation/fast-reset/belly_inputs_windows.csv).

The [original rail study](ledge-histories.md) found 21 windows in stomach slide and 46 on Mario’s backside. The transfer covers those 46 and all three [earlier opportunities](ledge-lead.md). The latter now occur at 6688 and 6689 on the charged retreat and 6743 on the streak. At 6688 Mario is at (−5891.3135, −4018.1777, −1912.0349), with speed −30.5516 and facing −30493.

* At each of the three earlier starts, try every raw stick with A alone. **All 196,608** outcomes stayed in stomach slide on 1404. None of their 786,432 ground quarters moved either intended coordinate more than seven lookup cells.
* At the 46 transferred windows try 13 stick choices with every subset of B, Z and C-up. All 4,784 with inherited A and 4,784 more releasing A on that update stayed grounded. Releasing A here is still an inherited-A run.
* [The action code](belly-actions.md) explains the result. Leaving the ground during stomach slide would set freefall for the next update. Butt slide sets airborne butt slide instead. On this dry slide, the slippery-floor flag blocks the B rollout, the slope prevents the slow stop, and a normal slippery wall hit reflects the stored velocity. A fresh A press is excluded.

## A full update over both walls

The [calculator](../instrumentation/fast-reset/belly_refresh.py) starts at **every** eligible nonrail road cell in X [−7484, −5087], Z [−4330, −1265] up to each stated height. A cell uses integer X and Z truncated toward zero with an interval of compatible Y values. This rectangle extends at least 462 cells each way around the feet for all eight [rail targets](ledge-cells.md). The search is local to this region. The room floor is Y −4587.

First, move Mario through the wall checks at the start of the update at unchanged Y. Check the upper wall, then the lower wall. Next allow a square of intended travel around the corrected point, then check low and high walls, in that order. A new floor can change the height before the next quarter. Repeat four times. This allows unrelated directions from one quarter to the next, more freedom than the ground step actually gives. It places **no limit on the size of a wall correction**. The radius is an integer change along each axis before the moving quarter’s wall calls. It is neither forward speed nor distance traveled after those calls.

| Initial gain allowed | Starting cells | Radius | Drop cells at poll, then quarters 1 to 4 |
| ---: | ---: | ---: | --- |
| 709.0855 | 1,751,858 | 26 or 44 | 0, 0, 0, 0, 0 |
| 709.0855 | 1,751,858 | 45 | 0, 0, 2, 3, 3 |
| 709.0855 | 1,751,858 | 46 | 0, 0, 7, 10, 10 |
| 740 | 1,961,841 | 26 | 0, 0, 0, 0, 0 |
| 760 | 2,098,269 | 26 | 0, 0, 0, 0, 0 |
| 800 | 2,365,302 | 26 | 0, 0, 0, 0, 0 |
| 810 | 2,430,742 | 26 | 0, 0, 0, 0, 0 |

The empty rows also had no possible direct rail selection, missing floor or exceptional support. Only the initial support is restricted to the small rectangle and the listed gain. The 810 run allowed intermediate gains through 850. Its highest final interval reached 838.289, an outer bound with no claim of reachability. Grounded positions can move into the larger storage rectangle X [−7720, −4860], Z [−4570, −990]. Assertions guard against clipping the moves or the corrections there.

At radius 45 the first two candidates are east, over death plane 1653 at X −5717 and Z −2940 or −2939. The immediately preceding height interval requires at least 703.784 above the room. The independent [two-step test](belly-outside.md) also finds these cells. It can admit movements of 47 cells with heights compatible with the records. It allows a prior intended move of 50. Those geometric candidates do not establish access to this much velocity or a subsequent grip. For example, a drop over a death plane is only useful if Mario returns to a usable rail in time.

The higher scan also has a limit. At 820, the poll already admits a possible contact with 984 and neighboring 977 and 985. The first moving quarter allows 1,032 east drop cell and floor pairs. These are survivors in an enlarged set, with no matched controller history. A nonempty set is insufficient even to claim a physical drop.

### What the numerical check assumes

The [wall calculation](belly-outside.md) follows the JP and US static mesh. It combines any compatible simultaneous contacts in each call. It broadens positions within each cell and joins same-cell height intervals by their outer hull. For a drop it tests the first winning static floor more than 100 below Mario, with a small rounding allowance. For the next grounded height it admits any qualifying road support under the +78 lookup and 100-unit drop rules, even one beaten by another floor. The two death-plane triangles together supply a fallback floor under every storage cell. The display-position fallback requires no floor at all.

The scan checks special floors separately, including the eight rails. An ordinary in-band floor outside the 29 checked road faces would also be flagged. In the empty cases all surviving road faces satisfy the slide-terrain test on normal Y below 0.9998477. Assume ordinary dry, unladen stomach slide, static noncamera collision, no water or shell override, no position wrap, no extra interaction or displacement, and feet at a returned road height at the start. The early stop on a nonslope over a lower floor fails at the poll itself here. A newly arrived action that never goes through this update is a different case.

## What Rocq checks

[The new proof](../proofs/BellyStep.v) is included in `pss_speed_boundary`. It checks the local binary32 movement equations and reuses generated-code syntax checks for the action selection, slide and ground step. It covers roads 1389, 1404–1430 and 1585 on JP and US. The acceleration magnitude computed from each normal is at most 17/8. It permits different qualifying faces for acceleration and the current quarter’s floor multiplier.

* Start with a stored horizontal slide norm from 20 through 101, individual components within ±512, normalized stick magnitude in [0,1], lateral and slope sine/cosine in [−1,1], adjusted forward factor in [−3,1], and the very slippery loss formula. Each movement component before the cap is at most 103.99 in magnitude. The intended step changes either coordinate by at most **26 cells**.
* More generally, for a finite coordinate from −8000 through −160 and a floor Y normal in [0,1], exceeding r cells in that coordinate requires a velocity component strictly larger in magnitude than 4r − 0.01, for integer r from 1 through 128. So **exceeding 44 requires over 175.99** on at least one axis. The comparison starts after the geometry poll. A wall correction itself is not charged as velocity.

The theorem does not formalize the Python sweep, controller histories or full game execution. In particular it does not assume that every new slide starts below 101. The project audit passed for both the new theorem and the main boundary, with four and six allowed foundations respectively and all 235 proof modules in the import closure.

### Can ordinary sliding build up to 175.99?

The [rational calculator](../instrumentation/fast-reset/belly_speed.py) checks a separate argument across updates. Start at one of the 70 logged arrivals, all with stored norm below 46 and absolute forward speed below 148. Use round-to-nearest binary32 including gradual underflow and no other writes to the movement vector.

1. At stored norm below 20, the squared speed error in [ChargeLimit](../proofs/ChargeLimit.v) gives components below 21. The two steering changes leave each below 27 if the game skips normalization. If it divides by a positive new norm, a rotated component divided by that norm has magnitude below 1.42. To see why, let t be the rounded sum of the rounded squares, ε = 2⁻²² and η = 2⁻¹⁴⁹. For either component a, (1−ε)a² ≤ t+η ≤ 2t. The rounded square root is at least (1−2ε)√t since t ≥ η. Allow η again on multiplication and division. The normalized component stays below 29, and the slope and friction leave it below 32.
2. From 20 through 101 apply the Rocq bound. In both cases the current forward magnitude stays below 148. The adjustment to a negative cosine therefore fits the allowed range. A large slide still gets its fast movement this update. [SlideCarry.capped](../proofs/SlideCarry.v) bounds the stored norm by 101 on the next one. A slippery reflection uses that stored norm, multiplies by 0.9 with a minimum of four and takes its new components from the game’s trig table. The calculator checks all 4,096 bins and bounds the reflected norm below 93. The [recheck](belly-interrupt.md) corrects the table wrap in that calculation and confirms the same bound.
3. For a tighter estimate, start at a norm limit L of 46. The renormalization disc in [TwinPillar](../proofs/TwinPillar.v) has radius L + 0.14. Allow 1.42 times the per-axis slope and rounding error, a loss factor up to 1.001 and 0.5 for recomputing speed. This gives the next stored limit min(101, L + 4), even after the ordinary reflection. The first intended allowances are 13, 14, 15 cells per axis and so on up to the uniform limit of 26.

These are local arithmetic and geometry restrictions. Repeated ordinary stomach slide stays inside the speed allowance while those conditions continue. It can still leave the region geographically.

## How long does this cover from the actual arrivals?

The 70 arrivals occupy 45 X/Z cells. Seed just those cells at their observed Y values. At 26 throughout, no drop or exceptional support occurs for five full updates. On the fifth update 9,076 possible endpoint cells extend past Z −1265. They are possible in the overestimate, and do not imply controller access.

With the growing allowances, the first **eight full updates** survive as grounded slides only. The scan stops at the first update where the outer bound leaves the starting rectangle. By then the proposed fifth- and ninth-quarter grabs are already past.

| Updates after arrival | Allowed cells on that update | X cells | Z cells | Upper gain in the scan |
| ---: | ---: | --- | --- | ---: |
| 1 | 13 | −5948 to −5888 | −2003 to −1733 | 579.834 |
| 4 | 16 | −6128 to −5883 | −2198 to −1538 | 604.486 |
| 7 | 19 | −6344 to −5855 | −2429 to −1307 | 633.027 |
| 8 | 20 | −6424 to −5855 | −2514 to −1222 | 643.655 |

There are 13,072 possible endpoint cells outside the rectangle on update eight, all on the downhill side. An interval endpoint is not a new climb record. The [record gains](climb-cuboids.md) remain **680.065918 west** and **646.004150 east**. The unconditional climb maximum, the least successful return height and the box-star pickup are all open.

**What to test instead.** The downhill edge at Z −1265 is at least 512 cells from even the nearest corrected grab feet at Z −1777. That exceeds the [ordinary flight allowance](ledge-flight.md) of 400 from the last support under its height and travel assumptions. Simply stepping off outside that edge cannot fix the timing in that model. The [action interruption check](belly-interrupt.md) now covers the usual rollout, low-speed stop, wall and pre-action checks. It also allows the speed replacement from a kick on every update. All 32 quarters still stay grounded in that calculation. An earlier airborne entry with extra lift or a different support remains open.

## Reproduce

Use the [controller commands](belly-inputs.md) first. For the following scripts use the PSS directory and Python with NumPy and SciPy. The proof audit uses the project pipeline in Ubuntu.

```sh
python -B instrumentation/fast-reset/belly_speed.py
python -B instrumentation/fast-reset/belly_refresh.py --move 26 44 --require-empty
python -B instrumentation/fast-reset/belly_refresh.py --move 45 46
python -B instrumentation/fast-reset/belly_refresh.py --move 26 --start-gain 740
python -B instrumentation/fast-reset/belly_refresh.py --move 26 --start-gain 760
python -B instrumentation/fast-reset/belly_refresh.py --move 26 --start-gain 800
python -B instrumentation/fast-reset/belly_refresh.py --move 26 --start-gain 810 --require-empty
python -B instrumentation/fast-reset/belly_refresh.py --move 26 --start-gain 820
python -B instrumentation/fast-reset/belly_refresh.py --windows 7
python -B instrumentation/fast-reset/belly_refresh.py --windows 12 --growth
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.BellyStep belly_step_checked
```
