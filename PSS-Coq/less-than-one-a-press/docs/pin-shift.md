# How far downhill should Mario land at Rory’s corner?

**Follow-up.** The [backward and forward searches](pin-feed.md) now include a version with no sideways component. The +288.391 and both +291 examples pass [the early ground-pound check](box-star.md) on the supplied landing grids. The approach from normal entry remains open.

**Moving downhill gets the pair on quarter one at low speed. Getting off the road afterward takes a different velocity.** We can now separate those requirements from the much longer flight to the box. Nothing in this calculation establishes a controller-only pickup.

[Guardrail overview](rory-pin.md) · [Controller approach](pin-late.md) · [Earlier pickup](pin-landing.md) · [Rocq](../proofs/PinShift.v)

## What changing three inputs buys us

The starting point is the JP controller run through sample 532, with A already held. Keep facing −28708, camera +4051 and the same freefall. Change the next three stick pairs to **(47, 110), (56, 110), (75, 110)**. Keep (44, 14) and (−16, 65) on 536 and 537. Center on 538.

The [calculator](../instrumentation/fast-reset/pin_shift_air.md) lands Mario on 1220 at X 1461.556030, Z −2797.003906 and +57.393822, about 12.065 farther downhill than the original +54.159672 landing. The first quarter reaches X 1455.93274, Z −2810.06323. The smaller wall check catches **894 and 1050 together**. It sends Mario back to X 1479.99927. On the third quarter he hits 1050 again. The run stays grounded.

Three changes are necessary within the calculator’s five-poll comparison, assuming no earlier correction and landing on quarter two of sample 537. The new sequence has not been replayed in JP. Its inputs use no new A press.

## Why the last five sticks are a poor place to keep searching

Rocq proves two different restrictions. Both take effect after the first smaller pair.

* **Westward speed.** The radius-24 push puts Mario at or east of X 1479.856. He needs to cross X 1456. Even if no other wall gets in his way, he needs more than 31.96 westward speed to do that by the end of the slide update. The original controller velocity and both shifted examples in the air report fall inside the same proved range, with X velocity from −24 to −15 and Z velocity from −57 to −49. Any modeled slide input leaves at most 31 westward speed. This covers intermediate stick magnitudes as well as full sticks.
* **The next catch.** Other inputs can beat 31.96. For example, +57.185658 at X 1464.007446, Z −2797.989746 yields 32.373875 westward. That line is already past the end of 1050 in Z on quarter three while still on its road side in X. The wall sends Mario back to X 1505.99841.

The second result extends beyond that example. Rocq bounds the last five air inputs together. An early forward input affects all remaining movement, while its sideways component lasts only one update. The proof gives each input its most favorable combination of the two, even allowing directions between raw stick values. With four full updates and half of the fifth, **landing Z is at least −2801.93**. More negative Z is farther downhill here.

Now suppose the radius-24 pair happens immediately. The first push returns Z to at most −2785.99. To keep the proposed fourth quarter at or above Z −2810 using the same downhill velocity and no extra uphill displacement, Rocq requires **landing Z below −2801.99**. The two ranges miss by more than 0.06. That gap is a separation between bounds, not an estimate of the movement needed to solve the route.

The calculator supplies the link to the wall. Westward speed stays below 35.676 in the five-poll calculation, too little to cross before quarter four. With no further displacement before that crossing, its proposal falls in the region where the lower query hits 1050 again. The [interval check](../instrumentation/fast-reset/pin_shift_air.md#what-the-interval-check-contributes) covers X 1450…1456, Z −2837…−2810 and query Y −1936…−1900. The push returns Mario east of 1456. That last mesh check is a calculator result.

This excludes the **clean fourth-quarter crossing from this specific five-input approach** under those conditions. It leaves other approach headings, a different landing quarter, extra wall corrections and other actions open.

## How cheaply can a supplied landing launch?

The smaller check returns Mario near X 1480. The larger one returns him near X 1506. The figures below are necessary **westward components after slide steering**, in speed units. They are strict lower bounds for the ordinary grade and no westward push. They do not give minimum incoming forward speeds.

| Pair on quarter one | Leave on quarter two | By quarter three | By quarter four |
|---|---:|---:|---:|
| Radius 24 | >95.89 | >47.94 | >31.96 |
| Radius 50 | >199.78 | >99.89 | >66.59 |

Rocq checks the following local examples against the JP and US geometry. Each starts with a supplied landing on 1541 and +10 sideways. The first two launch on quarter four. The other two launch on quarter two.

| Landing speed | X, Z | Facing | Slide stick relative to stored yaw | Launch speed |
|---:|---|---:|---|---:|
| +30.57 | 1462.25, −2809.875 | −19712 | Full at 0 | +32.182247 |
| +36 | 1462.25, −2806 | −24368 | Center | +37.087479 |
| +130 | 1460, −2808 | −24368 | Full at +8192 | +130.222092 |
| +291.015625 | 1494, −2786 | −23572 | Full at −3376 | +291.503235 |

The +30.57 example has very little room. Only two rows of Z worked at 1/8-unit spacing in the [position sweep](../instrumentation/fast-reset/pin_shift_pair.md). At +36 the window grew to 36 rows. No global minimum follows.

**Why stop optimizing the cheapest launches?** For a launch from X ≥ 1450 at up to +131 speed, Rocq allows every airborne direction and bounds the westward travel through 40 updates. Reaching any point of floor 1585 in that time would require at least 1,923 extra westward units beyond the modeled velocity sum. That allowance includes positional rounding and any wall displacement. The result concerns the scheduled rebound, leaving a different landing or action open.

## Which landing is worth aiming for?

The [flight calculator](../instrumentation/fast-reset/pin_shift_flight.md) found a line at **+291.015625**, about 10.613 slower than the earlier +301.628540 supplied JP pickup. It bounces on 1585 on airborne update 40 and clears the 500-unit timer test by 0.698. The third rise of a ground pound reaches the box’s height at a horizontal distance of 20.159 from its center. This is a geometric overlap. The calculator does not simulate breaking the box or collecting the star.

The same inputs worked from **576 of 1,500** integer positions. Every tested integer X from 1489 through 1512 paired with every integer Z from −2788 through −2765 worked. At X 1494 and Z −2786, varying just one parameter at a time gave the following results.

| Change | Values that retained geometric overlap |
|---|---|
| Forward speed at 1/64 spacing | +290.578125 through +291.390625 |
| Facing and stored yaw together | −23600 through −23569 |
| Sideways speed at 1/64 spacing | +9.5 through +10 |

The runs do not establish that all combinations work. The calculator also found a +288.390625 case using supplied +9.8125 sideways, with just 0.0083 clearance to spare. I favor the +291 line for a controller search. **Try to generate the velocity and facing first, then use the whole landing rectangle.** Optimizing a single exact coordinate before getting the heading would throw away most of the known room. The next decision is where a faster incoming flight can acquire that heading before the last five inputs. Holding the approach fixed at sample 532 costs too much.

## Proof scope and reproduction

`pin_shift_checked` is included in `pss_speed_boundary`. The local launch calculations use the two wall tests, the stated road floors, the inactive floor under the exit and the ordinary slide equations. They assume no unmodeled contact or alternate support. The approach bounds take explicit movement and rounding allowances. The calculator checks their fit to the measured start and the fixed-camera arithmetic. The Rocq result does not execute the whole game, verify the subsequent air schedule or certify a controller history. At camera yaws −3072 and −4096 it does check that raw (−55, −124) and (−128, 93) select the required full-strength table bins for the faster landing and first slide.

The three linked calculator notes give the local commands in Ubuntu-24.04. In Ubuntu, run the selected audit from the PSS proof directory.

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinShift pin_shift_checked
```

The audit passed with 142 of 142 modules connected. It reported four allowed foundations for the local theorem and six for the main boundary. No emulator was used for the new results.
