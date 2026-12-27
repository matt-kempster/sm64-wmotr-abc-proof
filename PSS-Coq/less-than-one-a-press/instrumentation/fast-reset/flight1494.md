# Go over 1494 or land on it?

**A bounce at the western end of 1502 can put Mario on the outer rail.** He can launch again and steer back toward the road, but by the time he turns he has fallen too low. The more useful landing is on the [inner rail, 1033](approach1494.md), reached by changing the approach earlier.

These are JP controller replays from the ordinary PSS window warp after castle setup, using [Kieran’s opening and the guardrail bypass](carry544.md#exact-inputs). They skip Rory Coughlan’s pin. Both start with the original [1040 landing](exit1040.md) at +119.439812 on 545. The raw stick pairs in [flight1494.py](flight1494.py) begin on 546. No velocity, action, position or yaw was assigned.

## Moving the landing

On the [original west flight](west1494.md) Mario touches down on 1494 at 558. Turning at 1194 leaves him too far west. On the new `ROAD` sticks he lands one update earlier. He reaches 1193 instead, then hits 1035. The nearest completed update in that comparison is 378.056 horizontal units from (919, −5600). Both A histories give the same movements through sample 624.

| Sample | Action or contact | X | Z | Signed forward speed |
| ---: | --- | ---: | ---: | ---: |
| 557 | Butt slide on 1494 | 894.960 | −6441.400 | +114.119 |
| 560 | Two pushes on 1193 | 831.159 | −6693.513 | +93.780 |
| 571 | Three pushes on 1035 | 634.821 | −5849.336 | −82.604 |

## The one extra update of held A

With the `RIM` sticks, watch the **first quarter of sample 558**. On 557 Mario is at X 875.175, Y −2386.879, Z −6321.466, with the road less than a unit below him. He catches 1502 just before leaving its western tip. The airborne slide bounces at X 862.768, Y −2387.604, Z −6344.256. On 559 the floor below him is already 1494.

| Sample | Release A on 559 | Hold through 559, release on 560 |
| ---: | --- | --- |
| 558 | Bounce with vertical speed +24 | Same |
| 559 | Vertical speed +6 | Vertical speed +20 |
| 560 | Y −2357.604 | Y −2343.604 |
| 563 | Pushed by 1194 | 56 units higher, pushed by 1193 |
| 565 | Backward air knockback | Lands on 1173 at +96.310 |
| 567 | Ground knockback at −17.291 | Airborne butt slide at +95.010 over the void |

The two release tests branch from the **same** inherited-A state after 558. Neither presses A again. Keeping A held gives the same landing as releasing at 560. A separate run with A up from entry also bounces at +24 and gets the knockback. This timing result applies to these inputs. With different sticks, A up can return Mario to the road instead.

The game checks vertical speed **strictly above 20**. On this bounce, the flags after 558 are 0x111 and the action is 0x0300088E. With the relevant flag and action tests satisfied, releasing early makes gravity divide +24 by four. Holding A through 559 gives the usual subtraction of four. At exactly +20, the special gravity test no longer applies. This also explains why the earlier +20 bounce, which happened two samples sooner, didn't show the same split.

## Can he turn back?

Starting after the +24 bounce, 6,144 inherited-A plans varied the first two stick directions and when to switch. They aimed relative to facing in air and slide yaw on the ground, then tried a sustained turn in the air. In 4,907 cases Mario entered backward air knockback. The other 1,237 first landed on 1173 and launched again. **Every relaunch went outward** with Z velocity at most −42.598. All 1,237 later obtained positive Z, but none touched the road again before the end of its window, up to 598 or the first different action. These counts describe this grid, including repeated inputs.

* The fastest observed relaunch came after 1173 → 1174. On 568 Mario lifted off at +100.945 with velocity (−64.561, −77.600). By 588 his Z velocity was +3.471 but Y had fallen to −3047.305. On 599 he entered freefall above the death floor. The same raw pads with A up put him on road floor 1490 on 568.
* The farthest return along Z after reversing in the grid reached Z −6665.353 on 598, already at Y −3735.644. He entered freefall on 600. Neither continuation broke the box or collected the star.

## Formal scope

[Landing1494.v](../../proofs/Landing1494.v) checks the landing branch of the generated JP and US airborne butt-slide functions, including the unused bounce, downward velocity, floor-normal test, velocity reversal and action-state store. It also checks the A-down and vertical-speed expressions, the action bit and the gravity arithmetic sites. It checks the local Float32 results for incoming −40 and −48, assuming the corresponding gravity branches. The earlier flag tests, live calls, rail contacts and replay timings are separate from the proof.

Of the 38 selected surfaces (1023, 1028, 1029, 1032, 1033, 1173, 1174 and 1476–1506), only **1173, 1174, 1476, 1499 and 1502** pass the floor-normal threshold in both level initializers, under the existing correctly rounded square-root assumption. Floor 1499 is farther uphill. The 1173 landing comes after the bounce opportunity has already been used. Passing the slope test alone cannot create a second bounce in that action. The [full audit](../../proofs/MainTheorem.v) included all 96 modules. No proof rules out every way of reaching the box.

## Reproduce

Use the [workspace variables](../../docs/guide.md). The survey varies the stick from 546. It scores from 555 onward, stopping at an action change out of sliding or shortly after the return to the rail. Of 9,000 plans with possible repeats, 1,623 first recorded a landing on 1494. Of those, 895 hit 1193 first among the tested outer walls, 704 hit 1194 first and 24 had neither within the window. No 903 push or linked T11 pair appeared in the scored windows. The two replay lines were also checked with 160 alternative input sequences at 11 starts on ROAD and 14 on RIM per A history. No 903, pair or box event appeared in those 8,000 comparisons of up to 22 updates.

~~~powershell
$script = "$pss/instrumentation/fast-reset/flight1494.py"
$movie = "build/pss-tyler/into1044/fast44.m64"
& $python -B $script $movie 9000
& $python -B $script $movie verify menu
& $python -B $script $movie ridge
& $python -B $script $movie release
~~~
