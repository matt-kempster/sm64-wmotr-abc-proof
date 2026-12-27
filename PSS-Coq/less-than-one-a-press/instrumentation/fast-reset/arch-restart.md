# A second airborne slide in the finish room

**Mario can bounce twice on the way from the upper arch through the finish room.** The trick is to land between the bounces. The first bounce on 1585 keeps the old timer. Sliding up the steps and off the east edge of the box platform starts a fresh airborne slide. Mario can steer again and gets another bounce. The second bounce is too low and too far east to collect the star on these inputs.

This is a [JP controller replay](arch_restart.py) from the ordinary PSS window warp after the usual castle setup. Kieran supplied the opening. The route takes the [upper arch](rory-arch.md) and bypasses Rory Coughlan’s guardrail pin. It does not use nim’s T11. All branches start from checkpoints of the controller run. Neither the position nor the heading is supplied.

## What the timer actually does

The [airborne slide check](../../docs/skip-flight.md#what-restarts-the-airborne-clock) increments the timer before testing the gap under Mario. He can keep steering past move 30 if the gap stays at or below 500. Above 500, move 31 or later switches him to freefall before slide steering runs. A rebound on a sufficiently flat floor spends the one rebound allowed by the current airborne action. The timer keeps going. Landing in grounded butt slide clears the timer and the rebound flag. Departing the edge starts airborne butt slide at zero again.

Here are the readings with inherited A. Poll numbers refer to completed controller updates. The floor column gives the floor under Mario even when he is in the air.

| Poll | Event | Floor | Timer | Rebound used | Speed | Facing |
| ---: | --- | ---: | ---: | --- | ---: | ---: |
| 2130 | First bounce | 1585 | 40 | yes | +234.207 | −5642 |
| 2158 | Still steering | 1783 | 68 | yes | +217.828 | +1504 |
| 2159 | Land in grounded slide | 1783 | 0 | no | +217.978 | +1504 |
| 2160 | First ground movement | 1783 | 1 | no | +202.681 | +1666 |
| 2161 | Second ground movement | 1783 | 2 | no | +97.914 | +1825 |
| 2173 | Leave the platform | 1794 | 0 | no | +76.036 | +3635 |
| 2181 | Second bounce | 1795 | 8 | yes | +65.245 | +7724 |
| 2190 | Land again | 1795 | 0 | no | +53.077 | +12324 |

**Why move the reset earlier?** On 2160 the actual horizontal velocity still has magnitude 202.681. The slide velocity saved for the next update has already been limited to 100. Mario needs an edge on that first movement to leave at anything like his arrival speed. Here he still has to go up the stairs. The new flight gives 17 steering updates and 8,689 yaw units of turn, about 47.7°. At the bounce he is already at X −5686, Z 6462. Contact with wall 735 then limits Z travel. The +16 rise peaks at Y −4547, **63 below the platform** and **222 below the minimum foot height for the [settled star](../../README.md#why-the-normal-recovery-stops-short)**.

## Does he need A?

No fresh A press is used. The first rebound gives +37.5 vertical speed. Holding A leaves +33.5 on the next update. Releasing A on 2131 or leaving it up throughout gives +9.375 instead. With the identical sticks Mario lands ten polls earlier on 1585 and misses the second launch through 2190. Releasing A on 2182, just after the second bounce, still gives +12 from +16. The [stronger gravity test](../../proofs/Landing1494.v) needs upward speed strictly above 20 as well as the relevant flags.

**With A up throughout**, changing the sticks from 2160 restores the launch. Mario leaves at +60.076 on 2188, bounces at +49.285 on 2196 and lands on 2205. Facing changes from +4933 to +13623. The first bounce being shorter changes the timing of the approach. The reset itself works either way.

## Inputs and search limits

Use the [2090 release](rory_arch_flight.py) through 2137. From 2138 through 2159 aim toward yaw +1504 by choosing a camera-relative stick each update. Use a target relative to Mario’s facing of +3072 through 2173, then +16384 through 2190. For the separate A-up continuation reuse the same raw controls through 2159, then aim at −512 relative through 2175, +6144 through 2188 and +16384 through 2205. The script records the actual sticks, timers, velocity components and wall contacts.

* Before the first bounce, 29 relative directions on 2116–2121 and 49 follow-ups gave 1,421 schedules. After a bounce the target was +960. Of those schedules 748 ended the airborne slide in backward knockback, 140 in a wall hit and 483 in freefall over 1653 on 2127–2129. All 483 entered backward knockback over that same void floor with the tested follow-up. The remaining 50 bounced on 1585 and landed in grounded slide. With +3072 relative on the next movement, none immediately relaunched. The farthest Z was 4988.969, short of the stairs at 5117.
* A separate 40 × 33 grid after the original rebound varied the target facing and ground stick. Of 1,320 inherited-A schedules, 292 had no airborne departure by 2183. With +16384 relative after departure, 497 entered knockback before bouncing and 531 bounced. The fastest launch was +76.902. The fastest **at the bounce** was +65.245, shown above. A further 30 movement choices at each of 12 polls on that replay gave no box break, child star or pickup through 2190.
* For A up, 255 ground schedules from 2160 gave 196 second bounces. Of those, 132 were back in grounded butt slide 17 updates after launch. The A-up example above was fastest at the bounce among those 132.

These are finite comparisons. They do not exclude an earlier exit elsewhere. The most useful next test is a landing beside a drop on the **first** ground movement while the actual velocity still exceeds 200. Neither replay breaks the yellow box or collects its star.

Run the workspace JP Wafel Python with `-B`, [arch_restart.py](arch_restart.py), the local `build/pss-tyler/into1044/fast44.m64` and `--grids`. Add `--csv` and a local output path for the individual polls. The retimed rows continue the A-up run from 2160. Offset 101 denotes A held through the last recorded poll of the main comparison.
