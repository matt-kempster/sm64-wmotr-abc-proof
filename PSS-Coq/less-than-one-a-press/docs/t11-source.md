# Does the pillar end the slide?

**Both calculated finishes keep airborne butt slide through the pillar.** A wall can shift Mario quite far sideways without changing his action. What matters for that change is the angle between Mario's facing and the wall normal. Both contacts here are well inside the allowed range.

The [source-branch checker](../instrumentation/fast-reset/t11-source.cpp) compares two existing steering programs from the same point on 1033. It reuses the [archived camera angles](../instrumentation/fast-reset/t11-waiting.csv) through movement 58. These are conditional calculations. The game source comparison and the [numeric log](../instrumentation/fast-reset/t11-source.txt) do not show that Mario can get to this point from the start or generate those camera angles along either line.

| Event | Original q84 turn program | Refined q84 program |
|---|---:|---:|
| Speed arriving on 1033 | +268.89971923828125 | +268.84356689453125 |
| Speed after the ground update | +269.835114 | +269.779053 |
| Angle difference at 1402, movement 23 quarter 4 | 3,142 | 3,191 |
| Angle difference at 770, movement 29 quarter 1 | 10,445 | 10,475 |
| Total wall correction through impact | 101.891112 | 109.091797 |
| Speed at impact on 1417, movement 34 quarter 1 | +256.661407 | +256.875183 |
| Gap above road after movement 49 | 498.721680 | 498.620117 |
| Gap above road after movement 50 | 500.108887 | 500.019531 |
| Feet Y after movement 59, before Z | −4407.641113 | −4408.208496 |
| First overlap, then Mario update for pickup | 2, then 14 | 3, then 15 |
| Worst rounded horizontal distance among 4,096 last stick direction bins at the tested point | 105.882919 | 82.327492 |

## Which game decisions matter?

* **Steering.** The raw inputs go through the dead zone and 64-unit normalization in `src/game/game_init.c` (`adjust_analog_stick`). With ordinary full-height control, `src/game/mario.c` (`update_mario_joystick_inputs`) gives magnitude 32. The ground stick is (−99, −43), with camera yaw 992 and stored slide yaw −14480. That gives turn +3034. In `src/game/mario_actions_moving.c`, `update_sliding_angle` sets velocity and forward speed before limiting the stored slide vector to 100. The fourth quarter leaves the ground. The airborne speed threshold is 32. Each of these positive-speed movements loses 0.35 and 1 and adds 1.5 times the cosine of the intended turn. In `src/game/mario_actions_airborne.c`, `update_air_with_turn` changes yaw by the sine term scaled by 512, with integer conversion. Freefall uses `update_air_without_turn`, keeps yaw fixed and adds the sideways sine term scaled by 10.
* **Wall and floor contacts.** In `src/game/mario_step.c`, `perform_air_quarter_step` checks the upper and lower probes before floor contact. For these ordinary walls, an absolute signed yaw difference **greater than** 0x6000 (24,576) would cause the wall-hit branch and backward knockback in `act_butt_slide_air`. Both lines avoid it. The two probe rows on each wall include a second push of zero. The body probe before movement 24 is separate and also adds zero. The q84 label refers to the approach at movement 21, not the actual contact at quarter 92. While 1652 or 1653 is beneath Mario at the sampled updates, the smallest gap is 4509.127930, safely above the 2048 death-barrier check in `src/game/interaction.c`. The PSS static collision list has no burning or vertical-wind surfaces.
* **Rebound and freefall.** The landing at air quarter 133 is the first, still descending and on normal Y 0.995563865, above the 0.9848077 threshold. The downward velocity is capped at −75, so the rebound gives +37.5. The action state advances and the timer continues. Once the timer exceeds 30, `act_butt_slide_air` switches to freefall only with a floor gap **above** 500. Both lines first meet this before movement 51. The refined line has just 0.01953125 to spare.
* **Attack.** After movement 59, a fresh Z with no B selects `ACT_GROUND_POUND` in `act_freefall`. The startup in `act_ground_pound` moves Mario upward by 20, 18, 16 and so on while setting vertical velocity to −50 and forward speed to zero. This negative vertical velocity enables the attack check in `src/game/interaction.c`. The startup animation uses loop end 11 (`assets/anims/anim_3C_3D.inc.c`) plus four. The refined line needs all 15 updates. Under [BBMaths's pickup clock](box-star.md), the feet reach −4298.208496 and the star can be collected.

The check assumes the existing 1033 entry and slide state, inherited A, a healthy unsquished Mario, static geometry en route, ordinary unclipped updates, and the [documented object order and clearance conditions](box-star.md) at the box. It checks the local numeric branches, not the entire game dispatch or camera logic. The archived 56-movement regression is a different line. No new emulator trial or game setup was used.

## Reproduce

With the [static tables](rail-all.md#reproduce-the-result) in place, run these commands from the PSS project in Ubuntu.

```bash
f=instrumentation/fast-reset
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" "$f/t11-source.cpp" -o build/t11-static/t11-source
cd build/t11-static
f=../../instrumentation/fast-reset
./t11-source "$f/t11-waiting.csv" > ../source-check.txt
diff -u --strip-trailing-cr "$f/t11-source.txt" ../source-check.txt
```
