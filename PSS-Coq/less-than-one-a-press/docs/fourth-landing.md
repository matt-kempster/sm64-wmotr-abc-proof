# Can another landing action rescue the fourth takeoff?

**The extra movement exists. All 93 tested schedules still fail under the conditions below.** A prepared backward freefall onto 1231 gave Mario a controllable landing, a neutral movement onto 1244 and a fresh airborne butt slide at −293.540. The facing fits the target. The negative speed sends him the other way. The flight from the third launch also finishes too soon to cause the freefall used for this test.

This extends [four immediate returns](four-returns.md). It does not rule out PSS with inherited A or with A released. It covers the same prepared finishes on 1541 and 1220, with one extra movement at the fourth landing. There is no new controller run from entry.

## What the player can do with the extra movement

In the JP game, start with a **supplied** freefall at (2233, −1470, 100), forward speed −300, yaw −32768, vertical velocity −75. Mario is facing downhill and moving uphill. Keep A held from before the test, or keep it released throughout. Use no other buttons.

| Poll | Raw stick X, Y | Result | X | Y | Z | Forward speed | Facing |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Touchdown | (120, 0) | Freefall landing on 1231 | 2235.500 | −1479.178 | 174.413 | −297.650 | −32768 |
| Extra movement | (0, 0) | Still in landing, now on 1244 | 2245.049 | −1391.125 | 458.634 | −297.650 | −32768 |
| Relaunch | (0, −120) | Airborne butt slide, timer and rebound state zero | 2299.000 | −1299.458 | 725.403 | −293.540 | −32513 |
| First air movement | (0, 0) | Airborne butt slide | 2330.024 | −1299.458 | 1016.516 | −291.190 | −32513 |

The first stick adds sideways motion without turning Mario. In `common_landing_action`, a neutral stick with speed below +16 clears vertical velocity and leaves the horizontal vector alone. This includes very large negative speeds. The next poll sees a slippery slope, and facing downhill selects butt slide. Mario gets off the edge before a second grounded slide can use the capped vector. In a comparison facing uphill at positive speed near the center, the extra update retained +298.25, then the game chose **stomach slide**.

The best backward example is still 31.083 below and 125.749 short in Z at takeoff, even comparing with the most generous lower endpoints. Reaching Z 1016 on the following movement is too late. The closest box starts at Y −1268.375 and Z 851.152. The target requires at least +294.778 speed (rounded) **at launch**. With no further action change, the reverse-speed proof below keeps even a −250 start negative for the entire finish.

## What happened to the 93 combinations?

The [original nine pairs](../instrumentation/fast-reset/four_arch.csv) alone would miss newly possible landings. We recomputed all [93 results](../instrumentation/fast-reset/four_extra.csv) and kept [52 paired landing and takeoff cuboids](../instrumentation/fast-reset/four_extra_cuboids.csv) for 26 cases. Each row key still specifies the quarter of the eventual landing, first rebound update, complete movements after the rebound and rebound surface. The four resets precede that rebound.

| Cases | First failing check for the fast arch starts |
| ---: | --- |
| 2 | There is no final support for either of the original 1256 cases. |
| 65 | Even with up to seven supported quarters, the landing height and ground connections do not meet the required takeoff. |
| 17 | Ten update-two rebounds and seven update-three rebounds need at least Z 1135.875. The most generous approach reaches Z 1119, a gap of at least 16.875. |
| 3 | For rebound floor 1241, the last support is too high once we require both its height and its Z to match the takeoff. |
| 6 | For rebound floors 1242 and 1247, Mario passes above the required surface before falling. |

**Why the extra 17 run out of road.** The calculator preserves the first three ordinary returns. It grants any direction on the extra movement with up to 100 raw units per axis per quarter. The final aimed slide must finish positive with 290 to 293 speed at the end of the specified flight. For these 26 schedules the launch has at most 25 air controls left, including partial updates. The yaw and speed bounds let the slide add at most 39 Z per quarter. Starting from the fourth landing ceiling gives **563 + 400 + 4 × 39 = 1119**. Wall corrections cannot extend this bound in the checked slab.

**Why the flat option runs out even sooner.** Landing supports 1230 and 1231 end by Z 217. The wall calculation grants even a pre-movement push to Z 285. From there, one free movement and the aimed slide reach at most Z 841. The first possible target starts at 851.15234375. Extra time spent farther back on those flat floors cannot help if the last freely aimed movement still begins there and the same height and wall bounds hold.

**Why the original nine fail even with the extra movement.** They all need a rebound on 1241, 1242 or 1247 during the first airborne update. On the last ground quarter Mario can advance at most 39 in Z. The new flight starts with zero vertical velocity and moves at least 70 back in Z on its first completed quarter. Each later quarter takes him farther down the same road. A target contact would therefore be at least 31 integer Z units downhill from the last support. The smallest height difference over that interval in the binary32 scan is 0.1600341796875. Mario's Y has not fallen yet. The game requires his feet to be at or below the floor. Gravity takes effect too late.

The calculator also tests the fourth takeoff cuboids one integer Z bin at a time. If the launch bin is **z**, the last support bin must be at least **z − 39**. After **k** completed air quarters, the contact bin can be at most **z − 70k**. Use the minimum height at the former and the maximum at the latter, clipped to the takeoff Y limits and the target floor's Z extent. Relax X. This yields necessary drops in Y at unchanged horizontal motion, rounded down below. A dash means no overlap in the support height or horizontal ranges. These are lower bounds. Supplying that drop would not guarantee a bounce.

| Floor | Quarter 1 | Quarter 2 | Quarter 3 | Quarter 4 |
| --- | ---: | ---: | ---: | ---: |
| 1241 | — | — | — | — |
| 1242 | 4.85375 | — | — | — |
| 1247 | 0.16003 | 0.52160 | 0.88317 | — |

The third-quarter 1247 entry exists only in the widened box. On 1241, launch Z starts at 935.3125, so the previous support bin must be at least 896. There the floor height is already −1227.906982, above the allowed maximum of −1227.990234. The highest allowable support bin is 879. Thus the 1241 obstruction is earlier than the airborne check.

The earlier, looser +64 bound also suffices to reject a level first rebound. The minimum six-unit drop is 0.0308837890625. Both checks use the final support height and the first actual displacement. A wall push sideways is fine. The road has no X slope here. For a remote launch, this still applies if the old support has the same Z and Y after the body push. A genuinely lower Y than that road, a downward initial velocity or a different action during the first flight would require a new analysis.

## What the landing actions actually allow

* **Ordinary airborne butt slide.** The third launch is at most Y −1483.4624. A fourth landing here needs Y at least −1482. The height budget permits at most 22 flight updates, or 21 for landings at Y −1460 or higher. The original nine boxes allow only 15 to 18 by the tighter calculation. In `act_butt_slide_air` the freefall test needs update 31 **and** a gap over 500. A bounce does not restart that timer. The incoming ordinary slide therefore cannot turn into the supplied freefall by waiting.
* **Timer reset, landing and slide steering.** On 1234, 1235, 1240 and 1244 the slope is too steep for an unused rebound. The game enters butt slide directly. On 1230 and 1231 an unused bounce can occur, but an already spent one also leads to butt slide. The first two ground slide polls advance the timer and run sliding. The jump or rollout branch tests for timer 5. A stick can steer the first slide, but a second ordinary slide uses the capped stored vector. The existing [carry proof](../proofs/SlideCarry.v) bounds that next launch below +118 without intervening writes. The flight needs at least +286.175 even before charging for yaw.
* **Freefall landing, remote sliding and C-up.** On the dry slide slopes the game tests whether to slide before camera input, A, or the off-floor flag. The remote-slide ordering can cause immediate sliding over a gap. It does not also grant a free walking movement. Going uphill while facing uphill selects stomach slide, which leaves the edge in freefall. The backward setup above works because Mario faces the other way. On 1231 first person did occur in 12 of the 357 supplied positive freefall schedules per A condition at X 2000. It did not give a qualifying launch.
* **Wall and ledge options.** Ordinary airborne butt slide asks for neither a ledge nor ceiling grab. A wall impact that the game reports as a hit sends it to backward air knockback. Freefall can grab a ledge. At the edge of 1244 one prepared freefall reached 1242 with +296.078 still displayed in ledge grab. Continuing the stick stopped Mario. Pressing Z immediately produced soft bonk at −8. The grab is too late to spend that speed on the tested launch.
* **Other controls.** The JP menu includes B plus C-up, delayed C-up, braking, braking with B, walking, camera turns, dive and rollout timings, neutral input, Z and stick changes. A menu name identifies the attempted inputs, not the action the game chose. A jump kick from an eligible walking setup is a different entry condition. Neither grounded slide helper offers it on those first two polls. A positive-speed freefall dive is capped at +48 on entry. Ground pound removes horizontal speed. The comparisons do not assume a way into some other fast action such as braking or a moving punch.

The relevant game functions are in `mario_actions_airborne.c` (`act_butt_slide_air`, `update_air_with_turn`, `update_air_without_turn`), `mario_actions_moving.c` (`common_landing_cancels`, `common_landing_action`, `should_begin_sliding`, `update_sliding_angle`, `common_slide_action_with_jump`, `stomach_slide_action`), `mario.c` (`mario_floor_is_slippery`, `set_mario_action_moving`), `mario_step.c` (ground and air quarter steps) and `mario_actions_automatic.c` (`act_ledge_grab`, `let_go_of_ledge`).

## JP comparisons

The [prepared JP check](../instrumentation/fast-reset/four_landing_jp.py) used a common game state and supplied poses one poll before contact. Only the inputs changed after preparation. These comparisons test what happens *if* Mario arrives in an action. They do not connect it to a controller start.

* At each of X 2000 and 2268, the slope test starts above 1244 at Y −1360, Z 435.3375 with +300 speed. It compares spent-bounce slide with timers 20 and 30, and separately supplied freefall. The flat test starts at Y −1470, Z 100 and compares spent slide at timer 20, positive freefall and backward freefall. Each uses 119 schedules at three input timings. That gives 4,284 five-update schedules per A history, including repeats. The timer-30 comparison deliberately lies outside the flight bound.
* From the 1244 edge, 319 of 357 schedules per slide timer and A history relaunched on the first ground update. A +295.955 example left at Y −1367.292 and Z 577.635 facing −51. Eleven schedules per timer reached a paired XYZ box during the follow-up. The fastest such entry launched at +88.990 with yaw +793. The dive-rollout input sequence that got there actually remained in slide. The freefall comparison entered ten times with a maximum of +82.199.
* The separate backward sweep uses 49 starting X values from 2220 through 2268 and five stick choices on each of two polls. In **77 of 1,225 schedules** the extra landing movement led to a fresh airborne butt slide. Speeds ranged from −293.540 to −287.288. None entered the paired takeoff box on that launch. The example above simultaneously had the largest magnitude, greatest height and greatest Z.
* All 19 recorded fields agreed between inherited and released A over the 5,509 schedules per history. The script also checks immediate Z release from the ledge separately. This local agreement says nothing about A at the later box interaction.

## What was certified

[LandingDispatch.v](../proofs/LandingDispatch.v) checks the JP and US static faces near the **original** landing hull, the height and timer restriction, and the generated slide helpers. Its local Clight executions run through the timer store with timer 0 or 1. They end before calling `update_sliding`. The extended boxes and contact classification come from the calculator.

[FourLanding.v](../proofs/FourLanding.v) checks both arctangent tables, a rounded positive-ratio index model, the signed facing restriction, the final quarter arithmetic, the extra-movement distance bound and the second-slide obstruction. With the standard negative airborne speed expression, an independent interval proof allows any normalized stick magnitude and cosine. Forward speed can increase by at most 3.853 per update. A start between −512 and −250 therefore stays at or below −153.675 through 25 controls. The result requires the same speed update throughout, with no independent speed write. The rebound contradiction uses explicit air displacement and road height premises.

[The calculator](../instrumentation/fast-reset/four_extra.py) supplies those premises separately. It reuses 33,702 static tiles and 1,064,948 possible quarter adjacencies, grants arbitrary earlier horizontal transfers between flights and restores low first contacts at an optimistic height ceiling. Four ordinary height budgets plus 320 extra rise units put 125 or more air controls out of reach. It checks up to 124. It keeps the last height and both horizontal coordinates on a single terminal tile before projecting to boxes. For the nine update-one rows it intersects the last support with the aimed Z bound again. [The road scan](../instrumentation/fast-reset/four_recontact.py) reads both regions' generated geometry and sine tables. The wall calculator bounds each body and ground correction. For initial Z up to 285 the body poll stays at or below 285 in the landing height band. Later corrections from that lower slab stay at or below 340. From 285 to 1119 there is no positive Z correction in the checked range.

The **combined exclusion is conditional**. The first three flights use the [ordinary archived fast-start assumptions](four-returns.md) for 1,826 launches, with one optional rebound per flight. The fourth landing allows one extra complete grounded action and the final slide, bounded raw horizontal quarters, ordinary support snaps, no wind, no dynamic object displacement, no graphical-position restoration and no unrelated action change mid-flight. The slower 276 starts were not reclassified for arbitrary extra speed gains. Neither a surviving projection nor a supplied gameplay trace proves controller access.

For further work, a proposed exception should explain **where a different vertical state or direction comes from**. For the first-update rows, even perfect earlier positioning does not help a level launch off this road at the required heading. A useful test would start from genuinely lower feet than the local support profile, or a different airborne action or rebound time, and recompute the finish conditions before searching controller inputs.

## Reproducing the checks

From the PSS proof directory, follow [the original geometry build](four-returns.md#reproduction) to rebuild the mesh and first-flight table. Recompile `arch4bridge` from this revision. Using the same working directory and `b` as that build, run the following.

```sh
b="$PWD/build"
(cd ../../../build/pss-tyler/corner-study && "$b/arch4bridge" extra > "$b/arch4extra.csv")
python3 -B instrumentation/fast-reset/four_returns.py --portable
python3 -B instrumentation/fast-reset/four_extra.py
```

Use `four_extra.py --portable` to check the saved tables and repeat the rebound scan without the archived trajectory files. It still needs the generated JP and US data. Use `--write` only to regenerate the tables. From the workspace root, with the archived inputs and Wafel environment available, the JP comparison is a separate PowerShell command.

```powershell
& 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/four_landing_jp.py'
```

The selected audit passed with 184 of 184 modules connected. The main theorem and landing dispatch used six allowed foundations each. The travel and signed speed proof used four. The first combined assumptions check ran out of memory. Removing duplicate generated module aliases reduced the new landing dispatch object from 46,583,941 to 124,360 bytes. A build with alternate garbage collection settings also failed. The final run used the stock pipeline and unchanged memory limit. Run from the PSS proof directory in Ubuntu.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary \
  PSS.Proofs.LandingDispatch landing_dispatch_checked \
  PSS.Proofs.FourLanding four_landing_checked
```
