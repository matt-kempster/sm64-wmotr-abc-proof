# Can Mario begin a high-speed butt slide above the road?

**Yes, given the right incoming action and speed.** The game calls the move a grounded butt slide, but Mario’s feet can be more than 100 units above the selected slope when it starts. There must still be a floor for the game to find. Starting in open air with an ordinary freefall action gives the player no button that directly requests this move.

**[Applying this to nim’s T11](rail-remote.md)** The two-flight calculator now separates nearby and remote support after the body pushes. A spent airborne butt slide can land straight into butt slide without going through the freefall landing checks below. The 1512 approach fails even with that option. The [follow-up on 1509](rail-drop.md) finds four remote timing combinations that permit a second takeoff in group 33. All four miss the next required rebound.

The technique is called **remote sliding** in the comment on `common_landing_cancels`. It does not create the initial speed. It lets Mario use his existing velocity for one movement in a place where we might have expected him to go straight into freefall.

## Why the gap does not cancel the slide

1. At the start of an update, the game pushes Mario away from walls, then looks up the floor at his new horizontal position. His height can still be the one he had before either push.
2. On a dry slide slope the game sets `INPUT_ABOVE_SLIDE`. If Mario is also more than 100 units above the floor, it sets `INPUT_OFF_FLOOR`. Both can be true. With inherited A and neutral stick the example uses input 172, with no fresh A press.
3. A freefall **landing** checks for a very steep surface first. Then it checks whether to slide, before it tests for being off the floor. On slide terrain, the slide bit suffices at this step. Facing within strictly a quarter turn of downhill selects butt slide. Facing the other way can give a stomach slide.
4. The ordinary speed cap changes the stored slide vector after the game has already copied this movement’s velocity. The first ground quarter tests the **new** floor again. To relaunch immediately, Mario must still be more than 100 units above that floor, with room overhead. A gap at the first check alone does not do it.

## A supported point that becomes remote

Supply the freefall landing action on 1088 at (−3930, 3113, 1672), speed +356, facing +16384 and aligned horizontal velocity. Keep A held and the stick neutral. Here is what the local calculation gives on both meshes.

| Moment | X | Feet Y | Z | Floor | Floor Y | Gap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Supplied start | −3930 | 3113 | 1672 | 1088 | 3113 | 0 |
| After 822 and 866 | −3892.613 | 3113 | 1722.385 | 1571 | 3003.962 | 109.038 |
| First ground quarter | −3806.124 | 3113 | 1722.433 | 1571 | 2990.192 | 122.808 |

Both walls see the same original position in the radius-50 pass. Their pushes add together. The new slope points at yaw +15097. The movement uses **+350.429016** and meets the ordinary airborne butt-slide departure test on quarter one.

**The incoming position is the catch.** The [last wall pass calculation](../instrumentation/fast-reset/remote19last.cpp) found no input position to the final radius-50 pass that can leave X in [−3931, −3929] and Z in [1671, 1673]. It checked the air pass at offset 30 with pre-snap Y in [3034, 3114], and the ground pass at offset 60 with Y in [3034, 3214]. These bands cover the ordinary 78-unit floor query tolerance and the 100-unit ground snap at the supplied height. Wall 866 covers the target even if the putative input position equals the output. The interval check includes pushes from other positions. This excludes ordinary accepted quarters in those bands in the static calculator. A canceled step or other position assignment would need its own analysis.

## Calculating the landing from a supplied freefall state

Here the [calculator](../instrumentation/fast-reset/remote19free.cpp) supplies a freefall state and calculates the landing as well. Each starts at +357.35, vertical velocity −75 with no fall damage or competing action. Hold A from before the test, use neutral stick and make no new button press. Air drag gives +356. All three land on the first quarter and begin the next movement above a slope.

| Floor | Supplied freefall X, Y, Z | Yaw | Gap at slide start | Movement speed | Outcome |
| --- | --- | ---: | ---: | ---: | --- |
| 1456 | −1805.66931, −3076.25, −3133.10547 | −17664 | 17.016 | +350.539 | Walls 1001 and 1002 open a gap. No relaunch. |
| 1489 | −115.052399, −2639.25, −5850.45508 | +4608 | 0.718 | +348.945 | Leaves on quarter 2 and lands on 1496 on the next air update. |
| 1489 | −107.058823, −2624.25, −5819.22510 | +4096 | 0.559 | +349.033 | Leaves on quarter 3 and lands back on 1489 on the next air update. |

On the 1489 lines, the air movement meets 1027. Wall 1026 shifts Mario before he starts sliding. He then meets 909 and 1027 on the departure quarter. Neither landing slope meets the 0.9848077 normal-Y threshold for the first bounce. In these three examples the feet really are above the road, but the gap at slide start is **below** the threshold for `INPUT_OFF_FLOOR`. Neither 1489 line exceeds the old one-unit support allowance.

The [other local cases](../instrumentation/fast-reset/remote19poll.md) include a 19.170 gap after landing from airborne butt slide and a +358.673 departure if the freefall landing action is supplied already 164.092 above floor 1541. No input sequence from normal PSS entry to any of these starts is known here.

## What happens to the 41 rebound targets?

**None of these exact approaches reopens.** There are two independent checks with different scopes.

- [RemoteSlide.v](../proofs/RemoteSlide.v) removes the old one-unit support requirement for an immediate first quarter that needs a slippery floor at or below Mario. Across the 164 numbered cases, live takeoff floors have less than 83 units of drop under the original bounds. For a possible takeoff over the death plane, every slide-eligible surface at the enclosed earlier query is at least 1.875 units **above** the feet. A more distant slippery floor below Mario cannot help. This uses the earlier speed and angle budget and the calculator’s enclosure of the two queries. It does not assume that Mario had his feet on a surface before the poll.
- The [revised inverse calculator](../instrumentation/fast-reset/remote19air.md) grants **any** earlier action and support, even a slide already active. Of 70 former drop candidates, 63 require an earlier landing before the intended first bounce. The other seven have at most 1.982 units of drop in the tighter calculation. The largest of those seven is row 29, quarter 4. Across all 164 cases, the largest remaining drop estimate is 28.58304. The flight reversal and floor selection here are calculator results.

Both use the [original rebound windows](rebound19.md) with the first bounce on air update one, two or three, ordinary zero initial vertical velocity, static geometry, no canceled quarter and no intermediate action change. The [follow-up on lift and action changes](variable-lift.md) checks the launch reset and rules out the 164 original schedules in the variable-velocity calculator. It also compares the effects of a possible Wii VC rounding difference. Neither result rules out every route to the box star.

## Verification and reproduction

[RemoteSlide.v](../proofs/RemoteSlide.v) checks the generated dry and off-floor tests, the landing descriptor, and the two input bits. It incorporates the existing localized Clight action proofs and checks the supplied 1541 calculation using binary32 operations. [RemotePush.v](../proofs/RemotePush.v) adds the 1088 example. It scans both static meshes for wall hits, admissible floors and overhead geometry at the three queries, then checks the actual rounded coordinates and speed. The module uses the mesh wall classification, ordinary wall order, slide terrain, very slippery friction, correctly rounded square root and ordinary action dispatch. These are local results. They do not execute an entire game frame or establish reachability, controller synchronization or a star pickup. The inverse wall calculation, the extra freefall examples and the tighter flight search are separate numerical checks.

The selected PSS audit passed with 156 of 156 modules connected to the main theorem and the six allowed foundations. The earlier separate audit of `remote_slide_checked` passed as well. All six local calculator examples and the last-pass checks reproduced. A [subsequent JP emulator check](../instrumentation/fast-reset/remote19jp.md) reproduced the supplied 1088 and 1541 starts. Across four trials, including incoming vertical velocities −75 and +37.5, the launch reset vertical speed to zero. The recorded airborne samples then read −4 and −8. The video uses the zero-velocity trials, with the intermediate 109.038 wall gap identified as calculated. Entry from the level warp remains open.

Use the PSS pipeline in Ubuntu. The second boundary includes the first.

```sh
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 \
  PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.RemotePush remote_push_checked
```

Use Ubuntu-24.04 for the static checks from this same project directory. The [rebound calculation](../instrumentation/fast-reset/remote19air.md) has separate instructions for the two input tables.

```sh
for check in remote19last remote19free remote19poll
do
  g++ -O3 -std=c++17 -ffp-contract=off -fopenmp -I../../../reference-sm64-decomp/include \
    "instrumentation/fast-reset/$check.cpp" -o "build/$check" || exit 1
  app="$PWD/build/$check"
  (cd ../../../build/pss-tyler/corner-study && "$app") || exit 1
done
```
