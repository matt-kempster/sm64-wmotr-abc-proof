# Can Mario keep speed on landing?

**Yes, farther down the slide.** In the JP replay, the same controller approach
through 1190 → 1037 → 1190 can either land faster and lose speed on the
second slide update or land on the narrow lip of 984 and steer in midair.
Neither continuation gets back to nim's T11. At the fast eastbound 1191
drop itself, the only landings we saw were ground pounds at zero speed.

## The split at sample 3715

Kieran supplied the opening. The castle approach is prepared. From the ordinary
PSS warp the replay uses controller inputs only, with inherited A and separately
with A up. Both histories produced these results. Samples count completed
updates. Speeds here are signed forward speeds, which can differ from actual
distance travelled when walls push Mario.

Archive 10, stick 3631, turns on 1190 at 3705, 1037 at 3708 and 1190 at
3711. At 3715 Mario enters freefall at (931.186, −2369.000, −5587.627),
speed +273.783844 and yaw −12152. The two branches use different stick inputs.

* **Keep as much speed as possible on impact.** Aim near +2048 relative to
  facing for three polls, then along Mario's facing. The script converts that
  to raw inputs using the current camera angle. Mario lands at +278.347473
  on 1408 at 3746. Two polls of (−124, −47) give +274.581451, then −90.681801.
  This was the greatest remaining magnitude at 3748 among the 127 tests.
* **Keep steering.** Use (11, 72), (−10, 108), (−22, 121) at 3716–3718,
  then center through 3744. Mario lands on 984 at +232.939301. Holding
  (−57, 127) for two polls produces +234.316757 and +234.349915 in
  `ACT_BUTT_SLIDE_AIR`. The first slide update takes him off the edge.
  He is already near X −6005, Y −3782 by 3746, far west and below T11.

To measure steering independently, center the first poll after the 984 landing.
At 3745 Mario faces −12117. Six polls of side input adjusted for camera and
facing reach yaw −9045 at +221.657013 or −15184 at +221.633987.
The former hits 766 at 3754. The latter bounces on 1131 at 3750 and
continues west beyond the road. This matches `act_butt_slide_air` calling
`update_air_with_turn`, whereas ordinary freefall uses
`update_air_without_turn` in `src/game/mario_actions_airborne.c`.

The 127 tests per landing per A history comprise center, the 30 standard
transition schedules and 16 full-stick directions with six first-poll button
choices. Only the first two polls of each schedule are used, so some coincide.
All 127 went into airborne butt slide on 984 and on the separate +230.212555
landing on 983. A fourth example lands on 982 at −243.491150. Using (−120, 0)
and then center gives freefall at −243.836639, then −241.486633. The other
tests on 982 also enter freefall, with three then diving.

## The eastbound comparison

At 3696, bank 5 prefix 1456 stick 34877 is at (1685.642, −2282.411, −6269.221),
+292.083801 and yaw +18918, with five pushes by 1191. Centering gives
pushes by 974 and 975 at 3697. Mario reaches X 8152.354 at 3720 in backward
air knockback and slows to −16 on 3721.

For each A history, center, 16 full-strength camera-adjusted directions
relative to facing, and 30 transition schedules with delays 0–3 gave
137 tests. Of these, 128 left the area and nine landed on 1165 at zero
speed in ground pound. No T11 wall pair, box break or star pickup was logged.

## What the geometry check covers

`land-drop1191.cpp` reads the six-bank output from `turn-drop1191.cpp`.
It merges 4,028 projected drops into 3,851 distinct position, speed, yaw and
floor combinations. It tries center or one of 32 ideal relative directions
for the first three updates and independently thereafter. It skips duplicate
tails when the trace already ended. In 3,843,915 trials, 115,329 projected
landings came from 365 drop states. All had 1037 → 1190 as the last two
reflections of the retained representative. Even the highest landing had
Y −3741.515869. The output file records improvements in speed magnitude per
drop and landing floor, so its line count differs from the number of landings.

The model stops at unsupported out-of-map or knockback cases, at low height,
or after 49 airborne updates. It omits ceilings, ledge grabs and action changes.
This finite screen suggests replays. It cannot rule out all input histories,
nor does it establish a minimum required speed.

## Reproduce

From the workspace root in PowerShell, run the JP checks without regenerating
the six banks. The programs use the existing local movie and Wafel installation.

```powershell
$fast = "reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset"
$python = "reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe"
& $python -B "$fast/land-drop1191.py" build/pss-tyler/into1044/fast44.m64
```

For the optional static check, first produce the drops file and corner-study
surface table. Run from the workspace root in Ubuntu-24.04.

```bash
fast=reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset
mkdir -p build/pss-tyler/land-drop1191
g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ireference-sm64-decomp/include \
  "$fast/land-drop1191.cpp" -o build/pss-tyler/land-drop1191/screen
cd build/pss-tyler/corner-study
OMP_NUM_THREADS=2 ../land-drop1191/screen 32 < ../turn-drop1191/drops > ../land-drop1191/hits32
```
