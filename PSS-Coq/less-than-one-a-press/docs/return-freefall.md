# Can we bring the exposed star within reach after climbing to 1412?

**[Extension to the next bends](climb-height.md)** covers road departures through Y −3815 outside the eight rail triangles. The ordinary flight limits below still hold there. The live-support drop result extends with a 440-unit limit on corrected positive Z. The 500-unit limit still holds for the lower region. The new airborne check distinguishes ordinary rail landings from ledge grabs.

**The stair punch gets Mario high enough, in freefall, with Z available. He misses horizontally.** The ordinary edge return is excluded under the bounds below. No uninterrupted controller run from the climb has collected the box’s star. We have no global disproof covering other routes.

## What counts as collecting?

The [original break and climb](uphill.md) use Kieran’s opening and the existing castle setup outside the course. From normal PSS entry the JP model uses controller inputs only. Mario breaks the box on 4245, leaves its child star waiting and touches 1412 on 6704 at (−5875.861, −3940.996, −2620.158). These tests follow the same child by its behavior, its parent and its active state. The star at the end of the timed challenge is a different object.

We used BBMaths’s [pickup cuboid](pickup-windows.md) and also checked the part of the collision disk outside it. With the normal 160-unit hitbox, the star can be touched at feet Y from −4325 to −4115 inclusive. The safe inner square is X −6467…−6303 and Z 5688…5852. The larger test uses rounded horizontal distance **strictly below 117** from (−6385, 5770). A fresh stationary ground pound can supply 110 of lift, so its lowest start is −4435. The platform is at −4484.

Once the child is tangible, the pickup itself needs no attack. The collision test compares the object cylinders. An outstretched hand or a diving animation adds no reach. Mario’s short hitbox is less helpful. See `detect_object_hitbox_overlap` in `object_collision.c`, the per-frame hitbox height in `mario.c`, object position in `object_list_processor.c` and `interact_star_or_key` in `interaction.c`. In the new search a star action on the return would interrupt the test, including a grounded star dance. No tested return awarded a star.

## The new controller sequence

Start with [the backward return](two-visits.md#returning-from-the-wall-climb) through sample 7029. Mario has already slid down, slowed on the platform and dived back uphill on 6926. His dive slide reverses and brings him back up the stairs. Here is one western route. Raw stick values through the turn are in [the trace](../instrumentation/fast-reset/return_freefall_edge.csv), rows `west-True` followed by `punch`.

| Sample | Controller | What happens |
| --- | --- | --- |
| 7030–7075 | Aim the stick at world yaw −2256, keep inherited A | Mario approaches the west end of the top step diagonally. |
| 7076 | B with raw stick (−116, −11), A still held | The first rollout movement catches the upper deck at (−6592.143, −4484, 5323.188). The landing stop retains **+26** vertical speed. |
| 7077 | Center the stick and release A and B | Mario stops moving horizontally. The +26 survives. |
| 7078 | Tap B with the stick centered and A up | A stationary punch steps off the corner. His feet stay at −4484 while the support drops to −4587. |
| 7079 | Release B | He enters freefall, rises 26 units and has +22 left. |
| 7081 | Neutral | Y −4418. He is high enough for Z. |
| 7084–7085 | Neutral, then Z | The last freefall position is (−6581.467, −4388, 5269.081), 538.070 horizontally from the center. Ground pound starts. |
| 7088–7094 | Neutral | His feet enter the star’s **height** band and reach −4278, still at the same X and Z. |

The branch keeps A held from before the warp until 7077, then releases it for good. This is 0.5×A. Keeping A held on the second B gives a jump kick instead. The punch is a stationary punch with forward movement, different from the moving-punch action. `stationary_ground_step` preserves the vertical component here. In `act_punching`, B with A up lets the punch move Mario across the edge. The next input sees the drop and `check_common_action_exits` selects freefall. This is a landing followed by a new departure. The [ordinary uninterrupted rollout](two-visits.md#can-the-rollout-turn-into-a-ground-pound) still ignores Z.

## What we tried

* **Straight return from 1412.** [486 steering plans](../instrumentation/fast-reset/return_freefall_steering.csv) used 9 initial stick directions, 9 through the tunnel and 6 for the finish, 200 updates each. None went airborne before reaching the deck. Of 55 visits to its top, 54 plans later went airborne and 9 entered freefall. Eight plans crossed the pickup disk, all at deck height. Zeros in the timing columns mean no event in the tested interval.
* **Far edge.** Keep the backward line through 7092, skip B and keep aiming along positive Z. Freefall starts at sample 7124 at Y −4484, vertical velocity zero, 320.590 units from center. Earliest Z peaks at −4374. Eight separate Z timings and a turn back without Z miss.
* **Stair interrupts.** B at 7067, 7070, 7072 or 7075 on the straight line stores +26. The [immediate poll](../instrumentation/fast-reset/return_freefall_stairs.csv) has no fresh B edge because B was just pressed. We varied 17 stick settings, 8 combinations of B, Z and C-up and two choices for keeping A. None went straight to freefall. The neutral intervening poll makes the second B possible.
* **Side edges.** Of 1,008 approach, timing and stick combinations, [48 stored +26 on the deck](../instrumentation/fast-reset/return_freefall_corners.csv). Four led to rising freefall after the punch. The successful requested approach yaws were −2256, −2240, +2176 and +2192. All pressed B on 7076 with a sideways stick aimed toward the closer side.
* **Steering back.** From each of those four releases we tried 64 fixed world stick directions and all nine high Z timings. Each of the 2,304 branches also got a separate dive comparison. [Closest by timing](../instrumentation/fast-reset/return_freefall_shots.csv) keeps the best pre-Z distance at each approach and age. The closest was **471.472** at Y −4418, after eleven movements with the stick aimed at +4096. Its Z startup reached −4308 without moving into the disk. The highest dive comparison reached only −4386.

These finite tests used the JP game model. They do not enumerate all possible controller histories. No position, velocity or action was supplied inside PSS.

## What Rocq rules out

**Where can an ordinary step become a fall?** [ReturnDrop](../proofs/ReturnDrop.v) checks the 1,126 static records in each of JP and US. Take a projected live origin at Y ≤ −3938 and a projected live destination with at most 500 net positive Z in the corrected quarter-step. The drop is at most 94.695 unless the step starts on the flat deck. The binary32 comparison still fails with one unit of height error at each end in the first case. In the exceptional deck case the lower support is at −4587 or back at Z ≤ 4067. Either way the new query puts Mario **over 201 units away on at least one axis** from every point in the full pickup disk, allowing a unit for coordinate truncation. This classifies the greater-than-100 drop test. Death-plane queries and movements that initiate flight another way are separate.

The same map check covers a potential recharge. Within 120 on each horizontal axis of a low projected origin, stepping directly onto 981/982 requires at least 80.88 units of rise and 1131/1133 at least 82.2. Both exceed 78 plus two units of allowance. An approach already airborne or a larger corrected step would need a different test.

**Can we turn the stored punch back in time?** [ReturnStar](../proofs/ReturnStar.v) gives the ideal unrounded minimum of +17.8 vertical speed for 49 units of lift, attained at movement five. At +26 the useful freefall movements are exactly 3–11. Movements 2 and 12 give 48. The maximum rise is 98, too low for direct contact. Granting a full ground pound still requires reaching the disk before the height runs out.

The horizontal bound grants a different facing each movement. It starts from forward magnitude at most 10, grants only 1/3 drag instead of 0.35, and couples the 1.5 forward and 10 sideways contributions through the stick’s length. The proof bounds each signed displacement by the speed-vector length plus 0.1. With the squared sideways coefficient rounded up to 101 and squared stick length up to 1.0001, eleven movements give at most **199.1** units on a chosen axis. Even another **1.9** of correction cannot cover a strict gap over 201. The theorem assumes the stated per-update speed bound, at most half a unit of vertical slack and no further lift beyond 110. It covers direct overlap as well as Z. The envelope is conditional, not a full floating-point simulation of arbitrary action sequences.

**Could a different action collect?** For any action using the usual full or shorter hitbox, a low static start with at most 1536 extra positive Z, at most 48 units of initial lift and at most 110 more still misses. [DeckFloor](../proofs/DeckFloor.v) includes both exposed-star height bands. Assuming the normal static candidate priority, the game’s binary32 floor-gap comparison cannot yield the greater-than-500 timer exit there.

[ReturnFlight](../proofs/ReturnFlight.v) checks a broader set of **last launches** from static supports at Y ≤ −3938. Each column below gives a sufficient upper bound on net positive Z progress per movement for exclusion, with **150 more Z total** and **two extra vertical units**. These are travel limits in the theorem, not measured speed caps. They allow walls and earlier movement techniques as long as the resulting motion obeys the bounds.

| Final flight | Direct contact excluded through | Reaching Z-start height excluded through |
| --- | ---: | ---: |
| Clean gravity-four arc, initial vertical speed 0 | 521 | 432 |
| Same with +26 | 261 | 172 on the road above deck level |
| Same with +30 | 221 | 132 on the road above deck level |
| Slide kick without a bounce | 252 | 189 |
| Zero-lift launch with at most one rebound | 201 | 170 after at least 30 movements |

For integer initial lift w from 0 to 30, the clean bounds are 521 − 10w and 432 − 10w. At or below deck height the second bound requires w ≤ 17. The timed single-rebound case also fails the 500 gap test at **any** speed over a live floor under the ordinary vertical envelope. An earlier flight, a different launch height, a renewed impulse outside these envelopes, a large wall correction, an exceptional floor query or a different way of building speed is not excluded by this result. Reaching the supplied pillar return still needs an actual controller connection.

## Reproduce

Use the usual Ubuntu proof pipeline and memory limit from the PSS directory.

```sh
OCAMLRUNPARAM=o=35 bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.ReturnStar return_star_checked PSS.Proofs.ReturnDrop return_drop_checked PSS.Proofs.ReturnFlight return_flight_checked PSS.Proofs.DeckFloor deck_floor_checked
```

The [JP replay and calculator](../instrumentation/fast-reset/return_freefall.py) check the archived rows without overwriting them.

```powershell
& '../../SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe' -B instrumentation/fast-reset/return_freefall.py ../../../build/pss-tyler/into1044/fast44.m64
```
