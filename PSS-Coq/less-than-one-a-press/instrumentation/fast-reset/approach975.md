# Negative speed at the outer rail

**Mario can touch 975 moving backward.** On the best of these JP approaches he leaves the road at −280.086182 and the next update pushes him off 974 and 975 at −279.236176. He is already falling. His facing stays at −9206. Pressing B reverses his horizontal velocity at the end of that update, but the next action sets speed to −16 before moving. None of the approaches below landed after touching 975, reached nim’s T11 pair or collected the box star in the tested windows.

## Repeat the contact

Start with the [2728 controller route](turn-drop1191.md) through sample 3626. Kieran supplied the opening. The castle setup precedes the ordinary PSS warp. In the slide these replays use only controller pads, with A held from the opening or up throughout. Keep the same A history all the way through.

* At 3627 press C-up with (−51, −126). At 3628 release C-up and use (0, −120). Center through 3701.
* Mario leaves 1190 and 1191 at X 1692.616, Y −2279.845, Z −6271.267 and speed −280.086182. The floor query now reports 1653, at Y −8191 far below him.
* On 3702 use one of these inputs. Speed is signed and measured at the end of the update.

| Input on 3702 | Action | Pushes | Speed on 3702 | Speed on 3703 with centered stick |
| --- | --- | --- | ---: | ---: |
| Center | Freefall | 974, 975 | −277.736176 | −275.386169 |
| (−84, 127) | Freefall | 974, 975 | −279.236176 | −276.886169 |
| B, center | Backward air knockback | 974, 975 | +262.736176 | −16 |
| B with (−84, 127) | Backward air knockback | 974, 975 | +264.236176 | −16 |
| Z, center | Ground pound | None | 0 | 0 |

The B tap with centered stick gives westward X velocity −203.098. Look at the positions, though. X goes 1692.616 → 2003.267 → 2015.635. The flash of westward velocity never moves Mario west. For each of the two B variants we tried all 256 combinations of B, Z, L, R and four C buttons and nine sticks with both axes chosen from {−120, 0, 120} on 3703. All 9,216 trials across the two A histories reproduced the same motion and action as the corresponding centered continuation. The Z tap instead lands on 1176 at zero speed on 3717 without making the contact.

In the decompilation, freefall uses the ledge check. Here the lower air query at Y + 30 finds both faces. The push is along the velocity so the ledge check fails, and this quarter returns without a bonk. Diving omits the ledge check. A wall hit in the dive gives a reflection followed by backward air knockback. That action passes −16 to the common knockback step, which sets the velocity before moving. See `perform_air_quarter_step` and `check_ledge_grab` in `mario_step.c`, and `act_freefall`, `act_dive`, `act_backward_air_kb` and `common_air_knockback_step` in `mario_actions_airborne.c`. These are code observations and finite JP tests. The ordinary ground reflection calculation applies to a different action.

## Which approaches were checked?

For each A history all 65,536 sticks at 3627 with C-up on 2728, followed by (0, −120), gave 424 groups by action, facing, signed speed and XYZ at 3628. One representative of each continued through 3738 or the first speed magnitude below 225. Hidden differences can survive grouping. Three representatives per side touched 975 at negative speed, all in freefall. The new (−51, −126) and (−49, −121) walks leave the road on 3701 at −280.086182, yaw −9206 and −9197 respectively. The original (−35, −128) does so on 3712 at −269.086182, yaw −4256.

Air1044 row 32418 drops at −279.951355, yaw −9205 on 3700. Every raw stick on 3701 with no extra buttons gave the same 974 → 975 pushes, yaw, freefall action and floor 1653 in each A history. The best retained speed was −279.101349 with (−84, 127). X velocity stayed at least +208.1397. The closest completed position among those inputs was still 326.221 horizontal units from the outer segment.

The [JP script](approach975.py) also checks the fast ground approaches from fast1205 row 791 at 3673 (−317.383942 on floor 1507) and bend-inputs row 41481 at 3678 (−312.721741 one update earlier). The first turns on 1188 at 3676. The second contacts 1189 first, but 1188 decides the turn at +311.721741 and yaw −4196.

At each of the six approaches above we replaced inputs starting two polls before, one before, at and one after the named comparison sample. The four airborne lines use the contact sample as the comparison. The menu covers 30 [movement alternatives](controller_transitions.py) and the original at each start, plus four button taps and 32 stick samples on the comparison poll. Each trial continues up to 100 updates past the comparison or area exit. These are 160 trials per line and A history, including repeated inputs. Neither ground line changed motion in any trial. On each air line, 134 comparisons gave freefall with both pushes, 16 gave backward air knockback with both pushes and ten gave a ground pound before contact. Only those ten landed, at zero speed. None of the 1,920 trials gave a 976 push or box-star event. This concerns the six tested approaches only.

## Reproduction

From the workspace root, generate the [standard forward archive](bidirectional-forward.md#reproduction) first. Then use the JP interpreter and the local opening movie.

```powershell
$py = 'reference-sm64-wmotr-abc-proof/SSL-Coq/less-than-one-a-press/build/wafel-pilot/python/python.exe'
$script = 'reference-sm64-wmotr-abc-proof/PSS-Coq/less-than-one-a-press/instrumentation/fast-reset/approach975.py'
$movie = 'build/pss-tyler/into1044/fast44.m64'
foreach ($mode in 'walk','air','probes','reverse') {
    & $py -B $script $movie $mode
    if ($LASTEXITCODE) { throw $mode }
}
```

Under `build/pss-tyler/approach975` the four `*-new.json` files keep the opening and controller histories for the [bidirectional calculator](../../docs/bidirectional.md). The JP exporter replayed every saved row from those controls. Append their routes to the standard archive to retain its reference targets. The most useful IDs with inherited A are `outer-walk77-held`, `outer-free-held`, `outer-dive-held` and `outer-aim-held`. The separate per-side files retain the test counts and individual comparisons.
