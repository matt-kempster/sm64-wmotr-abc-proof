# Which wall orders can still work?

**[Check facing and travel together](wall-ranges.md).** The companion calculator reads the same 606 wall normals. It keeps actual JP trajectories separate from angular possibilities, checks the glancing guard backward and tests changes between turns. Select an observed turn to inspect its complete ordinary sequence and the controller inputs around it.

**Start with the required exit and work backward.** The new [JP route](../instrumentation/fast-reset/reset-bypass.md) uses 1135 → 1009 → 1205 → 1014 → 1201 → 1191 → 1189. It skips 1041 and 1045. Six controller prefixes, two early facings and two late facings give 24 assisted pickups with inherited A. With A up the same inputs land on 1033 and miss the box. Mario generates the positions and speeds. The two supplied changes of facing remain open. nim identified T11 and Kieran developed the reference recordings.

[WallOrders.v](../proofs/WallOrders.v) checks the wall inventory, speed bounds, turning rules and specific exclusions below for JP and US. The [calculator](wall-orders.py) now includes [controller searches](#searching-controller-inputs), [quarter-step events](#which-movement-tricks-does-the-calculator-cover), [wall orders](#searching-longer-orders) and backward angle checks. These finite searches add no new Rocq theorem.

## Searching controller inputs

For a fixed order, the [steering check](yaw-costs.md#reproduction) uses the Rocq wall table and both regional arctangent tables. It reports the sign and required correction at each placement, including positive walk caps. The controller panel includes the two landing-stick comparisons and the −405 crouch slide.

Run `build/pss-tyler/start-wall-search.cmd` in the workspace and open the address it prints. The [runner](wall-live.py) serves this calculator on this computer only at `http://127.0.0.1:8741/`. It stops after 60 idle minutes or Ctrl+C. The standalone HTML can inspect saved JP results, export a job and run all three geometry tools offline. New controller searches need the JP Wafel runtime and local opening movie. The controller calculator uses no US replays.

**Controller inputs** starts from [one of thirteen checkpoints](../instrumentation/fast-reset/controller_starts.py). Twelve use only controller inputs from the normal PSS window warp after the prepared castle approach. Choose inherited A, A up or both. An optional release applies before the specified relative update and stays released. A fresh A press is excluded. The remaining checkpoint is a separately labeled **prepared comparison** after +1130 on 3629 and −7408 on 3674. Extending a prepared branch retains that history. It cannot establish controller access to the launch.

Pick a starting point, a [brute-force example](controller-studies.json) or a [movement study](../instrumentation/fast-reset/transition_routes.py), then choose **Run JP search**. The [searcher](../instrumentation/fast-reset/controller_search.py) branches full JP states at the points where inputs vary. It preserves camera, action, objects and earlier button holds. It checks every completed update in the scoring window. A route that unloads the area ends there. No later polls from the next level are scored.

- Each line gives duration, buttons, raw X and raw Y. A comma separates alternatives, `+` combines buttons and `-` adds none. Use CU, CD, CL and CR for C buttons. Use `1 base` to take the baseline input for that sample. Remaining updates use the selected tail.
- `1 - -128:127 -128:127` tries all 65,536 sticks in a single update. The rightmost choice varies fastest. A range can take a positive step. A duration of `1:3` tries holding that block's pad for one, two or three updates. Separate lines vary independently.
- Filter by action, event, floor, speed, XZ radius, circular yaw tolerance or a sequence of pushes. Pushes are an ordered subsequence through that update. A push need not turn Mario. Position and heading without tolerances can be used for ranking. Compare signed forward speed, horizontal velocity magnitude and XZ displacement after wall corrections. Use **XZ moved ≥** to require actual travel. First and last scored updates are inclusive. The runner observes the rest of the replay after the last scored update.
- The search keeps one best match per input schedule. It groups identical displayed states and keeps up to 12 examples per history. Counts include all matching schedules. Only the display groups states. A search covers at most 256 updates, 32 variable input blocks, 131,072 schedules per history and 500,000 scheduled updates overall. Both histories get the same trial budget. The page flags partial searches.
- Inspect a result and choose **Keep inputs through here** to fix the exact pads through a sample and append another variable block. **Inspect ground contacts** copies a first-person deceleration state to the quarter-step finder. Varying that state in geometry does not supply a way to reach it. Export the job to reproduce a search or save results to keep the ranked traces.

### Automatic movement checks

**Every JP controller search runs a second pass, including searches with no matches.** It uses one original schedule per selected A history. It picks the highest-ranked match, or the first longest replay if all schedules missed. The original counts stay separate. The runner reserves space for these checks within 500,000 updates and marks a reduced original search as partial.

The [30 alternatives](../instrumentation/fast-reset/controller_transitions.py) cover the neutral threshold, early and delayed C-up, walking and slide sticks, braking with and without B, B and Z steering, kicks, punches, camera taps, sustained sticks, three dive-to-rollout timings and three crouch-slide exits. Older saved studies retain their 24 alternatives per start. Five new [yaw and steering examples](yaw1201.md) use all 30, for 240 trials per history across eight starts. The actual action depends on the state. Each trial restores the JP state before the first replacement poll, changes up to four consecutive polls, and resumes the original schedule by update number. The A history and any permanent release remain fixed. Replacing an input can change how the game interprets a later button hold.

- Leave **Movement checks** blank for automatic timing. Up to eight starts sample C-up, action changes, air or landing, turns and the scoring window. To target a specific transition enter relative starts such as `25:28,87,89,91,93`. Update 1 follows the displayed checkpoint. Leave four or more updates from each start to see the full sequence. Extend the replay to inspect delayed speed loss.
- Expand the results for each history to inspect attempts by family and starting sample. The last scored update is the target for the motion comparison. A trial can match only from its first intervention onward. Event counts include events also seen on the original path. The same controls can occur in several attempts, especially when the replay ends early. The table gives distinct scheduled inputs per start.
- A missed target can still show the original trace and an example where Mario changed action. These comparisons are labeled as misses. **Keep inputs through here** preserves the selected prefix and moves the next check to the first editable update. Use this again after landing to test a second change. Saved examples from older versions without coverage need a fresh live search.
- Both geometry tools offer a return to the JP panel. If an original controller trace has the same sample and X, Y and Z, the page can load its actual inputs and reports any speed or yaw mismatch. This comparison does not reconstruct a full controller state from a position.

The [three-route sweep and landing trials](../instrumentation/fast-reset/transition_routes.md) include 11,328 attempts around 1184 and 1191. A second change after landing reaches freefall at −336.950. Select the two **Freefall near 762** studies to compare 441 velocity matches with zero matches after also requiring actual travel.

The [JP observer](../instrumentation/fast-reset/controller_observe.py) tracks the camera request, first-person and neutral bits separately. The JP pair tag checks consecutive logged pushes with matching endpoints. The launch tag adds an airborne action in that update. Use the quarter-step finder to check same-query timing on grounded starts. The pickup test requires the box's spawned child as the used object in action 0x1904. The timer star does not qualify.

## Results from the controller searches

**[1026 and the 1184 crossing](../instrumentation/fast-reset/air1026.md).** Choose **1026 · row 779** for the +321.784 turn on 1184 or **1026 · one stick** for the +321.764 turn after changing just 3603. Try **1026 · west via 1196** to see 1031 → 1184 → 1034 → 1189. All three compare both A histories. The [five-update proof](../proofs/Crossing1026.v) uses position bounds to remove remote walls from each successive turn choice.

**[Kicks from the 1512 and 1184 approaches](../instrumentation/fast-reset/movement1512.md).** The two **1512** studies show when steering returns on the original routes. Compare **Kick · 1511 from row 1** and **Kick · 1511 from 14485** on 3686–3687. Both keep more than 307 speed magnitude but turn east on 1038. **Kick · return to 1184** and **Kick · 1184 to 1189** reproduce slower returns. All six examples hold inherited A and include eight movement windows each.

**[Targeting the 1189 departure](../instrumentation/fast-reset/exit1041.md).** The **1512 · two updates before 1041** example shows the controller point at +310.614502, yaw −4196. The working comparison uses +320.642700 and −20696 there. The mirror and delayed walks show actual positions on 1041 and 1189, each with the wrong speed and heading. The fast reset study keeps +315.642700 and misses the target by 708.754. The other three comparisons reach 1041 after 1188, approach from 1193 or turn on 1189 through 1034. The studies rank the specified intermediate goals. The [prepared finishes](../instrumentation/fast-reset/inverse1041.md) use separate starting poses.

**[Walk on 3637](../instrumentation/fast-reset/walk3637.md).** The west study now keeps both air speed and travel above 313 on 3651, nine updates beyond the previous last fast movement. Inspect the next update to see the stop. The east study shows a glance on 1041 at 3720. It scores the 1189 target, so the original miss is available for inspection.

**A second and third jump kick are possible with inherited A.** Start at the [flat-lip checkpoint](../instrumentation/fast-reset/lip-timing.md) after 3637. The first jump kick has already landed on 1790. Choose the **Three kicks at the rear wall** example. Its next inputs are

```text
1 - 14 -18
1 B -120 0
13 base
1 B+CU -10 120
```

The walk on 3638 selects yaw +950. B on 3639 starts the second kick at −354.155243. Mario lands on 1790 on 3649 at −330.655182. The third kick starts on 3653. At 3654 horizontal velocity magnitude is 327.455, but wall 698 keeps Z at 4168 and the actual displacement is only 29.596 units. At 3659 the magnitude is 315.705 and XZ displacement is zero. This is a way to keep speed on the lip. It has not transported that speed to T11.

| Editable study | Measured JP result |
| --- | --- |
| Air after a second kick | Out of 2,352 inherited-A schedules, 657 became airborne, 604 landed within the six updates and 53 were still in jump kick on 3643. |
| Redirect the second kick | Change (14, −18) to (12, −18) on 3638 and keep B with (−120, 0) on 3639. Travel on the kick rises from 40.488 to 359.969 units. The slope costs most of the speed by 3642. |
| Land flat and leave for 1190 | After a flat second landing the C-up walk gives **349.337 units of travel** on 3654 at −344.268280. Wall 1190 leaves +280.268280 on 3718. |
| Approach the working 1189 exit | One return gets within 1.530358 XZ units of the row 5057 exit. It is 42.519654 speed and 3,534 yaw units short of matching it. |
| Avoid 698 on the east side | Kick by 696 on 3640, land flat and enter 782 at −343.157471. Omitting just B on 3640 gives zero speed by 3655. |
| Walk along 696 instead of kicking | Change the walk from 3639. Enter 782 at −348.122711 on 3645 and arrive at 1189 at +275.122711, facing −7996. |
| Delay the turn after 1136 | On 3634 C-up with (−40, −112) gives +1098. The next turn after 1136 is on 1062. A C-up stick of (−42, −119) instead turns on 1063 one update earlier. The 1062 route reaches 1189 at +281.083801 in both A histories. |
| Vary the third kick | On 3653 a 25 × 25 grid crossed with no button, C-up, B and B + C-up gives 2,500 schedules. All 1,250 with B have a jump kick above 300 horizontal speed at 3654. Neither remaining button choice meets that threshold on this grid. |
| Two inputs after 1191 | On the controller arrival at 3699, 1,296 changing two-pad choices per A history all end in deceleration at −274.837341 and yaw −32413 on 3712. This is a slower start than the prepared 3671 sweep. |
| [Steer on 1410](../instrumentation/fast-reset/regain3629.md) | B at 3646 changes heading while the camera bits are set. Compare with continued braking on 3647. |
| [Reach 1508 via 997 and 1191](../instrumentation/fast-reset/steering-window.md#the-1508-alternative-from-an-actual-controller-position) | Four inputs on 3692 agree after the 3691 arrival at −293.377. The controller study keeps the actual yaw −28883. |
| [Carry more speed via 1198](../instrumentation/fast-reset/side1198.md) | The extra walk gets Mario to 1191 at −300.783844 on 3688, gaining 5.406982 in magnitude. |
| [Reach the new turn on 1508](../instrumentation/fast-reset/side1198.md) | Row 34004 reaches −295.125946 and yaw −28959. Compare the prepared change to −315.843750, yaw −7376 in the wall orders. |
| [Check the fast departure on 3618](../instrumentation/fast-reset/link1198.md) | Row 48 reaches −371.393738 on 1410 with yaw zero. The prepared comparison supplies −5720 before 770. |
| [Select −5720 on 3618](../instrumentation/fast-reset/heading3618.md) | After the earlier charge, try seven C-up sticks on 3614. Only (−43, −126) matches. Mario reaches 1191 on 3675 at −300.783844. |
| [Reach 1508 from −5720](../instrumentation/fast-reset/heading3618.md) | Change two air sticks and the final walk. Mario leaves 1191 with the same heading and reaches 1508 on 3678 at −295.389618. |
| [Change only the C-up stick to −5841](../instrumentation/fast-reset/walk5841.md) | Cross in five movements each way, then turn on 785 and 1212. |
| [Keep the eight turns at −5841](../instrumentation/fast-reset/walk5841.md) | Move the first 770 turn to Z 2307.916. It comes one movement later and the return takes six. |
| [Save two movements via 1197](../instrumentation/fast-reset/join5841.md) | Controller row 8866 turns on 770 → 779 → 770 on 3619, 3624 and 3629. It reaches 1191 on 3673 and 1508 on 3676. |
| [Keep the speed on row 13292](../instrumentation/fast-reset/fast1001.md) | The rear sidestep resets yaw to 0. On 3618 Mario has −371.642700 and goes straight to 1135. |
| [Change the last air stick](../instrumentation/fast-reset/reset5673.md) | (−30, −128) on 3603 keeps −372.727142 at 3618. The sidestep still resets the heading. |
| [Aim at −5673 with the earlier walk](../instrumentation/fast-reset/alt5673.md) | (87, 64) on 3590 and the revised C-left and C-up inputs reproduce all eight wall yaws. At 3678 Mario reaches 1508 at −295.189575 and yaw −28809. |
| [Start the rear turn on 3605](../instrumentation/fast-reset/walk3605.md) | Skip one charge cycle. The maximal east turn runs off the corner on 3608. |
| [Turn west and leave through 1128](../instrumentation/fast-reset/walk3605.md#going-west-from-3594) | At −357.884 the first three turns match and the fourth changes. Watch the return through 1193. |
| [Keep all eight turns at −355.472](../instrumentation/fast-reset/walk3605.md#going-west-from-3594) | Reproduce −5673 then 1001 → 1198 → 1191, reaching 1508 five movements late. |
| [Reach 1191 through wall 1202](../instrumentation/fast-reset/front1191.md) | The unassisted positive departure has +301.884 and yaw −58. |
| [Approach 1191 from wall 1193](../instrumentation/fast-reset/front1191.md) | Without the supplied −4832 the line turns on 1188. |
| [Skip 1191 on the way to 1509](../instrumentation/fast-reset/front1191.md#the-direct-finish) | Row 14485 reaches +316.587 at yaw +8508. The supplied pickup heading is absent from this controller trace. |
| [Reach 1001 at the requested −5664 approach](../instrumentation/fast-reset/west1001.md) | The west walk reaches −355.508759 on 3618. All eight walls match through 1001 → 1198 → 1191. |
| [Cross 1512](../instrumentation/fast-reset/steering-window.md#what-the-controller-can-do) | Compare the two sticks on 3694 and 3704. Steering returns only in the latter comparison after freefall. |
| [Closer 1062 and shorter 997 alternatives](../instrumentation/fast-reset/detour1062.md) | The first reaches 1189 at +281.084. The second reaches 1190 two samples earlier at +282.884. Neither reaches T11. |
| All slide sticks | All 65,536 held-A sticks give butt slide on 3628. The maximum forward speed magnitude in this set is 361.013123. This reproduces the [earlier slide test](../instrumentation/fast-reset/flags.md#one-update-of-steering). |
| Recover from the 1136 drop | None of 1,764 two-pad schedules with inherited A lands within ten updates. Other input histories and longer flights remain open. |
| Prepared pickup | Override one of 3681–3685 with one of 27 pads, then resume the original tail. Of 135 schedules per A history, 15 collect with A held and zero with A up through 3853. Nine per history unload the area. Every trial uses the two supplied headings. |

**[Wall 698 can be cleared](../instrumentation/fast-reset/second-kick.md).** Out of 65,536 sticks before the fixed second B input, 110 end the kick update airborne over 778 with no 698 push. For sustained travel, the flat approaches work better. In 2,082 west and 68 east second-kick entries, plus 2,365 east walking comparisons, no JP replay touched 903 in the next 120 centered updates or through the first departure from deceleration, whichever came first. The controller-only box-star route remains open.

## Searching longer orders

Open `build/pss-tyler/wall-orders.html` under the workspace root. Select **Wall orders**. The first example runs automatically. Select another example, edit the states or bounds, then choose **Search routes**. The table shows the first timing found per order. A turn must change the speed sign. A push or glance does not count. The old backward angle check, one- and two-turn search and six speed ceilings remain below.

- **Ground replay** samples X and Z on the chosen grid around the center at fixed initial Y, and tries each signed facing in the selected circular range. A radius smaller than one grid step uses only the center. The [static model](wall-ground.js) follows the [road calculation](../instrumentation/late-1042/search/motion.h) with binary32 motion, floor queries, wall pushes and four quarters per movement. A missing floor, a drop or an unsupported turn ends that start. It counts horizontal distances between completed updates. It tests the final X, Y and Z separately. It assumes continued ground deceleration and never changes input, action or camera.
- **Wall regions** enumerates orders and the number of movements to each turn, including repeats. It admits a continuous start rectangle. It filters triangles by overlap with the optional wall Y interval, then uses padded XZ bounds. It does not determine the floor or simulate height. The displayed distances and corrections are lower bounds. Successive rectangles may be incompatible with one another. Use **Replay from center at this heading** to test the center on the actual static mesh. Replay chooses its own order.
- Enter signed speeds and facings at completed samples. Each movement loses one unit of magnitude. The final speed must have the requested sign and fit its tolerance. The search tries all eligible elapsed times from 1 through the update cap while magnitude remains at least 1. Facing ±32768 tries all headings. **Final wall IDs** means one of those walls must turn on the exit movement. Clear that box to allow a coast. The pool restricts turning walls only.
- The limits are 64 turns and 256 movements. The page shows the first 100 orders, with partial results marked when stopped manually, at the adjustable work cap or at 10,000 orders. An unfinished search gives no exclusion. The near misses in a failed replay already meet the time, travel, turn, wall and speed requirements. One minimizes XZ error and the other minimizes circular facing error. Neither ranking uses Y.

**How the regional calculation works.** From magnitude s after an update, d more movements allow scalar displacement from zero to U = d·s − d(d+1)/2 before corrections. The direction is the signed game sine and cosine of the incoming facing. The [search](wall-search.js) tests whether the leg can meet the next rectangle along this segment. It measures the least correction in the maximum of the two absolute axis errors, checking X, Z and the perpendicular to the direction. Each leg spends at least that much of the shared allowance. The next rectangle encloses the possible endpoints with the remaining allowance. Separately it adds minimum Euclidean gaps between rectangles and checks the remaining chord to the goal. Backward facing sets prune short suffixes. The search uses small numerical margins and ordinary JavaScript arithmetic. Its correction budget differs from the extra path length in the Rocq speed table.

**How much does replay narrow the search?** From the prepared 1205 exit at sample 3654 the comparison example has 17 movements, up to five turns and 15 allowed walls. There are 2,128 regional candidates across 80 distinct orders. The single starting state in ground replay gives 1014 → 1201 → 1191. On the longer examples, sweeps of 513 initial headings recover the six-turn prepared run through 1009 and the fourteen-turn controller run through 997. Each has one matching start. The latter ends at 1191 with −287.837341, yaw −32413. It does not reach the box. The [JP checkpoints](wall-checkpoints.json) test 119 turns and 561 ordered movement pushes across 26 cases. The assisted reference requires explicitly applying its recorded edit in the test harness. Neither search applies that edit.

## Which movement tricks does the calculator cover?

**Controller inputs** runs the [movement options](t11-routes.md#movement-options-to-keep-in-the-search) in JP, including the last 982 returns, dead zone, first-person request, walking, wall resets, jump kicks, braking, delayed slide steering and freefall. It can continue after a drop through landing and pickup. **Wall orders** assumes uninterrupted ground deceleration. Its heading sweep at 3671 still leaves a change during the path untested. The [working preparation](../instrumentation/fast-reset/reset-bypass.md#two-comparison-points) changes facing on 3674.

**Contacts & drops** uses the [quarter-step finder](wall-events.js) to search signed speed and yaw grids. It groups pushes by setup or movement quarter and collision radius. A pair requires 903 immediately followed by 1034 or 1038 within one upper query. The launch filter additionally requires a drop in that same quarter. Compare glances, turns, ordinary drops and coast updates. A candidate is a geometry result. The static model ends at loss of ground support. The prepared exit on 1189 gives 903 → 1034 on 3680 Q1 at +310.780701. The shifted 1190 example gives 903 → 1038 on 3665 Q4. In the [two speed examples](../instrumentation/contact-306/README.md) at +306.045898 and +305.959595 the corrected X coordinates are 919.066589 and 918.968811. Only the first has the demonstrated landing and pickup in that comparison.

For the exact 13-update sweep below, all 10,254 unsupported stops were drops over floor 1653. **No movement query pushed on 903** in the 826,896 attempted updates, including the stopping steps. The diagnostic excludes initial position corrections and ends at the first drop. This narrows the grounded approach only. The swept headings are hypothetical. The JP controller search can follow airborne branches reached from its own checkpoints.

## Results after 1191

**Five updates to the working exit.** Start at the prepared row 5057 state on 3671, (1515.406250, −2290.690674, −6318.636719), speed −319.780701 and facing −32044. Reach the 3676 target (1899.430420, −2252.885498, −5802.002930), +314.780701 and −14242 on 1189 or 1190. With ±0.05 on each horizontal coordinate, 100 wall padding, 200 total correction and 1,784 XZ travel, the regional screen retains **zero orders** over all 606 walls. The allowed counts are one, three or five turns including the last. The unchanged JP run coasts to X 1623.366943 and Z −4757.131836 with negative speed. The original pickup needs a supplied −7408 on 3674.

**Wider regions.** Keep the two speed magnitudes and five movements. Enlarge the start to X 1295…1595, Z −6500…−6200 and the exit to X 1740…2040, Z −6000…−5700. The sector example tries −32076…−32012 into the search and −14592…−13984 out with positive speed. The [regression tests](check-wall-orders.cjs) separately cover all 137 earlier facings from the four bands below, both exit signs and the same physical sector, adding a half-turn to the requested facing for negative speed. They find zero orders with the 60 local walls, and zero with all 208 walls whose vertex Y ranges intersect −2750…−1700. This covers up to four intervening turns under these assumptions. It is a finite model check, separate from the Rocq theorem for at most two intervening turns.

Wall height matters. With the 65 example headings, negative exit speed and the unrestricted 606-wall pool, 64 orders survive the XZ screen. All start on 789 or 790, whose lowest vertices are at Y 5120 and 4608 respectively. Filtering for late-road height removes them all.

**All 65,536 headings at the exact 3671 position.** The ground sweep keeps −319.780701, tries up to 13 movements, allows all turning walls and requires a positive exit on 1189 or 1190 at +306.780701…+318.780701. The 4,267 XZ travel budget never binds. Of 826,896 attempted movements, 10,254 end a start on an unsupported step. Among supported prefixes 13,091 exits meet the wall, speed, timing and travel tests. They occur on movements 1 (7,074), 7 (4,545) and 13 (1,472). **None faces −14592…−13984**, even before testing the final position. Counts are exits, so a start can contribute more than once.

| Prepared heading on 3671 | Turning walls through exit | Exit sample | Speed | Facing | XZ error from working exit |
| ---: | --- | ---: | ---: | ---: | ---: |
| −6817 | 1191 → 1037 → 1189 | 3678 | +312.780701 | −8895 | 0.157120 |
| −6829 | 1191 → 1037 → 1189 | 3678 | +312.780701 | −8883 | 0.157120 |
| −14769 | 1190 → 1037 → 1189 → 1042 → 1190 | 3684 | +306.780701 | −13765 | 320.829397 |

The first two tie in position and separate after the 1041 turn. The last is closest in angle, **219 yaw units outside the sector**. This speed is measured on 1190. It cannot be compared directly with speed at a later T11 launch. [JP replays](../instrumentation/fast-reset/search-routes.py) confirm all three coordinates, speeds and facings, with identical results for both A histories through 3705. The first two enter freefall on 3700. The last stays grounded. None touches 903 through 3705. These are supplied headings after the earlier +1130 preparation. Controller access, action changes, airborne continuations, different approach positions and other exit sectors remain open.

**[Moving the 1191 exit](../instrumentation/fast-reset/position1136.md#should-we-still-move-the-1191-exit).** In the [shifted starts](../instrumentation/fast-reset/shift1191.cjs), keeping the original +19774 before contact and −32044 after gave no positive return on 1189/1190 in 18,325 modeled turns. Changing both position and departure heading did open the sector. The 32 exact −14242 exits in the focused 226 × 609 grid were all on movement 13 and missed the working point by at least 397.558 units. JP confirms a prepared +24 X, +16 Z change before the turn and −14292 after it gives the exact heading 468.970 units from the target.

## Why a wall has several possible exits

Yaw is cyclic. +32767 and −32768 are neighbors. A maximum numeric yaw would tell us little. A wall’s normal, the incoming facing and the speed sign are all important.

1. At a proposed ordinary sign-changing reflection, take the signed 16-bit difference between normal and facing. An absolute difference of **10922 through 21845 inclusive** makes a glancing contact. A push can still move Mario. Missing floors and insufficient clearance can return a wall code earlier. Keep [these cases](yaw-costs.md#cases-to-keep-outside-the-ordinary-reflection-model) outside this rule.
2. For a true turn, the new facing is twice the normal minus the old facing, wrapped to signed 16 bits. The speed changes sign. The same calculation recovers the required incoming facing from the desired exit. The game uses the facing for the guard. Negative forward speed reverses the nominal travel direction.
3. A turn order lists only the walls that change facing. On the new route seven pushes on 997 can precede a turn on 1009 in the same update. Treating 997 as a turn in that update gives the wrong prediction.
4. Check speed and position separately. A passing order might require a wall behind Mario, a floor he cannot stand on, or more travel than his speed permits. An airborne or action-driven heading change needs a different analysis.

The [ordinary reflection](../proofs/EastTurn.v) and [glancing tests](../proofs/SecondTurn.v) are tied to the generated code by existing syntax checks. The new theorem proves the calculator's underlying forward recurrence equivalent to successive ordinary turns. It does not prove that Mario’s complete action selects those turns. The JavaScript is separately tested.

## Which orders fail

**The 997 target.** To leave 1201 or 1202 in +20452…+20560 after 997 → 1195 or 1205 → 1014 requires **+8408…+8516 into 997**. This includes +8472 for the assisted +20516 branch. These tests assume no other change of facing between turns.

| Earlier turns | Result for this target |
| --- | --- |
| 1150 or 1208 → 997 | Excluded. The earlier wall would glance. |
| 1053 or 1054 → 1148 or 1149 → 997 | Excluded. The required 1053/1054 turn would glance. |
| 1054 → 1156 → 997 | Angle example works. Enter at +3910, leave 1054 at −7738, leave 1156 at +8472 and leave 997 at +1920. |
| 1139 or 1140 → 997 | Requires −1902…−1794 going into the earlier wall. |

The [controller screen](../instrumentation/fast-reset/to997.md) found no target-speed turn and no target-range facing into 997 in 284,561 retained rows. The fastest turn entered at +320.883850, yaw +13061. The closest measured exit by position was within 0.005 units, short by 32.221954 speed and off by 402 yaw units. These are different runs.

**The 1009 alternative.** The newer [assisted bypass](../instrumentation/fast-reset/skip1041.md) uses a different 1201 sector, +19744…+19808. This requires +14354…+14418 into 1008/1009 and +2628…+2692 out. A preceding turn on 1139 or 1140 cannot provide it. A preceding turn on 1135 or 1136 requires +1096…+1160 going in. A [delayed walking route](../instrumentation/fast-reset/to997.md#the-separate-1009-shortcut) actually gets +1148 and leaves 1136 at +14366, but then turns on 1063. The 82 sampled starts in this heading range all turn on 1063 or 1064 next. This is a position and speed problem as well as a heading problem. In the [new east-side tests](../instrumentation/fast-reset/second-kick.md#a-target-for-a-shorter-route) seven second-kick and 64 walking entries in that band turn on 1063 and 1064 respectively. The 93 entries turning directly from 1135/1136 to 1008/1009 have initial facings of +671 or below.

**[The two orders after 1009](../instrumentation/fast-reset/position1136.md).** The +671 controller example goes to 1200. That shorter chain needs +1756…+1820 before 1136 to get +19744…+19808 after 1200. The +1096…+1160 band instead assumes 1205 → 1014 → 1201. The new east walk goes through 1062 rather than 1009, despite preserving the +14416 heading through the pushes on 1063 and 1064. Of 1,105,650 supplied post-turn starts for each band, the longer order reaches 1191 on 6,592, the shorter on zero.

**The late turn after 1191.** For a first turning wall in 1199–1202, followed by 1191/1192, the following results allow either speed sign. Compare the final facing for positive speed with h, and for negative speed with h + 32768.

| Remaining turns | Excluded h |
| --- | ---: |
| Directly to 1189/1190 | −14592…−13984 |
| Through 1037/1042, then 1189/1190 | −16337…−7792 |

The first wall would have to turn at a glancing angle. For example, 1191 → 1037 → 1189 can give −14048 if 1191 is entered at −1664. A turn on 1201 cannot output −1664. This explains how an order can work in isolation but fail when joined to a particular prefix.

**Other nearby walls.** A separate finite theorem covers a negative-speed departure from 1191 in any of 137 facings. It uses +32706…+32750, −32078…−32014, −32006…−31996 and −31947…−31932. These include the [earlier glances](../instrumentation/fast-reset/after1191.md) and the new bypasses. All 60 static wall triangles whose vertex boxes intersect X 0…3300, Y −2750…−1700 and Z −7500…−4300 have one of 30 checked normal yaws. **Zero, one or two** intervening ordinary turns chosen from these normals before 1189/1190 cannot yield the travel sector −14592…−13984. This even allows repetitions and inaccessible orders. It leaves at least three intervening turns, other regions, other departure headings, other finish sectors and other actions open.

## Speed bounds for all walls

The proof decodes 1,126 mesh triangles and checks the complete ordered list of **606 static wall triangles** against the six collision groups. The JP and US lists and arctangent tables agree. Each row includes the normal yaw from the generated data, an endpoint region and six conditional upper bounds. A normal of +32768 represents the same direction as −32768. The endpoint must have X at least the triangle’s least X minus 100, and Z within its Z range enlarged by 100 on both ends. These are hypotheses, especially when several walls push in a single update.

The first movement crossing Z = 4067 is counted at magnitude at most C. Each later movement must lose at least one unit of magnitude. Allow total extra horizontal travel of at most 200 units over the path, including pushes and rounding beyond speed. These are the [steps assumptions](../proofs/Transport1042.v). The presets C = 360 and 377 are comparison budgets. Neither is a stage-wide maximum. No per-wall column requires that all controller histories meet its assumptions.

- **Direct** uses the straight-line distance lower bound from the crossing, assuming crossing X ≤ −5740. It is valid even with intervening turns if the endpoint chord is no longer than the path traveled.
- **Five cuts** uses the first five road cross sections through X = −4716, in the specified order. The checked triangle projections give a lower bound of 8283.65388 + 0.9927(X + 4716) + 0.1199(Z + 3712) on path length.
- **Nine cuts** uses the full [road test](../proofs/Transport1042.v) through X = 620. Its lower bound is 14132 + 0.97609(X − 620) + 0.21735(Z + 5702). Only apply it after those crossings. In particular, the earlier 997 approach does not normally qualify.

For each bound the proof takes the lowest possible displacement estimate D over the endpoint region. If k movements can cover at most k(C − (k−1)/2) + 200 and this is less than D, at least k+1 movements are needed. The endpoint magnitude is then at most C−k. The table tries k from 64 down to 1. If no value is certified it keeps the crossing cap. Unmet conditions invalidate the column, even if the displayed number looks useful.

| Wall | Road cuts assumed | Ceiling from 360 | Ceiling from 377 | Example magnitude on a prepared run |
| ---: | ---: | ---: | ---: | ---: |
| 997 | 5 | 329 | 348 | 339.777 |
| 1009 | 5 | 328 | 346 | 339.781 |
| 1205 | 5 | 330 | 348 | 336.781 |
| 1201 | 5 | 329 | 348 | 329.781 |
| 1191 | 9 | 319 | 339 | 319.781 |
| 1189 | 9 | 317 | 336 | 314.781 |

The rows bound separate endpoints. A higher later ceiling does not mean the route gained speed. Under the same loss assumptions, carry earlier limits forward and subtract the number of additional movements. These are upper bounds. None claims a controller witness at the upper endpoint.

**A sharper 997 test.** For X ≥ −1636 and Z ≥ −3340 after the five cuts, the length must exceed 11385.77. Preserving at least 339.776 magnitude with crossing cap 359.838 would need over 4039 additional units. With no excess the crossing must exceed 371.305. At cap 376.784 and excess ≤170 the remaining magnitude is at most 345.784. Adding the ordered contact constraints in `walking_order` for 1129 → 1209 → 1054 → 1156 → 997 raises the length floor to over 13730.76. At cap 376.784, keeping 339.776 now requires **over 115 units** of extra travel. This last calculation requires the explicit contact inequalities in the theorem. They are not guaranteed for arbitrary pushed positions.

## What the two supplied changes tell us

For row 5057 the [full input log](../instrumentation/fast-reset/reset-bypass.md#row-5057) has yaw 0 on 3629 at −361.780701. A supplied +1130 lets Mario turn on 1135 at +14384, then on 1009, 1205, 1014, 1201 and 1191. After 1191 he faces −32044. On 3674, on floor 1512 without a wall push, a supplied −7408 sets up the +314.780701 exit from 1189 at −14242 and +310.780701 at T11. He collects the box’s child star on 3853.

**Exact replacement by one or two ordinary wall turns fails anywhere on the static mesh.** The stronger `corrections` theorem checks all 150 distinct normal yaws on all 606 walls. The starting and requested facings are 0 to +1129 or +1130, and −32044 or −32045 to −7408 or −7394. Even letting Mario reach any wall, repeat it and ignore time and distance gives no match under the normal reflection guard. A third sign-changing reflection alone would leave the wrong speed sign. This does not exclude a different target, an earlier change to what reaches the window, or a different action.

For the exact reset at yaw zero, ordinary turns preserve even parity, so +1129 also fails by [parity](../instrumentation/fast-reset/before1184.md#what-rocq-rules-out) for any number of those turns. All 2,304 tested constant pads at each of the two windows per A history leave the measured motion unchanged. This JP test covers four updates in each window. It does not prove that no changing controller history could do better.

**[When to change direction](../instrumentation/fast-reset/position1136.md#connecting-the-two-searches).** With the controller state on 3628, try one early correction after a sample from 3628 through 3636 in +1096…+1160. The 11 full chains use 3629 and +1120…+1130. From each, try every second heading after 3671 through 3674. The 30 pair hits in 2,883,584 trials all use +1129 or +1130 then −7408…−7394 on 3674. All 30 supplied combinations collect in JP with A held and miss with A up. The original 1191 position works for this later change. The prior theorem covers the two named late endpoints only.

**[Wider timing and road checks](../instrumentation/fast-reset/steering-window.md#can-the-road-make-the-turn).** For the 11 early headings, vary all 65,536 late headings after samples 3650…3683 and follow through 3684. The only pairs are still the 30 from 3674. Reversing speed sign along with the late heading produces 30 negative-speed launches. A separate [three-movement return](../instrumentation/fast-reset/short1191.md) reaches the box star with a different starting position and speed, moving the supplied late change to 3673 on 1508.

**[Changing the approach through 997 and 1198](../instrumentation/fast-reset/link1198.md).** In the wall orders, compare row 14755 at controller speed with the +336.625 preparation. The first turn moves from 1001 to 997. For an example with no supplied speed, follow the prepared −5720 example from 3618 to 1508, then the −7344 example from 3673 to 1189. Use the row 48 drop example for the T11 contact. The 5766 examples give a second route with different timing. Both JP continuations collect with inherited A on 3851. The two prepared facings in each line remain open to controller search.

**[Getting −5720 from the controller](../instrumentation/fast-reset/heading3618.md).** Compare controller rows 4949 and 14966 against prepared row 48. All three start the wall search at yaw −5720 on 3618, then turn on 770 on 3619. The new charge preserves the peak speed and finishes earlier. The extra walking time leaves less speed at the first reflection. The separate 14966 exit and drop examples supply both speed and heading on 1508.

**[Two five-movement crossings at −5841](../instrumentation/fast-reset/join5841.md).** Compare the two controller cases via 1198 and 1197. Only the latter saves both movements through 1191. The prepared row 8866 example changes speed and facing on 1508 to −314.378357 and −7536. This reaches the T11 drop five movements later. The separate prepared −371 and −368.75 comparisons supply the 3618 position and velocity and then change only yaw after 3673. The JP runs verify the resulting pickups with inherited A. The ground calculator ends at the drop.

**[Compare the two approaches to 1001](../instrumentation/fast-reset/fast1001.md).** On 3618 the [west walk](../instrumentation/fast-reset/west1001.md) has yaw −5664 and 13.241241 less speed magnitude than the −368.75 target. It reaches 1191 five movements later. The fast row 13292 has 2.892700 more speed magnitude than the target, at yaw 0. The two prepared 13292 examples keep position and speed throughout. Supply yaw −5673 on 3618 and −7328 on 3673. The 9-unit difference is between two proposed headings. The controller still needs the full 5,673-unit turn from 0. The separate drop example begins after the second change. JP verifies the pickup on 3851 with inherited A.

**Next investigation.** Score the working departure from 1189 while allowing different approaches on 1508. Two [prepared approaches](../instrumentation/fast-reset/feed1191.md#using-the-earlier-1189-turn-to-collect) separated by about 93 units before contact finish the turn only 0.2 apart. Test access to 1041 at yaw −20696 and +321.642700 after 1186, or enter the 1189 approach later. The [repeated 1037 turn](../instrumentation/fast-reset/return1191.md) leaves X below 1347 under its single-push conditions.

## Reproduce the proof and calculator

The PSS discipline audit checks the modules in the import closure of `pss_speed_boundary`. In Ubuntu from the PSS project directory run

```sh
bash pipeline/discipline-check.sh --full-build --build-timeout 600 --assumption-timeout 240 \
    PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.LipTurns lip_turns_checked \
    PSS.Proofs.WallOrders wall_orders_checked
```

Building the module writes the computed table to `proofs/WallOrders.table.out`. If only this ignored output is missing while the object file is current, use `touch proofs/WallOrders.v` before the pipeline build to request recompilation. From the same project directory with Python 3 and Node available run

```sh
python3 -B docs/wall-orders.py
node docs/check-wall-orders.cjs
node docs/check-wall-events.cjs
node docs/check-controller-panel.cjs
```

The outputs are `build/pss-tyler/wall-orders.html` and `build/pss-tyler/wall-caps.csv` under the workspace root. The script checks the integer speed calculation for each exported row. The calculator is a search aid. Only the orders and hypotheses in the Rocq boundary are certified. The [997 controller tests](../instrumentation/fast-reset/to997.md#reproduction), [bypass screens](../instrumentation/fast-reset/skip1041.md#other-screens-and-reproduction) and [paired pickups](../instrumentation/fast-reset/reset-bypass.md#reproduction) have separate reproduction steps.

The [mesh reader](wall_geometry.py) compares JP and US collision and sine initializers. The page embeds 1,126 triangles and the game sine table and can be opened offline. The Node test runs the generated script, exercises the controls in a DOM stub and repeats the searches above. The JP comparison uses the local Python, project and movie variables from the [guide](guide.md). Run these from the workspace root.

```powershell
& $python -B "$pss/instrumentation/fast-reset/search-checkpoints.py" $movie
& $python -B "$pss/instrumentation/fast-reset/search-routes.py" $movie
```

The first script checks both A histories against the committed checkpoint data. Its optional `--write` regenerates those data. The second checks 102 updates across three prepared continuations per A history.

To record the optional offline examples, run the following from the workspace root. Use the same guide variables. The longer studies include a full stick sweep. Regenerate the HTML after changing the recordings. For a saved job pass `--job` and the path to the exported JSON in place of `--demos`. The result is printed as JSON.

```powershell
& $python -B "$pss/docs/wall-live.py" --demos
& $python -B "$pss/docs/wall-live.py" --studies
& $python -B "$pss/instrumentation/fast-reset/check_controller_search.py" --demos
python -B "$pss/docs/wall-orders.py"
node "$pss/docs/check-controller-panel.cjs"
```

The launcher uses the workspace copy of the floor 982 opening movie from the guide. The generated page embeds recorded traces when present. The tracked sources contain the queries and tests. The live runner and the calculator do not include the ROM or input movie.
