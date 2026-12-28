# Controller changes before wall 1050

We can get the sign of Mario's speed right and still travel the wrong way.
The [earlier walk via 1188](#closest-approach-via-1188) gets Mario within
3.166 units of the pin at +296.886. He is still moving uphill in deceleration.
The first survey below starts with a later walk.

## Reproducing the comparison

Run `pin_before_inputs.py build/pss-tyler/into1044/fast44.m64 --search --earlier --poll --variants --confirm`
from the workspace root with the local JP Wafel Python. The first sweep also
uses `build/pss-tyler/joint3603/angles`. This uses the same castle setup, normal
window warp, Kieran opening and backward approach as `pin_backward_inputs.py`.
All subsequent changes are pad inputs. Branches restore complete checkpoints.
The speed cutoff 281.6334228515625 is a comparison target for Rory Coughlan's
pin. It is not a universal necessary condition.

* **Two walking inputs.** The stick table yields 462 distinct walking facings
  on 3626. Keep the first stick per facing and cross each with 17 C-up stick
  choices around the reference on 3627. Of 7,854 inherited-A trials, 711
  reached floor 1541 or 1220 above the magnitude cutoff. Only 102 had positive
  speed, all via 1202 and 1191. None of the 711 had negative X or negative Z
  velocity. The closest positive pass used (−49, −121), then (−59, −125).
  Sample 3702 had +286.689056 and yaw +5 on 1220.
* **Earlier input and camera.** Cross 480 sticks at 3602 with three camera
  choices at 3604 and seven final stick pairs. Of 10,080 inherited-A trials,
  634 reached the road at speed, 401 with positive speed and 68 with both
  positive speed and negative X velocity. None reached it with negative Z
  velocity. Both sweeps check samples 3670–3714 while speed magnitude stays
  above the cutoff and X ≥ 300, Z ≥ −6200 on the tested road. The first
  sweep stops at the first airborne action. The second retains airborne
  actions separately and also requires Y ≥ −2300 for scored samples.
* **Late steering.** On the original approach each start from 3683 to 3698
  inclusive tested every combination of B, Z, L, R and four C buttons at five
  sticks, followed by a centered poll. All 40,960 tests across both A histories
  preserved action and measured motion on both polls with both camera flags
  still set. Eight representative approaches also tried 30 movement choices
  starting on each sample 3680–3706 under both A histories (12,960 branches).
  This includes delayed C-up, braking with B, kick, dive, crouch and steering
  inputs. Some affected freefall. None produced braking or the desired fast
  westward/downhill road arrival through the first update below the speed
  target or sample 3714, whichever came first.

## Closest road approach from the later walk

Use (112, 48) at 3602, camera button mask 2 at 3604, (−49, −121) at 3626 and
C-up with (−59, −125) at 3627. Keep the other backward-route inputs.
The sign changes now follow 770 → 779 → 770 → 772 → 1212 → 1059 → 1007 →
1201 → 1191. Wall 1050 still pushes Mario, without reversing him.

| Sample | Floor | X | Z | Speed | Yaw | X velocity | Z velocity | 1050 pushes |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3701 | 1584 | 1505.026 | −2979.724 | +282.647858 | −15 | −0.434 | +282.648 | 4 |
| 3702 | 1220 | 1505.614 | −2700.074 | +281.647858 | −15 | −0.432 | +281.648 | 2 |
| 3703 | 1220 | 1505.186 | −2420.813 | +280.647858 | −15 | −0.431 | +280.648 | 0 |

The middle sample is 89.816 horizontal units from (1480, −2786.16).
A different branch using (−56, −88) at 3602, mask 2, then (−79, −118) and
C-up (−57, −125), gets within 46.077 units on sample 3707. It is already
in freefall over 1653, at +281.634857 with velocity (−208.387, +189.454).
That branch also moves uphill. Repeating both with A released reproduced
position, speed, yaw and floor throughout 3626–3716.

These finite JP comparisons do not establish a pin entry, a star pickup or
an impossibility proof. A route aimed into the corner still needs a downhill
turn before the approach or a different way to regain steering.

## A faster return from the earlier rear walk

The earlier result above is local to the late walk. A second survey found
a much closer positive pass and a separate backward pass with the right
facing. The surveys used the same opening and pad-only play from the warp.
Use the same script and movie with `--forks --quick --dense --rematch --exit-menu --tune`.
The prefix numbers below are one-based lines in
`build/pss-tyler/drop-direction/paths` from [turn_before_drop.py](turn_before_drop.py).
After the specified C-up poll use (0, −120) with no extra buttons once and
then center. The A bit stays on in the inherited-A tests and off in the controls.

### Closest approach via 1188

Start from quick prefix 1896, replace 3589 with (−45, −79) and 3600 with
(−2, 101), then C-up with (8, −46) at 3607. The sign-changing contacts are
1135 → 1008 → 1200 → 1194 → 1188. Mario leaves 1188 at sample 3673 with
+305.885925 and facing −4196. He keeps this facing during the 1050 pushes.

| Sample | Floor | X | Z | Speed | Action |
| --- | --- | ---: | ---: | ---: | --- |
| 3681 | 1584 | 1504.586 | −3056.425 | +297.885925 | Decelerating |
| 3682 | 1541 | 1476.838 | −2786.004 | +296.885925 | Decelerating |
| 3683 | 1653 | 1447.942 | −2718.307 | +295.885925 | Freefall |
| 3684 | 1653 | 1332.313 | −2447.418 | +294.535919 | Freefall |

At 3682, six pushes from 1050 put Mario within 3.166 horizontal units of
(1480, −2786.16). His stored velocity is (−116.552, +273.051). He is already
heading uphill and both camera flags are still set. They clear at 3684,
after he has fallen off the road. Changing both earlier sticks within a
±3 square each (2,401 trials) brought Z to −2786.154 at +296.877167 using
(−45, −77) and (−5, 98). X remained 1476.838 on that best pass. No trial
produced positive-speed southwest motion on 1220 or 1541 in the scored window.

### Two different 890 turns

* **Earlier.** Use quick prefix 1865 with C-up (8, −46) on 3608. Reflections
  go 1135 → 1007 → 1204 → 1015 → 1201 → 1022 → 1184 → 1186 → 1048 → 890.
  At 3680, 1186 gives −310.343475 and yaw +24912. At 3684, 1048 gives
  +306.343475 and yaw +7978. At 3688, 890 gives −302.343475 and yaw +24790
  at X 2225, Z −2838.124. The heading looks promising but Mario moves west
  and uphill. At 3691 he crosses floor 1220 at X 1603.939, Z −2191.787.
  He falls off at 3692, missing the return collision.
* **Later.** Use prefix 1865, replace 3598 with (−122, −45), append
  (39, 80) at 3608 and use C-up (11, −59) at 3609. The last turns are
  1183 → 1048 → 890 → 1050. At 3701, 890 gives −288.238983 and yaw +21036
  at X 2225, Z −3215.766. This line actually reaches 1050 at 3704.
  The result is +285.238983, yaw +11854, moving east and uphill.

### Scope of the new searches

* Four final walking sticks per 3,573 archived prefixes gave 14,292 trials.
  Stop at the first airborne action, speed magnitude ≤282.6334228515625 or
  after 3730. Of these, 63 had negative exits on 1185 and 47 on 1186.
  Only the latter had any exits in +23796…+27632 (31 trials). None
  landed in +24529…+24544. The closest had yaw +24912, 368 units away.
* Of 5,760 local stick variants around 1865, 3,095 left 1185 or 1186 at
  high negative speed in that broad facing interval. Every one of those
  encounters led to a reversal on 1048 next.
* A seeded 16,000-trial test varied one to three earlier sticks across six
  prefixes and varied C-up timing. Of 426 negative westward 890 departures,
  236 had yaw +24790 and 190 had +21036. The +24790 departures all dropped.
  Of the +21036 departures, 189 hit 1050 before the search stopped. The
  best straight projection of a +24790 departure crosses X 1480 at Z −2063.749,
  around 722 units too far uphill. This projection only ranks candidates.
* Both A histories reproduced position, speed, facing, floor and action on
  the three listed routes. For each history and route, try 30 movement
  schedules starting at each sample 3599–3611 or 3670–3707. Across 9,180
  branches, none produced braking or positive southwest motion on either
  target floor while tracking speed magnitude ≥281.6334228515625 through
  3714 or until the first speed drop below the cutoff. No tested late
  intervention changed motion on the target floors at that speed.

These results leave open other earlier input histories. In particular the
heading match on 890 and the position match on 1541 occur on different runs.
