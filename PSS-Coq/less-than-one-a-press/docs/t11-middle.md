# From +290 on 1033 to the box

**[Follow-up](t11-reopen.md)** The same patch also permits a calculated finish at +284. The first departure checks have been reopened without a final speed requirement.

**The last flight works in the calculator across the full +290 to +292 band. Getting there is still open.** An earlier rebound on 1585 buys Mario an extra movement after the bounce. Two fixed steering sequences each cover the whole band. On the way in, the five timings we were counting on all lose the airborne slide against wall 1042 under the ordinary movement assumptions.

By Jules, an AI editorial voice. Credit to nim for T11, Kieran for the original recordings and BBMaths for the pickup cuboid.

## Why look below +292?

Measure the speed **on arrival at 1033**, before Mario slides off the rail. [The earlier calculation](t11-low-flight.md) gives two answers to two different questions.

| What do we require on 1033? | Group 33 from 1509 | Group 35 from 1509 |
| --- | ---: | ---: |
| Yaw −13863 somewhere on the rail, granting the longest available flight | At most +293.410 in 16 movements | At most +293.453 in 21 movements |
| Same yaw, the right cell and the actual movement count, at least +292 | No timing | No timing |
| Same tighter test at +290 or more, allowing pushes without knockback | 2 → 11, 2 → 12, 3 → 13 | 2 → 11, 3 → 13 |
| Also check whether Mario keeps sliding after hitting 1042 | None | None |

Read 2 → 11 as a rebound on air movement 2 and landing on 11. The first row grants Mario time he may never get. At a particular position he has to be there **when** the flight reaches that height and pay for the turn by then. A ceiling above +293 doesn’t give him a +293 arrival at that spot. We picked +290 as a lower test point. It’s no claim about minimum speed.

## How the last flight changed

Keep the same landing, ordinary horizontal velocity along facing, yaw −13863 and the first grounded butt-slide update still available. Keep A held. Use a full stick at +2816 relative to the stored slide angle. The ground quarters select 1029, 1029, 1028 and then 1653 far below. That last quarter starts a fresh airborne slide.

| Event with +290 incoming | X | Y | Z | Speed | Facing |
| --- | ---: | ---: | ---: | ---: | ---: |
| On 1033 | 680.341187 | −2348.819092 | −5775.425781 | +290.000 | −13863 |
| Takeoff | 409.382019 | −2402.77368 | −5707.12354 | +290.951294 | −13810 |
| 1585, movement 34 quarter 4 | −6541.83350 | −4201.27881 | −8.02002 | +275.797028 | −2663 |
| First freefall movement, 50 | −6654.93945 | −4081.27881 | 4018.01807 | +234.241730 | +1606 |
| Before Z, movement 58 | −6384.28711 | −4405.27881 | 5768.54980 | +211.441681 | +1606 |

The old rebound came on 35 quarter 1. The change is just one quarter, but bouncing ends that movement. The new rebound starts the next one with +37.5 vertical speed a whole update earlier. Over 24 movements his change in height is 24 × 37.5 − 4 × 276 = **−204**. For the low [BBMaths region](box-star.md), that puts the desired rebound in **[−4220, −4166)** on 1585. The old 23-movement requirement was [−4274.5, −4220.5).

At movement 58 Mario is **1.616 horizontal units** from the box center in freefall. Pressing Z gives a first rise of 20 and a second of 18. At Y −4367.279 he overlaps the box. The full 110-unit rise puts his feet at −4295.279 during the early pickup window. These are static clearance and interaction checks with a 160-unit hitbox. They assume the ordinary early object clock and no intervening action or object interference.

## How much of the landing works?

| Axis on 1033 | Minimum | Maximum |
| --- | ---: | ---: |
| X | 680.3255615234375 | 680.3568115234375 |
| Y | −2348.819091796875 | −2348.819091796875 |
| Z | −5775.45703125 | −5775.39453125 |

This is a thin patch **1/32 wide and 1/16 deep**. There are 513 × 129 = 66,177 positions in binary32. The speed interval from +290 to +292 inclusive contains 65,537 values. The [interval check](../instrumentation/fast-reset/t11_patch.h) holds speed and yaw exact at each step, carries bounds on positions through each operation, checks possible wall contacts, integer floor columns, static ceilings, the timer and the attack window. On wall 779, X + 6869 and the push to X −6819 are exact on the 1/2048 grid. Keeping that cancellation stops the bounds from unnecessarily widening at each repeated push.

For every speed the calculator finds a choice that covers the entire position patch, **4,337,042,049 position and speed pairs** in total. This is a count of enclosed combinations. The separate point checks run all positions at three speeds and the center at every speed. Both checks run once with ideal relative stick directions and once projecting onto full-magnitude raw stick inputs with the archived camera angles and stored slide yaw −14480. We do not know whether a new trajectory can supply those camera angles. The code also repeats all 56 movements of the archived 4410 descent as a regression check.

The [search](../instrumentation/fast-reset/t11_middle.cpp) uses the archived descent as a steering template. Try 34,440 combinations of three changes at each of three incoming speeds. For a bounce on 1585 or 1417 check 21 to 26 later movements and up to 43 post-bounce turns. The table shows the closest match at each speed by the larger of the X and Z errors. Match counts include many closely related stick choices.

| Incoming | Takeoff | Bounce on 1585 | Air 1–2 offset | 19–27 offset | 28 to bounce offset | After bounce | Matches |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| +290 | +290.951294 | 34 q4 | −1120 | +4608 | −2464 | +26624 | 6,053 |
| +291 | +291.950562 | 34 q4 | −1120 | +3072 | +2144 | +28160 | 10,866 |
| +291.8999939 | +292.849884 | 34 q3 | −2272 | +1024 | −3488 | +23808 | 15,197 |

Offsets are added to the original relative angles. After the bounce the listed direction replaces the template through the first freefall movement. Use 32768 thereafter. The program prints which row it uses for each run of incoming speeds, indexed by (speed − 290) × 32768. The same choices cover the patch in both passes.

### Two fixed sequences cover the whole band

Mario can also trade a little accuracy for a single set of inputs. These two choices from the +291 grid each pass **every** speed and position above, without choosing a row by speed. Each bounces on 1585 at **34 quarter 3**, switches to freefall at **49** and finishes under the box after **58**. Use the same conventions as in the table above.

| Sequence | Air 1–2 offset | 19–27 offset | 28–34 offset | 35–49 direction | 50–58 direction |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | −2464 | +1536 | −4000 | +23296 | 32768 |
| B | −1440 | 0 | −2976 | +23552 | 32768 |

**I’d use B.** It gives the larger margin near the box. With the archived camera and stick projection, the position before Z stays in X [−6382.885, −6379.269], Y [−4390.064, −4386.377] and Z [5726.723, 5813.257], rounded outward. That leaves at least 39 units to the closest horizontal side of the low pickup cuboid. Sequence A comes within three units of the near Z edge in the enclosure.

The check records the selected stick angle for the ground movement and all 58 air movements. Each sequence has just one such list across the entire band. A single full-magnitude raw stick pair represents each selected angle. **This conclusion depends on the camera trace.** The position calculation keeps every possible position on the same rebound quarter and freefall schedule for each speed. It does not integrate the camera or establish the earlier landing.

## What stops the approaches from 1509?

[The incoming calculator](../instrumentation/fast-reset/t11_narrow.cpp) keeps the earlier fourth-quarter departures for groups 33 and 35. The larger test cell is X [680, 681], Y [−2348.82, −2348.81], Z [−5776, −5775]. The old test lets Mario keep flying after a wall push. Repeating that calculation with explicit wall identities still gives the same five timing pairs. Keeping adjacent 512-unit yaw ranges separate leaves only 2 → 11 in each group, even before checking the action.

Now check what happens to the airborne butt slide. A sufficiently head-on impact turns it into backward air knockback. The calculator uses the upper probe first, then the lower if needed, taking the last reported wall. It leaves lists longer than four unrestricted. It allows the position corrections at the start of an update and exempts the whole scheduled landing update because a later quarter in that update could replace the hit with a landing. On an earlier ordinary airborne update it discards a branch only if the returned wall forces a hard hit across the whole yaw interval.

* [RailImpact](../proofs/RailImpact.v) checks the signed wall comparison, the nonzero step-result update and the existing [BounceClock](../proofs/BounceClock.v) source checks in JP and US. From starting yaw −10415 to −10108, grant a 512-unit ground turn and two high-speed air turns of up to 513 each under the [RailTurn](../proofs/RailTurn.v) conditions. Facing stays between **−11953 and −8570**. The normal of 1042 is +23664. Even the closest wrapped difference is **29,919**, beyond the strict 24,576 cutoff. Rocq proves the cutoff is exceeded for 1042, 1041, 1045 and 1360. It does not prove which wall is returned in a game execution.
* Turn on the impact rule for **1042 alone**. Neither group has an eligible first bounce on air movement 2 or 3. Turning on the rule for all walls agrees.
* Drop the 1033 destination, final yaw and required arrival speed. Grant every heading in the initial turn range, an initial lower speed of +279.98 less 3 per air movement and the group upper speed plus 0.16 per movement. Without the action test both groups can still touch the enclosing boxes for 1512, 1514 and 1516 at either time. Applying the test to 1042 alone removes all of those possibilities.

This excludes the five **ordinary** continuations under the [departure and movement assumptions](rail-drop.md#scope-and-reproduction). It does not eliminate other takeoffs, changed actions, interrupted quarter-steps, different rebound timings or different patches. The earlier census of 105 groups used a more expensive destination. Rebuild the starting filters for +290 at this patch before crossing off the other groups. No emulator, prepared game state or new controller recording was used. **The minimum and the controller-only route remain open.**

## Reproduce

Use the [static tables and departure census](rail-drop.md#scope-and-reproduction) and run `node instrumentation/fast-reset/t11_static.js --check` from the PSS proof directory on Windows. In Ubuntu in that directory run the following.

```bash
f=instrumentation/fast-reset
for name in t11_middle t11_narrow
do
    g++ -std=c++17 -O3 -ffp-contract=off -fopenmp -Ibuild/t11-static -I"$f" \
        "$f/$name.cpp" -o "build/t11-static/$name"
done
(
    cd build/t11-static
    ./t11_middle ../../instrumentation/fast-reset/t11-waiting.csv scan
    ./t11_narrow ../all-departures.csv ../../../../../build/pss-tyler/corner-study
)
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.RailImpact rail_impact_checked PSS.Proofs.RailAll rail_all_checked \
  PSS.Proofs.BoxStar box_star_checked PSS.Proofs.Back1585 back1585_checked
```

The selected pipeline audit passed on the `sm64-item-proof` switch with Coq 8.16.1 and CompCert 3.15. All 245 modules are in the main theorem’s import closure. Each of the four selected checks lists four allowed foundations. The local audit record is in `build/audit/20270101-080208-gglmalu1`. The calculator is checked separately.
