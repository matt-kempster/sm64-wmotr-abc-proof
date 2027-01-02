# When does the airborne slide actually become freefall?

Imagine a rebound at the end of airborne slide movement 19. Mario hits the floor, the game applies gravity and his downward speed reaches −75. A sufficiently flat floor allows the first bounce and sends him up at +37.5. Keep A held for the next 11 movements and his vertical speed at the first possible switch is +37.5 − 44 = **−6.5**. Release it immediately after the bounce and the first of those 11 updates can give +37.5 ÷ 4 = +9.375. The remaining ten subtract 40, leaving **−30.625**. This example tests the clock arithmetic. It makes no claim about whether the road actually provides that bounce and the necessary clearance.

## The order matters

* A grounded butt slide can leave the floor with upward speed zero. Setting the airborne action resets its timer.
* Each ordinary airborne butt slide update increments the timer **before** steering. If the new value exceeds 30 and Mario's feet are **more than 500** above the selected floor, his action becomes freefall. At least 30 slide movements must have completed. The switch consumes no extra movement.
* Gravity runs even on the first bounce update, before the game negates and halves the vertical speed. The bounce leaves the timer running. A second landing leaves this action and ends the segment.
* Setting freefall records a new peak height. Neither the slide nor freefall selects a jump impulse in the airborne setter. Both use the ordinary gravity branch in the model unless the special ascent condition is active. The airborne slide has the jump-height flag, so when Mario rises faster than 20, releasing A can replace one subtraction by four with a division by four. At most one division can matter because the result is already at most +9.375. Freefall lacks this flag.

[MidairClock.v](../proofs/MidairClock.v) reads the generated JP and US action switch, the peak and flag assignments and the gravity call. It reuses [BounceClock](../proofs/BounceClock.v), [Landing1494](../proofs/Landing1494.v), [LiftEntry](../proofs/LiftEntry.v) and [BounceLift](../proofs/BounceLift.v) for the timer, launch, rebound and gravity instructions. These are local source checks. They leave the actual dispatch and the collision geometry as separate obligations.

## How many starting vertical speeds are there?

Let **j** count completed slide movements through the first bounce and **k** count the ones after it. The timer needs **j + k ≥ 30**. The ordinary bounce gives min(2j, 37.5). Each later ordinary movement subtracts four down to −75. The extra ascent branch is allowed on any eligible movement. This is generous about which inputs and flags can be present.

For the catalogue we can replace any j above 30 with 30 because the launch speed and timer eligibility have both saturated. Even the largest rebound reaches terminal speed again after 29 further updates. Without a rebound, Mario is already at **−75** when the timer first permits a change.

| Input policy during the preceding airborne slide | Distinct vertical speeds in the enclosure |
|---|---:|
| Inherited A held, ordinary gravity | 61 |
| Inherited A may be released, including the held case | 198 |
| Additional values from the second check | 137 |

The proof works in eighths of a speed unit and checks the binary32 tick, ascent comparison and quarter-step displacement across all 901 values in the working range. It proves that every switch under the local recurrence belongs to the corresponding list. **An entry in the list may be physically unreachable.** Two different earlier bounces can also give the same speed. The approach calculation must retain both histories.

## Turning a landing height into a transition height

Start with the height just before Mario snaps onto 1033. For every accepted air quarter, subtract one fourth of the vertical speed for that movement, working back to the switch. The proof bounds the error on this recovered height by **one unit per 2,048 quarters**, or at most 0.06640625 for 34 full movements. The calculator allows extra slack. This statement assumes normal quarters with pre-step Y between −8170 and +8170 and no intervening snap, wind, ceiling or canceled quarter.

After 29 complete freefall movements, every listed speed becomes −75. At 35 movements and beyond, the last six therefore have the same vertical speeds. The [long-flight projection argument](t11-forward-band.md) applies if the final six require 2X − Z above 10126 and the earlier wall queries obey their stated bounds. These numerical premises are calculator checks. The proof of the quarter cost and the in-bounds contradiction comes from [FreeRail](../proofs/FreeRail.v).

### Reproduction

The selected PSS discipline audit compiled the capstone and checked the new theorem against the four allowed foundations. It found all 252 modules in the capstone’s import closure, no proof holes and no integration problems. The older 134-case freefall calculation also reproduced with the revised probe code.

From the PSS project run

~~~bash
OCAMLRUNPARAM=o=8,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MidairClock midair_clock_checked
~~~
