# Can floor 982 deliver the shifted landing?

**[The six direct launches from 1597](direct1597.md)** All six put the road too close for the timed switch into freefall on the tested approach. In a supplied JP comparison, Mario landed and relaunched near (1505, −2786) only after we gave him a spent bounce or started him in freefall.

**[Two independent problems with the 1591 flight](flight1591.md)** The ordinary approach to 1597 fails the height test. Supplying the later bounce allows a fast enough turn, but the forward and backward position ranges are already separate after 26 movements.

**[Fourteen elevated rebounds](rebound14.md)** None of the 4,225 distinct supplied states that reached the box’s hit area in the aligned search passed the ordinary takeoff test. The forward search finds different candidates on 1597, 1599 and 1601.

**[Floor 1244 follow-up](climb1244.md)** The +282.200 estimate below already grants the full slope boost. At the recorded velocity the best hypothetical slide gives +273.650. A first-update takeoff anywhere on 1244 with at most one ordinary rebound also falls short of both height requirements. The earlier height screen below allows an extra supported quarter.

**The fast returns from floor 982 have enough speed near the corner. They travel in the wrong direction.** A direct drop that already points at the patch runs into a different problem. Mario cannot descend fast enough before leaving it. An earlier airborne turn or a rebound gives him more time, but the remaining approaches in the calculator need him much higher up the road.

[Guardrail overview](rory-pin.md) · [Quarter-one pair](pin-shift.md) · [Where to press Z](box-star.md) · [Rocq](../proofs/PinFeed.v)

The goal is a controller sequence from normal entry, with A already held and no new press. I have neither a controller solution nor an impossibility proof for the full level. The comparisons below use the static calculator and Rocq. A JP replay label refers to an earlier recorded test.

## A second way to finish

Both examples land at X 1494 and Z −2786, make the lower 894 and 1050 contacts on the first ground quarter and leave on the second quarter. Both take a rebound on 1585, switch to freefall and reach [the pickup region](box-star.md). The approach that leads into this landing is the missing part.

| Supplied landing | Speed | Facing | Sideways | Distance from the box center at Z input |
|---|---:|---:|---:|---:|
| Freefall | +291.015625 | −23572 | +10 | 20.159 |
| Airborne butt slide with a previous bounce | +291.265625 | −23216 | 0 | 16.000 |

The [second landing](../instrumentation/fast-reset/pin_feed_actions.md) uses the fact that Mario has already spent his first bounce. This lets him land in butt slide and immediately relaunch, resetting the timer. It avoids having to supply the sideways component on the last poll. At this center the calculator found 42 consecutive successful full-strength direction bins on the first slide, from −3968 to −3297 relative to stored slide yaw. Rocq proves that **whatever the camera and stored slide yaw**, a legal full-strength stick can reach the first 288 yaw values in that interval. It also checks the first two ground quarters at the illustrated input for both regional builds. The full set of flying inputs and their camera history remain unverified.

## Why an ordinary direct fall fails

For the entire rectangle X 1489…1512 and Z −2788…−2765, [PinFeed](../proofs/PinFeed.v) proves two incompatible bounds on a direct approach.

* **Room for at most 17 quarter-steps.** At each air quarter grant any facing from −23632 through −23201, speed +287…+410 and up to 10 sideways either way. Even with this freedom, X decreases at least 52 and Z decreases at least 41.15. The weighted coordinate 104X − 100Z drops at least 600. Checking every live support triangle in the generated JP and US meshes leaves no starting point for 18 such steps. This allows the launch up to 131 east of the support point and up to 131 either way in Z.
* **At least 21 quarter-steps to land from above.** At that rate the road slopes away too fast for vertical speed −16 or gentler. A normal departure with nonnegative vertical speed loses at most four per completed update. It needs five full updates and at least one more quarter to get low enough. This assumes the last quarter starts at or above the projected 1220 or 1541 road and ends at or below it, with the height tolerances in the theorem.

These statements require uninterrupted motion within the heading and speed bounds. A turn outside the band or an intervening push can break the first premise. A separate theorem excludes a last wall correction at least one quarter back under the explicit `adjusted` conditions, including projected Y at most −1450 and bounds on the total push. The eastern edge cases require another four quarters above the road with at most 0.1 height gain. A wall push outside those limits remains open.

For the +290.5…+291.5 freefall band, the [action check](../instrumentation/fast-reset/pin_feed_actions.md) also found no static support in 684 jump-kick timings. With +9.5…+10 sideways at the end, the last three update starts had less than 175 clearance. The slide timer requires more than 500 to transfer then.

## Working back from both finishes

The [backward calculator](../instrumentation/fast-reset/pin_feed_inverse.md) starts with all real X and Z in the landing rectangle. The freefall target covers +288.390625…+291.5, facing −23600…−23505, with +9.5…+10 sideways. The aligned target covers +290.5…+292, facing −23248…−23201 and no sideways. It allows turning by up to 512 per airborne slide update, uncertain wall pushes and all four possible landing quarters. It uses ordinary gravity with no canceled movement, new air action or intervening vertical correction.

| Approach | Timing cases | Excluded by calculator | Unresolved | Lowest remaining support Y, rounded down |
|---|---:|---:|---:|---:|
| Freefall from vertical speed zero | 648 | 648 | 0 | — |
| Airborne slide to freefall, no bounce | 544 | 492 | 52 | −214 |
| Bounce then transfer to freefall | 11,080 | 10,850 | 230 | −559 |
| Bounce then stay in airborne slide | 11,912 | 11,844 | 68 | −906 |
| Total | 24,184 | 23,834 | 350 | |

A timing case can represent many positions and inputs. An unresolved box only means some floor might fit. The numbers are calculator results. They do not measure the odds of success.

## What the earlier approach needs

In the remaining transfer cases there are at most 46 air updates including the last partial one. In the aligned cases there are at most 34. [Rocq](../proofs/PinFeed.v) bounds the positive air-speed increase by 0.153 per update under the ordinary high-speed formula. Grant up to five upward snaps of 79 units between the decision to start sliding and the support check. Combining these bounds gives the following necessary conditions, conditional on the timing and height envelopes.

| Branch | Minimum Y before the launch maneuver | Required speed entering flight | Best generous estimate in the [forward scan](../instrumentation/fast-reset/pin_feed_high.md) |
|---|---:|---:|---:|
| Transfer to freefall | −954 | Above +281.35 | +270.529, even allowing Y down to −985 |
| Stay in airborne slide | −1301 | Above +285.29 | +282.200 |

**What does the 3.09 gap mean?** It compares the rounded numbers for launching toward Rory’s corner. The slide needs at least +290.5 at the landing and has at most 34 air updates to gain speed. Subtracting 34 × 0.153 gives +285.298 at launch. The best estimate with unrestricted facing is +282.200378 on 1244, starting at +277.783844 and granting a favorable slide immediately. Using the unrounded numbers leaves about **3.10** to find. Requiring a suitable slope and downhill facing drops the best estimate to +268.314728, about **16.98** short. Neither estimate establishes a controller launch. The position, rebound and landing direction still have to work together.

For freefall, +288.390625 minus 46 × 0.153 gives +281.352625. The +270.529297 estimate includes positions up to 31 units too low. Even this generous comparison falls short by about 10.82. These are necessary speeds for the timing cases above. A different flight or an extra source of speed could change them.

The forward scan used 15,254,833 saved or projected starting rows plus an overlapping return bank. It granted a fresh slide in a favorable direction, including where camera control is uncertain. Its launch estimate depends on the incoming slide vector matching the speed magnitude and the stated rounding allowance. Only a subset of starts have been checked with the emulator. This does not establish a global speed ceiling.

The [first-drop scan](../instrumentation/fast-reset/pin_feed_982.md) found 1,234,006 retained first drops fast enough by a generous speed test alone. They all go uphill. Even the nearest starts at least 17.972 units uphill in Z. Rocq shows that an uncorrected positive flight with speed 35…480, heading cosine at least 0.72 and up to ten units sideways cannot return from Z ≥ −2748 to Z ≤ −2765. The earlier JP example at +304.384 is already west of the patch.

The [expanded turn test](../instrumentation/fast-reset/pin_feed_982.md#extend-the-turn-back-to-the-first-saved-walk) tried every single heading replacement from the first saved walk on four JP approaches, plus a separate pass granting a speed reversal at that update. Among 42,336,256 trials, the 432 first drops with enough potential speed and the desired facing were all west of X 1489 and moving farther west. No ground state matched the requested position, speed and facing together. The extended pass uses the floor class before the ground step and static ceiling tests. It treats every heading replacement as available even when the controller cannot make it.

## What remains open

A separate high landing that restores control, multiple action changes before the first drop, an earlier charge or vertical correction, or a finish outside these velocity bands can still change the outcome. A useful new observation would be an approach meeting one row of the height and speed table simultaneously. A path straight to the [box-star region](box-star.md) could skip the guardrail entirely.

## Reproduce

The individual calculator notes give commands and data requirements for Ubuntu-24.04. In Ubuntu from the PSS proof directory run

```bash
bash pipeline/discipline-check.sh --build-timeout 600 --assumption-timeout 240 PSS.Proofs.MainTheorem pss_speed_boundary PSS.Proofs.PinFeed pin_feed_checked PSS.Proofs.BoxStar box_star_checked
```

The selected audit passed using Coq 8.16.1 and CompCert 3.15. All 144 modules connect to the main theorem. Both local statements used four allowed foundations, the main boundary six. The audit checks proof hygiene and linkage. The calculator sweeps and gameplay reachability remain separate.
