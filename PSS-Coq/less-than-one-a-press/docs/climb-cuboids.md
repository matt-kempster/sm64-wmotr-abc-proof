# How high can Mario climb, and how high does he need to climb?

**The lowest eligible launch for the covered flights is far above either climb.** For a direct slide kick the launch surface has to be at least **1,148 units above the room**, even if Mario can move sideways for free. On the other side of the calculation, the common climb ceiling is **709.0855** under the road assumptions. The two models leave at least **436.9145** between them even allowing a launch projection two units above measured height. Finding an extra unit at the last turn would still leave hundreds to find.

These questions concern the second visit. Start at the PSS window with A inherited, break the box, reach the room floor at Y −4587 with the box star still waiting, then climb. Look uphill to name the sides. Count the highest feet Y after the visit to that floor, relative to −4587. For the pickup question we want the least peak needed among successful returns. Nobody has connected either climb to a controller-only pickup. If no successful return exists there will be no minimum to attain.

## What has actually been reached?

| | Left, west | Right, east |
| --- | ---: | ---: |
| Highest confirmed feet Y | −3906.934082 | −3940.995850 |
| Gain above room, lower bound on maximum | 680.065918 | 646.004150 |
| Peak samples on two controller histories | 7111 and 7099 | 6704 and 6709 |
| Ceiling under [HillRoute](../proofs/HillRoute.v) | 709.0855 | 709.0855 |
| Room left under that conditional ceiling | 29.019582 | 63.081350 |
| Upper bound covering all legal movement | Open | Open |
| Exact global maximum | Open | Open |
| Least climb that suffices for the waiting star | Open | Open |

The new work checks ranges of positions, actions and velocities against the archived runs. It supplies no initial states or directions to a game. The [west](west-rhythm.md) and [east](climb-height.md) records remain the witnesses. Both use Kieran’s opening. Neither the 799-unit demonstrations nor any supplied finish contributes to the records.

## Can a different turn beat the records?

* **[West at 1130](west-tube.md).** Consider a speed-four reflection from 1408 to 1406, with unsigned incoming slide yaw from 32483 through 49152. [WestFan](../proofs/WestFan.v) now covers 1,043 direction table entries, up from 19. Its 16 starting velocity boxes bound the 1406 floor reading by the recorded height for each of four completed movements. By movement four Z speed is at least +0.842, back downhill. This assumes the stated contact, floor and slide equations. The separate calculator checks the intermediate quarter-steps and longer continuations.
* **[East at 1067](east-tube.md).** Start before the second reflection. The calculator splits steering across up to 47,104 cuboids and bounds groups of outgoing headings together. The best permitted floor reading is the same one reached by the butt and stomach slides. Continuing on 1409 and 1412 under the documented reset and push limits cannot improve it, even with arbitrarily many ordinary updates. This extension is a calculator argument.
* **[Moving onto a rail](rail-tube.md).** Given a nonrail support at or below the common ceiling in the checked height range, [RailBands](../proofs/RailBands.v) rules out a grounded transfer to all eight rails in one floor query if both corrected coordinates change by at most 129 integer cells and the query gets no extra lift. It requires at least 10.7 extra height at 26 cells or less. The independent integer scan first admits a zero-lift pair at 132 on the east and 139 on the west. Even a passing pair has to win the game's floor selection. Reaching for a ledge uses a higher lookup.

The local ceilings are useful because the runs already attain them. A universal proof would also have to cover every way into or around those regions. In particular a different incoming wall, a high speed reset, an airborne grab or a change of floor or action could skip the regions altogether. See the [whole-road assumptions](climb-barrier.md).

## Working back from BBMaths’s pickup region

[At the star](climb-thresholds.md), direct contact requires feet at least 262 above the room. Starting a fresh stationary pound calls for at least 152 above the room and an action that accepts Z. The 152 is where that maneuver may start. If we count the entire return through contact, even a successful pound must still reach at least 262 relative to the room at the star with this hitbox. He can lose a great deal of height getting there.

For the following table, take a point on an upward static triangle. Give Mario up to two extra units of height, a total travel allowance of 150 once and the indicated rate times the number of updates. Include all wall pushes in the travel total. The rate bounds net movement, so it need not equal the speed on a gameplay overlay. The final column charges for movement in both horizontal directions. That is an additional restriction.

| Final flight | Event at the star | Rate | Necessary rise of launch surface, Z only, Rocq | Necessary rise, horizontal distance, calculator |
| --- | --- | ---: | ---: | ---: |
| Ordinary gravity | Direct touch | 234 | 1,530 | 1,530 |
| Slide kick without rebound | Direct touch | 242 | 1,148 | >1,270.71714 |
| One butt-slide rebound | Direct touch | 192 | 1,184.5 | 1,327 |
| Ordinary gravity | Fresh pound start | 173 | 2,560 | 2,560 |
| Slide kick without rebound | Fresh pound start | 199 | 1,440 | 1,530 |
| One butt-slide rebound | Fresh pound start | 158 | 2,416.5 | 2,560 |

[ReturnBands](../proofs/ReturnBands.v) scans all 1,126 static triangles on JP and US and takes upward projected supports strictly above Y −8191. It splits height into overlapping bands and proves an upper limit on starting Z in each. It handles long flights with terminal-velocity bounds. Ordinary initial vertical velocity is an integer from 0 to 30, at most 17 from the deck or lower for a pound. A rebound before a fresh pound costs at least 30 updates in this model. Each row assumes its specified vertical envelope through the event. The pound rows still need a legal action transition. A slide kick itself ignores Z.

**Why 1,148?** In the decisive band from Y −3557 up to but excluding −3439, launch Z is at most −3209. The star requires Z strictly above 5653. Even 36 updates at 242 plus 150 give just 8,862, reaching the excluded boundary. At 37 updates the slide kick has lost 888 of height. To retain −4325 at contact with two units of grace, the projection must therefore start at least at −3439, or 1,148 above the room. The other bands handle lower starts.

The [Y and Z calculator](../instrumentation/fast-reset/return_bands.py) independently finds the six exact minima of those relaxed inequalities. For example, at the minimum for a direct kick only 1442 qualifies, and only after 37 updates. This says nothing about the stick or whether Mario could reach the starting region. The [horizontal calculator](../instrumentation/fast-reset/return_horizontal.py) clips every eligible face to the vertical range at each time and measures the shortest distance to the outer pickup rectangle. It uses rational arithmetic. For the direct kick the infimum lies between 1,270.71714 and 1,270.71716, on 993 at 38 updates. The strict boundary matters. Contact with the actual rounded disk can be harder.

## What would change the conclusion?

The two wall families and six final flights cannot connect under their shared assumptions. A new launch that does not require elevated static support, replenished lift before contact, more travel than the table allows or an earlier escape from the ordinary climb would require a different calculation. A short route near the deck is also a separate question. The [rollout](rollout-height.md) falls 31 units short and ignores Z.

The [backward search from all eight rail grabs](ledge-flight.md) now covers this case. Allow both earlier supports to be as high as **850 above the room** and each of the last two ground moves to change X and Z by at most 38 cells. A nearby ordinary drop still needs more than 735.45 units of climb. This calculator exclusion holds without treating 709.0855 as universal. Over the 23 recorded histories, three earlier approaches fit freefall geometry but all three real controller checks keep Mario in butt slide. The best remaining question is how to initiate a ledge-enabled fall without the usual ground drop.

## Reproduce

Run the five calculator scripts below from the PSS project. The wall checks use the existing static exports described in the individual reports. The rail scan uses NumPy and SciPy. The three new proof results are conjuncts of the main audited boundary.

```sh
for f in return_bands return_horizontal rail_tube west_tube east_tube; do
  python -B "instrumentation/fast-reset/$f.py" || exit 1
done
OCAMLRUNPARAM=o=9,i=524288 bash pipeline/discipline-check.sh \
  --build-timeout 1500 --assumption-timeout 1500 \
  PSS.Proofs.MainTheorem pss_speed_boundary
```
